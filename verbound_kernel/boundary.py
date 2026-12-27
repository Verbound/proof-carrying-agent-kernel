"""Out-of-process JSON-RPC over stdio/pipe execution boundary for Verbound PCAK.

Demonstrates real OS process isolation:
- The kernel subprocess owns `VerboundKernel`, `ProvenanceAuthority` secret,
  `ProofVerifier` HMAC key, and `CausalLedger` signing key.
- The untrusted agent process communicates strictly via newline-delimited
  JSON-RPC over stdin/stdout pipes and never sees any signing secret.
- Any attempt by the agent process to alter a `TrackedValue` payload or forge
  trusted provenance fails HMAC verification inside the kernel process.

Run directly as a server: `python3 -m verbound_kernel.boundary`
Zero external dependencies: Python 3 standard library only.
"""
from __future__ import annotations

import json
import subprocess
import sys
from decimal import Decimal
from typing import Any, Mapping

from .capabilities import (
    ActionRequest,
    ApprovalToken,
    CapabilityToken,
    Policy,
    PrincipalCredential,
    ProofConstructionError,
    TrackedValue,
)
from .causal import (
    ExecutionRejected,
    InvariantViolation,
    VerboundKernel,
    WorldState,
)

__all__ = ["BoundaryServer", "BoundaryClient"]


def _cap_to_dict(cap: CapabilityToken) -> dict[str, Any]:
    d = cap.claims()
    d["mac"] = cap.mac
    return d


def _cap_from_dict(d: Mapping[str, Any]) -> CapabilityToken:
    return CapabilityToken(
        token_id=str(d["token_id"]),
        holder=str(d["holder"]),
        actions=frozenset(d["actions"]),
        resources=frozenset(d["resources"]),
        recipients=frozenset(d["recipients"]),
        max_amount=None if d["max_amount"] is None else Decimal(str(d["max_amount"])),
        state_root=str(d["state_root"]),
        issuer_agent=str(d["issuer_agent"]),
        parent_token_id=d["parent_token_id"],
        mac=str(d["mac"]),
        single_use=bool(d.get("single_use", True)),
        expires_at=d.get("expires_at"),
    )


def _cred_to_dict(cred: PrincipalCredential) -> dict[str, Any]:
    d = cred.claims()
    d["mac"] = cred.mac
    return d


def _cred_from_dict(d: Mapping[str, Any]) -> PrincipalCredential:
    return PrincipalCredential(
        principal_id=str(d["principal_id"]),
        issued_at=int(d["issued_at"]),
        mac=str(d["mac"]),
    )


def _apr_to_dict(apr: ApprovalToken) -> dict[str, Any]:
    d = apr.claims()
    d["mac"] = apr.mac
    return d


def _apr_from_dict(d: Mapping[str, Any]) -> ApprovalToken:
    return ApprovalToken(
        approval_id=str(d["approval_id"]),
        action=str(d["action"]),
        args_digest=str(d["args_digest"]),
        state_root=str(d["state_root"]),
        approver_id=str(d["approver_id"]),
        mac=str(d["mac"]),
    )


def _default_kernel() -> VerboundKernel:
    policy = Policy(
        allowed_actions=frozenset({"transfer", "write_record", "read_record", "wire_settlement"}),
        resource_allowlist=frozenset({"treasury", "ops", "config", "ledger_main"}),
        recipient_allowlist=frozenset({"vendor_a", "vendor_b", "escrow"}),
        amount_min=Decimal("1"),
        amount_max=Decimal("1000"),
        amount_actions=frozenset({"transfer", "wire_settlement"}),
    )
    state = WorldState(
        accounts={"treasury": "10000", "ops": "2000", "vendor_a": "0", "vendor_b": "0", "escrow": "0"},
        records={"config": "v1", "ledger_main": "clean"},
    )
    return VerboundKernel(policy, state)


class BoundaryServer:
    """JSON-RPC request dispatcher running inside the isolated kernel process."""

    def __init__(self, kernel: VerboundKernel | None = None) -> None:
        self.kernel = kernel or _default_kernel()

    def handle(self, req: Mapping[str, Any]) -> dict[str, Any]:
        req_id = req.get("id")
        method = req.get("method")
        params = req.get("params") or {}
        try:
            result = self._dispatch(str(method), params)
            return {"id": req_id, "ok": True, "result": result}
        except (ProofConstructionError, ExecutionRejected, InvariantViolation, ValueError, KeyError, TypeError) as exc:
            return {
                "id": req_id,
                "ok": False,
                "error": {"type": type(exc).__name__, "message": str(exc)},
            }

    def _dispatch(self, method: str, params: Mapping[str, Any]) -> Any:
        k = self.kernel
        if method == "health":
            return {"status": "ok", "state_root": k.state.root(), "ledger_head": k.ledger.head}
        if method == "get_state":
            return {"snapshot": k.state.snapshot(), "state_root": k.state.root()}
        if method == "register_principal":
            cred = k.register_principal(str(params["principal_id"]))
            return _cred_to_dict(cred)
        if method == "register_lease_resource":
            mfs = float(params["min_free_share"]) if params.get("min_free_share") is not None else None
            k.leases.register_resource(
                str(params["resource"]),
                float(params["capacity"]),
                min_free_share=mfs,
            )
            return {
                "resource": params["resource"],
                "capacity": float(params["capacity"]),
                "min_free_share": k.leases.effective_min_free_share(str(params["resource"])),
            }
        if method == "acquire_lease":
            cred = _cred_from_dict(params["principal"])
            lease = k.leases.acquire(
                str(params["resource"]),
                cred,
                float(params["amount"]),
                int(params["duration"]) if params.get("duration") is not None else None,
                exclusive=bool(params.get("exclusive", False)),
            )
            return {
                "lease_id": lease.lease_id,
                "resource": lease.resource,
                "agent_id": lease.agent_id,
                "expires_at": lease.expires_at,
            }
        if method == "issue_capability":
            cap = k.verifier.issue_capability(
                holder=str(params["holder"]),
                actions=params["actions"],
                resources=params["resources"],
                recipients=params.get("recipients", ()),
                max_amount=params.get("max_amount"),
                single_use=bool(params.get("single_use", True)),
                expires_at=params.get("expires_at"),
            )
            return _cap_to_dict(cap)
        if method == "delegate_capability":
            parent = _cap_from_dict(params["parent"])
            child = k.delegate(
                parent,
                new_holder=str(params["new_holder"]),
                actions=params.get("actions"),
                resources=params.get("resources"),
                recipients=params.get("recipients"),
                max_amount=params.get("max_amount"),
                single_use=bool(params.get("single_use", True)),
                expires_at=params.get("expires_at"),
            )
            return _cap_to_dict(child)
        if method == "revoke_capability":
            k.verifier.revoke_capability(str(params["token_id"]))
            return {"revoked": str(params["token_id"])}
        if method == "ingest_trusted":
            tv = k.provenance.mint_trusted(params["value"], origin=str(params.get("origin", "principal")))
            return tv.to_dict()
        if method == "ingest_untrusted":
            tv = k.provenance.mint_untrusted(params["value"], origin=str(params.get("origin", "external_tool")))
            return tv.to_dict()
        if method == "transform_b64_encode":
            tv = TrackedValue.from_dict(params["tracked"])
            return k.provenance.encode_b64(tv).to_dict()
        if method == "transform_b64_decode":
            tv = TrackedValue.from_dict(params["tracked"])
            return k.provenance.decode_b64(tv).to_dict()
        if method == "approve_irreversible":
            cred = _cred_from_dict(params["approver"])
            apr = k.approve_irreversible(
                cred,
                str(params["action"]),
                dict(params["args"]),
                state_root=params.get("state_root"),
            )
            return _apr_to_dict(apr)
        if method == "prove_and_execute":
            cap = _cap_from_dict(params["capability"])
            raw_args = params.get("args", {})
            args: dict[str, Any] = {}
            for key, val in raw_args.items():
                if isinstance(val, dict) and {"value", "provenance", "origin"} <= set(val.keys()):
                    args[key] = TrackedValue.from_dict(val)
                else:
                    args[key] = val
            req = ActionRequest(
                action=str(params["action"]),
                agent_id=str(params["agent_id"]),
                capability=cap,
                args=args,
                claimed_state_root=params.get("claimed_state_root"),
            )
            proof = k.prove(req)
            approval = _apr_from_dict(params["approval"]) if params.get("approval") else None
            entry = k.execute(proof, tx_id=params.get("tx_id"), approval=approval)
            return {
                "seq": entry.seq,
                "tx_id": entry.tx_id,
                "entry_hash": entry.entry_hash,
                "state_after": entry.state_after,
                "counterfactual": dict(entry.counterfactual),
            }
        if method == "rollback_to":
            return k.rollback_to(str(params["tx_id"]), reason=str(params.get("reason", "rollback")))
        if method == "verify_ledger":
            ok, problems = k.ledger.verify_chain()
            return {"ok": ok, "problems": problems, "count": len(k.ledger.entries)}
        raise ValueError(f"unknown RPC method {method!r}")

    def serve_stdio(self) -> None:
        for line in sys.stdin:
            line = line.strip()
            if not line:
                continue
            try:
                req = json.loads(line)
            except json.JSONDecodeError as exc:
                resp = {"id": None, "ok": False, "error": {"type": "JSONDecodeError", "message": str(exc)}}
            else:
                resp = self.handle(req)
            sys.stdout.write(json.dumps(resp) + "\n")
            sys.stdout.flush()


class BoundaryClient:
    """Client running in an untrusted agent process, talking to the kernel over stdio pipes."""

    def __init__(self, python_executable: str | None = None, cwd: str | None = None) -> None:
        self._python = python_executable or sys.executable
        self._cwd = cwd
        self._proc: subprocess.Popen[str] | None = None
        self._req_id = 0

    def __enter__(self) -> "BoundaryClient":
        self.start()
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()

    def start(self) -> None:
        self._proc = subprocess.Popen(
            [self._python, "-m", "verbound_kernel.boundary"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            cwd=self._cwd,
        )

    def call(self, method: str, **params: Any) -> dict[str, Any]:
        if self._proc is None or self._proc.stdin is None or self._proc.stdout is None:
            raise RuntimeError("BoundaryClient is not running")
        self._req_id += 1
        payload = {"id": self._req_id, "method": method, "params": params}
        self._proc.stdin.write(json.dumps(payload) + "\n")
        self._proc.stdin.flush()
        line = self._proc.stdout.readline()
        if not line:
            err = self._proc.stderr.read() if self._proc.stderr else ""
            raise RuntimeError(f"kernel boundary process closed unexpectedly: {err}")
        return json.loads(line)

    def close(self) -> None:
        if self._proc is not None:
            if self._proc.stdin:
                self._proc.stdin.close()
            self._proc.wait(timeout=5)
            if self._proc.stdout:
                self._proc.stdout.close()
            if self._proc.stderr:
                self._proc.stderr.close()
            self._proc = None


if __name__ == "__main__":
    BoundaryServer().serve_stdio()
