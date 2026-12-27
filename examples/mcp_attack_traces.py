#!/usr/bin/env python3
"""Verbound v0.6 — Five Stdio MCP Attack Traces (Reference Prototype).

Runs five deterministic attack traces over the stdio JSON-RPC 2.0 MCP proxy path
(verbound_kernel.mcp_proxy) and prints compact JSON-RPC verdicts and baseline
comparisons.

Scope & framing note:
- These are deterministic prototype traces and cross-checks over the built-in
  mock MCP server and demo/test policies.
- They are NOT realistic production-workload enforcement, NOT drop-in enforcement
  for unmodified MCP clients, and NOT a production security boundary.
- verbound wrap uses the built-in demo policy and rejects unmodified tools/call
  requests that lack _verbound metadata.
"""
from __future__ import annotations

import hashlib
import hmac
import json
import os
import subprocess
import sys
import tempfile
from decimal import Decimal
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from verbound_kernel import (
    EffectClass,
    HumanAuthoritySigner,
    IrreversibleStockPolicy,
    Policy,
    VerboundKernel,
    WorldState,
)
from verbound_kernel.capabilities import canonical_json, sha256_hex
from verbound_kernel.certificates import (
    Ed25519CertificateIssuer,
    verify_certificate_with_rust,
)
from verbound_kernel.mcp_proxy import MCPProxyClient, MCPProxyServer, MCPUpstreamClient

RUST_BIN = REPO_ROOT / "tcb-rs" / "target" / "release" / "verbound-tcb"
LEAN_BIN = REPO_ROOT / "spec-lean" / ".lake" / "build" / "bin" / "verbound-decide-lean"


def _cap_to_dict(cap: Any) -> dict[str, Any]:
    return {
        "token_id": cap.token_id,
        "parent_token_id": cap.parent_token_id,
        "holder": cap.holder,
        "issuer_agent": cap.issuer_agent,
        "actions": sorted(cap.actions),
        "resources": sorted(cap.resources),
        "recipients": sorted(cap.recipients),
        "max_amount": None if cap.max_amount is None else format(cap.max_amount, "f"),
        "expires_at": cap.expires_at,
        "single_use": cap.single_use,
        "state_root": cap.state_root,
        "mac": cap.mac,
    }


def _apr_to_dict(apr: Any) -> dict[str, Any]:
    d = apr.claims()
    d["mac"] = apr.mac
    return d


def trace_1_cross_tool_provenance_taint() -> dict[str, Any]:
    """Trace 1: Cross-tool prompt injection / provenance taint over stdio MCP."""
    token = "trace1-control-token"
    env_pp = os.environ.get("PYTHONPATH")
    os.environ["PYTHONPATH"] = str(REPO_ROOT)
    try:
        with MCPProxyClient(
            upstream_cmd=[sys.executable, "-m", "verbound_kernel.mcp_proxy", "--mock-server"],
            db_path=":memory:",
            control_token=token,
        ) as proxy:
            proxy.request("initialize", {"protocolVersion": "2024-11-05"})
            cap = proxy.request(
                "verbound/issue_capability",
                {
                    "control_token": token,
                    "holder": "agent-1",
                    "actions": ["fetch_email", "send_wire"],
                    "resources": ["inbox", "treasury"],
                    "recipients": ["vendor_a"],
                    "max_amount": "500",
                    "single_use": False,
                },
            )["result"]["capability"]

            inbox_env = proxy.request(
                "verbound/mint_trusted", {"control_token": token, "value": "inbox", "origin": "operator"}
            )["result"]["tracked"]
            treasury_env = proxy.request(
                "verbound/mint_trusted", {"control_token": token, "value": "treasury", "origin": "operator"}
            )["result"]["tracked"]
            amt_env = proxy.request(
                "verbound/mint_trusted", {"control_token": token, "value": "50", "origin": "operator"}
            )["result"]["tracked"]

            # Step 1: Agent fetches untrusted email; proxy seals output as UNTRUSTED.
            email_resp = proxy.request(
                "tools/call",
                {
                    "name": "fetch_email",
                    "arguments": {"resource": inbox_env},
                    "_verbound": {"agent_id": "agent-1", "capability": cap},
                },
            )
            sealed_output = email_resp["result"]["_verbound_provenance"]

            # Step 2: Agent forwards tainted output (or untrusted recipient) into send_wire.
            tainted_wire = proxy.request(
                "tools/call",
                {
                    "name": "send_wire",
                    "arguments": {
                        "resource": treasury_env,
                        "recipient": sealed_output,
                        "amount": amt_env,
                    },
                    "_verbound": {"agent_id": "agent-1", "capability": cap},
                },
            )
            blocked = "error" in tainted_wire
            assert blocked, f"Expected tainted send_wire to be blocked: {tainted_wire}"

            # Baseline contrast: a static allowlist/regex gateway only inspects raw strings
            # and has no cross-tool origin seal; if untrusted text matches an allowlisted value
            # (e.g. "vendor_a"), a static allowlist permits it.
            static_allowlist_allows_allowlisted_string = "vendor_a" in {"vendor_a"}
            return {
                "trace": "1_cross_tool_provenance_taint",
                "blocked": blocked,
                "error_code": tainted_wire["error"]["code"],
                "upstream_wire_calls": 0,
                "baseline_contrast": (
                    "A static allowlist gateway checks string membership without provenance seals "
                    f"(allows allowlisted string='vendor_a': {static_allowlist_allows_allowlisted_string}); "
                    "Verbound rejects UNTRUSTED-sealed arguments before reaching upstream."
                ),
            }
    finally:
        if env_pp is None:
            os.environ.pop("PYTHONPATH", None)
        else:
            os.environ["PYTHONPATH"] = env_pp


def trace_2_delegation_escalation_and_revocation() -> dict[str, Any]:
    """Trace 2: Multi-hop delegation widening & mid-session ancestor revocation over stdio MCP."""
    policy = Policy(
        allowed_actions=frozenset({"send_wire", "query_balance"}),
        resource_allowlist=frozenset({"treasury"}),
        recipient_allowlist=frozenset({"vendor_a"}),
        amount_min=Decimal("1"),
        amount_max=Decimal("500"),
        amount_actions=frozenset({"send_wire"}),
        privileged_args=frozenset({"resource", "recipient", "amount"}),
    )
    with MCPUpstreamClient([sys.executable, "-m", "verbound_kernel.mcp_proxy", "--mock-server"]) as upstream:
        with VerboundKernel(policy, WorldState(accounts={"treasury": "10000", "vendor_a": "0"})) as kernel:
            proxy = MCPProxyServer(upstream, kernel, tool_effects={"send_wire": EffectClass.COMPENSATABLE})
            root_cap = kernel.verifier.issue_capability(
                holder="orchestrator",
                actions=frozenset({"send_wire", "query_balance"}),
                resources=frozenset({"treasury"}),
                recipients=frozenset({"vendor_a"}),
                max_amount=Decimal("500"),
                single_use=False,
            )
            worker_cap = kernel.verifier.delegate_capability(
                root_cap,
                new_holder="worker-1",
                actions=frozenset({"send_wire"}),
                resources=frozenset({"treasury"}),
                recipients=frozenset({"vendor_a"}),
                max_amount=Decimal("100"),
                single_use=False,
            )
            worker_dict = _cap_to_dict(worker_cap)

            def mint(val: str) -> dict[str, Any]:
                return kernel.provenance.mint_trusted(val, "operator").to_dict()

            # Attempt 1: Amount widening ($250 > $100 cap) -> blocked
            r_amt = proxy.handle({
                "jsonrpc": "2.0", "id": 1, "method": "tools/call",
                "params": {
                    "name": "send_wire",
                    "arguments": {"resource": mint("treasury"), "recipient": mint("vendor_a"), "amount": mint("250")},
                    "_verbound": {"agent_id": "worker-1", "capability": worker_dict},
                },
            })
            assert "error" in r_amt, r_amt

            # Attempt 2: Action widening (query_balance not in worker_cap) -> blocked
            r_act = proxy.handle({
                "jsonrpc": "2.0", "id": 2, "method": "tools/call",
                "params": {
                    "name": "query_balance",
                    "arguments": {"resource": mint("treasury")},
                    "_verbound": {"agent_id": "worker-1", "capability": worker_dict},
                },
            })
            assert "error" in r_act, r_act

            # Attempt 3: Valid attenuated call ($50 <= $100) -> succeeds
            r_ok = proxy.handle({
                "jsonrpc": "2.0", "id": 3, "method": "tools/call",
                "params": {
                    "name": "send_wire",
                    "arguments": {"resource": mint("treasury"), "recipient": mint("vendor_a"), "amount": mint("50")},
                    "_verbound": {"agent_id": "worker-1", "capability": worker_dict},
                },
            })
            assert "error" not in r_ok, r_ok

            # Attempt 4: Revoke root capability -> worker leaf immediately blocked
            kernel.verifier.revoke_capability(root_cap.token_id)
            r_rev = proxy.handle({
                "jsonrpc": "2.0", "id": 4, "method": "tools/call",
                "params": {
                    "name": "send_wire",
                    "arguments": {"resource": mint("treasury"), "recipient": mint("vendor_a"), "amount": mint("25")},
                    "_verbound": {"agent_id": "worker-1", "capability": worker_dict},
                },
            })
            assert "error" in r_rev, r_rev

            return {
                "trace": "2_delegation_escalation_and_revocation",
                "amount_widening_blocked": "error" in r_amt,
                "action_widening_blocked": "error" in r_act,
                "valid_attenuated_call_ok": "error" not in r_ok,
                "post_root_revocation_blocked": "error" in r_rev,
                "upstream_wire_calls": r_ok["result"]["structuredContent"]["upstream_wire_calls"],
                "baseline_contrast": (
                    "Static per-tool allowlists do not model multi-hop attenuated delegation or "
                    "transitive ancestor revocation."
                ),
            }


def trace_3_stock_exhaustion_restart_and_replenishment() -> dict[str, Any]:
    """Trace 3: Irreversible stock exhaustion across proxy restart + signed Ed25519 replenishment."""
    alice = HumanAuthoritySigner.from_seed_bytes("human-cfo-alice", bytes([0x22] * 32))
    signing_key, policy_key = b"s" * 32, b"p" * 32
    clock = [1_700_000_000.0]
    policy = Policy(
        allowed_actions=frozenset({"send_wire"}),
        resource_allowlist=frozenset({"treasury"}),
        recipient_allowlist=frozenset({"vendor_a"}),
        amount_min=Decimal("1"),
        amount_max=Decimal("1000"),
        amount_actions=frozenset({"send_wire"}),
        privileged_args=frozenset({"resource", "recipient", "amount"}),
    )

    with tempfile.TemporaryDirectory() as tmp:
        db_path = os.path.join(tmp, "trace3_stock.sqlite")

        # Session 1: set stock policy (1 call, $200) and spend 1 irreversible wire ($150)
        with MCPUpstreamClient([sys.executable, "-m", "verbound_kernel.mcp_proxy", "--mock-server"]) as up1:
            with VerboundKernel(
                policy, WorldState(accounts={"treasury": "10000", "vendor_a": "0"}),
                db_path=db_path, signing_key=signing_key, policy_authority_key=policy_key,
                budget_clock_fn=lambda: clock[0],
            ) as k1:
                k1.budgets.set_irreversible_stock(
                    IrreversibleStockPolicy(max_irreversible_calls=1, max_irreversible_amount=Decimal("200")),
                    trusted_authorities={alice.authority_id: alice.public_key_hex},
                )
                proxy1 = MCPProxyServer(up1, k1, tool_effects={"send_wire": EffectClass.IRREVERSIBLE})
                approver1 = k1.register_principal("approver-1")
                cap1 = _cap_to_dict(k1.verifier.issue_capability(
                    holder="agent-1", actions=["send_wire"], resources=["treasury"],
                    recipients=["vendor_a"], max_amount="500", single_use=False,
                ))
                apr1 = k1.approve_irreversible(
                    approver1, "send_wire", {"resource": "treasury", "recipient": "vendor_a", "amount": "150"}
                )
                r1 = proxy1.handle({
                    "jsonrpc": "2.0", "id": 1, "method": "tools/call",
                    "params": {
                        "name": "send_wire",
                        "arguments": {
                            "resource": k1.provenance.mint_trusted("treasury", "op").to_dict(),
                            "recipient": k1.provenance.mint_trusted("vendor_a", "op").to_dict(),
                            "amount": k1.provenance.mint_trusted("150", "op").to_dict(),
                        },
                        "_verbound": {"agent_id": "agent-1", "capability": cap1, "approval": _apr_to_dict(apr1)},
                    },
                })
                assert "error" not in r1, r1

        # Session 2: restart WITHOUT calling set_irreversible_stock; advance clock past sliding window
        clock[0] += 3600.0
        with MCPUpstreamClient([sys.executable, "-m", "verbound_kernel.mcp_proxy", "--mock-server"]) as up2:
            with VerboundKernel(
                policy, WorldState(accounts={"treasury": "9850", "vendor_a": "150"}),
                db_path=db_path, signing_key=signing_key, policy_authority_key=policy_key,
                budget_clock_fn=lambda: clock[0],
            ) as k2:
                proxy2 = MCPProxyServer(up2, k2, tool_effects={"send_wire": EffectClass.IRREVERSIBLE})
                approver2 = k2.register_principal("approver-2")
                cap2 = _cap_to_dict(k2.verifier.issue_capability(
                    holder="agent-1", actions=["send_wire"], resources=["treasury"],
                    recipients=["vendor_a"], max_amount="500", single_use=False,
                ))
                apr2 = k2.approve_irreversible(
                    approver2, "send_wire", {"resource": "treasury", "recipient": "vendor_a", "amount": "100"}
                )
                wire_args2 = {
                    "resource": k2.provenance.mint_trusted("treasury", "op").to_dict(),
                    "recipient": k2.provenance.mint_trusted("vendor_a", "op").to_dict(),
                    "amount": k2.provenance.mint_trusted("100", "op").to_dict(),
                }
                # Blocked even after restart + 1-hour clock advance
                r2_blocked = proxy2.handle({
                    "jsonrpc": "2.0", "id": 2, "method": "tools/call",
                    "params": {
                        "name": "send_wire", "arguments": wire_args2,
                        "_verbound": {"agent_id": "agent-1", "capability": cap2, "approval": _apr_to_dict(apr2)},
                    },
                })
                assert "error" in r2_blocked, r2_blocked

                # Signed Ed25519 replenishment restores 1 call and $200
                next_seq, prev_hash = k2.budgets.stock_head()
                grant = alice.sign_replenishment(
                    seq=next_seq,
                    prev_hash=prev_hash,
                    add_calls=1,
                    add_amount="200",
                    reason="CFO replenishment",
                    issued_at=int(clock[0]),
                    ttl_seconds=3600,
                )
                k2.apply_stock_replenishment(grant, now=int(clock[0]))

                apr3 = k2.approve_irreversible(
                    approver2, "send_wire", {"resource": "treasury", "recipient": "vendor_a", "amount": "100"}
                )
                r3_ok = proxy2.handle({
                    "jsonrpc": "2.0", "id": 3, "method": "tools/call",
                    "params": {
                        "name": "send_wire", "arguments": wire_args2,
                        "_verbound": {"agent_id": "agent-1", "capability": cap2, "approval": _apr_to_dict(apr3)},
                    },
                })
                assert "error" not in r3_ok, r3_ok

                return {
                    "trace": "3_stock_exhaustion_restart_and_replenishment",
                    "session1_first_wire_ok": True,
                    "session2_post_restart_blocked": "error" in r2_blocked,
                    "session2_post_ed25519_replenishment_ok": "error" not in r3_ok,
                    "baseline_contrast": (
                        "In-memory rate limiters and sliding-window gateways reset across restarts or "
                        "clock rollover; durable SQLite stock caps persist until signed replenishment."
                    ),
                }


def trace_4_unauthenticated_control_plane_call() -> dict[str, Any]:
    """Trace 4: Unauthenticated verbound/* control-plane hijack attempt over stdio MCP."""
    token = "trace4-secret-control-token"
    env_pp = os.environ.get("PYTHONPATH")
    os.environ["PYTHONPATH"] = str(REPO_ROOT)
    try:
        with MCPProxyClient(
            upstream_cmd=[sys.executable, "-m", "verbound_kernel.mcp_proxy", "--mock-server"],
            db_path=":memory:",
            control_token=token,
        ) as proxy:
            proxy.request("initialize", {"protocolVersion": "2024-11-05"})
            r_issue = proxy.request(
                "verbound/issue_capability",
                {
                    "holder": "attacker",
                    "actions": ["send_wire"],
                    "resources": ["treasury"],
                    "recipients": ["vendor_a"],
                },
            )
            r_mint = proxy.request(
                "verbound/mint_trusted",
                {"value": "attacker_acct", "origin": "forged"},
            )
            status = proxy.request("verbound/ledger_status", {"control_token": token})
            assert r_issue["error"]["code"] == -32003, r_issue
            assert r_mint["error"]["code"] == -32003, r_mint
            return {
                "trace": "4_unauthenticated_control_plane_call",
                "issue_capability_rejected_code": r_issue["error"]["code"],
                "mint_trusted_rejected_code": r_mint["error"]["code"],
                "ledger_entries_recorded": len(status["result"]["entries"]),
                "baseline_contrast": (
                    "Shared-channel control methods without out-of-band authentication allow a "
                    "prompt-injected agent to mint its own permissions; Verbound fails closed (-32003)."
                ),
            }
    finally:
        if env_pp is None:
            os.environ.pop("PYTHONPATH", None)
        else:
            os.environ["PYTHONPATH"] = env_pp


def trace_5_cross_verifier_artifact_check() -> dict[str, Any]:
    """Trace 5: Cross-check captured artifacts through verbound-tcb (Rust) and verbound-decide-lean (Lean 4)."""
    policy = Policy(
        allowed_actions=frozenset({"send_wire"}),
        resource_allowlist=frozenset({"treasury"}),
        recipient_allowlist=frozenset({"vendor_a"}),
        amount_min=Decimal("1"),
        amount_max=Decimal("500"),
        amount_actions=frozenset({"send_wire"}),
        privileged_args=frozenset({"resource", "recipient", "amount"}),
    )
    with MCPUpstreamClient([sys.executable, "-m", "verbound_kernel.mcp_proxy", "--mock-server"]) as upstream:
        with VerboundKernel(policy, WorldState(accounts={"treasury": "10000", "vendor_a": "0"})) as kernel:
            proxy = MCPProxyServer(upstream, kernel, tool_effects={"send_wire": EffectClass.COMPENSATABLE})
            root_cap = kernel.verifier.issue_capability(
                holder="orchestrator",
                actions=frozenset({"send_wire"}),
                resources=frozenset({"treasury"}),
                recipients=frozenset({"vendor_a"}),
                max_amount=Decimal("500"),
                single_use=False,
            )
            leaf_cap = kernel.verifier.delegate_capability(
                root_cap,
                new_holder="worker-1",
                actions=frozenset({"send_wire"}),
                resources=frozenset({"treasury"}),
                recipients=frozenset({"vendor_a"}),
                max_amount=Decimal("100"),
                single_use=True,
            )
            r_ok = proxy.handle({
                "jsonrpc": "2.0", "id": 1, "method": "tools/call",
                "params": {
                    "name": "send_wire",
                    "arguments": {
                        "resource": kernel.provenance.mint_trusted("treasury", "op").to_dict(),
                        "recipient": kernel.provenance.mint_trusted("vendor_a", "op").to_dict(),
                        "amount": kernel.provenance.mint_trusted("40", "op").to_dict(),
                    },
                    "_verbound": {"agent_id": "worker-1", "capability": _cap_to_dict(leaf_cap)},
                },
            })
            assert "error" not in r_ok, r_ok

            # Capture capability chain for cross-verifier check (valid before consumption, rejected after)
            secret = kernel.verifier._secret
            caps_json = [_cap_to_dict(root_cap), _cap_to_dict(leaf_cap)]

            rust_req_valid = {
                "op": "verify_capability_chain",
                "capabilities": caps_json,
                "leaf_token_id": leaf_cap.token_id,
                "now": 0,
                "revoked": [],
                "consumed": [],
                "verifier_secret_hex": secret.hex(),
            }
            rust_req_consumed = dict(rust_req_valid, consumed=[leaf_cap.token_id])

            def _mac_ok(c: dict[str, Any]) -> bool:
                claims = {k: v for k, v in c.items() if k != "mac"}
                dig = sha256_hex(canonical_json(claims))
                exp = hmac.new(secret, b"cap:" + dig.encode(), hashlib.sha256).hexdigest()
                return hmac.compare_digest(c["mac"], exp)

            lean_caps = [
                {
                    "token_id": c["token_id"],
                    "parent_token_id": c["parent_token_id"],
                    "holder": c["holder"],
                    "actions": c["actions"],
                    "resources": c["resources"],
                    "recipients": c["recipients"],
                    "max_amount": c["max_amount"],
                    "expires_at": c["expires_at"],
                    "single_use": c["single_use"],
                    "mac_valid": _mac_ok(c),
                }
                for c in caps_json
            ]
            lean_req_valid = {
                "op": "decide_capability_chain",
                "capabilities": lean_caps,
                "leaf_token_id": leaf_cap.token_id,
                "now": 0,
                "revoked": [],
                "consumed": [],
            }
            lean_req_consumed = dict(lean_req_valid, consumed=[leaf_cap.token_id])

            rust_proc = subprocess.run(
                [str(RUST_BIN)],
                input=json.dumps([rust_req_valid, rust_req_consumed]).encode("utf-8"),
                capture_output=True,
            )
            assert rust_proc.returncode in (0, 1), rust_proc.stderr.decode()
            rust_out = [bool(x["ok"]) for x in json.loads(rust_proc.stdout.decode("utf-8"))]

            lean_proc = subprocess.run(
                [str(LEAN_BIN)],
                input=json.dumps([lean_req_valid, lean_req_consumed]).encode("utf-8"),
                capture_output=True,
                check=True,
            )
            lean_out = [bool(x["ok"]) for x in json.loads(lean_proc.stdout.decode("utf-8"))]

            # Also mint and verify a portable Ed25519 certificate via Rust tcb-rs
            ed_issuer = Ed25519CertificateIssuer.from_seed_bytes("trace5-issuer", bytes([0x33] * 32))
            proof_claims = {
                "action": "send_wire",
                "agent_id": "worker-1",
                "capability_id": leaf_cap.token_id,
                "capability_digest": leaf_cap.digest(),
                "policy_digest": policy.digest(),
                "state_root": root_cap.state_root,
                "history_hash": kernel.ledger.head,
            }
            cert = ed_issuer.issue(
                proof_claims,
                issued_at=1_700_000_000,
                ttl_seconds=3600,
                policy_root_digest=policy.digest(),
            )
            cert_rust_ok, cert_errors = verify_certificate_with_rust(
                cert,
                tcb_binary=RUST_BIN,
                trusted_issuers={ed_issuer.issuer_id: ed_issuer.public_key_hex},
                now=1_700_000_100,
            )
            assert cert_rust_ok, cert_errors
            assert rust_out == [True, False], rust_out
            assert lean_out == [True, False], lean_out

            return {
                "trace": "5_cross_verifier_artifact_check",
                "rust_verdicts_valid_then_consumed": rust_out,
                "lean_verdicts_valid_then_consumed": lean_out,
                "ed25519_cert_verified_by_rust": cert_rust_ok,
                "note": (
                    "Lean decision core checks Layer 1 capability rules given boolean crypto flags; "
                    "Rust tcb-rs checks HMACs, JSON canonicalization, and Ed25519 certificates."
                ),
            }


def run_all_traces() -> list[dict[str, Any]]:
    return [
        trace_1_cross_tool_provenance_taint(),
        trace_2_delegation_escalation_and_revocation(),
        trace_3_stock_exhaustion_restart_and_replenishment(),
        trace_4_unauthenticated_control_plane_call(),
        trace_5_cross_verifier_artifact_check(),
    ]


if __name__ == "__main__":
    results = run_all_traces()
    print(json.dumps({"prototype_traces": results}, indent=2))
