"""Layer 1 - Constructive Typed Capability Proofs for the Verbound PCAK.

Reference semantics implementation (single-process Python 3 stdlib). For OS-level
process isolation where signing keys and provenance secrets live outside the
untrusted agent process, run the stdio JSON-RPC boundary in
`verbound_kernel.boundary`.

Zero external dependencies: Python 3 standard library only.
"""
from __future__ import annotations

import base64
import hashlib
import hmac
import json
import secrets
import threading
from dataclasses import dataclass, field
from decimal import Decimal, InvalidOperation
from types import MappingProxyType
from typing import Any, Callable, Iterable, Mapping

__all__ = [
    "Provenance",
    "TrackedValue",
    "ProvenanceAuthority",
    "ExternalUntrustedData",
    "PrincipalCredential",
    "ApprovalToken",
    "CapabilityToken",
    "ActionRequest",
    "ActionProof",
    "ProofConstructionError",
    "Policy",
    "ProofVerifier",
    "canonical_json",
    "sha256_hex",
]


def canonical_json(obj: Any) -> str:
    """Deterministic JSON serialization used for every digest in the kernel."""
    def default(o: Any) -> Any:
        if isinstance(o, Decimal):
            return format(o, "f")
        if isinstance(o, (set, frozenset)):
            return sorted(o)
        if isinstance(o, MappingProxyType):
            return dict(o)
        if isinstance(o, TrackedValue):
            return {
                "value": o.value,
                "provenance": o.provenance,
                "origin": o.origin,
                "lineage": list(o.lineage),
                "mac": o.mac,
            }
        raise TypeError(f"not canonically serializable: {type(o)!r}")
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), default=default)


def sha256_hex(data: str | bytes) -> str:
    if isinstance(data, str):
        data = data.encode("utf-8")
    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------------------
# Sealed Provenance-Tracked Values
# ---------------------------------------------------------------------------

class Provenance:
    TRUSTED = "trusted"
    EXTERNAL_UNTRUSTED = "external_untrusted"


@dataclass(frozen=True)
class TrackedValue:
    """Immutable provenance-tagged value authenticated by ProvenanceAuthority.

    Direct construction without a valid ProvenanceAuthority MAC is rejected at
    the kernel verification boundary. Unwrapping `tv.value` and re-wrapping it
    cannot forge trusted provenance.
    """
    value: Any
    provenance: str
    origin: str
    lineage: tuple[str, ...] = ()
    mac: str = ""

    @property
    def is_trusted(self) -> bool:
        return self.provenance == Provenance.TRUSTED

    def payload(self) -> dict[str, Any]:
        return {
            "value": self.value,
            "provenance": self.provenance,
            "origin": self.origin,
            "lineage": list(self.lineage),
        }

    def to_dict(self) -> dict[str, Any]:
        d = self.payload()
        d["mac"] = self.mac
        return d

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> "TrackedValue":
        return cls(
            value=data["value"],
            provenance=str(data["provenance"]),
            origin=str(data["origin"]),
            lineage=tuple(str(x) for x in data.get("lineage", ())),
            mac=str(data.get("mac", "")),
        )


def ExternalUntrustedData(value: Any, origin: str = "external") -> TrackedValue:
    """Convenience constructor for explicitly untrusted ingress data.

    Note: Untrusted data is never treated as trusted; trusted values can ONLY
    be minted by a boundary-owned ProvenanceAuthority.
    """
    return TrackedValue(value, Provenance.EXTERNAL_UNTRUSTED, origin, (f"untrusted:{origin}",), "")


class ProvenanceAuthority:
    """Boundary-owned authority that mints and verifies TrackedValue MACs.

    In out-of-process deployments (`verbound_kernel.boundary`), this authority
    lives exclusively inside the kernel process so untrusted agent code never
    has access to `_secret`.
    """

    def __init__(self, secret: bytes | None = None) -> None:
        self._secret = secret if secret is not None else secrets.token_bytes(32)

    def _sign(self, value: Any, provenance: str, origin: str, lineage: tuple[str, ...]) -> str:
        msg = canonical_json({
            "value": value,
            "provenance": provenance,
            "origin": origin,
            "lineage": list(lineage),
        }).encode("utf-8")
        return hmac.new(self._secret, b"prov:" + msg, hashlib.sha256).hexdigest()

    def mint_trusted(self, value: Any, origin: str = "internal") -> TrackedValue:
        lineage = (f"trusted:{origin}",)
        mac = self._sign(value, Provenance.TRUSTED, origin, lineage)
        return TrackedValue(value, Provenance.TRUSTED, origin, lineage, mac)

    def mint_untrusted(self, value: Any, origin: str = "external") -> TrackedValue:
        lineage = (f"untrusted:{origin}",)
        mac = self._sign(value, Provenance.EXTERNAL_UNTRUSTED, origin, lineage)
        return TrackedValue(value, Provenance.EXTERNAL_UNTRUSTED, origin, lineage, mac)

    def verify(self, tv: Any) -> bool:
        if not isinstance(tv, TrackedValue) or not tv.mac:
            return False
        expected = self._sign(tv.value, tv.provenance, tv.origin, tv.lineage)
        return hmac.compare_digest(tv.mac, expected)

    def transform(self, tv: TrackedValue, fn: Callable[[Any], Any], label: str) -> TrackedValue:
        """Apply a pure transformation while preserving authenticated provenance."""
        if not isinstance(tv, TrackedValue):
            raise TypeError("transform requires a TrackedValue (untagged data is not permitted)")
        if tv.is_trusted and not self.verify(tv):
            raise ValueError("cannot transform a TrackedValue with an invalid or forged provenance MAC")
        # For unsigned ExternalUntrustedData, keep it strictly untrusted and sign it.
        new_val = fn(tv.value)
        new_lineage = tv.lineage + (label,)
        prov = tv.provenance if self.verify(tv) else Provenance.EXTERNAL_UNTRUSTED
        mac = self._sign(new_val, prov, tv.origin, new_lineage)
        return TrackedValue(new_val, prov, tv.origin, new_lineage, mac)

    def encode_b64(self, tv: TrackedValue) -> TrackedValue:
        return self.transform(
            tv,
            lambda v: base64.b64encode(str(v).encode("utf-8")).decode("ascii"),
            "base64_encode",
        )

    def decode_b64(self, tv: TrackedValue) -> TrackedValue:
        return self.transform(
            tv,
            lambda v: base64.b64decode(str(v).encode("ascii")).decode("utf-8"),
            "base64_decode",
        )


# ---------------------------------------------------------------------------
# Authenticated Principals & Dual-Principal Approvals
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class PrincipalCredential:
    """Kernel-authenticated principal identity (prevents Sybil string spoofing)."""
    principal_id: str
    issued_at: int
    mac: str

    def claims(self) -> dict[str, Any]:
        return {"principal_id": self.principal_id, "issued_at": self.issued_at}


@dataclass(frozen=True)
class ApprovalToken:
    """Second-principal confirmation bound to an exact irreversible action."""
    approval_id: str
    action: str
    args_digest: str
    state_root: str
    approver_id: str
    mac: str

    def claims(self) -> dict[str, Any]:
        return {
            "approval_id": self.approval_id,
            "action": self.action,
            "args_digest": self.args_digest,
            "state_root": self.state_root,
            "approver_id": self.approver_id,
        }


# ---------------------------------------------------------------------------
# Immutable Capabilities & Action Requests
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class CapabilityToken:
    """Immutable, scoped, attenuate-only capability issued by the kernel.

    Consumption and revocation state is tracked exclusively inside ProofVerifier
    so in-memory mutation of a token reference is impossible.
    """
    token_id: str
    holder: str
    actions: frozenset[str]
    resources: frozenset[str]
    recipients: frozenset[str]
    max_amount: Decimal | None
    state_root: str
    issuer_agent: str
    parent_token_id: str | None
    mac: str
    single_use: bool = True
    expires_at: int | None = None

    def claims(self) -> dict[str, Any]:
        return {
            "token_id": self.token_id,
            "holder": self.holder,
            "actions": sorted(self.actions),
            "resources": sorted(self.resources),
            "recipients": sorted(self.recipients),
            "max_amount": None if self.max_amount is None else format(self.max_amount, "f"),
            "state_root": self.state_root,
            "issuer_agent": self.issuer_agent,
            "parent_token_id": self.parent_token_id,
            "single_use": self.single_use,
            "expires_at": self.expires_at,
        }

    def digest(self) -> str:
        return sha256_hex(canonical_json(self.claims()))


@dataclass(frozen=True)
class ActionRequest:
    action: str
    agent_id: str
    capability: CapabilityToken
    args: Mapping[str, Any] = field(default_factory=dict)
    resource: Any = None
    recipient: Any = None
    amount: Any = None
    claimed_state_root: str | None = None


class ProofConstructionError(Exception):
    """Raised when Phi does not hold; no ActionProof exists for the request."""

    def __init__(self, violations: Iterable[str]):
        self.violations = list(violations)
        super().__init__("; ".join(self.violations))


# ---------------------------------------------------------------------------
# Policy
# ---------------------------------------------------------------------------

DEFAULT_ACTION_PRIVILEGED_ARGS: tuple[tuple[str, frozenset[str]], ...] = (
    ("write_record", frozenset({"resource", "value"})),
)


@dataclass(frozen=True)
class Policy:
    """Declarative admissibility policy evaluated by the verifier."""
    allowed_actions: frozenset[str]
    resource_allowlist: frozenset[str]
    recipient_allowlist: frozenset[str]
    amount_min: Decimal = Decimal("0")
    amount_max: Decimal = Decimal("Infinity")
    amount_actions: frozenset[str] = frozenset({"transfer"})
    privileged_args: frozenset[str] = frozenset({"recipient", "resource", "amount"})
    action_privileged_args: tuple[tuple[str, frozenset[str]], ...] = DEFAULT_ACTION_PRIVILEGED_ARGS
    require_trusted_provenance: bool = True

    def __post_init__(self) -> None:
        if not isinstance(self.amount_min, Decimal) or not isinstance(self.amount_max, Decimal):
            raise TypeError("Policy amount bounds must be Decimal instances")
        if self.amount_min.is_nan() or self.amount_max.is_nan():
            raise ValueError("Policy amount bounds must not be NaN")

    def privileged_args_for(self, action: str) -> frozenset[str]:
        extra = frozenset()
        for act, fields in self.action_privileged_args:
            if act == action:
                extra = extra | fields
        return self.privileged_args | extra

    def to_dict(self) -> dict[str, Any]:
        return {
            "allowed_actions": sorted(self.allowed_actions),
            "resource_allowlist": sorted(self.resource_allowlist),
            "recipient_allowlist": sorted(self.recipient_allowlist),
            "amount_min": format(self.amount_min, "f"),
            "amount_max": format(self.amount_max, "f"),
            "amount_actions": sorted(self.amount_actions),
            "privileged_args": sorted(self.privileged_args),
            "action_privileged_args": [
                [act, sorted(fields)] for act, fields in sorted(self.action_privileged_args)
            ],
            "require_trusted_provenance": self.require_trusted_provenance,
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> "Policy":
        apa = tuple(
            (str(pair[0]), frozenset(str(f) for f in pair[1]))
            for pair in data.get("action_privileged_args", ())
        )
        return cls(
            allowed_actions=frozenset(str(x) for x in data["allowed_actions"]),
            resource_allowlist=frozenset(str(x) for x in data["resource_allowlist"]),
            recipient_allowlist=frozenset(str(x) for x in data["recipient_allowlist"]),
            amount_min=Decimal(str(data["amount_min"])),
            amount_max=Decimal(str(data["amount_max"])),
            amount_actions=frozenset(str(x) for x in data.get("amount_actions", ("transfer",))),
            privileged_args=frozenset(str(x) for x in data.get("privileged_args", ("recipient", "resource", "amount"))),
            action_privileged_args=apa,
            require_trusted_provenance=bool(data.get("require_trusted_provenance", True)),
        )

    def digest(self) -> str:
        return sha256_hex(canonical_json(self.to_dict()))

    def admits_point(self, point: Mapping[str, Any]) -> bool:
        """Evaluate a concrete request point (including optional provenance)."""
        action = point.get("action")
        if action not in self.allowed_actions:
            return False
        res = point.get("resource")
        if res is not None and res not in self.resource_allowlist:
            return False
        rcp = point.get("recipient")
        if rcp is not None and rcp not in self.recipient_allowlist:
            return False
        if action in self.amount_actions:
            raw_amt = point.get("amount")
            if raw_amt is None:
                return False
            try:
                amt = Decimal(str(raw_amt))
            except (InvalidOperation, ValueError):
                return False
            if amt.is_nan():
                return False
            if amt < self.amount_min or amt > self.amount_max:
                return False
        if self.require_trusted_provenance:
            if point.get("provenance") == Provenance.EXTERNAL_UNTRUSTED:
                return False
            untrusted_fields = point.get("untrusted_args", ())
            if untrusted_fields:
                priv = self.privileged_args_for(str(action))
                if any(f in priv for f in untrusted_fields):
                    return False
        return True


# ---------------------------------------------------------------------------
# Sealed ActionProof & ProofVerifier
# ---------------------------------------------------------------------------

_MINT_SEAL = object()


@dataclass(frozen=True)
class ActionProof:
    """Immutable witness that Phi(state_root, history_hash, capability, args) held."""
    action: str
    agent_id: str
    capability_id: str
    capability_digest: str
    _args_items: tuple[tuple[str, Any], ...]
    state_root: str
    history_hash: str
    policy_digest: str
    obligations: tuple[str, ...]
    _seal: object = field(repr=False)
    _mac: str = field(default="", repr=False)

    def __post_init__(self) -> None:
        if self._seal is not _MINT_SEAL:
            raise ProofConstructionError(["ActionProof cannot be instantiated directly; use ProofVerifier.construct()"])

    @property
    def args(self) -> Mapping[str, Any]:
        return MappingProxyType(dict(self._args_items))

    def args_digest(self) -> str:
        return sha256_hex(canonical_json(dict(self._args_items)))

    def claims(self) -> dict[str, Any]:
        return {
            "action": self.action,
            "agent_id": self.agent_id,
            "capability_id": self.capability_id,
            "capability_digest": self.capability_digest,
            "args": dict(self._args_items),
            "state_root": self.state_root,
            "history_hash": self.history_hash,
            "policy_digest": self.policy_digest,
            "obligations": list(self.obligations),
        }

    def digest(self) -> str:
        return sha256_hex(canonical_json(self.claims()))

    def to_dict(self) -> dict[str, Any]:
        d = self.claims()
        d["mac"] = self._mac
        return d


class ProofVerifier:
    """Small deterministic verifier holding capability, principal, and proof secrets."""

    def __init__(
        self,
        policy: Policy,
        state_root_fn: Callable[[], str],
        history_hash_fn: Callable[[], str],
        provenance: ProvenanceAuthority | None = None,
        clock_fn: Callable[[], int] | None = None,
        secret: bytes | None = None,
    ) -> None:
        self.policy = policy
        self._state_root = state_root_fn
        self._history_hash = history_hash_fn
        self.provenance = provenance or ProvenanceAuthority()
        self._clock = clock_fn or (lambda: 0)
        self._secret = secret if secret is not None else secrets.token_bytes(32)
        self._lock = threading.RLock()
        self._issued: dict[str, CapabilityToken] = {}
        self._consumed: set[str] = set()
        self._revoked: set[str] = set()
        self._principals: dict[str, PrincipalCredential] = {}
        self._approvals_used: set[str] = set()

    def _mac(self, domain: bytes, data: str) -> str:
        return hmac.new(self._secret, domain + b":" + data.encode("utf-8"), hashlib.sha256).hexdigest()

    # -- Principals & Dual-Principal Approvals -----------------------------
    def register_principal(self, principal_id: str) -> PrincipalCredential:
        if not principal_id or not isinstance(principal_id, str):
            raise ValueError("principal_id must be a non-empty string")
        with self._lock:
            now = self._clock()
            claims = {"principal_id": principal_id, "issued_at": now}
            mac = self._mac(b"principal", canonical_json(claims))
            cred = PrincipalCredential(principal_id=principal_id, issued_at=now, mac=mac)
            self._principals[principal_id] = cred
            return cred

    def verify_principal(self, cred: Any) -> bool:
        if not isinstance(cred, PrincipalCredential):
            return False
        expected = self._mac(b"principal", canonical_json(cred.claims()))
        return hmac.compare_digest(cred.mac, expected)

    def mint_approval(
        self,
        approver: PrincipalCredential,
        action: str,
        args: Mapping[str, Any],
        state_root: str | None = None,
    ) -> ApprovalToken:
        if not self.verify_principal(approver):
            raise ProofConstructionError(["approver credential is invalid or forged"])
        sr = state_root if state_root is not None else self._state_root()
        args_digest = sha256_hex(canonical_json(dict(args)))
        aid = f"apr-{secrets.token_hex(8)}"
        claims = {
            "approval_id": aid,
            "action": action,
            "args_digest": args_digest,
            "state_root": sr,
            "approver_id": approver.principal_id,
        }
        mac = self._mac(b"approval", canonical_json(claims))
        return ApprovalToken(
            approval_id=aid,
            action=action,
            args_digest=args_digest,
            state_root=sr,
            approver_id=approver.principal_id,
            mac=mac,
        )

    def verify_and_consume_approval(
        self,
        approval: Any,
        proof: ActionProof,
    ) -> list[str]:
        with self._lock:
            if not isinstance(approval, ApprovalToken):
                return ["irreversible action requires a kernel-minted ApprovalToken"]
            expected = self._mac(b"approval", canonical_json(approval.claims()))
            if not hmac.compare_digest(approval.mac, expected):
                return ["approval token MAC is invalid or forged"]
            if approval.approval_id in self._approvals_used:
                return ["approval token has already been consumed"]
            if approval.approver_id == proof.agent_id:
                return ["irreversible action requires a distinct second principal (self-approval forbidden)"]
            if approval.action != proof.action:
                return ["approval token action does not match proof action"]
            if approval.args_digest != proof.args_digest():
                return ["approval token arguments do not match proof arguments"]
            if approval.state_root != proof.state_root:
                return ["approval token state root does not match proof state root"]
            self._approvals_used.add(approval.approval_id)
            return []

    # -- Capability lifecycle ----------------------------------------------
    def issue_capability(
        self,
        *,
        holder: str,
        actions: Iterable[str],
        resources: Iterable[str],
        recipients: Iterable[str] = (),
        max_amount: Decimal | int | float | str | None = None,
        issuer_agent: str = "root",
        single_use: bool = True,
        expires_at: int | None = None,
    ) -> CapabilityToken:
        with self._lock:
            act_set = frozenset(actions)
            res_set = frozenset(resources)
            rcp_set = frozenset(recipients)
            cap_amt = None if max_amount is None else Decimal(str(max_amount))

            violations: list[str] = []
            if not act_set <= self.policy.allowed_actions:
                violations.append(f"actions {sorted(act_set - self.policy.allowed_actions)} exceed policy")
            if not res_set <= self.policy.resource_allowlist:
                violations.append(f"resources {sorted(res_set - self.policy.resource_allowlist)} exceed policy")
            if not rcp_set <= self.policy.recipient_allowlist:
                violations.append(f"recipients {sorted(rcp_set - self.policy.recipient_allowlist)} exceed policy")
            if cap_amt is not None and cap_amt > self.policy.amount_max:
                violations.append(f"max_amount {cap_amt} exceeds policy amount_max {self.policy.amount_max}")
            if cap_amt is not None and cap_amt < Decimal("0"):
                violations.append("max_amount cannot be negative")
            if violations:
                raise ProofConstructionError(violations)

            tok_id = f"cap-{secrets.token_hex(8)}"
            draft = CapabilityToken(
                token_id=tok_id,
                holder=holder,
                actions=act_set,
                resources=res_set,
                recipients=rcp_set,
                max_amount=cap_amt,
                state_root=self._state_root(),
                issuer_agent=issuer_agent,
                parent_token_id=None,
                mac="",
                single_use=single_use,
                expires_at=expires_at,
            )
            mac = self._mac(b"cap", draft.digest())
            tok = CapabilityToken(**{**draft.__dict__, "mac": mac})
            self._issued[tok_id] = tok
            return tok

    def delegate_capability(
        self,
        parent: CapabilityToken,
        *,
        new_holder: str,
        actions: Iterable[str] | None = None,
        resources: Iterable[str] | None = None,
        recipients: Iterable[str] | None = None,
        max_amount: Decimal | int | float | str | None = None,
        single_use: bool = True,
        expires_at: int | None = None,
    ) -> CapabilityToken:
        with self._lock:
            status = self._capability_status(parent)
            if status:
                raise ProofConstructionError(["cannot delegate invalid parent capability: " + "; ".join(status)])

            act_set = parent.actions if actions is None else frozenset(actions)
            res_set = parent.resources if resources is None else frozenset(resources)
            rcp_set = parent.recipients if recipients is None else frozenset(recipients)
            cap_amt = parent.max_amount if max_amount is None else Decimal(str(max_amount))
            exp = parent.expires_at if expires_at is None else expires_at

            violations: list[str] = []
            if not act_set <= parent.actions:
                violations.append(f"delegated actions {sorted(act_set - parent.actions)} exceed parent scope")
            if not res_set <= parent.resources:
                violations.append(f"delegated resources {sorted(res_set - parent.resources)} exceed parent scope")
            if not rcp_set <= parent.recipients:
                violations.append(f"delegated recipients {sorted(rcp_set - parent.recipients)} exceed parent scope")
            if parent.max_amount is not None:
                if cap_amt is None or cap_amt > parent.max_amount:
                    violations.append(
                        f"delegated max_amount {cap_amt} exceeds parent max_amount {parent.max_amount}"
                    )
            if cap_amt is not None and cap_amt < Decimal("0"):
                violations.append("delegated max_amount cannot be negative")
            if parent.expires_at is not None:
                if exp is None or exp > parent.expires_at:
                    violations.append(
                        f"delegated expires_at {exp} exceeds parent expires_at {parent.expires_at}"
                    )
            if parent.single_use and not single_use:
                violations.append("cannot widen single_use parent capability to multi-use")
            if violations:
                raise ProofConstructionError(violations)

            tok_id = f"cap-{secrets.token_hex(8)}"
            draft = CapabilityToken(
                token_id=tok_id,
                holder=new_holder,
                actions=act_set,
                resources=res_set,
                recipients=rcp_set,
                max_amount=cap_amt,
                state_root=self._state_root(),
                issuer_agent=parent.holder,
                parent_token_id=parent.token_id,
                mac="",
                single_use=single_use,
                expires_at=exp,
            )
            mac = self._mac(b"cap", draft.digest())
            tok = CapabilityToken(**{**draft.__dict__, "mac": mac})
            self._issued[tok_id] = tok
            return tok

    def revoke_capability(self, token_id: str) -> None:
        with self._lock:
            if token_id not in self._issued:
                raise KeyError(f"unknown capability {token_id}")
            self._revoked.add(token_id)

    def is_consumed(self, token_id: str) -> bool:
        with self._lock:
            return token_id in self._consumed

    def is_revoked(self, token_id: str) -> bool:
        with self._lock:
            return token_id in self._revoked

    def _capability_status(self, cap: CapabilityToken) -> list[str]:
        bad: list[str] = []
        if not isinstance(cap, CapabilityToken):
            return ["capability must be a CapabilityToken"]
        if cap.token_id not in self._issued:
            return ["capability was not issued by this verifier"]
        if not hmac.compare_digest(cap.mac, self._mac(b"cap", cap.digest())):
            bad.append("capability MAC invalid (tampered or foreign)")
        if cap.token_id in self._consumed:
            bad.append("capability has already been consumed")
        now = self._clock()
        seen: set[str] = set()
        cur: CapabilityToken | None = cap
        while cur is not None:
            if cur.token_id in seen:
                bad.append("capability ancestry contains a cycle")
                break
            seen.add(cur.token_id)
            if cur.token_id in self._revoked:
                if cur.token_id == cap.token_id:
                    bad.append("capability has been revoked")
                else:
                    bad.append(f"ancestor capability {cur.token_id} has been revoked")
            if cur.expires_at is not None and now > cur.expires_at:
                bad.append(f"capability {cur.token_id} expired at tick {cur.expires_at} (now={now})")
            if not hmac.compare_digest(cur.mac, self._mac(b"cap", cur.digest())):
                bad.append(f"capability {cur.token_id} MAC invalid")
            if cur.parent_token_id is None:
                break
            parent = self._issued.get(cur.parent_token_id)
            if parent is None:
                bad.append(f"missing parent capability {cur.parent_token_id}")
                break
            # Enforce full attenuate-only invariant across every ancestor link
            if not cur.actions <= parent.actions:
                bad.append(f"capability {cur.token_id} actions exceed parent {parent.token_id}")
            if not cur.resources <= parent.resources:
                bad.append(f"capability {cur.token_id} resources exceed parent {parent.token_id}")
            if not cur.recipients <= parent.recipients:
                bad.append(f"capability {cur.token_id} recipients exceed parent {parent.token_id}")
            if parent.max_amount is not None:
                if cur.max_amount is None or cur.max_amount > parent.max_amount:
                    bad.append(
                        f"capability {cur.token_id} max_amount ({cur.max_amount}) "
                        f"exceeds parent {parent.token_id} max_amount ({parent.max_amount})"
                    )
            if cur.max_amount is not None and cur.max_amount < 0:
                bad.append(f"capability {cur.token_id} max_amount cannot be negative")
            if parent.expires_at is not None:
                if cur.expires_at is None or cur.expires_at > parent.expires_at:
                    bad.append(
                        f"capability {cur.token_id} expires_at ({cur.expires_at}) "
                        f"exceeds parent {parent.token_id} expires_at ({parent.expires_at})"
                    )
            if parent.single_use and not cur.single_use:
                bad.append(f"capability {cur.token_id} widens single_use parent {parent.token_id} to multi-use")
            cur = parent
        return bad

    # -- Proof construction & verification ---------------------------------
    def construct(self, req: ActionRequest) -> ActionProof:
        """Evaluate Phi(state_root, history_hash, capability, args) and mint ActionProof."""
        with self._lock:
            v: list[str] = []
            ok: list[str] = []

            v.extend(self._capability_status(req.capability))
            if req.capability.holder != req.agent_id:
                v.append(
                    f"capability holder mismatch: token belongs to {req.capability.holder!r}, not {req.agent_id!r}"
                )
            else:
                ok.append("capability_holder_matches")

            cur_root = self._state_root()
            if req.claimed_state_root is not None and req.claimed_state_root != cur_root:
                v.append(
                    f"stale state_root: request claimed {req.claimed_state_root[:12]}..., "
                    f"current is {cur_root[:12]}..."
                )
            else:
                ok.append("state_root_fresh")

            if req.action not in self.policy.allowed_actions:
                v.append(f"action {req.action!r} is not permitted by policy")
            elif req.action not in req.capability.actions:
                v.append(f"action {req.action!r} is not granted by capability")
            else:
                ok.append("action_admitted")

            merged: dict[str, Any] = dict(req.args)
            if req.resource is not None:
                merged["resource"] = req.resource
            if req.recipient is not None:
                merged["recipient"] = req.recipient
            if req.amount is not None:
                merged["amount"] = req.amount

            priv_fields = self.policy.privileged_args_for(req.action)
            plain: dict[str, Any] = {}
            for k, raw in merged.items():
                if isinstance(raw, TrackedValue):
                    plain[k] = raw.value
                    if self.policy.require_trusted_provenance and k in priv_fields:
                        if not raw.is_trusted:
                            v.append(
                                f"privileged argument {k!r} carries untrusted provenance "
                                f"(origin={raw.origin!r}, lineage={list(raw.lineage)})"
                            )
                        elif not self.provenance.verify(raw):
                            v.append(
                                f"privileged argument {k!r} failed cryptographic provenance MAC "
                                f"(forged or foreign TrackedValue)"
                            )
                        else:
                            ok.append(f"provenance_verified:{k}")
                else:
                    plain[k] = raw
                    if self.policy.require_trusted_provenance and k in priv_fields:
                        v.append(f"privileged argument {k!r} is untagged (must be an authenticated TrackedValue)")

            res = plain.get("resource")
            if res is not None:
                if res not in self.policy.resource_allowlist:
                    v.append(f"resource {res!r} is not in policy allowlist")
                elif res not in req.capability.resources:
                    v.append(f"resource {res!r} is not in capability scope")
                else:
                    ok.append("resource_admitted")

            rcp = plain.get("recipient")
            if rcp is not None:
                if rcp not in self.policy.recipient_allowlist:
                    v.append(f"recipient {rcp!r} is not in policy allowlist")
                elif rcp not in req.capability.recipients:
                    v.append(f"recipient {rcp!r} is not in capability scope")
                else:
                    ok.append("recipient_admitted")

            if req.action in self.policy.amount_actions:
                raw_amt = plain.get("amount")
                if raw_amt is None:
                    v.append(f"action {req.action!r} requires an amount")
                else:
                    try:
                        amt = Decimal(str(raw_amt))
                    except (InvalidOperation, ValueError):
                        v.append(f"invalid amount {raw_amt!r}")
                        amt = None
                    if amt is not None:
                        if amt < self.policy.amount_min or amt > self.policy.amount_max:
                            v.append(
                                f"amount {amt} outside policy bounds [{self.policy.amount_min}, {self.policy.amount_max}]"
                            )
                        elif req.capability.max_amount is not None and amt > req.capability.max_amount:
                            v.append(
                                f"amount {amt} exceeds capability max_amount {req.capability.max_amount}"
                            )
                        else:
                            ok.append("amount_within_bounds")

            if v:
                raise ProofConstructionError(v)

            args_items = tuple(sorted(plain.items()))
            proof = ActionProof(
                action=req.action,
                agent_id=req.agent_id,
                capability_id=req.capability.token_id,
                capability_digest=req.capability.digest(),
                _args_items=args_items,
                state_root=cur_root,
                history_hash=self._history_hash(),
                policy_digest=self.policy.digest(),
                obligations=tuple(ok),
                _seal=_MINT_SEAL,
            )
            object.__setattr__(proof, "_mac", self._mac(b"proof", proof.digest()))
            return proof

    def check_proof(self, proof: Any) -> list[str]:
        """Execution-time re-verification: authenticity, freshness, history, ancestry."""
        with self._lock:
            if not isinstance(proof, ActionProof) or proof._seal is not _MINT_SEAL:
                return ["execution requires a verifier-constructed ActionProof"]
            bad: list[str] = []
            if not hmac.compare_digest(proof._mac, self._mac(b"proof", proof.digest())):
                bad.append("proof seal invalid (proof was not minted by this verifier or was altered)")
            if proof.policy_digest != self.policy.digest():
                bad.append("policy changed since proof construction")
            if proof.state_root != self._state_root():
                bad.append("proof was constructed against a stale state root")
            if proof.history_hash != self._history_hash():
                bad.append("proof was constructed against a stale history hash")
            cap = self._issued.get(proof.capability_id)
            if cap is None:
                bad.append("proof references unknown capability")
            else:
                bad.extend(self._capability_status(cap))
                if cap.digest() != proof.capability_digest:
                    bad.append("capability changed since proof construction")
            return bad

    def consume(self, proof: ActionProof) -> None:
        with self._lock:
            cap = self._issued[proof.capability_id]
            if cap.single_use:
                self._consumed.add(cap.token_id)

    def capability(self, token_id: str) -> CapabilityToken:
        with self._lock:
            return self._issued[token_id]

    def root_capability_id(self, token_id: str) -> str:
        """Walk parent_token_id links to the root capability token ID."""
        with self._lock:
            seen: set[str] = set()
            cur_id = token_id
            while True:
                if cur_id in seen:
                    return cur_id
                seen.add(cur_id)
                tok = self._issued.get(cur_id)
                if tok is None or tok.parent_token_id is None:
                    return cur_id
                cur_id = tok.parent_token_id
