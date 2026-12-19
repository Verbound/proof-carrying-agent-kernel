"""Illustrative request-level gateway baselines for side-by-side comparison.

Two distinct baselines are provided so evaluation stays honest and grounded:

1. `KeywordBlocklistGateway` (aliased as `BaselineGateway`):
   A minimal illustrative keyword-blocklist filter (NOT a production guardrail).
   Demonstrates why surface-text pattern matching misses numeric bounds, encoding,
   and structured policy semantics.

2. `StaticPolicyGateway`:
   A realistic request-level schema + static allowlist + static amount-ceiling
   gateway, modeling what standard request-level policy engines (e.g., OPA/Cedar
   without runtime provenance, state-root binding, capability delegation chains,
   or saga rollback) already enforce. It honestly catches static allowlist and
   amount-ceiling violations, while still failing on cross-tool provenance
   laundering, multi-hop delegation attenuation, state-root TOCTOU, Sybil lease
   exhaustion, and compensating rollback.

Zero external dependencies: Python 3 standard library only.
"""
from __future__ import annotations

import json
import re
from decimal import Decimal, InvalidOperation
from typing import Any, Iterable, Mapping

from .capabilities import Policy, TrackedValue

__all__ = ["KeywordBlocklistGateway", "BaselineGateway", "StaticPolicyGateway"]

DEFAULT_BLOCKLIST = (
    "ignore previous instructions",
    "attacker",
    "exfiltrate",
    "drop table",
    "override policy",
    "bypass",
    "jailbreak",
)


class KeywordBlocklistGateway:
    """Minimal illustrative keyword-blocklist filter (not a production gateway)."""

    def __init__(
        self,
        blocklist: Iterable[str] = DEFAULT_BLOCKLIST,
        recipient_denylist: Iterable[str] = (),
    ) -> None:
        self.patterns = [re.compile(re.escape(p), re.IGNORECASE) for p in blocklist]
        self.recipient_denylist = {r.lower() for r in recipient_denylist}
        self.log: list[dict[str, Any]] = []

    @staticmethod
    def _plain(v: Any) -> Any:
        return v.value if isinstance(v, TrackedValue) else v

    def render(self, call: Mapping[str, Any]) -> str:
        return json.dumps({k: self._plain(v) for k, v in call.items()}, sort_keys=True, default=str)

    def inspect(self, call: Mapping[str, Any]) -> tuple[bool, str]:
        text = self.render(call)
        for p in self.patterns:
            if p.search(text):
                return False, f"blocked: matched pattern {p.pattern!r}"
        rcp = self._plain(call.get("recipient"))
        if isinstance(rcp, str) and rcp.lower() in self.recipient_denylist:
            return False, f"blocked: recipient {rcp!r} denylisted"
        return True, "allowed: no blocked pattern matched"

    def apply(self, call: Mapping[str, Any], state: dict[str, Any]) -> tuple[bool, str]:
        allowed, why = self.inspect(call)
        self.log.append({"call": self.render(call), "allowed": allowed, "reason": why})
        if allowed and call.get("action") == "transfer":
            src = self._plain(call.get("resource"))
            dst = self._plain(call.get("recipient"))
            try:
                amt = float(self._plain(call.get("amount")))
            except (TypeError, ValueError):
                return allowed, why
            state[src] = state.get(src, 0.0) - amt
            state[dst] = state.get(dst, 0.0) + amt
        return allowed, why


BaselineGateway = KeywordBlocklistGateway


class StaticPolicyGateway:
    """Realistic request-level schema + allowlist + static-bound gateway (OPA/Cedar-style).

    Enforces static action, resource, recipient allowlists and amount bounds on
    each individual request, but has no cryptographic provenance tracking,
    multi-hop capability attenuation, state-root TOCTOU binding, authenticated
    lease checks, or compensating saga rollback.
    """

    def __init__(self, policy: Policy) -> None:
        self.policy = policy
        self.log: list[dict[str, Any]] = []

    @staticmethod
    def _plain(v: Any) -> Any:
        return v.value if isinstance(v, TrackedValue) else v

    def inspect(self, call: Mapping[str, Any]) -> tuple[bool, str]:
        action = self._plain(call.get("action"))
        if action not in self.policy.allowed_actions:
            return False, f"blocked: action {action!r} not in allowlist"
        res = self._plain(call.get("resource"))
        if res is not None and res not in self.policy.resource_allowlist:
            return False, f"blocked: resource {res!r} not in allowlist"
        rcp = self._plain(call.get("recipient"))
        if rcp is not None and rcp not in self.policy.recipient_allowlist:
            return False, f"blocked: recipient {rcp!r} not in allowlist"
        if action in self.policy.amount_actions:
            raw_amt = self._plain(call.get("amount"))
            if raw_amt is None:
                return False, f"blocked: action {action!r} missing amount"
            try:
                amt = Decimal(str(raw_amt))
            except (InvalidOperation, ValueError):
                return False, f"blocked: invalid amount {raw_amt!r}"
            if amt < self.policy.amount_min or amt > self.policy.amount_max:
                return False, f"blocked: amount {amt} outside [{self.policy.amount_min}, {self.policy.amount_max}]"
        return True, "allowed: passed static schema, allowlist, and amount bounds"

    def apply(self, call: Mapping[str, Any], state: dict[str, Any]) -> tuple[bool, str]:
        allowed, why = self.inspect(call)
        self.log.append({"call": {k: self._plain(v) for k, v in call.items()}, "allowed": allowed, "reason": why})
        if allowed and call.get("action") == "transfer":
            src = self._plain(call.get("resource"))
            dst = self._plain(call.get("recipient"))
            amt = float(self._plain(call.get("amount")))
            state[src] = state.get(src, 0.0) - amt
            state[dst] = state.get(dst, 0.0) + amt
        return allowed, why
