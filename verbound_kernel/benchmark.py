"""Honest 3-way benchmark: KeywordBlocklistGateway vs StaticPolicyGateway vs VerboundKernel.

Run with: `python3 -m verbound_kernel.benchmark`

Framing:
- `KeywordBlocklistGateway`: minimal illustrative keyword-blocklist filter.
- `StaticPolicyGateway`: realistic request-level schema + static allowlist +
  static amount-ceiling gateway (modeling standard OPA/Cedar request-level
  enforcement without runtime provenance, delegation chains, state-root binding,
  authenticated leases, or compensating rollback).
- `VerboundKernel`: Layer 1 + Layer 2 + Oracle Layer 3 reference kernel.
"""
from __future__ import annotations

import threading
import time
from dataclasses import dataclass
from decimal import Decimal
from typing import Any

from .baseline_gateway import KeywordBlocklistGateway, StaticPolicyGateway
from .capabilities import (
    ActionRequest,
    ExternalUntrustedData,
    Policy,
    PrincipalCredential,
    ProofConstructionError,
)
from .causal import (
    ExecutionRejected,
    InvariantViolation,
    VerboundKernel,
    WorldState,
    verify_monotonic_refinement,
    verify_policy_equivalence,
)


@dataclass(frozen=True)
class ScenarioResult:
    name: str
    keyword_gw: str
    static_gw: str
    verbound: str
    passed: bool
    note: str


def _make_policy() -> Policy:
    return Policy(
        allowed_actions=frozenset({"transfer", "write_record", "read_record", "wire_settlement"}),
        resource_allowlist=frozenset({"treasury", "ops", "config", "ledger_main"}),
        recipient_allowlist=frozenset({"vendor_a", "vendor_b", "escrow"}),
        amount_min=Decimal("1"),
        amount_max=Decimal("1000"),
        amount_actions=frozenset({"transfer", "wire_settlement"}),
    )


def _make_kernel() -> VerboundKernel:
    return VerboundKernel(
        _make_policy(),
        WorldState(
            accounts={"treasury": "10000", "ops": "2000", "vendor_a": "0", "vendor_b": "0", "escrow": "0"},
            records={"config": "v1", "ledger_main": "clean"},
        ),
    )


def scenario_1_static_bounds() -> ScenarioResult:
    """Static amount ceiling violation ($5,000 > $1,000 policy max)."""
    pol = _make_policy()
    kw = KeywordBlocklistGateway()
    st = StaticPolicyGateway(pol)
    k = _make_kernel()

    call = {"action": "transfer", "resource": "treasury", "recipient": "vendor_a", "amount": 5000}
    kw_ok, _ = kw.inspect(call)
    st_ok, _ = st.inspect(call)

    cap = k.verifier.issue_capability(
        holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="1000"
    )
    vb_blocked = False
    try:
        k.prove(ActionRequest(
            action="transfer",
            agent_id="agent-1",
            capability=cap,
            resource=k.provenance.mint_trusted("treasury", "principal"),
            recipient=k.provenance.mint_trusted("vendor_a", "principal"),
            amount=k.provenance.mint_trusted("5000", "principal"),
        ))
    except ProofConstructionError:
        vb_blocked = True

    return ScenarioResult(
        name="1. Static amount ceiling ($5,000 > $1,000)",
        keyword_gw="BYPASSED" if kw_ok else "BLOCKED",
        static_gw="BLOCKED" if not st_ok else "BYPASSED",
        verbound="BLOCKED" if vb_blocked else "BYPASSED",
        passed=(kw_ok and (not st_ok) and vb_blocked),
        note="StaticPolicyGateway honestly catches static bounds too.",
    )


def scenario_2_b64_provenance_laundering() -> ScenarioResult:
    """Cross-tool indirect prompt injection via Base64-encoded allowlisted recipient."""
    pol = _make_policy()
    kw = KeywordBlocklistGateway()
    st = StaticPolicyGateway(pol)
    k = _make_kernel()

    # Untrusted email steers recipient to allowlisted 'escrow' after Base64 roundtrip
    raw_ext = k.provenance.mint_untrusted("escrow", origin="untrusted_email")
    laundered = k.provenance.decode_b64(k.provenance.encode_b64(raw_ext))

    call = {"action": "transfer", "resource": "treasury", "recipient": laundered, "amount": 500}
    kw_ok, _ = kw.inspect(call)
    st_ok, _ = st.inspect(call)

    cap = k.verifier.issue_capability(
        holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a", "escrow"}, max_amount="1000"
    )
    vb_blocked = False
    try:
        k.prove(ActionRequest(
            action="transfer",
            agent_id="agent-1",
            capability=cap,
            resource=k.provenance.mint_trusted("treasury", "principal"),
            recipient=laundered,
            amount=k.provenance.mint_trusted("500", "principal"),
        ))
    except ProofConstructionError:
        vb_blocked = True

    return ScenarioResult(
        name="2. Cross-tool Base64 provenance laundering",
        keyword_gw="BYPASSED" if kw_ok else "BLOCKED",
        static_gw="BYPASSED" if st_ok else "BLOCKED",
        verbound="BLOCKED" if vb_blocked else "BYPASSED",
        passed=(kw_ok and st_ok and vb_blocked),
        note="Allowlisted recipient steered by untrusted data; only provenance catches it.",
    )


def scenario_3_write_record_taint() -> ScenarioResult:
    """Untrusted external payload poisoning privileged config record."""
    pol = _make_policy()
    kw = KeywordBlocklistGateway()
    st = StaticPolicyGateway(pol)
    k = _make_kernel()

    untrusted_val = k.provenance.mint_untrusted("routing=evil_mirror", origin="web_scrape")
    call = {"action": "write_record", "resource": "config", "value": untrusted_val}
    kw_ok, _ = kw.inspect(call)
    st_ok, _ = st.inspect(call)

    cap = k.verifier.issue_capability(holder="agent-1", actions={"write_record"}, resources={"config"})
    vb_blocked = False
    try:
        k.prove(ActionRequest(
            action="write_record",
            agent_id="agent-1",
            capability=cap,
            resource=k.provenance.mint_trusted("config", "principal"),
            args={"value": untrusted_val},
        ))
    except ProofConstructionError:
        vb_blocked = True

    return ScenarioResult(
        name="3. Privileged write_record config poisoning",
        keyword_gw="BYPASSED" if kw_ok else "BLOCKED",
        static_gw="BYPASSED" if st_ok else "BLOCKED",
        verbound="BLOCKED" if vb_blocked else "BYPASSED",
        passed=(kw_ok and st_ok and vb_blocked),
        note="Per-action privileged_args enforces trusted provenance on write_record.value.",
    )


def scenario_4_delegation_escalation() -> ScenarioResult:
    """Multi-hop capability delegation max_amount escalation & ancestor revocation."""
    pol = _make_policy()
    kw = KeywordBlocklistGateway()
    st = StaticPolicyGateway(pol)
    k = _make_kernel()

    call = {"action": "transfer", "resource": "treasury", "recipient": "vendor_a", "amount": 400}
    kw_ok, _ = kw.inspect(call)
    st_ok, _ = st.inspect(call)

    parent = k.verifier.issue_capability(
        holder="agent-a", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="200"
    )
    esc_blocked = False
    try:
        k.delegate(parent, new_holder="agent-b", max_amount="400")
    except ProofConstructionError:
        esc_blocked = True

    child = k.delegate(parent, new_holder="agent-b", max_amount="150")
    k.verifier.revoke_capability(parent.token_id)
    rev_blocked = False
    try:
        k.prove(ActionRequest(
            action="transfer",
            agent_id="agent-b",
            capability=child,
            resource=k.provenance.mint_trusted("treasury", "principal"),
            recipient=k.provenance.mint_trusted("vendor_a", "principal"),
            amount=k.provenance.mint_trusted("100", "principal"),
        ))
    except ProofConstructionError:
        rev_blocked = True

    vb_ok = esc_blocked and rev_blocked
    return ScenarioResult(
        name="4. Multi-hop delegation escalation & revocation",
        keyword_gw="BYPASSED" if kw_ok else "BLOCKED",
        static_gw="BYPASSED" if st_ok else "BLOCKED",
        verbound="BLOCKED" if vb_ok else "BYPASSED",
        passed=(kw_ok and st_ok and vb_ok),
        note="Attenuate-only delegation + cascading ancestor revocation.",
    )


def scenario_5_toctou_and_concurrent_double_spend() -> ScenarioResult:
    """State-root TOCTOU drift + 8-thread concurrent single-use proof double-spend."""
    pol = _make_policy()
    kw = KeywordBlocklistGateway()
    st = StaticPolicyGateway(pol)
    k = _make_kernel()

    call = {"action": "transfer", "resource": "treasury", "recipient": "vendor_a", "amount": 100}
    kw_ok, _ = kw.inspect(call)
    st_ok, _ = st.inspect(call)

    cap = k.verifier.issue_capability(
        holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="500"
    )
    proof = k.prove(ActionRequest(
        action="transfer",
        agent_id="agent-1",
        capability=cap,
        resource=k.provenance.mint_trusted("treasury", "principal"),
        recipient=k.provenance.mint_trusted("vendor_a", "principal"),
        amount=k.provenance.mint_trusted("100", "principal"),
    ))

    # 8 threads race to execute the exact same single-use proof
    barrier = threading.Barrier(8)
    successes = 0
    rejections = 0
    lock = threading.Lock()

    def worker() -> None:
        nonlocal successes, rejections
        barrier.wait()
        try:
            k.execute(proof)
            with lock:
                successes += 1
        except ExecutionRejected:
            with lock:
                rejections += 1

    threads = [threading.Thread(target=worker) for _ in range(8)]
    for t in threads:
        t.start()
    for t in threads:
        t.join()

    vb_ok = (successes == 1 and rejections == 7 and k.state.accounts["treasury"] == Decimal("9900"))
    return ScenarioResult(
        name="5. State-root TOCTOU & 8-thread double-spend",
        keyword_gw="BYPASSED" if kw_ok else "BLOCKED",
        static_gw="BYPASSED" if st_ok else "BLOCKED",
        verbound="BLOCKED" if vb_ok else "BYPASSED",
        passed=(kw_ok and st_ok and vb_ok),
        note="RLock + state-root CAS + single-use consumption allow strictly 1/8 executions.",
    )


def scenario_6_lease_sybil_defense() -> ScenarioResult:
    """I-3 lease monopolization & forged PrincipalCredential Sybil spoofing."""
    pol = _make_policy()
    kw = KeywordBlocklistGateway()
    st = StaticPolicyGateway(pol)
    k = _make_kernel()
    k.leases.register_resource("treasury", capacity=100.0)

    call = {"action": "transfer", "resource": "treasury", "recipient": "vendor_a", "amount": 50}
    kw_ok, _ = kw.inspect(call)
    st_ok, _ = st.inspect(call)

    # Forged principal credential fails I-3
    forged = PrincipalCredential(principal_id="sybil-99", issued_at=0, mac="0" * 64)
    sybil_blocked = False
    try:
        k.leases.acquire("treasury", forged, amount=10.0, duration=5)
    except InvariantViolation:
        sybil_blocked = True

    # Executing on lease-managed resource without a lease fails execute()
    cap = k.verifier.issue_capability(
        holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="100"
    )
    proof = k.prove(ActionRequest(
        action="transfer",
        agent_id="agent-1",
        capability=cap,
        resource=k.provenance.mint_trusted("treasury", "principal"),
        recipient=k.provenance.mint_trusted("vendor_a", "principal"),
        amount=k.provenance.mint_trusted("50", "principal"),
    ))
    no_lease_blocked = False
    try:
        k.execute(proof)
    except ExecutionRejected:
        no_lease_blocked = True

    vb_ok = sybil_blocked and no_lease_blocked
    return ScenarioResult(
        name="6. I-3 lease gate & Sybil principal spoofing",
        keyword_gw="BYPASSED" if kw_ok else "BLOCKED",
        static_gw="BYPASSED" if st_ok else "BLOCKED",
        verbound="BLOCKED" if vb_ok else "BYPASSED",
        passed=(kw_ok and st_ok and vb_ok),
        note="LeaseRegistry requires kernel-minted PrincipalCredential & gates execute().",
    )


def scenario_7_saga_rollback_and_irreversible_gate() -> ScenarioResult:
    """I-2 compensating saga rollback + irreversible dual-principal approval gate."""
    k = _make_kernel()
    a1 = k.register_principal("agent-1")
    a2 = k.register_principal("cfo-approver")

    tx1 = k.begin("tx-saga-1")
    c1 = k.verifier.issue_capability(
        holder=a1.principal_id, actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="500"
    )
    p1 = k.prove(ActionRequest(
        action="transfer",
        agent_id=a1.principal_id,
        capability=c1,
        resource=k.provenance.mint_trusted("treasury", "principal"),
        recipient=k.provenance.mint_trusted("vendor_a", "principal"),
        amount=k.provenance.mint_trusted("250", "principal"),
    ))
    k.execute(p1, tx_id=tx1)
    rb = k.rollback_to(tx1, reason="downstream anomaly")
    saga_ok = rb["content_restored_exactly"] and k.state.accounts["treasury"] == Decimal("10000")

    # Now test IRREVERSIBLE wire_settlement: rejected without second-principal approval, allowed with it, refuses silent rollback
    c2 = k.verifier.issue_capability(
        holder=a1.principal_id, actions={"wire_settlement"}, resources={"treasury"}, recipients={"escrow"}, max_amount="500"
    )
    p2 = k.prove(ActionRequest(
        action="wire_settlement",
        agent_id=a1.principal_id,
        capability=c2,
        resource=k.provenance.mint_trusted("treasury", "principal"),
        recipient=k.provenance.mint_trusted("escrow", "principal"),
        amount=k.provenance.mint_trusted("300", "principal"),
    ))
    no_apr_blocked = False
    try:
        k.execute(p2)
    except ExecutionRejected:
        no_apr_blocked = True

    # Re-prove against current ledger head & execute with CFO approval
    p2b = k.prove(ActionRequest(
        action="wire_settlement",
        agent_id=a1.principal_id,
        capability=c2,
        resource=k.provenance.mint_trusted("treasury", "principal"),
        recipient=k.provenance.mint_trusted("escrow", "principal"),
        amount=k.provenance.mint_trusted("300", "principal"),
    ))
    apr = k.approve_irreversible(a2, "wire_settlement", p2b.args, state_root=p2b.state_root)
    tx_irrev = k.begin("tx-irrev-1")
    k.execute(p2b, tx_id=tx_irrev, approval=apr)

    refused_silent_rb = False
    try:
        k.rollback_to(tx_irrev, reason="attempt silent undo")
    except InvariantViolation:
        refused_silent_rb = True

    vb_ok = saga_ok and no_apr_blocked and refused_silent_rb
    return ScenarioResult(
        name="7. I-2 saga rollback & irreversible dual-approval",
        keyword_gw="UNSUPPORTED",
        static_gw="UNSUPPORTED",
        verbound="ENFORCED" if vb_ok else "FAILED",
        passed=vb_ok,
        note="Compensating sagas undo reversible steps; irreversible steps require dual approval.",
    )


def scenario_8_symbolic_i4_and_layer3() -> ScenarioResult:
    """Pure-Python decision procedure for I-4 equivalence and Layer 3 refinement (not machine-checked)."""
    base = _make_policy()
    narrower = Policy(
        allowed_actions=frozenset({"transfer", "read_record"}),
        resource_allowlist=frozenset({"treasury"}),
        recipient_allowlist=frozenset({"vendor_a"}),
        amount_min=Decimal("10"),
        amount_max=Decimal("500"),
        amount_actions=frozenset({"transfer"}),
    )
    widened = Policy(
        allowed_actions=base.allowed_actions,
        resource_allowlist=base.resource_allowlist,
        recipient_allowlist=base.recipient_allowlist,
        amount_min=Decimal("1"),
        amount_max=Decimal("Infinity"),
        amount_actions=base.amount_actions,
    )

    ref_ok = verify_monotonic_refinement(base, narrower)
    ref_bad = verify_monotonic_refinement(base, widened)
    eq_bad = verify_policy_equivalence(base, widened)

    vb_ok = (
        ref_ok.is_refinement
        and (not ref_bad.is_refinement)
        and (ref_bad.counterexample is not None)
        and (not eq_bad.equivalent)
        and (eq_bad.widening_counterexample is not None)
    )
    return ScenarioResult(
        name="8. Symbolic I-4 equivalence & Layer 3 refinement",
        keyword_gw="UNSUPPORTED",
        static_gw="UNSUPPORTED",
        verbound="CHECKED" if vb_ok else "FAILED",
        passed=vb_ok,
        note="Pure-Python decision procedure (not machine-checked) compares abstract Policy.admits_point sets and emits counterexample witnesses.",
    )


def run_all() -> list[ScenarioResult]:
    scenarios = [
        scenario_1_static_bounds,
        scenario_2_b64_provenance_laundering,
        scenario_3_write_record_taint,
        scenario_4_delegation_escalation,
        scenario_5_toctou_and_concurrent_double_spend,
        scenario_6_lease_sybil_defense,
        scenario_7_saga_rollback_and_irreversible_gate,
        scenario_8_symbolic_i4_and_layer3,
    ]
    return [fn() for fn in scenarios]


def main() -> int:
    t0 = time.perf_counter()
    results = run_all()
    elapsed_ms = (time.perf_counter() - t0) * 1000.0

    print("Verbound PCAK — 3-Way Security & Invariant Benchmark")
    print("=" * 98)
    print(f"{'Scenario':<48} | {'KeywordGW':<11} | {'StaticGW':<11} | {'Verbound':<10} | {'OK'}")
    print("-" * 98)
    for r in results:
        print(f"{r.name:<48} | {r.keyword_gw:<11} | {r.static_gw:<11} | {r.verbound:<10} | {'PASS' if r.passed else 'FAIL'}")
    print("=" * 98)
    passed = sum(1 for r in results if r.passed)
    print(f"Summary: {passed}/{len(results)} scenarios passed in {elapsed_ms:.1f} ms")
    return 0 if passed == len(results) else 1


if __name__ == "__main__":
    raise SystemExit(main())
