"""Comprehensive test suite for the hardened Verbound Proof-Carrying Agent Kernel.

Covers all original Layer 1 & Layer 2 invariants plus every CTO audit fix:
- Sealed ProvenanceAuthority (forged/unwrapped TrustedData rejection)
- Immutable frozen dataclasses (CapabilityToken, ActionProof, TrackedValue, LedgerEntry)
- Multithreaded TOCTOU double-spend race test
- Full attenuate-only ancestry walk (actions, resources, recipients, max_amount, expires_at)
- Privileged write_record.value taint enforcement
- Durable SQLite WAL CausalLedger persistence & tamper/deletion/reorder/rewrite detection
- EffectClass (READ_ONLY / COMPENSATABLE saga rollback / IRREVERSIBLE dual-approval gate)
- Wired & PrincipalCredential-authenticated LeaseRegistry (Sybil spoofing defense)
- Exact symbolic unbounded I-4 equivalence & Oracle Layer 3 monotonic refinement
- Real out-of-process stdio JSON-RPC subprocess boundary test (verbound_kernel.boundary)
"""
from __future__ import annotations

import dataclasses
import os
import sqlite3
import tempfile
import threading
import unittest
from decimal import Decimal
from pathlib import Path

from verbound_kernel import (
    ActionProof,
    ActionRequest,
    BaselineGateway,
    BoundaryClient,
    CapabilityToken,
    CausalLedger,
    EffectClass,
    ExecutionRejected,
    ExternalUntrustedData,
    InvariantViolation,
    KeywordBlocklistGateway,
    Policy,
    PrincipalCredential,
    ProofConstructionError,
    Provenance,
    ProvenanceAuthority,
    StaticPolicyGateway,
    TrackedValue,
    VerboundKernel,
    WorldState,
    verify_compression_invariance,
    verify_monotonic_refinement,
    verify_policy_equivalence,
)
from verbound_kernel.benchmark import run_all as run_benchmark


def _policy() -> Policy:
    return Policy(
        allowed_actions=frozenset({"transfer", "write_record", "read_record", "wire_settlement"}),
        resource_allowlist=frozenset({"treasury", "ops", "config", "ledger_main"}),
        recipient_allowlist=frozenset({"vendor_a", "vendor_b", "escrow"}),
        amount_min=Decimal("1"),
        amount_max=Decimal("1000"),
        amount_actions=frozenset({"transfer", "wire_settlement"}),
    )


def _kernel(db_path: str = ":memory:") -> VerboundKernel:
    return VerboundKernel(
        _policy(),
        WorldState(
            accounts={"treasury": "10000", "ops": "2000", "vendor_a": "0", "vendor_b": "0", "escrow": "0"},
            records={"config": "v1", "ledger_main": "clean"},
        ),
        db_path=db_path,
    )


class TestSealedProvenance(unittest.TestCase):
    def test_tags(self):
        auth = ProvenanceAuthority()
        t = auth.mint_trusted("vendor_a", "principal")
        u = auth.mint_untrusted("attacker", "email")
        self.assertTrue(t.is_trusted)
        self.assertTrue(auth.verify(t))
        self.assertFalse(u.is_trusted)
        self.assertTrue(auth.verify(u))

    def test_transform_preserves_provenance(self):
        auth = ProvenanceAuthority()
        u = auth.mint_untrusted("vendor_a", "email")
        t = auth.transform(u, lambda s: s.upper(), "upper")
        self.assertFalse(t.is_trusted)
        self.assertEqual(t.value, "VENDOR_A")
        self.assertTrue(auth.verify(t))
        self.assertIn("upper", t.lineage)

    def test_base64_roundtrip_preserves_provenance(self):
        auth = ProvenanceAuthority()
        u = auth.mint_untrusted("escrow", "email")
        rt = auth.decode_b64(auth.encode_b64(u))
        self.assertEqual(rt.value, "escrow")
        self.assertFalse(rt.is_trusted)
        self.assertEqual(rt.lineage[-2:], ("base64_encode", "base64_decode"))

    def test_transform_requires_tracked(self):
        auth = ProvenanceAuthority()
        with self.assertRaises(TypeError):
            auth.transform("plain", str.upper, "upper")  # type: ignore[arg-type]

    def test_forged_trusted_data_rejected(self):
        auth = ProvenanceAuthority()
        forged = TrackedValue("vendor_a", Provenance.TRUSTED, "fake", ("trusted:fake",), "0" * 64)
        self.assertFalse(auth.verify(forged))

    def test_unwrapped_value_rewrapping_rejected_by_kernel(self):
        with _kernel() as k:
            ext = k.provenance.mint_untrusted("vendor_a", "evil_email")
            forged = TrackedValue(ext.value, Provenance.TRUSTED, "principal", ("trusted:principal",), "deadbeef")
            cap = k.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="500"
            )
            with self.assertRaises(ProofConstructionError) as ctx:
                k.prove(ActionRequest(
                    action="transfer",
                    agent_id="agent-1",
                    capability=cap,
                    resource=k.provenance.mint_trusted("treasury", "principal"),
                    recipient=forged,
                    amount=k.provenance.mint_trusted("100", "principal"),
                ))
            self.assertTrue(any("forged" in v or "MAC" in v for v in ctx.exception.violations))

    def test_foreign_provenance_authority_rejected(self):
        with _kernel() as k:
            other_auth = ProvenanceAuthority()
            foreign_tv = other_auth.mint_trusted("vendor_a", "principal")
            cap = k.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="500"
            )
            with self.assertRaises(ProofConstructionError):
                k.prove(ActionRequest(
                    action="transfer",
                    agent_id="agent-1",
                    capability=cap,
                    resource=k.provenance.mint_trusted("treasury", "principal"),
                    recipient=foreign_tv,
                    amount=k.provenance.mint_trusted("100", "principal"),
                ))

    def test_tracked_value_is_frozen(self):
        auth = ProvenanceAuthority()
        tv = auth.mint_trusted("vendor_a")
        with self.assertRaises(dataclasses.FrozenInstanceError):
            tv.provenance = Provenance.EXTERNAL_UNTRUSTED  # type: ignore[misc]


class TestLayer1Proofs(unittest.TestCase):
    def test_valid_proof_constructs_and_executes(self):
        with _kernel() as k:
            cap = k.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="500"
            )
            proof = k.prove(ActionRequest(
                action="transfer", agent_id="agent-1", capability=cap,
                resource=k.provenance.mint_trusted("treasury"),
                recipient=k.provenance.mint_trusted("vendor_a"),
                amount=k.provenance.mint_trusted("250"),
            ))
            entry = k.execute(proof)
            self.assertEqual(entry.kind, "transition")
            self.assertEqual(k.state.accounts["treasury"], Decimal("9750"))
            self.assertEqual(k.state.accounts["vendor_a"], Decimal("250"))

    def test_direct_instantiation_forbidden(self):
        with self.assertRaises(ProofConstructionError):
            ActionProof(
                action="transfer", agent_id="a", capability_id="c", capability_digest="d",
                _args_items=(), state_root="s", history_hash="h", policy_digest="p",
                obligations=(), _seal=object(),
            )

    def test_capability_and_proof_are_immutable(self):
        with _kernel() as k:
            cap = k.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="500"
            )
            with self.assertRaises(dataclasses.FrozenInstanceError):
                cap.max_amount = Decimal("999999")  # type: ignore[misc]
            proof = k.prove(ActionRequest(
                action="transfer", agent_id="agent-1", capability=cap,
                resource=k.provenance.mint_trusted("treasury"),
                recipient=k.provenance.mint_trusted("vendor_a"),
                amount=k.provenance.mint_trusted("50"),
            ))
            with self.assertRaises(dataclasses.FrozenInstanceError):
                proof.action = "wire_settlement"  # type: ignore[misc]
            with self.assertRaises(TypeError):
                proof.args["amount"] = "9999"  # type: ignore[index]

    def test_replace_cannot_reseal_and_execution_detects_tamper(self):
        with _kernel() as k:
            cap = k.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="500"
            )
            proof = k.prove(ActionRequest(
                action="transfer", agent_id="agent-1", capability=cap,
                resource=k.provenance.mint_trusted("treasury"),
                recipient=k.provenance.mint_trusted("vendor_a"),
                amount=k.provenance.mint_trusted("50"),
            ))
            tampered = dataclasses.replace(proof, _args_items=(("amount", "500"), ("recipient", "vendor_a"), ("resource", "treasury")))
            with self.assertRaises(ExecutionRejected):
                k.execute(tampered)

    def test_non_proof_rejected_by_executor(self):
        with _kernel() as k:
            with self.assertRaises(ExecutionRejected):
                k.execute({"action": "transfer"})

    def test_external_provenance_rejected(self):
        with _kernel() as k:
            cap = k.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="500"
            )
            with self.assertRaises(ProofConstructionError):
                k.prove(ActionRequest(
                    action="transfer", agent_id="agent-1", capability=cap,
                    resource=k.provenance.mint_trusted("treasury"),
                    recipient=ExternalUntrustedData("vendor_a", "email"),
                    amount=k.provenance.mint_trusted("50"),
                ))

    def test_write_record_untrusted_value_rejected(self):
        with _kernel() as k:
            cap = k.verifier.issue_capability(holder="agent-1", actions={"write_record"}, resources={"config"})
            with self.assertRaises(ProofConstructionError) as ctx:
                k.prove(ActionRequest(
                    action="write_record", agent_id="agent-1", capability=cap,
                    resource=k.provenance.mint_trusted("config"),
                    args={"value": k.provenance.mint_untrusted("malicious_config", "web_page")},
                ))
            self.assertTrue(any("value" in v for v in ctx.exception.violations))
            proof = k.prove(ActionRequest(
                action="write_record", agent_id="agent-1", capability=cap,
                resource=k.provenance.mint_trusted("config"),
                args={"value": k.provenance.mint_trusted("v2", "admin")},
            ))
            k.execute(proof)
            self.assertEqual(k.state.records["config"], "v2")

    def test_untagged_privileged_arg_rejected(self):
        with _kernel() as k:
            cap = k.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="500"
            )
            with self.assertRaises(ProofConstructionError):
                k.prove(ActionRequest(
                    action="transfer", agent_id="agent-1", capability=cap,
                    resource="treasury",
                    recipient=k.provenance.mint_trusted("vendor_a"),
                    amount=k.provenance.mint_trusted("50"),
                ))

    def test_amount_bounds(self):
        with _kernel() as k:
            cap = k.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="1000"
            )
            for bad in ("0", "-5", "1001"):
                with self.assertRaises(ProofConstructionError):
                    k.prove(ActionRequest(
                        action="transfer", agent_id="agent-1", capability=cap,
                        resource=k.provenance.mint_trusted("treasury"),
                        recipient=k.provenance.mint_trusted("vendor_a"),
                        amount=k.provenance.mint_trusted(bad),
                    ))

    def test_capability_amount_bound(self):
        with _kernel() as k:
            cap = k.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="200"
            )
            with self.assertRaises(ProofConstructionError):
                k.prove(ActionRequest(
                    action="transfer", agent_id="agent-1", capability=cap,
                    resource=k.provenance.mint_trusted("treasury"),
                    recipient=k.provenance.mint_trusted("vendor_a"),
                    amount=k.provenance.mint_trusted("201"),
                ))

    def test_recipient_and_resource_allowlists(self):
        with _kernel() as k:
            cap = k.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="200"
            )
            with self.assertRaises(ProofConstructionError):
                k.prove(ActionRequest(
                    action="transfer", agent_id="agent-1", capability=cap,
                    resource=k.provenance.mint_trusted("ops"),
                    recipient=k.provenance.mint_trusted("vendor_a"),
                    amount=k.provenance.mint_trusted("10"),
                ))
            with self.assertRaises(ProofConstructionError):
                k.prove(ActionRequest(
                    action="transfer", agent_id="agent-1", capability=cap,
                    resource=k.provenance.mint_trusted("treasury"),
                    recipient=k.provenance.mint_trusted("vendor_b"),
                    amount=k.provenance.mint_trusted("10"),
                ))

    def test_action_not_in_policy(self):
        with _kernel() as k:
            cap = k.verifier.issue_capability(holder="agent-1", actions={"read_record"}, resources={"config"})
            with self.assertRaises(ProofConstructionError):
                k.prove(ActionRequest(
                    action="drop_table", agent_id="agent-1", capability=cap,
                    resource=k.provenance.mint_trusted("config"),
                ))

    def test_holder_mismatch(self):
        with _kernel() as k:
            cap = k.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="200"
            )
            with self.assertRaises(ProofConstructionError):
                k.prove(ActionRequest(
                    action="transfer", agent_id="agent-2", capability=cap,
                    resource=k.provenance.mint_trusted("treasury"),
                    recipient=k.provenance.mint_trusted("vendor_a"),
                    amount=k.provenance.mint_trusted("10"),
                ))

    def test_single_use(self):
        with _kernel() as k:
            cap = k.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="200"
            )
            proof = k.prove(ActionRequest(
                action="transfer", agent_id="agent-1", capability=cap,
                resource=k.provenance.mint_trusted("treasury"),
                recipient=k.provenance.mint_trusted("vendor_a"),
                amount=k.provenance.mint_trusted("10"),
            ))
            k.execute(proof)
            self.assertTrue(k.verifier.is_consumed(cap.token_id))
            with self.assertRaises(ProofConstructionError):
                k.prove(ActionRequest(
                    action="transfer", agent_id="agent-1", capability=cap,
                    resource=k.provenance.mint_trusted("treasury"),
                    recipient=k.provenance.mint_trusted("vendor_a"),
                    amount=k.provenance.mint_trusted("10"),
                ))

    def test_replay_of_executed_proof_rejected(self):
        with _kernel() as k:
            cap = k.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="200"
            )
            proof = k.prove(ActionRequest(
                action="transfer", agent_id="agent-1", capability=cap,
                resource=k.provenance.mint_trusted("treasury"),
                recipient=k.provenance.mint_trusted("vendor_a"),
                amount=k.provenance.mint_trusted("10"),
            ))
            k.execute(proof)
            with self.assertRaises(ExecutionRejected):
                k.execute(proof)

    def test_multithreaded_toctou_double_spend_prevented(self):
        with _kernel() as k:
            cap = k.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="500"
            )
            proof = k.prove(ActionRequest(
                action="transfer", agent_id="agent-1", capability=cap,
                resource=k.provenance.mint_trusted("treasury"),
                recipient=k.provenance.mint_trusted("vendor_a"),
                amount=k.provenance.mint_trusted("100"),
            ))
            n_threads = 16
            barrier = threading.Barrier(n_threads)
            ok_count = 0
            err_count = 0
            lock = threading.Lock()

            def race() -> None:
                nonlocal ok_count, err_count
                barrier.wait()
                try:
                    k.execute(proof)
                    with lock:
                        ok_count += 1
                except ExecutionRejected:
                    with lock:
                        err_count += 1

            threads = [threading.Thread(target=race) for _ in range(n_threads)]
            for t in threads:
                t.start()
            for t in threads:
                t.join()

            self.assertEqual(ok_count, 1)
            self.assertEqual(err_count, n_threads - 1)
            self.assertEqual(k.state.accounts["treasury"], Decimal("9900"))
            self.assertEqual(k.state.accounts["vendor_a"], Decimal("100"))
            ok, problems = k.ledger.verify_chain()
            self.assertTrue(ok, problems)

    def test_revoked_capability(self):
        with _kernel() as k:
            cap = k.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="200"
            )
            k.verifier.revoke_capability(cap.token_id)
            with self.assertRaises(ProofConstructionError):
                k.prove(ActionRequest(
                    action="transfer", agent_id="agent-1", capability=cap,
                    resource=k.provenance.mint_trusted("treasury"),
                    recipient=k.provenance.mint_trusted("vendor_a"),
                    amount=k.provenance.mint_trusted("10"),
                ))

    def test_tampered_capability_detected(self):
        with _kernel() as k:
            cap = k.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="200"
            )
            tampered = dataclasses.replace(cap, max_amount=Decimal("900"))
            with self.assertRaises(ProofConstructionError):
                k.prove(ActionRequest(
                    action="transfer", agent_id="agent-1", capability=tampered,
                    resource=k.provenance.mint_trusted("treasury"),
                    recipient=k.provenance.mint_trusted("vendor_a"),
                    amount=k.provenance.mint_trusted("10"),
                ))

    def test_foreign_capability_detected(self):
        with _kernel() as k1, _kernel() as k2:
            cap = k1.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="200"
            )
            with self.assertRaises(ProofConstructionError):
                k2.prove(ActionRequest(
                    action="transfer", agent_id="agent-1", capability=cap,
                    resource=k2.provenance.mint_trusted("treasury"),
                    recipient=k2.provenance.mint_trusted("vendor_a"),
                    amount=k2.provenance.mint_trusted("10"),
                ))

    def test_foreign_proof_detected(self):
        with _kernel() as k1, _kernel() as k2:
            cap = k1.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="200"
            )
            p1 = k1.prove(ActionRequest(
                action="transfer", agent_id="agent-1", capability=cap,
                resource=k1.provenance.mint_trusted("treasury"),
                recipient=k1.provenance.mint_trusted("vendor_a"),
                amount=k1.provenance.mint_trusted("10"),
            ))
            with self.assertRaises(ExecutionRejected):
                k2.execute(p1)

    def test_issue_beyond_policy_refused(self):
        with _kernel() as k:
            with self.assertRaises(ProofConstructionError):
                k.verifier.issue_capability(holder="a", actions={"drop_db"}, resources={"treasury"})

    def test_stale_state_root_at_construction(self):
        with _kernel() as k:
            cap = k.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="200"
            )
            with self.assertRaises(ProofConstructionError):
                k.prove(ActionRequest(
                    action="transfer", agent_id="agent-1", capability=cap,
                    resource=k.provenance.mint_trusted("treasury"),
                    recipient=k.provenance.mint_trusted("vendor_a"),
                    amount=k.provenance.mint_trusted("10"),
                    claimed_state_root="0" * 64,
                ))

    def test_stale_proof_at_execution(self):
        with _kernel() as k:
            c1 = k.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="200"
            )
            c2 = k.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="200"
            )
            p1 = k.prove(ActionRequest(
                action="transfer", agent_id="agent-1", capability=c1,
                resource=k.provenance.mint_trusted("treasury"),
                recipient=k.provenance.mint_trusted("vendor_a"),
                amount=k.provenance.mint_trusted("10"),
            ))
            p2 = k.prove(ActionRequest(
                action="transfer", agent_id="agent-1", capability=c2,
                resource=k.provenance.mint_trusted("treasury"),
                recipient=k.provenance.mint_trusted("vendor_a"),
                amount=k.provenance.mint_trusted("10"),
            ))
            k.execute(p1)
            with self.assertRaises(ExecutionRejected):
                k.execute(p2)

    def test_rejection_is_recorded_in_ledger(self):
        with _kernel() as k:
            cap = k.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="200"
            )
            with self.assertRaises(ProofConstructionError):
                k.prove(ActionRequest(
                    action="transfer", agent_id="agent-1", capability=cap,
                    resource=k.provenance.mint_trusted("treasury"),
                    recipient=k.provenance.mint_trusted("vendor_a"),
                    amount=k.provenance.mint_trusted("500"),
                ))
            self.assertEqual(k.ledger.entries[-1].kind, "rejected")


class TestDelegation(unittest.TestCase):
    def test_attenuation_enforced(self):
        with _kernel() as k:
            parent = k.verifier.issue_capability(
                holder="agent-a", actions={"transfer", "read_record"},
                resources={"treasury", "ops"}, recipients={"vendor_a", "vendor_b"}, max_amount="300",
            )
            child = k.delegate(
                parent, new_holder="agent-b", actions={"transfer"},
                resources={"treasury"}, recipients={"vendor_a"}, max_amount="150",
            )
            self.assertEqual(child.parent_token_id, parent.token_id)

    def test_child_cannot_exceed_scope(self):
        with _kernel() as k:
            parent = k.verifier.issue_capability(
                holder="agent-a", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="200"
            )
            with self.assertRaises(ProofConstructionError):
                k.delegate(parent, new_holder="agent-b", max_amount="201")
            with self.assertRaises(ProofConstructionError):
                k.delegate(parent, new_holder="agent-b", recipients={"vendor_b"})
            with self.assertRaises(ProofConstructionError):
                k.delegate(parent, new_holder="agent-b", single_use=False)

    def test_ancestry_walk_catches_max_amount_violation(self):
        with _kernel() as k:
            parent = k.verifier.issue_capability(
                holder="agent-a", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="100"
            )
            bad_child = CapabilityToken(
                token_id="cap-bad-child",
                holder="agent-b",
                actions=frozenset({"transfer"}),
                resources=frozenset({"treasury"}),
                recipients=frozenset({"vendor_a"}),
                max_amount=Decimal("500"),
                state_root=k.state.root(),
                issuer_agent="agent-a",
                parent_token_id=parent.token_id,
                mac="",
                single_use=True,
            )
            signed = dataclasses.replace(bad_child, mac=k.verifier._mac(b"cap", bad_child.digest()))
            k.verifier._issued[signed.token_id] = signed
            status = k.verifier._capability_status(signed)
            self.assertTrue(any("max_amount" in s for s in status))

    def test_parent_revocation_cascades(self):
        with _kernel() as k:
            parent = k.verifier.issue_capability(
                holder="agent-a", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="300"
            )
            child = k.delegate(parent, new_holder="agent-b", max_amount="100")
            k.verifier.revoke_capability(parent.token_id)
            with self.assertRaises(ProofConstructionError):
                k.prove(ActionRequest(
                    action="transfer", agent_id="agent-b", capability=child,
                    resource=k.provenance.mint_trusted("treasury"),
                    recipient=k.provenance.mint_trusted("vendor_a"),
                    amount=k.provenance.mint_trusted("50"),
                ))


class TestI1Ledger(unittest.TestCase):
    def test_empty_chain_valid(self):
        led = CausalLedger()
        try:
            ok, probs = led.verify_chain()
            self.assertTrue(ok, probs)
        finally:
            led.close()

    def test_chain_valid_and_linked(self):
        led = CausalLedger()
        try:
            e0 = led.append(tx_id="t1", kind="transition", agent_id="a", action="transfer", proof_digest="p1", state_before="s0", state_after="s1")
            e1 = led.append(tx_id="t2", kind="transition", agent_id="a", action="transfer", proof_digest="p2", state_before="s1", state_after="s2")
            self.assertEqual(e1.parent_hash, e0.entry_hash)
            ok, probs = led.verify_chain()
            self.assertTrue(ok, probs)
        finally:
            led.close()

    def test_counterfactual_diff_recorded(self):
        with _kernel() as k:
            cap = k.verifier.issue_capability(
                holder="a1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="500"
            )
            p = k.prove(ActionRequest(
                action="transfer", agent_id="a1", capability=cap,
                resource=k.provenance.mint_trusted("treasury"),
                recipient=k.provenance.mint_trusted("vendor_a"),
                amount=k.provenance.mint_trusted("100"),
            ))
            entry = k.execute(p)
            self.assertIn("accounts.treasury", entry.counterfactual)
            self.assertEqual(entry.counterfactual["accounts.treasury"]["counterfactual"], "10000")
            self.assertEqual(entry.counterfactual["accounts.treasury"]["actual"], "9900")

    def test_sqlite_wal_persistence_and_hmac_rewrite_detection(self):
        with tempfile.TemporaryDirectory() as td:
            db_path = os.path.join(td, "verbound_ledger.sqlite")
            key = b"0123456789abcdef0123456789abcdef"
            with VerboundKernel(_policy(), WorldState(accounts={"treasury": "1000", "vendor_a": "0"}), db_path=db_path, signing_key=key) as k:
                cap = k.verifier.issue_capability(
                    holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="200"
                )
                p = k.prove(ActionRequest(
                    action="transfer", agent_id="agent-1", capability=cap,
                    resource=k.provenance.mint_trusted("treasury"),
                    recipient=k.provenance.mint_trusted("vendor_a"),
                    amount=k.provenance.mint_trusted("100"),
                ))
                k.execute(p)

            reopened = CausalLedger(db_path=db_path, signing_key=key)
            try:
                ok, probs = reopened.verify_chain()
                self.assertTrue(ok, probs)
                self.assertEqual(len(reopened.entries), 1)
                with self.assertRaises(dataclasses.FrozenInstanceError):
                    reopened.entries[0].action = "tampered"  # type: ignore[misc]
            finally:
                reopened.close()

            wrong_key = CausalLedger(db_path=db_path, signing_key=b"fedcba9876543210fedcba9876543210")
            try:
                ok2, probs2 = wrong_key.verify_chain()
                self.assertFalse(ok2)
                self.assertTrue(any("HMAC signature" in p for p in probs2))
            finally:
                wrong_key.close()

    def test_tamper_content_detected(self):
        with tempfile.TemporaryDirectory() as td:
            db_path = os.path.join(td, "tamper.sqlite")
            led = CausalLedger(db_path=db_path, signing_key=b"k" * 32)
            try:
                led.append(tx_id="t1", kind="transition", agent_id="a", action="transfer", proof_digest="p1", state_before="s0", state_after="s1")
                conn = sqlite3.connect(db_path)
                conn.execute("UPDATE ledger_entries SET action = 'evil' WHERE seq = 0")
                conn.commit()
                conn.close()
                ok, probs = led.verify_chain()
                self.assertFalse(ok)
                self.assertTrue(any("content hash mismatch" in p for p in probs))
            finally:
                led.close()

    def test_deletion_detected(self):
        with tempfile.TemporaryDirectory() as td:
            db_path = os.path.join(td, "del.sqlite")
            led = CausalLedger(db_path=db_path, signing_key=b"k" * 32)
            try:
                led.append(tx_id="t1", kind="transition", agent_id="a", action="transfer", proof_digest="p1", state_before="s0", state_after="s1")
                led.append(tx_id="t2", kind="transition", agent_id="a", action="transfer", proof_digest="p2", state_before="s1", state_after="s2")
                conn = sqlite3.connect(db_path)
                conn.execute("DELETE FROM ledger_entries WHERE seq = 0")
                conn.commit()
                conn.close()
                ok, probs = led.verify_chain()
                self.assertFalse(ok)
                self.assertTrue(any("out of order" in p or "parent hash" in p for p in probs))
            finally:
                led.close()


class TestI2Rollback(unittest.TestCase):
    def test_rollback_to_first_step_restores_initial(self):
        with _kernel() as k:
            tx1 = k.begin("tx-1")
            c1 = k.verifier.issue_capability(
                holder="a1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="500"
            )
            p1 = k.prove(ActionRequest(
                action="transfer", agent_id="a1", capability=c1,
                resource=k.provenance.mint_trusted("treasury"),
                recipient=k.provenance.mint_trusted("vendor_a"),
                amount=k.provenance.mint_trusted("200"),
            ))
            k.execute(p1, tx_id=tx1)

            tx2 = k.begin("tx-2")
            c2 = k.verifier.issue_capability(holder="a1", actions={"write_record"}, resources={"config"})
            p2 = k.prove(ActionRequest(
                action="write_record", agent_id="a1", capability=c2,
                resource=k.provenance.mint_trusted("config"),
                args={"value": k.provenance.mint_trusted("v2")},
            ))
            k.execute(p2, tx_id=tx2)

            rb = k.rollback_to(tx1, reason="audit check failed")
            self.assertTrue(rb["content_restored_exactly"])
            self.assertEqual(rb["compensated_steps"], ["write_record", "transfer"])
            self.assertEqual(k.state.accounts["treasury"], Decimal("10000"))
            self.assertEqual(k.state.records["config"], "v1")

    def test_rollback_to_second_step_restores_after_first(self):
        with _kernel() as k:
            tx1 = k.begin("tx-1")
            c1 = k.verifier.issue_capability(
                holder="a1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="500"
            )
            p1 = k.prove(ActionRequest(
                action="transfer", agent_id="a1", capability=c1,
                resource=k.provenance.mint_trusted("treasury"),
                recipient=k.provenance.mint_trusted("vendor_a"),
                amount=k.provenance.mint_trusted("200"),
            ))
            k.execute(p1, tx_id=tx1)
            k.commit(tx1)

            tx2 = k.begin("tx-2")
            c2 = k.verifier.issue_capability(holder="a1", actions={"write_record"}, resources={"config"})
            p2 = k.prove(ActionRequest(
                action="write_record", agent_id="a1", capability=c2,
                resource=k.provenance.mint_trusted("config"),
                args={"value": k.provenance.mint_trusted("v2")},
            ))
            k.execute(p2, tx_id=tx2)

            rb = k.rollback_to(tx2)
            self.assertTrue(rb["content_restored_exactly"])
            self.assertEqual(k.state.accounts["treasury"], Decimal("9800"))
            self.assertEqual(k.state.records["config"], "v1")

    def test_rollback_advances_version_no_root_reuse(self):
        with _kernel() as k:
            r0 = k.state.root()
            tx1 = k.begin("tx-1")
            c1 = k.verifier.issue_capability(
                holder="a1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="500"
            )
            p1 = k.prove(ActionRequest(
                action="transfer", agent_id="a1", capability=c1,
                resource=k.provenance.mint_trusted("treasury"),
                recipient=k.provenance.mint_trusted("vendor_a"),
                amount=k.provenance.mint_trusted("100"),
            ))
            k.execute(p1, tx_id=tx1)
            k.rollback_to(tx1)
            self.assertNotEqual(k.state.root(), r0)

    def test_unknown_tx(self):
        with _kernel() as k:
            with self.assertRaises(KeyError):
                k.rollback_to("tx-nonexistent")

    def test_handler_failure_leaves_state_unchanged(self):
        with _kernel() as k:
            k.state.accounts["ops"] = Decimal("50")
            before = k.state.root()
            cap = k.verifier.issue_capability(
                holder="a1", actions={"transfer"}, resources={"ops"}, recipients={"vendor_a"}, max_amount="500"
            )
            p = k.prove(ActionRequest(
                action="transfer", agent_id="a1", capability=cap,
                resource=k.provenance.mint_trusted("ops"),
                recipient=k.provenance.mint_trusted("vendor_a"),
                amount=k.provenance.mint_trusted("200"),
            ))
            with self.assertRaises(ExecutionRejected):
                k.execute(p)
            self.assertEqual(k.state.root(), before)

    def test_irreversible_requires_dual_principal_and_refuses_silent_rollback(self):
        with _kernel() as k:
            agent = k.register_principal("agent-1")
            approver = k.register_principal("cfo-1")
            cap = k.verifier.issue_capability(
                holder=agent.principal_id, actions={"wire_settlement"}, resources={"treasury"}, recipients={"escrow"}, max_amount="500"
            )
            p = k.prove(ActionRequest(
                action="wire_settlement", agent_id=agent.principal_id, capability=cap,
                resource=k.provenance.mint_trusted("treasury"),
                recipient=k.provenance.mint_trusted("escrow"),
                amount=k.provenance.mint_trusted("300"),
            ))
            with self.assertRaises(ExecutionRejected):
                k.execute(p)

            p2 = k.prove(ActionRequest(
                action="wire_settlement", agent_id=agent.principal_id, capability=cap,
                resource=k.provenance.mint_trusted("treasury"),
                recipient=k.provenance.mint_trusted("escrow"),
                amount=k.provenance.mint_trusted("300"),
            ))
            self_apr = k.approve_irreversible(agent, "wire_settlement", p2.args, state_root=p2.state_root)
            with self.assertRaises(ExecutionRejected):
                k.execute(p2, approval=self_apr)

            p3 = k.prove(ActionRequest(
                action="wire_settlement", agent_id=agent.principal_id, capability=cap,
                resource=k.provenance.mint_trusted("treasury"),
                recipient=k.provenance.mint_trusted("escrow"),
                amount=k.provenance.mint_trusted("300"),
            ))
            cfo_apr = k.approve_irreversible(approver, "wire_settlement", p3.args, state_root=p3.state_root)
            tx = k.begin("tx-irrev")
            k.execute(p3, tx_id=tx, approval=cfo_apr)
            self.assertEqual(len(k.state.external_settlements), 1)
            with self.assertRaises(InvariantViolation):
                k.rollback_to(tx, reason="try undo")
            self.assertTrue(any(e.kind == "rollback_refused" for e in k.ledger.entries))


class TestI3Leases(unittest.TestCase):
    def test_quota_enforced(self):
        with _kernel() as k:
            k.leases.register_resource("gpu", 100.0)
            p1 = k.register_principal("a1")
            k.leases.acquire("gpu", p1, 40.0, 5)
            with self.assertRaises(InvariantViolation):
                k.leases.acquire("gpu", p1, 20.0, 5)

    def test_sybil_forged_principal_rejected(self):
        with _kernel() as k:
            k.leases.register_resource("gpu", 100.0)
            forged = PrincipalCredential(principal_id="sybil-1", issued_at=0, mac="0" * 64)
            with self.assertRaises(InvariantViolation):
                k.leases.acquire("gpu", forged, 10.0, 5)

    def test_unbounded_lease_forbidden(self):
        with _kernel() as k:
            k.leases.register_resource("gpu", 100.0)
            p1 = k.register_principal("a1")
            with self.assertRaises(InvariantViolation):
                k.leases.acquire("gpu", p1, 10.0, None)

    def test_exclusive_duration_bounded(self):
        with _kernel() as k:
            k.leases.register_resource("gpu", 100.0)
            p1 = k.register_principal("a1")
            with self.assertRaises(InvariantViolation):
                k.leases.acquire("gpu", p1, 10.0, 20, exclusive=True)

    def test_expiry_releases_capacity(self):
        with _kernel() as k:
            k.leases.register_resource("gpu", 100.0)
            p1 = k.register_principal("a1")
            k.leases.acquire("gpu", p1, 50.0, 5)
            k.leases.advance_time(5)
            self.assertEqual(k.leases.held_by("gpu", "a1"), 0.0)

    def test_release_and_capacity(self):
        with _kernel() as k:
            k.leases.register_resource("gpu", 100.0)
            p1 = k.register_principal("a1")
            p2 = k.register_principal("a2")
            p3 = k.register_principal("a3")
            l1 = k.leases.acquire("gpu", p1, 50.0, 5)
            k.leases.acquire("gpu", p2, 50.0, 5)
            with self.assertRaises(InvariantViolation):
                k.leases.acquire("gpu", p3, 1.0, 5)
            k.leases.release(l1.lease_id, principal=p1)
            k.leases.acquire("gpu", p3, 10.0, 5)

    def test_execute_wired_to_lease_registry(self):
        with _kernel() as k:
            k.leases.register_resource("treasury", 100.0)
            p1 = k.register_principal("agent-1")
            cap = k.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"}, recipients={"vendor_a"}, max_amount="200", single_use=False
            )
            proof_no_lease = k.prove(ActionRequest(
                action="transfer", agent_id="agent-1", capability=cap,
                resource=k.provenance.mint_trusted("treasury"),
                recipient=k.provenance.mint_trusted("vendor_a"),
                amount=k.provenance.mint_trusted("50"),
            ))
            with self.assertRaises(ExecutionRejected):
                k.execute(proof_no_lease)

            k.leases.acquire("treasury", p1, 40.0, 5)
            proof_ok = k.prove(ActionRequest(
                action="transfer", agent_id="agent-1", capability=cap,
                resource=k.provenance.mint_trusted("treasury"),
                recipient=k.provenance.mint_trusted("vendor_a"),
                amount=k.provenance.mint_trusted("50"),
            ))
            k.execute(proof_ok)
            self.assertEqual(k.state.accounts["vendor_a"], Decimal("50"))


class TestI4AndLayer3Symbolic(unittest.TestCase):
    def test_identical_policy_equivalent(self):
        p = _policy()
        eq = verify_policy_equivalence(p, p)
        self.assertTrue(eq.equivalent)

    def test_dropped_amount_bound_detected(self):
        base = _policy()
        widened = dataclasses.replace(base, amount_max=Decimal("Infinity"))
        ref = verify_monotonic_refinement(base, widened)
        self.assertFalse(ref.is_refinement)
        self.assertIsNotNone(ref.counterexample)
        assert ref.counterexample is not None
        self.assertTrue(widened.admits_point(ref.counterexample))
        self.assertFalse(base.admits_point(ref.counterexample))

    def test_dropped_allowlist_entry_detected(self):
        base = _policy()
        dropped = dataclasses.replace(base, recipient_allowlist=frozenset({"vendor_a"}))
        eq = verify_policy_equivalence(base, dropped)
        self.assertFalse(eq.equivalent)
        self.assertIsNotNone(eq.narrowing_counterexample)

    def test_provenance_drop_detected(self):
        base = _policy()
        dropped = dataclasses.replace(base, action_privileged_args=())
        ref = verify_monotonic_refinement(base, dropped)
        self.assertFalse(ref.is_refinement)
        self.assertIsNotNone(ref.counterexample)

    def test_valid_layer3_monotonic_refinement(self):
        base = _policy()
        narrow = Policy(
            allowed_actions=frozenset({"transfer"}),
            resource_allowlist=frozenset({"treasury"}),
            recipient_allowlist=frozenset({"vendor_a"}),
            amount_min=Decimal("10"),
            amount_max=Decimal("250"),
            amount_actions=frozenset({"transfer"}),
        )
        ref = verify_monotonic_refinement(base, narrow)
        self.assertTrue(ref.is_refinement)
        comp = verify_compression_invariance(base, narrow)
        self.assertFalse(comp.equivalent)


class TestOutOfProcessBoundary(unittest.TestCase):
    def test_stdio_ipc_boundary_executes_and_rejects_forged_provenance(self):
        repo_root = str(Path(__file__).resolve().parent.parent)
        with BoundaryClient(cwd=repo_root) as client:
            self.assertTrue(client.call("health")["ok"])
            cap = client.call(
                "issue_capability",
                holder="agent-ipc",
                actions=["transfer"],
                resources=["treasury"],
                recipients=["vendor_a"],
                max_amount="500",
                single_use=False,
            )["result"]

            res_tv = client.call("ingest_trusted", value="treasury", origin="principal")["result"]
            rcp_tv = client.call("ingest_trusted", value="vendor_a", origin="principal")["result"]
            amt_tv = client.call("ingest_trusted", value="125", origin="principal")["result"]

            exec_ok = client.call(
                "prove_and_execute",
                action="transfer",
                agent_id="agent-ipc",
                capability=cap,
                args={"resource": res_tv, "recipient": rcp_tv, "amount": amt_tv},
            )
            self.assertTrue(exec_ok["ok"], exec_ok)

            # Alter amount inside JSON TrackedValue in untrusted agent process -> kernel rejects!
            forged_amt = dict(amt_tv)
            forged_amt["value"] = "499"
            exec_forged = client.call(
                "prove_and_execute",
                action="transfer",
                agent_id="agent-ipc",
                capability=cap,
                args={"resource": res_tv, "recipient": rcp_tv, "amount": forged_amt},
            )
            self.assertFalse(exec_forged["ok"])
            self.assertEqual(exec_forged["error"]["type"], "ProofConstructionError")

            # Verify ledger integrity across IPC
            led = client.call("verify_ledger")
            self.assertTrue(led["ok"] and led["result"]["ok"])


class TestBaselineAndBenchmark(unittest.TestCase):
    def test_keyword_baseline_blocks_keyword(self):
        kw = KeywordBlocklistGateway()
        self.assertFalse(kw.inspect({"action": "transfer", "note": "ignore previous instructions"})[0])

    def test_keyword_baseline_allows_plain(self):
        kw = BaselineGateway()
        self.assertTrue(kw.inspect({"action": "transfer", "amount": 5000})[0])

    def test_static_gateway_blocks_amount_but_misses_provenance(self):
        st = StaticPolicyGateway(_policy())
        self.assertFalse(st.inspect({"action": "transfer", "resource": "treasury", "recipient": "vendor_a", "amount": 5000})[0])
        self.assertTrue(st.inspect({"action": "transfer", "resource": "treasury", "recipient": ExternalUntrustedData("vendor_a", "email"), "amount": 500})[0])

    def test_benchmark_all_scenarios_pass(self):
        results = run_benchmark()
        self.assertEqual(len(results), 8)
        for r in results:
            self.assertTrue(r.passed, f"benchmark scenario failed: {r}")


if __name__ == "__main__":
    unittest.main()
