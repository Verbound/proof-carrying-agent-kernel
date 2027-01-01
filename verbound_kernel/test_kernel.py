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
- Pure-Python I-4 equivalence & Layer 3 monotonic refinement decision procedure (not machine-checked)
- Real out-of-process stdio JSON-RPC subprocess boundary test (verbound_kernel.boundary)
"""
from __future__ import annotations

import dataclasses
import sys
import json
import subprocess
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
from verbound_kernel.mcp_proxy import MCPProxyClient
from verbound_kernel.capabilities import canonical_json, sha256_hex
from verbound_kernel import (
    BudgetPolicy,
    GENESIS_HASH,
    PolicyAnchor,
    PolicyRelaxationError,
    ProofVerifier,


)


def _policy() -> Policy:
    return Policy(
        allowed_actions=frozenset({"transfer", "write_record", "read_record", "wire_settlement"}),
        resource_allowlist=frozenset({"treasury", "ops", "config", "ledger_main"}),
        recipient_allowlist=frozenset({"vendor_a", "vendor_b", "escrow"}),
        amount_min=Decimal("1"),
        amount_max=Decimal("1000"),
        amount_actions=frozenset({"transfer", "wire_settlement"}),
    )


def _state() -> WorldState:
    return WorldState(
        accounts={"treasury": "10000", "ops": "2000", "vendor_a": "0", "vendor_b": "0", "escrow": "0"},
        records={"config": "v1", "ledger_main": "clean"},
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

    def test_large_bound_witnesses_and_python_optimize_flag(self):
        # Defect (i) regression: bounds near +/-1E+30 previously collapsed under 28-digit Decimal rounding
        base_hi = Policy(
            allowed_actions=frozenset({"transfer"}),
            resource_allowlist=frozenset({"treasury"}),
            recipient_allowlist=frozenset({"vendor_a"}),
            amount_min=Decimal("1E+30"),
            amount_max=Decimal("Infinity"),
            amount_actions=frozenset({"transfer"}),
        )
        wide = dataclasses.replace(base_hi, amount_min=Decimal("-Infinity"), amount_max=Decimal("Infinity"))
        ref1 = verify_monotonic_refinement(base_hi, wide)
        self.assertFalse(ref1.is_refinement)
        self.assertIsNotNone(ref1.counterexample)
        assert ref1.counterexample is not None
        self.assertTrue(wide.admits_point(ref1.counterexample))
        self.assertFalse(base_hi.admits_point(ref1.counterexample))

        base_lo = dataclasses.replace(base_hi, amount_min=Decimal("-Infinity"), amount_max=Decimal("-1E+30"))
        ref2 = verify_monotonic_refinement(base_lo, wide)
        self.assertFalse(ref2.is_refinement)
        self.assertIsNotNone(ref2.counterexample)
        assert ref2.counterexample is not None
        self.assertTrue(wide.admits_point(ref2.counterexample))
        self.assertFalse(base_lo.admits_point(ref2.counterexample))

        # Extreme positive upper bound and negative lower bound (non-zero sign)
        base_pos = dataclasses.replace(base_hi, amount_min=Decimal("-Infinity"), amount_max=Decimal("1E+100"))
        ref3 = verify_monotonic_refinement(base_pos, wide)
        self.assertFalse(ref3.is_refinement)
        assert ref3.counterexample is not None
        self.assertTrue(wide.admits_point(ref3.counterexample))
        self.assertFalse(base_pos.admits_point(ref3.counterexample))

        base_neg = dataclasses.replace(base_hi, amount_min=Decimal("-1E+100"), amount_max=Decimal("Infinity"))
        ref4 = verify_monotonic_refinement(base_neg, wide)
        self.assertFalse(ref4.is_refinement)
        assert ref4.counterexample is not None
        self.assertTrue(wide.admits_point(ref4.counterexample))
        self.assertFalse(base_neg.admits_point(ref4.counterexample))

        # Verify valid counterexample under python3 -O as well
        code = (
            "from decimal import Decimal; "
            "from verbound_kernel.capabilities import Policy; "
            "from verbound_kernel.causal import verify_monotonic_refinement; "
            "b = Policy(frozenset({'transfer'}), frozenset({'t'}), frozenset({'v'}), Decimal('1E+30'), Decimal('Infinity'), frozenset({'transfer'})); "
            "w = Policy(frozenset({'transfer'}), frozenset({'t'}), frozenset({'v'}), Decimal('-Infinity'), Decimal('Infinity'), frozenset({'transfer'})); "
            "r = verify_monotonic_refinement(b, w); "
            "assert (not r.is_refinement) and r.counterexample is not None; "
            "ok = w.admits_point(r.counterexample) and (not b.admits_point(r.counterexample)); "
            "print('OK' if ok else 'BAD')"
        )
        proc = subprocess.run(
            [sys.executable, "-O", "-c", code],
            cwd=str(Path(__file__).resolve().parent.parent),
            capture_output=True,
            text=True,
            check=True,
        )
        self.assertEqual(proc.stdout.strip(), "OK")

    def test_nan_amounts_and_bounds_rejected_cleanly(self):
        # Defect (ii) regression: NaN amounts must return False instead of raising InvalidOperation
        p = _policy()
        self.assertFalse(p.admits_point({"action": "transfer", "resource": "treasury", "recipient": "vendor_a", "amount": Decimal("NaN")}))
        self.assertFalse(p.admits_point({"action": "transfer", "resource": "treasury", "recipient": "vendor_a", "amount": "NaN"}))
        self.assertFalse(p.admits_point({"action": "transfer", "resource": "treasury", "recipient": "vendor_a", "amount": float("nan")}))
        with self.assertRaises(ValueError):
            dataclasses.replace(p, amount_min=Decimal("NaN"))
        with self.assertRaises(ValueError):
            dataclasses.replace(p, amount_max=Decimal("NaN"))
        bad_dict = p.to_dict()
        bad_dict["amount_max"] = "NaN"
        with self.assertRaises(ValueError):
            Policy.from_dict(bad_dict)

    def test_empty_policy_and_dropped_amount_requirement(self):
        base = _policy()
        empty = dataclasses.replace(base, amount_min=Decimal("100"), amount_max=Decimal("10"), allowed_actions=frozenset({"transfer"}))
        self.assertTrue(verify_monotonic_refinement(base, empty).is_refinement)
        dropped_amt = dataclasses.replace(base, amount_actions=frozenset())
        ref = verify_monotonic_refinement(base, dropped_amt)
        self.assertFalse(ref.is_refinement)
        assert ref.counterexample is not None
        self.assertTrue(dropped_amt.admits_point(ref.counterexample))
        self.assertFalse(base.admits_point(ref.counterexample))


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


# ===========================================================================
# v0.2: Cumulative & rate-limited SQLite WAL budgets
# ===========================================================================

def _treq(k: VerboundKernel, cap: CapabilityToken, agent: str, amount: str, recipient: str = "vendor_a") -> ActionRequest:
    return ActionRequest(
        action="transfer",
        agent_id=agent,
        capability=cap,
        resource=k.provenance.mint_trusted("treasury", "principal"),
        recipient=k.provenance.mint_trusted(recipient, "principal"),
        amount=k.provenance.mint_trusted(amount, "principal"),
    )


class _FakeClock:
    def __init__(self, t: float = 1_000_000.0) -> None:
        self.t = t

    def __call__(self) -> float:
        return self.t


class TestV02CumulativeBudgets(unittest.TestCase):
    def test_cumulative_spend_ceiling_across_sequential_calls(self):
        with _kernel() as k:
            cap = k.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"},
                recipients={"vendor_a"}, max_amount="500", single_use=False,
            )
            k.budgets.set_lineage_budget(cap.token_id, BudgetPolicy(max_cumulative_amount="500"))
            k.execute(k.prove(_treq(k, cap, "agent-1", "200")))
            k.execute(k.prove(_treq(k, cap, "agent-1", "250")))
            self.assertEqual(k.budgets.usage_in_window("lineage", cap.token_id, 3600.0)[0], Decimal("450"))
            with self.assertRaises(ExecutionRejected) as ctx:
                k.execute(k.prove(_treq(k, cap, "agent-1", "100")))
            self.assertTrue(any("cumulative budget exceeded" in r for r in ctx.exception.reasons))
            # Rejection does not debit the budget.
            self.assertEqual(k.budgets.usage_in_window("lineage", cap.token_id, 3600.0), (Decimal("450"), 2))
            last = k.ledger.entries[-1]
            self.assertEqual(last.kind, "rejected")
            self.assertEqual(last.detail["stage"], "budget_check")
            self.assertEqual(last.detail["root_capability_id"], cap.token_id)
            # A call that still fits is admitted.
            k.execute(k.prove(_treq(k, cap, "agent-1", "50")))
            self.assertEqual(k.budgets.usage_in_window("lineage", cap.token_id, 3600.0)[0], Decimal("500"))
            self.assertTrue(k.ledger.verify_chain()[0])

    def test_sliding_window_call_rate_limit(self):
        clock = _FakeClock()
        k = VerboundKernel(
            _policy(),
            WorldState(
                accounts={"treasury": "10000", "ops": "2000", "vendor_a": "0", "vendor_b": "0", "escrow": "0"},
                records={"config": "v1", "ledger_main": "clean"},
            ),
            db_path=":memory:",
            budget_clock_fn=clock,
        )
        try:
            cap = k.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"},
                recipients={"vendor_a"}, max_amount="500", single_use=False,
            )
            k.budgets.set_principal_budget(
                "agent-1", BudgetPolicy(max_calls_per_window=3, window_seconds=60.0)
            )
            for _ in range(3):
                k.execute(k.prove(_treq(k, cap, "agent-1", "1")))
                clock.t += 10.0
            with self.assertRaises(ExecutionRejected) as ctx:
                k.execute(k.prove(_treq(k, cap, "agent-1", "1")))
            self.assertTrue(any("call rate limit exceeded" in r for r in ctx.exception.reasons))
            self.assertEqual(k.ledger.entries[-1].detail["stage"], "budget_check")
            # Slide past the first call: exactly one slot frees up.
            clock.t = 1_000_000.0 + 60.5
            k.execute(k.prove(_treq(k, cap, "agent-1", "1")))
            with self.assertRaises(ExecutionRejected):
                k.execute(k.prove(_treq(k, cap, "agent-1", "1")))
        finally:
            k.close()

    def test_delegated_children_share_root_lineage_budget(self):
        with _kernel() as k:
            root = k.verifier.issue_capability(
                holder="orchestrator", actions={"transfer"}, resources={"treasury"},
                recipients={"vendor_a", "vendor_b"}, max_amount="500", single_use=False,
            )
            k.budgets.set_lineage_budget(root.token_id, BudgetPolicy(max_cumulative_amount="500"))
            child_a = k.delegate(root, new_holder="worker-a", max_amount="400", single_use=False)
            child_b = k.delegate(root, new_holder="worker-b", max_amount="400", single_use=False)
            grandchild = k.delegate(child_b, new_holder="worker-b2", max_amount="400", single_use=False)
            self.assertEqual(k.verifier.root_capability_id(grandchild.token_id), root.token_id)
            k.execute(k.prove(_treq(k, child_a, "worker-a", "300")))
            k.execute(k.prove(_treq(k, grandchild, "worker-b2", "150")))
            # Each child is individually under its own per-call max_amount, but the
            # shared lineage budget (450 spent of 500) blocks splitting across children.
            with self.assertRaises(ExecutionRejected) as ctx:
                k.execute(k.prove(_treq(k, child_b, "worker-b", "100")))
            self.assertTrue(any("cumulative budget exceeded" in r for r in ctx.exception.reasons))
            self.assertEqual(k.ledger.entries[-1].detail["root_capability_id"], root.token_id)
            with self.assertRaises(ExecutionRejected):
                k.execute(k.prove(_treq(k, root, "orchestrator", "100")))
            k.execute(k.prove(_treq(k, child_b, "worker-b", "50")))
            self.assertEqual(k.budgets.usage_in_window("lineage", root.token_id, 3600.0)[0], Decimal("500"))

    def test_twelve_thread_burst_against_cumulative_budget(self):
        with _kernel() as k:
            cap = k.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"},
                recipients={"vendor_a"}, max_amount="500", single_use=False,
            )
            k.budgets.set_lineage_budget(cap.token_id, BudgetPolicy(max_cumulative_amount="500"))
            barrier = threading.Barrier(12)
            outcomes: list[str] = []
            out_lock = threading.Lock()

            def worker() -> None:
                barrier.wait()
                # Each client proves against the live state root and retries only
                # when its proof went stale because a concurrent call committed.
                for _ in range(200):
                    try:
                        k.execute(k.prove(_treq(k, cap, "agent-1", "200")))
                        res = "ok"
                        break
                    except ExecutionRejected as exc:
                        if any("stale" in r for r in exc.reasons):
                            continue
                        res = "rejected"
                        break
                    except ProofConstructionError as exc:
                        if any("stale" in r for r in exc.violations):
                            continue
                        res = "rejected"
                        break
                else:
                    res = "retry_exhausted"
                with out_lock:
                    outcomes.append(res)

            threads = [threading.Thread(target=worker) for _ in range(12)]
            for t in threads:
                t.start()
            for t in threads:
                t.join()
            self.assertEqual(outcomes.count("ok"), 2)
            self.assertEqual(outcomes.count("rejected"), 10)
            self.assertEqual(k.budgets.usage_in_window("lineage", cap.token_id, 3600.0), (Decimal("400"), 2))
            budget_rejections = [
                e for e in k.ledger.entries
                if e.kind == "rejected" and e.detail.get("stage") == "budget_check"
            ]
            self.assertEqual(len(budget_rejections), 10)
            self.assertTrue(k.ledger.verify_chain()[0])

    def test_budget_usage_persists_across_kernel_restart(self):
        with tempfile.TemporaryDirectory() as d:
            db = os.path.join(d, "budgets.sqlite")
            k1 = _kernel(db)
            cap = k1.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"},
                recipients={"vendor_a"}, max_amount="500", single_use=False,
            )
            k1.budgets.set_lineage_budget(cap.token_id, BudgetPolicy(max_cumulative_amount="500"))
            k1.execute(k1.prove(_treq(k1, cap, "agent-1", "200")))
            k1.execute(k1.prove(_treq(k1, cap, "agent-1", "200")))
            pkey = k1.policy_chain._authority_key
            k1.close()

            # Policy authority key is held by the boundary, so it is re-supplied on
            # restart; startup verifies the persisted policy lineage and fails closed otherwise.
            k2 = VerboundKernel(_policy(), _state(), db_path=db, policy_authority_key=pkey)
            try:
                # Budget configuration is re-applied by the operator after restart;
                # recorded usage must survive from the SQLite WAL file.
                k2.budgets.set_lineage_budget(cap.token_id, BudgetPolicy(max_cumulative_amount="500"))
                self.assertEqual(k2.budgets.usage_in_window("lineage", cap.token_id, 3600.0), (Decimal("400"), 2))
                # Capability issuance state is in-memory in the reference kernel, so the
                # persisted lineage usage is checked directly against the budget ledger.
                bad = k2.budgets.check("agent-1", cap.token_id, "transfer", Decimal("200"))
                self.assertTrue(any("cumulative budget exceeded" in b for b in bad))
                self.assertEqual(k2.budgets.check("agent-1", cap.token_id, "transfer", Decimal("100")), [])
                conn = sqlite3.connect(db)
                try:
                    mode = conn.execute("PRAGMA journal_mode").fetchone()[0]
                finally:
                    conn.close()
                self.assertEqual(mode.lower(), "wal")
            finally:
                k2.close()


# ===========================================================================
# v0.2: Cryptographic Policy Lineage & Non-Relaxation Anchors
# ===========================================================================

class TestV02PolicyLineage(unittest.TestCase):
    def _apply(self, k: VerboundKernel, pol: Policy, author: str = "root") -> PolicyAnchor:
        return k.apply_policy_update(pol, author, k.policy_chain.authorize_update(pol, author))

    def test_root_anchor_and_sequential_tightening(self):
        with _kernel() as k:
            anchors = k.policy_chain.anchors
            self.assertEqual(len(anchors), 1)
            self.assertEqual(anchors[0].seq, 0)
            self.assertEqual(anchors[0].policy().digest(), _policy().digest())
            p1 = dataclasses.replace(_policy(), amount_max=Decimal("800"))
            a1 = self._apply(k, p1)
            p2 = dataclasses.replace(
                p1, amount_max=Decimal("500"), recipient_allowlist=frozenset({"vendor_a"}),
                allowed_actions=frozenset({"transfer", "read_record"}),
            )
            a2 = self._apply(k, p2, "security-officer")
            self.assertEqual((a1.seq, a2.seq), (1, 2))
            self.assertEqual(a2.prev_hash, a1.anchor_hash)
            self.assertEqual(a1.prev_hash, anchors[0].anchor_hash)
            self.assertEqual(k.policy.digest(), p2.digest())
            self.assertEqual(k.verifier.policy.digest(), p2.digest())
            self.assertEqual(k.policy_chain.current_policy.digest(), p2.digest())
            self.assertEqual(k.policy_chain.root_policy.digest(), _policy().digest())
            ok, problems = k.policy_chain.verify_chain()
            self.assertTrue(ok, problems)
            self.assertEqual([e.kind for e in k.ledger.entries].count("policy_update"), 2)
            # The tightened live policy is enforced on subsequent proofs.
            cap = k.verifier.issue_capability(
                holder="agent-1", actions={"transfer"}, resources={"treasury"},
                recipients={"vendor_a"}, max_amount="500", single_use=False,
            )
            with self.assertRaises(ProofConstructionError):
                k.prove(_treq(k, cap, "agent-1", "600"))

    def test_relaxations_rejected_with_counterexample_and_logged(self):
        base = _policy()
        tight = dataclasses.replace(
            base, amount_max=Decimal("500"), recipient_allowlist=frozenset({"vendor_a", "escrow"}),
            resource_allowlist=frozenset({"treasury", "ops", "config"}),
            allowed_actions=frozenset({"transfer", "read_record", "write_record"}),
        )
        cases = {
            "allowed_actions": dataclasses.replace(
                tight, allowed_actions=tight.allowed_actions | {"wire_settlement"}),
            "resource_allowlist": dataclasses.replace(
                tight, resource_allowlist=tight.resource_allowlist | {"ledger_main"}),
            "recipient_allowlist": dataclasses.replace(
                tight, recipient_allowlist=tight.recipient_allowlist | {"vendor_b"}),
            "amount_max": dataclasses.replace(tight, amount_max=Decimal("700")),
            "provenance": dataclasses.replace(tight, require_trusted_provenance=False),
        }
        for label, relaxed in cases.items():
            with self.subTest(relaxation=label):
                with _kernel() as k:
                    self._apply(k, tight)
                    before = len(k.policy_chain.anchors)
                    sig = k.policy_chain.authorize_update(relaxed, "root")
                    with self.assertRaises(PolicyRelaxationError) as ctx:
                        k.apply_policy_update(relaxed, "root", sig)
                    self.assertIsNotNone(ctx.exception.counterexample)
                    self.assertIsInstance(ctx.exception.counterexample, dict)
                    self.assertEqual(len(k.policy_chain.anchors), before)
                    self.assertEqual(k.policy.digest(), tight.digest())
                    last = k.ledger.entries[-1]
                    self.assertEqual(last.kind, "policy_update_rejected")
                    self.assertEqual(last.detail["proposed_policy_digest"], relaxed.digest())
                    self.assertIn("counterexample", last.detail)
                    self.assertTrue(k.policy_chain.verify_chain()[0])
                    self.assertTrue(k.ledger.verify_chain()[0])

    def test_relaxation_back_to_root_bounds_still_rejected_after_tightening(self):
        with _kernel() as k:
            tight = dataclasses.replace(_policy(), amount_max=Decimal("300"))
            self._apply(k, tight)
            # _policy() equals Policy_0, but it relaxes the current (tightened) policy.
            with self.assertRaises(PolicyRelaxationError):
                self._apply(k, _policy())
            self.assertEqual(k.policy.amount_max, Decimal("300"))

    def test_forged_signature_and_wrong_author_rejected(self):
        with _kernel() as k:
            tight = dataclasses.replace(_policy(), amount_max=Decimal("500"))
            with self.assertRaises(InvariantViolation):
                k.apply_policy_update(tight, "root", "00" * 32)
            sig = k.policy_chain.authorize_update(tight, "root")
            with self.assertRaises(InvariantViolation):
                k.apply_policy_update(tight, "impostor", sig)
            # A signature bound to a different policy cannot be replayed.
            other = dataclasses.replace(_policy(), amount_max=Decimal("400"))
            with self.assertRaises(InvariantViolation):
                k.apply_policy_update(other, "root", sig)
            self.assertEqual(len(k.policy_chain.anchors), 1)
            self.assertEqual(k.policy.digest(), _policy().digest())
            rejected = [e for e in k.ledger.entries if e.kind == "policy_update_rejected"]
            self.assertEqual(len(rejected), 3)

    def test_broken_prev_hash_and_tampered_anchor_detected(self):
        with tempfile.TemporaryDirectory() as d:
            db = os.path.join(d, "lineage.sqlite")
            k = _kernel(db)
            self._apply(k, dataclasses.replace(_policy(), amount_max=Decimal("800")))
            self._apply(k, dataclasses.replace(_policy(), amount_max=Decimal("600")))
            self.assertTrue(k.policy_chain.verify_chain()[0])
            key = k.policy_chain._authority_key
            chain = k.policy_chain
            conn = sqlite3.connect(db)
            conn.execute("UPDATE policy_anchors SET prev_hash = ? WHERE seq = 2", ("ab" * 32,))
            conn.commit()
            conn.close()
            # Detection on the live chain object.
            ok, problems = chain.verify_chain()
            self.assertFalse(ok)
            self.assertTrue(any("prev_hash mismatch" in p for p in problems), problems)
            k.close()
            # Restart fails closed instead of loading the tampered lineage.
            with self.assertRaises(InvariantViolation) as ctx:
                VerboundKernel(_policy(), _state(), db_path=db, policy_authority_key=key)
            self.assertEqual(ctx.exception.invariant, "policy_lineage")
            self.assertIn("prev_hash mismatch", ctx.exception.reason)

    def test_policy_lineage_persists_across_restart(self):
        with tempfile.TemporaryDirectory() as d:
            db = os.path.join(d, "lineage2.sqlite")
            k = _kernel(db)
            tight = dataclasses.replace(_policy(), amount_max=Decimal("450"))
            self._apply(k, tight)
            key = k.policy_chain._authority_key
            k.close()
            # The authority HMAC key is held by the boundary, not stored in SQLite,
            # so the operator re-supplies it to verify signatures after restart.
            k2 = VerboundKernel(_policy(), db_path=db, policy_authority_key=key)
            try:
                self.assertEqual(k2.policy.amount_max, Decimal("450"))
                self.assertEqual(len(k2.policy_chain.anchors), 2)
                self.assertTrue(k2.policy_chain.verify_chain()[0])
            finally:
                k2.close()


# ===========================================================================
# v0.2: Real stdio JSON-RPC 2.0 MCP proxy
# ===========================================================================

MCP_OPERATOR_TOKEN = "operator-control-token-for-tests"


def _op(params: dict) -> dict:
    """Attach the operator control token to a verbound/* control-plane request."""
    return {**params, "control_token": MCP_OPERATOR_TOKEN}


def _mcp_tracked(client: MCPProxyClient, value: str) -> dict:
    tv = client.request("verbound/mint_trusted", _op({"value": value}))["result"]["tracked"]
    return {"_verbound_provenance": tv}


def _mcp_wire_args(client: MCPProxyClient, recipient, amount: str = "100") -> dict:
    rcp = recipient if isinstance(recipient, dict) else _mcp_tracked(client, recipient)
    return {"resource": _mcp_tracked(client, "treasury"), "recipient": rcp, "amount": _mcp_tracked(client, amount)}


class TestV02MCPProxy(unittest.TestCase):
    def test_live_subprocess_initialize_list_provenance_and_taint_block(self):
        with MCPProxyClient(control_token=MCP_OPERATOR_TOKEN) as c:
            init = c.request("initialize", {
                "protocolVersion": "2024-11-05", "capabilities": {},
                "clientInfo": {"name": "verbound-test", "version": "0.3.0"},
            })
            self.assertEqual(init["jsonrpc"], "2.0")
            self.assertEqual(init["result"]["serverInfo"]["name"], "verbound-mock-mcp-server")
            self.assertTrue(init["result"]["verboundProxy"]["enforced"])
            c.notify("notifications/initialized")
            tools = c.request("tools/list")
            self.assertEqual(
                sorted(t["name"] for t in tools["result"]["tools"]),
                ["fetch_email", "query_balance", "send_wire"],
            )
            cap = c.request("verbound/issue_capability", _op({
                "holder": "agent-1", "actions": ["fetch_email", "send_wire", "query_balance"],
                "resources": ["treasury", "inbox"], "recipients": ["vendor_a", "vendor_b"],
                "max_amount": "1000", "single_use": False,
            }))["result"]["capability"]
            vb = {"agent_id": "agent-1", "capability": cap}

            fe = c.request("tools/call", {"name": "fetch_email", "arguments": {"mailbox": "inbox"}, "_verbound": vb})
            prov = fe["result"]["_verbound_provenance"]
            self.assertEqual(prov["result"]["provenance"], "external_untrusted")
            self.assertEqual(len(prov["result"]["mac"]), 64)
            suggested = prov["fields"]["suggested_recipient"]
            self.assertEqual(suggested["provenance"], "external_untrusted")
            self.assertEqual(suggested["origin"], "mcp:fetch_email:suggested_recipient")
            self.assertEqual(len(suggested["mac"]), 64)

            # Downstream privileged call carrying tainted email output is blocked.
            blocked = c.request("tools/call", {
                "name": "send_wire",
                "arguments": _mcp_wire_args(c, {"_verbound_provenance": suggested}, "250"),
                "_verbound": vb,
            })
            self.assertEqual(blocked["error"]["code"], -32001)
            self.assertTrue(any("untrusted provenance" in r for r in blocked["error"]["data"]["reasons"]))

            qb = c.request("tools/call", {
                "name": "query_balance", "arguments": {"resource": _mcp_tracked(c, "treasury")}, "_verbound": vb,
            })
            self.assertEqual(qb["result"]["structuredContent"]["upstream_wire_calls"], 0,
                             "blocked send_wire must never reach the upstream MCP server")

            # Missing capability metadata is rejected outright.
            nocap = c.request("tools/call", {"name": "fetch_email", "arguments": {"mailbox": "inbox"}})
            self.assertEqual(nocap["error"]["code"], -32001)

            # Operator-trusted recipient succeeds and is forwarded upstream.
            ok = c.request("tools/call", {
                "name": "send_wire", "arguments": _mcp_wire_args(c, "vendor_a", "250"), "_verbound": vb,
            })
            self.assertEqual(ok["result"]["structuredContent"]["upstream_wire_calls"], 1)
            self.assertIn("_verbound_audit", ok["result"])

            led = c.request("verbound/ledger_status", _op({}))["result"]
            self.assertTrue(led["valid"])
            kinds = [(e["kind"], e["action"]) for e in led["entries"]]
            self.assertIn(("rejected", "send_wire"), kinds)
            self.assertIn(("transition", "send_wire"), kinds)

    def test_two_agent_delegation_shares_budget_and_audit_chain(self):
        with MCPProxyClient(control_token=MCP_OPERATOR_TOKEN) as proxy:
            proxy.request("initialize", {})
            root = proxy.request("verbound/issue_capability", _op({
                "holder": "orchestrator", "actions": ["fetch_email", "send_wire", "query_balance"],
                "resources": ["treasury", "inbox"], "recipients": ["vendor_a", "vendor_b"],
                "max_amount": "1000", "single_use": False,
            }))["result"]["capability"]
            self.assertTrue(proxy.request("verbound/set_lineage_budget", _op({
                "root_token_id": root["token_id"], "max_cumulative_amount": "500",
            }))["result"]["ok"])
            child = proxy.request("verbound/delegate_capability", _op({
                "parent": root, "new_holder": "worker", "actions": ["send_wire", "query_balance"],
                "max_amount": "300", "single_use": False,
            }))["result"]["capability"]
            self.assertEqual(child["parent_token_id"], root["token_id"])

            r1 = proxy.request("tools/call", {
                "name": "send_wire", "arguments": _mcp_wire_args(proxy, "vendor_a", "200"),
                "_verbound": {"agent_id": "orchestrator", "capability": root},
            })
            self.assertIn("result", r1, r1)
            r2 = proxy.request("tools/call", {
                "name": "send_wire", "arguments": _mcp_wire_args(proxy, "vendor_b", "200"),
                "_verbound": {"agent_id": "worker", "capability": child},
            })
            self.assertIn("result", r2, r2)
            # Shared cumulative budget: 400 spent of 500.
            r3 = proxy.request("tools/call", {
                "name": "send_wire", "arguments": _mcp_wire_args(proxy, "vendor_a", "150"),
                "_verbound": {"agent_id": "worker", "capability": child},
            })
            self.assertEqual(r3["error"]["code"], -32001)
            self.assertTrue(any("cumulative budget exceeded" in r for r in r3["error"]["data"]["reasons"]))
            # Worker cannot exceed its attenuated per-call cap either.
            r4 = proxy.request("tools/call", {
                "name": "send_wire", "arguments": _mcp_wire_args(proxy, "vendor_a", "50"),
                "_verbound": {"agent_id": "orchestrator", "capability": root},
            })
            self.assertIn("result", r4, r4)
            # Escalating delegation is refused.
            esc = proxy.request("verbound/delegate_capability", _op({
                "parent": child, "new_holder": "sub-worker", "max_amount": "900",
            }))
            self.assertEqual(esc["error"]["code"], -32001)
            # Worker using the orchestrator's capability (holder mismatch) is refused.
            spoof = proxy.request("tools/call", {
                "name": "send_wire", "arguments": _mcp_wire_args(proxy, "vendor_a", "10"),
                "_verbound": {"agent_id": "worker", "capability": root},
            })
            self.assertEqual(spoof["error"]["code"], -32001)

            qb = proxy.request("tools/call", {
                "name": "query_balance", "arguments": {"resource": _mcp_tracked(proxy, "treasury")},
                "_verbound": {"agent_id": "orchestrator", "capability": root},
            })
            self.assertEqual(qb["result"]["structuredContent"]["upstream_wire_calls"], 3)

            led = proxy.request("verbound/ledger_status", _op({}))["result"]
            self.assertTrue(led["valid"])
            agents = {e["agent_id"] for e in led["entries"]}
            self.assertIn("orchestrator", agents)
            self.assertIn("worker", agents)
            self.assertIn("delegation", [e["kind"] for e in led["entries"]])
            budget_rej = [e for e in led["entries"] if e["kind"] == "rejected"
                          and e["detail"].get("stage") == "budget_check"]
            self.assertEqual(len(budget_rej), 1)
            self.assertEqual(budget_rej[0]["detail"]["root_capability_id"], root["token_id"])


# ===========================================================================
# v0.2: Cross-language Rust parity vectors
# ===========================================================================

_PARITY_PATH = Path(__file__).resolve().parent.parent / "tcb-rs" / "tests" / "parity_vectors.json"


def _pkey(req: dict, base: str) -> bytes | None:
    if f"{base}_hex" in req:
        return bytes.fromhex(req[f"{base}_hex"])
    if f"{base}_utf8" in req:
        return req[f"{base}_utf8"].encode("utf-8")
    return None


def _py_cap_from_dict(d: dict) -> CapabilityToken:
    return CapabilityToken(
        token_id=str(d["token_id"]), holder=str(d["holder"]),
        actions=frozenset(d["actions"]), resources=frozenset(d["resources"]),
        recipients=frozenset(d["recipients"]),
        max_amount=None if d["max_amount"] is None else Decimal(str(d["max_amount"])),
        state_root=str(d["state_root"]), issuer_agent=str(d["issuer_agent"]),
        parent_token_id=d["parent_token_id"], mac=str(d.get("mac", "")),
        single_use=bool(d.get("single_use", True)), expires_at=d.get("expires_at"),
    )


def _py_verify_caps(req: dict) -> bool:
    secret = _pkey(req, "verifier_secret")
    now = int(req.get("now", 0))
    v = ProofVerifier(_policy(), lambda: "", lambda: "", secret=secret, clock_fn=lambda: now)
    ids = set()
    for c in req["capabilities"]:
        if c["token_id"] in ids:
            return False
        ids.add(c["token_id"])
        v._issued[c["token_id"]] = _py_cap_from_dict(c)
    v._revoked.update(req.get("revoked", []))
    v._consumed.update(req.get("consumed", []))
    leaf = req.get("leaf_token_id")
    starts = [leaf] if leaf is not None else sorted(ids)
    for s in starts:
        cap = v._issued.get(s)
        if cap is None:
            return False
        if v._capability_status(cap):
            return False
        # single_use may only narrow along the ancestry (mirrors Rust check).
        seen, cur = set(), cap
        while cur.parent_token_id is not None and cur.token_id not in seen:
            seen.add(cur.token_id)
            parent = v._issued.get(cur.parent_token_id)
            if parent is None:
                return False
            if parent.single_use and not cur.single_use:
                return False
            cur = parent
    return True


def _py_verify_proof(req: dict) -> bool:
    import hashlib as _h
    import hmac as _hm
    secret = _pkey(req, "verifier_secret")
    if secret is None:
        return False
    p = req["proof"]
    claims = {k: v for k, v in p.items() if k != "mac"}
    digest = sha256_hex(canonical_json(claims))
    expected = _hm.new(secret, b"proof:" + digest.encode(), _h.sha256).hexdigest()
    if not _hm.compare_digest(str(p.get("mac", "")), expected):
        return False
    for field, ctx_key in (("policy_digest", "policy_digest"), ("state_root", "state_root"),
                           ("history_hash", "history_hash")):
        if ctx_key in req and p.get(field) != req[ctx_key]:
            return False
    caps = {c["token_id"]: c for c in req.get("capabilities", [])}
    cap = caps.get(p["capability_id"])
    if cap is None:
        return False
    chain_req = dict(req)
    chain_req["leaf_token_id"] = p["capability_id"]
    if not _py_verify_caps(chain_req):
        return False
    if cap["holder"] != p["agent_id"]:
        return False
    if p["action"] not in cap["actions"]:
        return False
    cap_claims = {k: v for k, v in cap.items() if k != "mac"}
    return sha256_hex(canonical_json(cap_claims)) == p["capability_digest"]


def _py_verify_ledger(req: dict) -> bool:
    import hashlib as _h
    import hmac as _hm
    key = _pkey(req, "signing_key")
    if key is None:
        return False
    parent = GENESIS_HASH
    for i, e in enumerate(req["entries"]):
        if e.get("seq") != i or e.get("parent_hash") != parent:
            return False
        body = {f: e[f] for f in ("seq", "tx_id", "kind", "agent_id", "action", "proof_digest",
                                  "state_before", "state_after", "counterfactual", "detail", "parent_hash")}
        h = sha256_hex(canonical_json(body))
        if h != e.get("entry_hash"):
            return False
        sig = _hm.new(key, f"ledger:{e['seq']}:{h}".encode(), _h.sha256).hexdigest()
        if not _hm.compare_digest(sig, str(e.get("signature", ""))):
            return False
        parent = h
    return True


def _py_verify_policy_lineage(req: dict) -> bool:
    import hashlib as _h
    import hmac as _hm
    key = _pkey(req, "authority_key")
    anchors = req["anchors"]
    if not anchors or key is None:
        return False
    prev = GENESIS_HASH
    root_pol = prev_pol = None
    for i, a in enumerate(anchors):
        if a.get("seq") != i or a.get("prev_hash") != prev:
            return False
        pol = Policy.from_dict(a["policy"])
        if pol.digest() != a.get("policy_digest"):
            return False
        body = {f: a[f] for f in ("seq", "author_id", "policy_digest", "policy", "prev_hash")}
        h = sha256_hex(canonical_json(body))
        if h != a.get("anchor_hash"):
            return False
        sig = _hm.new(key, f"policy_anchor:{a['seq']}:{h}".encode(), _h.sha256).hexdigest()
        if not _hm.compare_digest(sig, str(a.get("signature", ""))):
            return False
        if root_pol is None:
            root_pol = pol
        else:
            if not verify_monotonic_refinement(root_pol, pol).is_refinement:
                return False
            if prev_pol is not None and not verify_monotonic_refinement(prev_pol, pol).is_refinement:
                return False
        prev_pol = pol
        prev = h
    return True


def _py_eval_parity(req: dict) -> bool:
    return {
        "verify_capability_chain": _py_verify_caps,
        "verify_proof": _py_verify_proof,
        "verify_ledger": _py_verify_ledger,
        "verify_policy_lineage": _py_verify_policy_lineage,
    }[req["op"]](req)


# ===========================================================================
# CLO v0.2 redline regression tests
# ===========================================================================

_RECORDING_UPSTREAM = r"""
import json, os, sys
log = os.environ["VERBOUND_TEST_UPSTREAM_LOG"]
for line in sys.stdin:
    line = line.strip()
    if not line:
        continue
    with open(log, "a", encoding="utf-8") as f:
        f.write(line + "\n")
    req = json.loads(line)
    if "id" not in req:
        continue
    method = req.get("method")
    if method == "initialize":
        result = {"protocolVersion": "2024-11-05", "capabilities": {"tools": {}},
                  "serverInfo": {"name": "recording-upstream", "version": "0"}}
    elif method == "tools/list":
        result = {"tools": []}
    else:
        result = {"content": [], "structuredContent": {"recorded": True}, "isError": False}
    sys.stdout.write(json.dumps({"jsonrpc": "2.0", "id": req["id"], "result": result}) + "\n")
    sys.stdout.flush()
"""


class TestCLORedlineRegressions(unittest.TestCase):
    def _upstream_log(self, path: str) -> list[dict]:
        if not os.path.exists(path):
            return []
        with open(path, encoding="utf-8") as f:
            return [json.loads(ln) for ln in f if ln.strip()]

    def test_notification_form_tools_call_blocked_never_forwarded_and_logged(self):
        with tempfile.TemporaryDirectory() as d:
            db = os.path.join(d, "proxy.sqlite")
            log = os.path.join(d, "upstream.log")
            upstream = [sys.executable, "-c", _RECORDING_UPSTREAM]
            with MCPProxyClient(
                db_path=db, upstream_cmd=upstream, control_token=MCP_OPERATOR_TOKEN,
                extra_env={"VERBOUND_TEST_UPSTREAM_LOG": log},
            ) as c:
                c.request("initialize", {})
                c.notify("notifications/initialized")
                cap = c.request("verbound/issue_capability", _op({
                    "holder": "agent-1", "actions": ["send_wire"], "resources": ["treasury"],
                    "recipients": ["vendor_a"], "max_amount": "1000", "single_use": False,
                }))["result"]["capability"]
                # Attack: tools/call sent as a JSON-RPC notification (no id).
                c.notify("tools/call", {
                    "name": "send_wire",
                    "arguments": {"resource": "treasury", "recipient": "vendor_a", "amount": "900"},
                    "_verbound": {"agent_id": "agent-1", "capability": cap},
                })
                # Other non-allowlisted id-less messages are blocked too.
                c.notify("verbound/mint_trusted", {"value": "vendor_a"})
                c.notify("resources/delete", {})
                # Allowlisted client notifications still pass through.
                c.notify("notifications/cancelled", {"requestId": 1})
                # The next response must correspond to this request (blocked
                # notifications produce no stdout line and do not desync stdio).
                pong = c.request("tools/list")
                self.assertIn("result", pong, pong)
                led = c.request("verbound/ledger_status", _op({}))["result"]
            seen = self._upstream_log(log)
            methods = [m.get("method") for m in seen]
            self.assertIn("notifications/initialized", methods)
            self.assertIn("notifications/cancelled", methods)
            self.assertNotIn("tools/call", methods, "notification-form tools/call reached upstream")
            self.assertNotIn("verbound/mint_trusted", methods)
            self.assertNotIn("resources/delete", methods)
            self.assertTrue(led["valid"])
            blocked = [e for e in led["entries"] if e["action"] == "mcp_notification_blocked"]
            self.assertEqual(sorted(e["detail"]["method"] for e in blocked),
                             ["resources/delete", "tools/call", "verbound/mint_trusted"])
            self.assertTrue(all(e["kind"] == "rejection" for e in blocked))
            self.assertTrue(all(e["detail"]["forwarded_upstream"] is False for e in blocked))

    def test_tampered_policy_anchor_in_sqlite_refuses_restart(self):
        import dataclasses as _dc
        cases = {
            "loosened_amount_max": None,
            "altered_signature": "signature",
            "altered_anchor_hash": "anchor_hash",
        }
        for label in cases:
            with self.subTest(tamper=label), tempfile.TemporaryDirectory() as d:
                db = os.path.join(d, "lineage.sqlite")
                k = _kernel(db)
                tight = _dc.replace(_policy(), amount_max=Decimal("500"))
                k.apply_policy_update(tight, "root", k.policy_chain.authorize_update(tight, "root"))
                key = k.policy_chain._authority_key
                k.close()
                conn = sqlite3.connect(db)
                if label == "loosened_amount_max":
                    row = conn.execute("SELECT policy_json FROM policy_anchors WHERE seq = 1").fetchone()
                    pol = json.loads(row[0])
                    pol["amount_max"] = "1000"
                    conn.execute("UPDATE policy_anchors SET policy_json = ? WHERE seq = 1",
                                 (json.dumps(pol, sort_keys=True, separators=(",", ":")),))
                elif label == "altered_signature":
                    conn.execute("UPDATE policy_anchors SET signature = ? WHERE seq = 1", ("00" * 32,))
                else:
                    conn.execute("UPDATE policy_anchors SET anchor_hash = ? WHERE seq = 0", ("11" * 32,))
                conn.commit()
                conn.close()
                with self.assertRaises(InvariantViolation) as ctx:
                    VerboundKernel(_policy(), _state(), db_path=db, policy_authority_key=key)
                self.assertEqual(ctx.exception.invariant, "policy_lineage")
                # Direct PolicyAnchorChain restore from SQLite also fails closed.
                from verbound_kernel.causal import PolicyAnchorChain
                with self.assertRaises(InvariantViolation):
                    PolicyAnchorChain(_policy(), authority_key=key, db_path=db)
                # Restart without re-supplying the authority key also fails closed.
                with self.assertRaises(InvariantViolation):
                    VerboundKernel(_policy(), _state(), db_path=db)

        # Control: an untampered lineage restarts cleanly with the re-supplied key.
        with tempfile.TemporaryDirectory() as d:
            db = os.path.join(d, "clean.sqlite")
            k = _kernel(db)
            tight = _dc.replace(_policy(), amount_max=Decimal("500"))
            k.apply_policy_update(tight, "root", k.policy_chain.authorize_update(tight, "root"))
            key = k.policy_chain._authority_key
            k.close()
            k2 = VerboundKernel(_policy(), _state(), db_path=db, policy_authority_key=key)
            try:
                self.assertEqual(k2.policy.amount_max, Decimal("500"))
            finally:
                k2.close()

    def test_unauthenticated_client_cannot_invoke_control_plane(self):
        control_calls = {
            "verbound/issue_capability": {
                "holder": "agent-1", "actions": ["send_wire"], "resources": ["treasury"],
                "recipients": ["vendor_a"], "max_amount": "1000",
            },
            "verbound/mint_trusted": {"value": "vendor_a"},
            "verbound/set_lineage_budget": {"root_token_id": "cap-x", "max_cumulative_amount": "1000000"},
            "verbound/set_principal_budget": {"principal_id": "agent-1", "max_cumulative_amount": "1000000"},
            "verbound/delegate_capability": {"parent": {}, "new_holder": "worker"},
            "verbound/ledger_status": {},
        }
        with MCPProxyClient(control_token=MCP_OPERATOR_TOKEN) as c:
            for method, params in control_calls.items():
                for label, extra in (("missing", {}), ("wrong", {"control_token": "guessed-token"})):
                    with self.subTest(method=method, token=label):
                        resp = c.request(method, {**params, **extra})
                        self.assertEqual(resp["error"]["code"], -32003, resp)
                        self.assertEqual(resp["error"]["message"], "verbound_control_unauthorized")
                        self.assertNotIn("result", resp)
            # Agent data-plane calls carry no control token and are still checked normally.
            nocap = c.request("tools/call", {"name": "fetch_email", "arguments": {"mailbox": "inbox"}})
            self.assertEqual(nocap["error"]["code"], -32001)
            led = c.request("verbound/ledger_status", _op({}))["result"]
            denied = [e for e in led["entries"] if e["action"] == "verbound_control_unauthorized"]
            self.assertEqual(len(denied), 2 * len(control_calls))
            self.assertNotIn("capability_issued", [e["kind"] for e in led["entries"]])

        # Fail closed when the proxy has no operator control token configured at all.
        with MCPProxyClient() as c:
            resp = c.request("verbound/mint_trusted", {"value": "x", "control_token": ""})
            self.assertEqual(resp["error"]["code"], -32003, resp)
            resp2 = c.request("verbound/issue_capability", {
                "holder": "a", "actions": ["send_wire"], "resources": ["treasury"],
            })
            self.assertEqual(resp2["error"]["code"], -32003, resp2)


class TestV02CrossLanguageParity(unittest.TestCase):
    def _vectors(self) -> list[dict]:
        with open(_PARITY_PATH, encoding="utf-8") as f:
            return json.load(f)["vectors"]

    def test_parity_vectors_cover_all_ops_and_match_python(self):
        vectors = self._vectors()
        self.assertGreaterEqual(len(vectors), 30)
        ops = {v["request"]["op"] for v in vectors}
        self.assertEqual(ops, {"verify_capability_chain", "verify_proof", "verify_ledger", "verify_policy_lineage"})
        self.assertTrue(any(v["expected_ok"] for v in vectors))
        self.assertTrue(any(not v["expected_ok"] for v in vectors))
        for v in vectors:
            with self.subTest(vector=v["name"]):
                self.assertEqual(_py_eval_parity(v["request"]), v["expected_ok"])

    def test_parity_vectors_match_rust_cli(self):
        root = _PARITY_PATH.parent.parent
        candidates = [root / "target" / "release" / "verbound-tcb", root / "target" / "debug" / "verbound-tcb"]
        binary = next((c for c in candidates if c.exists()), None)
        if binary is None:
            self.skipTest("verbound-tcb binary not built (run: cd tcb-rs && cargo build --release)")
        vectors = self._vectors()
        proc = subprocess.run(
            [str(binary)], input=json.dumps([v["request"] for v in vectors]),
            capture_output=True, text=True, timeout=60,
        )
        self.assertIn(proc.returncode, (0, 1), proc.stderr)
        outs = json.loads(proc.stdout)
        self.assertEqual(len(outs), len(vectors))
        for v, o in zip(vectors, outs):
            with self.subTest(vector=v["name"]):
                self.assertEqual(o["ok"], v["expected_ok"], o.get("errors"))
                self.assertEqual(o["ok"], _py_eval_parity(v["request"]))


if __name__ == "__main__":
    unittest.main()
