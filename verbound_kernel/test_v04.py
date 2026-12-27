"""Verbound v0.4 test suite:
1. Durable irreversible-action stock cap & signed human-authority replenishments (Python + Rust).
2. Global free-capacity floor in LeaseRegistry.
3. Cross-check regression tests combining stock cap, lease floor, sliding-window budgets,
   Ed25519 certificates, and MCP proxy paths.
"""

from __future__ import annotations

import os
import sys
import sqlite3
import tempfile
import unittest
from decimal import Decimal

from verbound_kernel import (
    ActionRequest,
    BudgetPolicy,
    Ed25519CertificateIssuer,
    EffectClass,
    ExecutionRejected,
    GENESIS_HASH,
    HumanAuthoritySigner,
    InvariantViolation,
    IrreversibleStockPolicy,
    Policy,
    PrincipalCredential,
    StockReplenishment,
    VerboundKernel,
    WorldState,
    verify_certificate_with_rust,
    verify_ed25519_certificate,
    verify_stock_ledger,
    verify_stock_with_rust,
)
from verbound_kernel.boundary import _apr_to_dict
from verbound_kernel.stock_budget import _default_tcb_binary
from verbound_kernel.mcp_proxy import MCPProxyServer, MCPUpstreamClient


def _v04_policy() -> Policy:
    return Policy(
        allowed_actions=frozenset({"transfer", "wire_settlement", "send_wire", "query_balance", "fetch_email"}),
        resource_allowlist=frozenset({"treasury", "ops", "inbox"}),
        recipient_allowlist=frozenset({"vendor_a", "vendor_b", "escrow"}),
        amount_min=Decimal("1"),
        amount_max=Decimal("1000"),
        amount_actions=frozenset({"transfer", "wire_settlement", "send_wire"}),
        privileged_args=frozenset({"resource", "recipient", "amount"}),
    )


def _v04_state() -> WorldState:
    return WorldState(
        accounts={"treasury": "10000", "ops": "2000", "vendor_a": "0", "vendor_b": "0", "escrow": "0"},
        records={"inbox": "active"},
    )


def _register_handlers(k: VerboundKernel) -> None:
    def _transfer(state: WorldState, args: dict) -> dict:
        src = str(args["resource"])
        dst = str(args["recipient"])
        amt = Decimal(str(args["amount"]))
        state.accounts[src] -= amt
        state.accounts[dst] = state.accounts.get(dst, Decimal("0")) + amt
        return {"src": src, "dst": dst, "amt": amt}

    def _undo_transfer(state: WorldState, ctx: dict) -> None:
        state.accounts[ctx["src"]] += ctx["amt"]
        state.accounts[ctx["dst"]] -= ctx["amt"]

    k.register_handler(
        "transfer",
        _transfer,
        effect_class=EffectClass.COMPENSATABLE,
        compensator=_undo_transfer,
    )
    k.register_handler(
        "wire_settlement",
        _transfer,
        effect_class=EffectClass.IRREVERSIBLE,
    )


class TestDurableIrreversibleStockCap(unittest.TestCase):
    def test_stock_cap_blocks_when_exhausted_and_survives_window_rollover(self):
        clock = [1_700_000_000.0]
        alice = HumanAuthoritySigner.from_seed_bytes("human-cfo-alice", bytes([0x11] * 32))

        with VerboundKernel(_v04_policy(), _v04_state(), budget_clock_fn=lambda: clock[0]) as k:
            _register_handlers(k)
            k.budgets.set_default_principal_budget(
                BudgetPolicy(max_cumulative_amount=Decimal("500"), max_calls_per_window=2, window_seconds=60.0)
            )
            k.budgets.set_irreversible_stock(
                IrreversibleStockPolicy(max_irreversible_calls=2, max_irreversible_amount=Decimal("500")),
                trusted_authorities={alice.authority_id: alice.public_key_hex},
            )
            approver = k.register_principal("approver-1")
            cap = k.verifier.issue_capability(
                holder="agent-1",
                actions=["transfer", "wire_settlement"],
                resources=["treasury"],
                recipients=["vendor_a"],
                max_amount="500",
                single_use=False,
            )

            def _exec_irrev(amt: str) -> None:
                args = {
                    "resource": k.provenance.mint_trusted("treasury", "op"),
                    "recipient": k.provenance.mint_trusted("vendor_a", "op"),
                    "amount": k.provenance.mint_trusted(amt, "op"),
                }
                proof = k.prove(ActionRequest("wire_settlement", "agent-1", cap, args))
                apr = k.approve_irreversible(approver, "wire_settlement", proof.args)
                k.execute(proof, approval=apr)

            # Consume both irreversible stock calls (2 calls, $200 total).
            _exec_irrev("100")
            _exec_irrev("100")

            # Advance clock far past the 60s sliding window so the sliding window resets completely.
            clock[0] += 86_400.0

            # Reversible action now succeeds because the sliding window rolled over.
            rev_args = {
                "resource": k.provenance.mint_trusted("treasury", "op"),
                "recipient": k.provenance.mint_trusted("vendor_a", "op"),
                "amount": k.provenance.mint_trusted("50", "op"),
            }
            rev_proof = k.prove(ActionRequest("transfer", "agent-1", cap, rev_args))
            k.execute(rev_proof)

            # Irreversible action is STILL blocked because durable stock does not reset on window rollover.
            with self.assertRaises(ExecutionRejected) as cm:
                _exec_irrev("50")
            self.assertTrue(any("irreversible stock calls exhausted" in e for e in cm.exception.reasons))

            spent, calls = k.budgets.irreversible_usage_total()
            self.assertEqual(calls, 2)
            self.assertEqual(spent, Decimal("200"))

    def test_stock_cap_amount_ceiling_blocks_fractional_overflow(self):
        with VerboundKernel(_v04_policy(), _v04_state()) as k:
            _register_handlers(k)
            k.budgets.set_irreversible_stock(
                IrreversibleStockPolicy(max_irreversible_calls=10, max_irreversible_amount=Decimal("500.00"))
            )
            approver = k.register_principal("approver-1")
            cap = k.verifier.issue_capability(
                holder="agent-1",
                actions=["wire_settlement"],
                resources=["treasury"],
                recipients=["vendor_a"],
                max_amount="500",
                single_use=False,
            )

            args1 = {
                "resource": k.provenance.mint_trusted("treasury", "op"),
                "recipient": k.provenance.mint_trusted("vendor_a", "op"),
                "amount": k.provenance.mint_trusted("450.25", "op"),
            }
            p1 = k.prove(ActionRequest("wire_settlement", "agent-1", cap, args1))
            k.execute(p1, approval=k.approve_irreversible(approver, "wire_settlement", p1.args))

            # $450.25 + $49.76 = $500.01 > $500.00 -> blocked
            args2 = {
                "resource": k.provenance.mint_trusted("treasury", "op"),
                "recipient": k.provenance.mint_trusted("vendor_a", "op"),
                "amount": k.provenance.mint_trusted("49.76", "op"),
            }
            p2 = k.prove(ActionRequest("wire_settlement", "agent-1", cap, args2))
            with self.assertRaises(ExecutionRejected) as cm:
                k.execute(p2, approval=k.approve_irreversible(approver, "wire_settlement", p2.args))
            self.assertTrue(any("irreversible stock amount exhausted" in e for e in cm.exception.reasons))

    def test_signed_human_authority_replenishment_unblocks_and_persists_across_restart(self):
        alice = HumanAuthoritySigner.from_seed_bytes("human-cfo-alice", bytes([0x11] * 32))
        now = 1_700_000_000
        signing_key = b"k" * 32
        policy_key = b"p" * 32

        with tempfile.TemporaryDirectory() as tmp:
            db_path = os.path.join(tmp, "verbound_v04.sqlite")
            with VerboundKernel(
                _v04_policy(),
                _v04_state(),
                db_path=db_path,
                signing_key=signing_key,
                policy_authority_key=policy_key,
                budget_clock_fn=lambda: float(now),
            ) as k1:
                _register_handlers(k1)
                k1.budgets.set_irreversible_stock(
                    IrreversibleStockPolicy(max_irreversible_calls=1, max_irreversible_amount=Decimal("200")),
                    trusted_authorities={alice.authority_id: alice.public_key_hex},
                )
                approver = k1.register_principal("approver-1")
                cap = k1.verifier.issue_capability(
                    holder="agent-1",
                    actions=["wire_settlement"],
                    resources=["treasury"],
                    recipients=["vendor_a"],
                    max_amount="500",
                    single_use=False,
                )
                args = {
                    "resource": k1.provenance.mint_trusted("treasury", "op"),
                    "recipient": k1.provenance.mint_trusted("vendor_a", "op"),
                    "amount": k1.provenance.mint_trusted("200", "op"),
                }
                p1 = k1.prove(ActionRequest("wire_settlement", "agent-1", cap, args))
                k1.execute(p1, approval=k1.approve_irreversible(approver, "wire_settlement", p1.args))

            # Reopen on same SQLite WAL DB: consumed stock persists and blocks next call.
            with VerboundKernel(
                _v04_policy(),
                _v04_state(),
                db_path=db_path,
                signing_key=signing_key,
                policy_authority_key=policy_key,
                budget_clock_fn=lambda: float(now + 100),
            ) as k2:
                _register_handlers(k2)
                k2.budgets.set_irreversible_stock(
                    IrreversibleStockPolicy(max_irreversible_calls=1, max_irreversible_amount=Decimal("200")),
                    trusted_authorities={alice.authority_id: alice.public_key_hex},
                )
                approver = k2.register_principal("approver-1")
                cap = k2.verifier.issue_capability(
                    holder="agent-1",
                    actions=["wire_settlement"],
                    resources=["treasury"],
                    recipients=["vendor_a"],
                    max_amount="500",
                    single_use=False,
                )
                args = {
                    "resource": k2.provenance.mint_trusted("treasury", "op"),
                    "recipient": k2.provenance.mint_trusted("vendor_a", "op"),
                    "amount": k2.provenance.mint_trusted("150", "op"),
                }
                p2 = k2.prove(ActionRequest("wire_settlement", "agent-1", cap, args))
                with self.assertRaises(ExecutionRejected):
                    k2.execute(p2, approval=k2.approve_irreversible(approver, "wire_settlement", p2.args))

                # Apply signed human-authority replenishment.
                next_seq, prev_hash = k2.budgets.stock_head()
                self.assertEqual((next_seq, prev_hash), (0, GENESIS_HASH))
                repl = alice.sign_replenishment(
                    seq=next_seq,
                    prev_hash=prev_hash,
                    add_calls=1,
                    add_amount="300",
                    reason="CFO approved additional settlement",
                    issued_at=now,
                    ttl_seconds=3600,
                )
                k2.apply_stock_replenishment(repl, now=now + 100)

                # Now the irreversible call succeeds.
                p3 = k2.prove(ActionRequest("wire_settlement", "agent-1", cap, args))
                k2.execute(p3, approval=k2.approve_irreversible(approver, "wire_settlement", p3.args))

                # Verify causal ledger integrity including the stock_replenishment audit entry.
                ok_led, led_errs = k2.ledger.verify_chain()
                self.assertTrue(ok_led, led_errs)
                self.assertIn("stock_replenishment", [e.kind for e in k2.ledger.entries])

    def test_replenishment_fails_closed_on_unsigned_replayed_tampered_untrusted_and_expired(self):
        alice = HumanAuthoritySigner.from_seed_bytes("human-cfo-alice", bytes([0x11] * 32))
        rogue = HumanAuthoritySigner.from_seed_bytes("rogue-signer", bytes([0x99] * 32))
        now = 1_700_000_000

        with VerboundKernel(_v04_policy(), _v04_state(), budget_clock_fn=lambda: float(now)) as k:
            k.budgets.set_irreversible_stock(
                IrreversibleStockPolicy(max_irreversible_calls=0, max_irreversible_amount=Decimal("0")),
                trusted_authorities={alice.authority_id: alice.public_key_hex},
            )
            valid = alice.sign_replenishment(
                seq=0,
                prev_hash=GENESIS_HASH,
                add_calls=1,
                add_amount="100",
                reason="valid top-up",
                issued_at=now,
                ttl_seconds=600,
                replenishment_id="repl-unique-1",
            )

            # 1. Unsigned
            unsigned = dict(valid.to_dict(), signature_hex="")
            with self.assertRaises(InvariantViolation):
                k.apply_stock_replenishment(unsigned, now=now)

            # 2. Tampered payload (add_calls)
            tampered = dict(valid.to_dict(), add_calls=999)
            with self.assertRaises(InvariantViolation):
                k.apply_stock_replenishment(tampered, now=now)

            # 3. Untrusted signer
            untrusted = rogue.sign_replenishment(
                seq=0,
                prev_hash=GENESIS_HASH,
                add_calls=1,
                add_amount="100",
                reason="rogue",
                issued_at=now,
                ttl_seconds=600,
            )
            with self.assertRaises(InvariantViolation):
                k.apply_stock_replenishment(untrusted, now=now)

            # 4. Expired
            with self.assertRaises(InvariantViolation):
                k.apply_stock_replenishment(valid, now=now + 601)

            # 5. Valid application succeeds
            k.apply_stock_replenishment(valid, now=now + 10)

            # 6. Exact replay rejected (both seq and replenishment_id)
            with self.assertRaises(InvariantViolation):
                k.apply_stock_replenishment(valid, now=now + 20)

            # 7. Replay of replenishment_id at next seq rejected
            replayed_id = alice.sign_replenishment(
                seq=1,
                prev_hash=valid.record_hash,
                add_calls=1,
                add_amount="100",
                reason="replayed id",
                issued_at=now,
                ttl_seconds=600,
                replenishment_id="repl-unique-1",
            )
            with self.assertRaises(InvariantViolation):
                k.apply_stock_replenishment(replayed_id, now=now + 20)

            self.assertEqual(len(k.budgets.stock_replenishments()), 1)

    def test_tampered_sqlite_replenishment_row_fails_closed(self):
        alice = HumanAuthoritySigner.from_seed_bytes("human-cfo-alice", bytes([0x11] * 32))
        now = 1_700_000_000

        with tempfile.TemporaryDirectory() as tmp:
            db_path = os.path.join(tmp, "tamper.sqlite")
            with VerboundKernel(_v04_policy(), _v04_state(), db_path=db_path) as k:
                _register_handlers(k)
                k.budgets.set_irreversible_stock(
                    IrreversibleStockPolicy(max_irreversible_calls=0, max_irreversible_amount=Decimal("0")),
                    trusted_authorities={alice.authority_id: alice.public_key_hex},
                )
                repl = alice.sign_replenishment(
                    seq=0,
                    prev_hash=GENESIS_HASH,
                    add_calls=1,
                    add_amount="100",
                    reason="legit",
                    issued_at=now,
                    ttl_seconds=3600,
                )
                k.apply_stock_replenishment(repl, now=now)

                # Direct SQLite tampering: inflate add_calls from 1 to 100 on disk.
                conn = sqlite3.connect(db_path)
                try:
                    conn.execute("UPDATE stock_replenishments SET add_calls = 100 WHERE seq = 0")
                    conn.commit()
                finally:
                    conn.close()

                errs = k.budgets.check_irreversible_stock(Decimal("50"))
                self.assertTrue(errs, "tampered SQLite replenishment row must fail closed")
                self.assertTrue(any("record_hash mismatch" in e or "signature" in e for e in errs))

    def test_rust_tcb_cross_verification_matches_python_stock_verdicts(self):
        alice = HumanAuthoritySigner.from_seed_bytes("human-cfo-alice", bytes([0x11] * 32))
        now = 1_700_000_000

        with VerboundKernel(_v04_policy(), _v04_state(), budget_clock_fn=lambda: float(now)) as k:
            _register_handlers(k)
            k.budgets.set_irreversible_stock(
                IrreversibleStockPolicy(max_irreversible_calls=1, max_irreversible_amount=Decimal("200")),
                trusted_authorities={alice.authority_id: alice.public_key_hex},
            )
            approver = k.register_principal("approver-1")
            cap = k.verifier.issue_capability(
                holder="agent-1",
                actions=["wire_settlement"],
                resources=["treasury"],
                recipients=["vendor_a"],
                max_amount="500",
                single_use=False,
            )
            args = {
                "resource": k.provenance.mint_trusted("treasury", "op"),
                "recipient": k.provenance.mint_trusted("vendor_a", "op"),
                "amount": k.provenance.mint_trusted("200", "op"),
            }
            p1 = k.prove(ActionRequest("wire_settlement", "agent-1", cap, args))
            k.execute(p1, approval=k.approve_irreversible(approver, "wire_settlement", p1.args))

            # Exhausted state: both Python and Rust must reject proposed call.
            exhausted = k.budgets.export_stock_state(proposed_calls=1, proposed_amount=Decimal("50"))
            ok_py, _ = verify_stock_ledger(
                initial_max_calls=exhausted["initial_max_calls"],
                initial_max_amount=exhausted["initial_max_amount"],
                scope=exhausted["scope"],
                usage_records=exhausted["usage_records"],
                replenishments=exhausted["replenishments"],
                trusted_authorities=exhausted["trusted_authorities"],
                proposed_calls=exhausted["proposed_calls"],
                proposed_amount=exhausted["proposed_amount"],
            )
            ok_rs, rs_errs = verify_stock_with_rust(exhausted)
            self.assertFalse(ok_py)
            self.assertFalse(ok_rs)
            self.assertTrue(rs_errs)

            # Replenished state: both Python and Rust must accept.
            repl = alice.sign_replenishment(
                seq=0,
                prev_hash=GENESIS_HASH,
                add_calls=1,
                add_amount="100",
                reason="cross-check replenishment",
                issued_at=now,
                ttl_seconds=3600,
            )
            k.apply_stock_replenishment(repl, now=now)
            replenished = k.budgets.export_stock_state(proposed_calls=1, proposed_amount=Decimal("100"))
            ok_rs2, rs_errs2 = verify_stock_with_rust(replenished)
            self.assertTrue(ok_rs2, rs_errs2)

            # Tampered exported payload: Rust must reject.
            tampered = dict(replenished)
            tampered["replenishments"] = [dict(replenished["replenishments"][0], add_calls=50)]
            ok_rs3, _ = verify_stock_with_rust(tampered)
            self.assertFalse(ok_rs3)


class TestGlobalFreeCapacityLeaseFloor(unittest.TestCase):
    def test_coalition_of_registered_principals_blocked_by_global_floor(self):
        with VerboundKernel(_v04_policy(), _v04_state(), lease_min_free_share=0.2) as k:
            k.leases.register_resource("gpu", 100.0)
            p1 = k.register_principal("agent-1")
            p2 = k.register_principal("agent-2")
            p3 = k.register_principal("agent-3")

            # Each stays under max_share=0.5 (50), but combined ceiling is 80 (20% free floor).
            k.leases.acquire("gpu", p1, 40.0, 5)
            k.leases.acquire("gpu", p2, 40.0, 5)
            self.assertAlmostEqual(k.leases.free_capacity("gpu"), 20.0)
            self.assertAlmostEqual(k.leases.available_capacity("gpu"), 0.0)

            with self.assertRaises(InvariantViolation) as cm:
                k.leases.acquire("gpu", p3, 1.0, 5)
            self.assertIn("global free-capacity floor", cm.exception.reason)

            ok, problems = k.leases.verify()
            self.assertTrue(ok, problems)

    def test_capacity_returns_on_release_and_expiry(self):
        with VerboundKernel(_v04_policy(), _v04_state(), lease_min_free_share=0.2) as k:
            k.leases.register_resource("gpu", 100.0)
            p1 = k.register_principal("agent-1")
            p2 = k.register_principal("agent-2")
            p3 = k.register_principal("agent-3")

            l1 = k.leases.acquire("gpu", p1, 40.0, 10)
            k.leases.acquire("gpu", p2, 40.0, 4)

            # Blocked at the 20% floor.
            with self.assertRaises(InvariantViolation):
                k.leases.acquire("gpu", p3, 10.0, 5)

            # Release p1 -> 40 becomes available above floor.
            k.leases.release(l1.lease_id, p1)
            self.assertAlmostEqual(k.leases.available_capacity("gpu"), 40.0)
            l3 = k.leases.acquire("gpu", p3, 30.0, 10)
            self.assertAlmostEqual(k.leases.available_capacity("gpu"), 10.0)

            # Still cannot breach floor (40 + 30 + 15 = 85 > 80).
            with self.assertRaises(InvariantViolation):
                k.leases.acquire("gpu", p1, 15.0, 5)

            # Advance time past p2's expiry (tick 4) -> p2's 40 returns.
            k.leases.advance_time(4)
            self.assertAlmostEqual(k.leases.total_held("gpu"), 30.0)
            self.assertAlmostEqual(k.leases.available_capacity("gpu"), 50.0)

            # p1 can now acquire 45 (30 + 45 = 75 <= 80), while p3 still holds 30.
            k.leases.acquire("gpu", p1, 45.0, 5)
            self.assertTrue(l3.active(k.leases.now))
            self.assertAlmostEqual(k.leases.free_capacity("gpu"), 25.0)
            self.assertAlmostEqual(k.leases.available_capacity("gpu"), 5.0)

    def test_per_resource_floor_override_validation_and_verify(self):
        with VerboundKernel(_v04_policy(), _v04_state(), lease_min_free_share=0.1) as k:
            k.leases.register_resource("treasury", 100.0, min_free_share=0.3)
            self.assertAlmostEqual(k.leases.min_free_capacity("treasury"), 30.0)

            with self.assertRaises(ValueError):
                k.leases.register_resource("bad1", 100.0, min_free_share=-0.1)
            with self.assertRaises(ValueError):
                k.leases.register_resource("bad2", 100.0, min_free_share=1.0)
            with self.assertRaises(ValueError):
                k.leases.set_min_free_share("treasury", float("nan"))

            p1 = k.register_principal("agent-1")
            p2 = k.register_principal("agent-2")
            k.leases.acquire("treasury", p1, 40.0, 5)
            k.leases.acquire("treasury", p2, 30.0, 5)
            # Raising the floor above current free capacity is detected by verify().
            k.leases.set_min_free_share("treasury", 0.4)
            ok, problems = k.leases.verify()
            self.assertFalse(ok)
            self.assertTrue(any("global free-capacity floor" in p for p in problems))

    def test_sybil_principal_check_still_enforced_with_floor(self):
        with VerboundKernel(_v04_policy(), _v04_state(), lease_min_free_share=0.2) as k:
            k.leases.register_resource("gpu", 100.0)
            forged = PrincipalCredential("sybil-1", 0, "0" * 64)
            with self.assertRaises(InvariantViolation) as cm:
                k.leases.acquire("gpu", forged, 10.0, 5)
            self.assertIn("Sybil", cm.exception.reason)


class TestV04CrossCheckRegressions(unittest.TestCase):
    def test_budget_timing_plus_lease_coalition_plus_stock_replenishment(self):
        clock = [1_700_000_000.0]
        alice = HumanAuthoritySigner.from_seed_bytes("human-cfo-alice", bytes([0x33] * 32))

        with VerboundKernel(
            _v04_policy(),
            _v04_state(),
            budget_clock_fn=lambda: clock[0],
            lease_min_free_share=0.25,
        ) as k:
            _register_handlers(k)
            k.leases.register_resource("treasury", 100.0)
            k.budgets.set_default_principal_budget(
                BudgetPolicy(max_cumulative_amount=Decimal("200"), max_calls_per_window=2, window_seconds=30.0)
            )
            k.budgets.set_irreversible_stock(
                IrreversibleStockPolicy(max_irreversible_calls=1, max_irreversible_amount=Decimal("150")),
                trusted_authorities={alice.authority_id: alice.public_key_hex},
            )

            p1 = k.register_principal("agent-1")
            p2 = k.register_principal("agent-2")
            p3 = k.register_principal("agent-3")
            approver = k.register_principal("approver-1")

            # Coalition of p1 (40) + p2 (35) fills the 75% allocatable ceiling (25% free floor).
            l1 = k.leases.acquire("treasury", p1, 40.0, 5)
            k.leases.acquire("treasury", p2, 35.0, 5)
            with self.assertRaises(InvariantViolation):
                k.leases.acquire("treasury", p3, 5.0, 5)

            cap1 = k.verifier.issue_capability(
                holder="agent-1",
                actions=["transfer", "wire_settlement"],
                resources=["treasury"],
                recipients=["vendor_a"],
                max_amount="500",
                single_use=False,
            )
            cap3 = k.verifier.issue_capability(
                holder="agent-3",
                actions=["transfer"],
                resources=["treasury"],
                recipients=["vendor_a"],
                max_amount="500",
                single_use=False,
            )

            # agent-3 has no lease (blocked by floor) -> execute rejected at lease_check.
            a3 = {
                "resource": k.provenance.mint_trusted("treasury", "op"),
                "recipient": k.provenance.mint_trusted("vendor_a", "op"),
                "amount": k.provenance.mint_trusted("10", "op"),
            }
            with self.assertRaises(ExecutionRejected):
                k.execute(k.prove(ActionRequest("transfer", "agent-3", cap3, a3)))

            # agent-1 consumes the single durable irreversible stock call ($100).
            a1 = {
                "resource": k.provenance.mint_trusted("treasury", "op"),
                "recipient": k.provenance.mint_trusted("vendor_a", "op"),
                "amount": k.provenance.mint_trusted("100", "op"),
            }
            pr1 = k.prove(ActionRequest("wire_settlement", "agent-1", cap1, a1))
            k.execute(pr1, approval=k.approve_irreversible(approver, "wire_settlement", pr1.args))

            # Advance sliding-window budget clock (30s -> +120s), keeping leases alive.
            clock[0] += 120.0

            # Sliding-window reversible transfer succeeds after rollover.
            pr_rev = k.prove(ActionRequest("transfer", "agent-1", cap1, a1))
            k.execute(pr_rev)

            # Second irreversible call is still blocked by durable stock despite window rollover.
            pr2 = k.prove(ActionRequest("wire_settlement", "agent-1", cap1, a1))
            with self.assertRaises(ExecutionRejected) as cm:
                k.execute(pr2, approval=k.approve_irreversible(approver, "wire_settlement", pr2.args))
            self.assertTrue(any("irreversible stock" in e for e in cm.exception.reasons))

            # Signed human replenishment unblocks agent-1's second irreversible call.
            seq, prev = k.budgets.stock_head()
            repl = alice.sign_replenishment(
                seq=seq,
                prev_hash=prev,
                add_calls=1,
                add_amount="150",
                reason="approved second settlement",
                issued_at=int(clock[0]),
                ttl_seconds=3600,
            )
            k.apply_stock_replenishment(repl, now=int(clock[0]))

            # Release p1's lease -> p3 can now acquire a lease, while p1's renewed lease allows execution.
            k.leases.release(l1.lease_id, p1)
            k.leases.acquire("treasury", p3, 20.0, 5)
            k.leases.acquire("treasury", p1, 20.0, 5)

            pr3 = k.prove(ActionRequest("wire_settlement", "agent-1", cap1, a1))
            k.execute(pr3, approval=k.approve_irreversible(approver, "wire_settlement", pr3.args))

            # Verify full causal ledger and lease invariants.
            self.assertTrue(k.ledger.verify_chain()[0])
            self.assertTrue(k.leases.verify()[0])

    def test_stock_cap_plus_ed25519_certificate_python_and_rust_parity(self):
        alice = HumanAuthoritySigner.from_seed_bytes("human-cfo-alice", bytes([0x44] * 32))
        issuer = Ed25519CertificateIssuer.from_seed_bytes("org-alpha", bytes([0x55] * 32))
        now = 1_700_000_000

        with VerboundKernel(_v04_policy(), _v04_state(), budget_clock_fn=lambda: float(now)) as k:
            _register_handlers(k)
            k.budgets.set_irreversible_stock(
                IrreversibleStockPolicy(max_irreversible_calls=1, max_irreversible_amount=Decimal("250")),
                trusted_authorities={alice.authority_id: alice.public_key_hex},
            )
            approver = k.register_principal("approver-1")
            cap = k.verifier.issue_capability(
                holder="agent-1",
                actions=["wire_settlement"],
                resources=["treasury"],
                recipients=["vendor_a"],
                max_amount="500",
                single_use=False,
            )
            args = {
                "resource": k.provenance.mint_trusted("treasury", "op"),
                "recipient": k.provenance.mint_trusted("vendor_a", "op"),
                "amount": k.provenance.mint_trusted("200", "op"),
            }
            proof = k.prove(ActionRequest("wire_settlement", "agent-1", cap, args))
            k.execute(proof, approval=k.approve_irreversible(approver, "wire_settlement", proof.args))

            # Issue portable Ed25519 action certificate and verify in both Python and Rust.
            cert = issuer.issue(proof, issued_at=now, ttl_seconds=3600, policy_chain=k.policy_chain)
            ok_c_py, c_py_errs = verify_ed25519_certificate(
                cert,
                proof=proof,
                policy_anchors=[a.to_dict() for a in k.policy_chain.anchors],
                trusted_issuers={issuer.issuer_id: issuer.public_key_hex},
                now=now + 10,
            )
            self.assertTrue(ok_c_py, c_py_errs)
            ok_c_rs, c_rs_errs = verify_certificate_with_rust(
                cert,
                tcb_binary=_default_tcb_binary(),
                proof=proof,
                policy_anchors=[a.to_dict() for a in k.policy_chain.anchors],
                trusted_issuers={issuer.issuer_id: issuer.public_key_hex},
                now=now + 10,
            )
            self.assertTrue(ok_c_rs, c_rs_errs)

            # Stock state after execution: 0 remaining calls, Rust confirms next call is blocked.
            state_payload = k.budgets.export_stock_state(proposed_calls=1, proposed_amount=Decimal("50"))
            ok_s_rs, _ = verify_stock_with_rust(state_payload)
            self.assertFalse(ok_s_rs)

    def test_mcp_proxy_enforces_irreversible_stock_cap_and_lease_floor(self):
        clock = [1_700_000_000.0]
        alice = HumanAuthoritySigner.from_seed_bytes("human-cfo-alice", bytes([0x66] * 32))
        op_token = "v04-mcp-test-token"

        kernel = VerboundKernel(
            _v04_policy(),
            _v04_state(),
            budget_clock_fn=lambda: clock[0],
            lease_min_free_share=0.2,
        )
        kernel.leases.register_resource("treasury", 100.0)
        kernel.budgets.set_default_principal_budget(
            BudgetPolicy(max_cumulative_amount=Decimal("500"), max_calls_per_window=5, window_seconds=30.0)
        )
        kernel.budgets.set_irreversible_stock(
            IrreversibleStockPolicy(max_irreversible_calls=1, max_irreversible_amount=Decimal("300")),
            trusted_authorities={alice.authority_id: alice.public_key_hex},
        )

        p1 = kernel.register_principal("agent-1")
        p2 = kernel.register_principal("agent-2")
        p3 = kernel.register_principal("agent-3")
        approver = kernel.register_principal("approver-1")

        # p1 (40) + p2 (40) reach the 80% allocatable ceiling (20% global free floor).
        kernel.leases.acquire("treasury", p1, 40.0, 10)
        kernel.leases.acquire("treasury", p2, 40.0, 10)
        with self.assertRaises(InvariantViolation):
            kernel.leases.acquire("treasury", p3, 1.0, 10)

        with MCPUpstreamClient([sys.executable, "-m", "verbound_kernel.mcp_proxy", "--mock-server"]) as upstream:
            proxy = MCPProxyServer(
                upstream,
                kernel=kernel,
                control_token=op_token,
                tool_effects={
                    "fetch_email": EffectClass.READ_ONLY,
                    "query_balance": EffectClass.READ_ONLY,
                    "send_wire": EffectClass.IRREVERSIBLE,
                },
            )
            try:
                init = proxy.handle({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}})
                self.assertEqual(init["result"]["verboundProxy"]["version"], "0.4.0")

                cap1 = proxy.handle({
                    "jsonrpc": "2.0", "id": 2, "method": "verbound/issue_capability",
                    "params": {
                        "control_token": op_token,
                        "holder": "agent-1",
                        "actions": ["send_wire", "query_balance"],
                        "resources": ["treasury"],
                        "recipients": ["vendor_a"],
                        "max_amount": "500",
                        "single_use": False,
                    },
                })["result"]["capability"]

                cap3 = proxy.handle({
                    "jsonrpc": "2.0", "id": 3, "method": "verbound/issue_capability",
                    "params": {
                        "control_token": op_token,
                        "holder": "agent-3",
                        "actions": ["send_wire"],
                        "resources": ["treasury"],
                        "recipients": ["vendor_a"],
                        "max_amount": "500",
                        "single_use": False,
                    },
                })["result"]["capability"]

                def _mint(val: str) -> dict:
                    return {
                        "_verbound_provenance": kernel.provenance.mint_trusted(val, "operator").to_dict()
                    }

                wire_args = {"resource": _mint("treasury"), "recipient": _mint("vendor_a"), "amount": _mint("100")}

                # 1. agent-3 (blocked from lease by global floor) cannot call send_wire via MCP.
                apr3 = kernel.approve_irreversible(
                    approver, "send_wire", {"resource": "treasury", "recipient": "vendor_a", "amount": "100"}
                )
                r_no_lease = proxy.handle({
                    "jsonrpc": "2.0", "id": 4, "method": "tools/call",
                    "params": {
                        "name": "send_wire",
                        "arguments": wire_args,
                        "_verbound": {"agent_id": "agent-3", "capability": cap3, "approval": _apr_to_dict(apr3)},
                    },
                })
                self.assertIn("error", r_no_lease)
                self.assertEqual(r_no_lease["error"]["code"], -32001)

                # 2. agent-1's first irreversible MCP send_wire succeeds.
                apr1 = kernel.approve_irreversible(
                    approver, "send_wire", {"resource": "treasury", "recipient": "vendor_a", "amount": "100"}
                )
                r_ok1 = proxy.handle({
                    "jsonrpc": "2.0", "id": 5, "method": "tools/call",
                    "params": {
                        "name": "send_wire",
                        "arguments": wire_args,
                        "_verbound": {"agent_id": "agent-1", "capability": cap1, "approval": _apr_to_dict(apr1)},
                    },
                })
                self.assertNotIn("error", r_ok1, r_ok1)
                self.assertEqual(r_ok1["result"]["structuredContent"]["upstream_wire_calls"], 1)

                # 3. Roll sliding window forward: second irreversible MCP send_wire is STILL blocked by stock cap!
                clock[0] += 3600.0
                apr2 = kernel.approve_irreversible(
                    approver, "send_wire", {"resource": "treasury", "recipient": "vendor_a", "amount": "100"}
                )
                r_blocked = proxy.handle({
                    "jsonrpc": "2.0", "id": 6, "method": "tools/call",
                    "params": {
                        "name": "send_wire",
                        "arguments": wire_args,
                        "_verbound": {"agent_id": "agent-1", "capability": cap1, "approval": _apr_to_dict(apr2)},
                    },
                })
                self.assertIn("error", r_blocked)
                self.assertEqual(r_blocked["error"]["code"], -32001)
                self.assertTrue(
                    any("irreversible stock" in r for r in r_blocked["error"]["data"]["reasons"])
                )

                # 4. Signed human replenishment unblocks agent-1's second irreversible MCP send_wire.
                seq, prev = kernel.budgets.stock_head()
                repl = alice.sign_replenishment(
                    seq=seq,
                    prev_hash=prev,
                    add_calls=1,
                    add_amount="200",
                    reason="MCP settlement replenishment",
                    issued_at=int(clock[0]),
                    ttl_seconds=3600,
                )
                kernel.apply_stock_replenishment(repl, now=int(clock[0]))

                apr4 = kernel.approve_irreversible(
                    approver, "send_wire", {"resource": "treasury", "recipient": "vendor_a", "amount": "100"}
                )
                r_ok2 = proxy.handle({
                    "jsonrpc": "2.0", "id": 7, "method": "tools/call",
                    "params": {
                        "name": "send_wire",
                        "arguments": wire_args,
                        "_verbound": {"agent_id": "agent-1", "capability": cap1, "approval": _apr_to_dict(apr4)},
                    },
                })
                self.assertNotIn("error", r_ok2, r_ok2)
                self.assertEqual(r_ok2["result"]["structuredContent"]["upstream_wire_calls"], 2)
            finally:
                kernel.close()


if __name__ == "__main__":
    unittest.main()
