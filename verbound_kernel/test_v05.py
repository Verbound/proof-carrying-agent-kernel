"""Regression tests for Verbound v0.5 stock hardening.

Covers:
1. Hash-chained and HMAC-SHA256-sealed irreversible_usage rows + sealed usage head
   (middle deletion, tail deletion, table truncation, row reorder, in-place edit,
   head tampering/deletion) verified in both Python and Rust (tcb-rs).
2. Persisted HMAC-SHA256-sealed stock_policy_state and pinned trusted_authorities
   with true fail-closed restart behavior (restart without reapplying policy,
   wrong seal/signing key, deleted or tampered persisted policy, and backward
   compatibility when no stock policy or usage exists).
3. Signed replenishment succeeding after restart without reapplying policy when
   the chain is intact, and failing closed when the usage chain is tampered.
4. End-to-end MCP proxy path across restart, signed replenishment, and SQL tamper.
5. Preserved replenishment expiry semantics and committed stock parity vectors.
"""

from __future__ import annotations

import json
import os
import sqlite3
import sys
import tempfile
import unittest
from decimal import Decimal
from pathlib import Path

from verbound_kernel.capabilities import ActionRequest, CapabilityToken, Policy
from verbound_kernel.causal import (
    EffectClass,
    ExecutionRejected,
    GENESIS_HASH,
    InvariantViolation,
    VerboundKernel,
    WorldState,
)
from verbound_kernel.boundary import _apr_to_dict
from verbound_kernel.mcp_proxy import MCPProxyServer, MCPUpstreamClient, _cap_to_dict
from verbound_kernel.stock_budget import (
    HumanAuthoritySigner,
    IrreversibleStockPolicy,
    verify_stock_ledger,
    verify_stock_with_rust,
)


def _v05_policy() -> Policy:
    return Policy(
        allowed_actions=frozenset({"wire_settlement", "query_balance"}),
        resource_allowlist=frozenset({"treasury", "ops"}),
        recipient_allowlist=frozenset({"vendor_a", "vendor_b"}),
        amount_min=Decimal("1"),
        amount_max=Decimal("1000"),
        amount_actions=frozenset({"wire_settlement"}),
        privileged_args=frozenset({"resource", "recipient", "amount"}),
    )


def _v05_state() -> WorldState:
    return WorldState(
        accounts={"treasury": "10000", "ops": "2000", "vendor_a": "0", "vendor_b": "0"},
        records={"ledger": "active"},
    )


def _register_handlers(k: VerboundKernel) -> None:
    def _wire(state: WorldState, args: dict) -> dict:
        amt = Decimal(str(args["amount"]))
        src = str(args["resource"])
        dst = str(args["recipient"])
        state.accounts[src] -= amt
        state.accounts[dst] += amt
        return {"transferred": str(amt)}

    k.register_handler("wire_settlement", _wire, effect_class=EffectClass.IRREVERSIBLE)
    k.register_handler("query_balance", lambda s, a: {"ok": True}, effect_class=EffectClass.READ_ONLY)


def _exec_wire(k: VerboundKernel, approver, cap: CapabilityToken, amount: str) -> None:
    args = {
        "resource": k.provenance.mint_trusted("treasury", "op"),
        "recipient": k.provenance.mint_trusted("vendor_a", "op"),
        "amount": k.provenance.mint_trusted(amount, "op"),
    }
    proof = k.prove(ActionRequest("wire_settlement", cap.holder, cap, args))
    apr = k.approve_irreversible(approver, "wire_settlement", proof.args)
    k.execute(proof, approval=apr)


class TestV05SealedUsageChain(unittest.TestCase):
    """Hash-chained + HMAC-sealed irreversible_usage rows and sealed head anchor."""

    def _setup_three_uses(self, db_path: str, signing_key: bytes, policy_key: bytes, now: int) -> None:
        alice = HumanAuthoritySigner.from_seed_bytes("human-cfo-alice", bytes([0x11] * 32))
        with VerboundKernel(
            _v05_policy(),
            _v05_state(),
            db_path=db_path,
            signing_key=signing_key,
            policy_authority_key=policy_key,
            budget_clock_fn=lambda: float(now),
        ) as k:
            _register_handlers(k)
            k.budgets.set_irreversible_stock(
                IrreversibleStockPolicy(max_irreversible_calls=5, max_irreversible_amount=Decimal("1000")),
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
            _exec_wire(k, approver, cap, "100")
            _exec_wire(k, approver, cap, "120")
            _exec_wire(k, approver, cap, "130")

    def _assert_tampered_fails_python_and_rust(
        self, db_path: str, signing_key: bytes, policy_key: bytes, now: int
    ) -> None:
        with VerboundKernel(
            _v05_policy(),
            _v05_state(),
            db_path=db_path,
            signing_key=signing_key,
            policy_authority_key=policy_key,
            budget_clock_fn=lambda: float(now + 10),
        ) as k:
            _register_handlers(k)
            errs = k.budgets.check_irreversible_stock(Decimal("10"))
            self.assertTrue(errs, "Python check_irreversible_stock must fail closed on tamper")

            approver = k.register_principal("approver-1")
            cap = k.verifier.issue_capability(
                holder="agent-1",
                actions=["wire_settlement"],
                resources=["treasury"],
                recipients=["vendor_a"],
                max_amount="500",
                single_use=False,
            )
            with self.assertRaises(ExecutionRejected):
                _exec_wire(k, approver, cap, "10")

            exported = k.budgets.export_stock_state(proposed_calls=1, proposed_amount=Decimal("10"))
            ok_py, py_errs = verify_stock_ledger(
                initial_max_calls=exported["initial_max_calls"],
                initial_max_amount=exported["initial_max_amount"],
                scope=exported["scope"],
                usage_records=exported["usage_records"],
                replenishments=exported["replenishments"],
                trusted_authorities=exported["trusted_authorities"],
                proposed_calls=exported["proposed_calls"],
                proposed_amount=exported["proposed_amount"],
                usage_head=exported["usage_head"],
                usage_seal_key_hex=exported["usage_seal_key_hex"],
                require_usage_chain=True,
                stock_policy=exported.get("stock_policy"),
            )
            ok_rs, rs_errs = verify_stock_with_rust(exported)
            self.assertFalse(ok_py, "Python verify_stock_ledger must reject tampered usage chain")
            self.assertTrue(py_errs)
            self.assertFalse(ok_rs, "Rust tcb-rs verify_stock_ledger must reject tampered usage chain")
            self.assertTrue(rs_errs)

    def test_delete_middle_usage_row_fails_closed_python_and_rust(self):
        signing_key, policy_key, now = b"s" * 32, b"p" * 32, 1_700_000_000
        with tempfile.TemporaryDirectory() as tmp:
            db_path = os.path.join(tmp, "del_mid.sqlite")
            self._setup_three_uses(db_path, signing_key, policy_key, now)
            conn = sqlite3.connect(db_path)
            try:
                conn.execute("DELETE FROM irreversible_usage WHERE seq = 1")
                conn.commit()
            finally:
                conn.close()
            self._assert_tampered_fails_python_and_rust(db_path, signing_key, policy_key, now)

    def test_delete_tail_usage_row_fails_closed_python_and_rust(self):
        signing_key, policy_key, now = b"s" * 32, b"p" * 32, 1_700_000_000
        with tempfile.TemporaryDirectory() as tmp:
            db_path = os.path.join(tmp, "del_tail.sqlite")
            self._setup_three_uses(db_path, signing_key, policy_key, now)
            conn = sqlite3.connect(db_path)
            try:
                conn.execute("DELETE FROM irreversible_usage WHERE seq = 2")
                conn.commit()
            finally:
                conn.close()
            self._assert_tampered_fails_python_and_rust(db_path, signing_key, policy_key, now)

    def test_truncate_usage_table_fails_closed_python_and_rust(self):
        signing_key, policy_key, now = b"s" * 32, b"p" * 32, 1_700_000_000
        with tempfile.TemporaryDirectory() as tmp:
            db_path = os.path.join(tmp, "truncate.sqlite")
            self._setup_three_uses(db_path, signing_key, policy_key, now)
            conn = sqlite3.connect(db_path)
            try:
                conn.execute("DELETE FROM irreversible_usage")
                conn.commit()
            finally:
                conn.close()
            self._assert_tampered_fails_python_and_rust(db_path, signing_key, policy_key, now)

    def test_reorder_usage_rows_fails_closed_python_and_rust(self):
        signing_key, policy_key, now = b"s" * 32, b"p" * 32, 1_700_000_000
        with tempfile.TemporaryDirectory() as tmp:
            db_path = os.path.join(tmp, "reorder.sqlite")
            self._setup_three_uses(db_path, signing_key, policy_key, now)
            conn = sqlite3.connect(db_path)
            try:
                # Swap physical order by swapping seq/id via temp rows.
                rows = conn.execute(
                    "SELECT seq, scope, principal_id, root_token_id, action, calls, amount, ts, tx_id, prev_hash, record_hash, seal_mac FROM irreversible_usage ORDER BY id ASC"
                ).fetchall()
                conn.execute("DELETE FROM irreversible_usage")
                for r in [rows[1], rows[0], rows[2]]:
                    conn.execute(
                        "INSERT INTO irreversible_usage (seq, scope, principal_id, root_token_id, action, calls, amount, ts, tx_id, prev_hash, record_hash, seal_mac) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
                        r,
                    )
                conn.commit()
            finally:
                conn.close()
            self._assert_tampered_fails_python_and_rust(db_path, signing_key, policy_key, now)

    def test_in_place_edit_usage_row_fails_closed_python_and_rust(self):
        signing_key, policy_key, now = b"s" * 32, b"p" * 32, 1_700_000_000
        with tempfile.TemporaryDirectory() as tmp:
            db_path = os.path.join(tmp, "edit.sqlite")
            self._setup_three_uses(db_path, signing_key, policy_key, now)
            conn = sqlite3.connect(db_path)
            try:
                conn.execute("UPDATE irreversible_usage SET amount = '1' WHERE seq = 0")
                conn.commit()
            finally:
                conn.close()
            self._assert_tampered_fails_python_and_rust(db_path, signing_key, policy_key, now)

    def test_tampered_or_deleted_usage_head_fails_closed_python_and_rust(self):
        signing_key, policy_key, now = b"s" * 32, b"p" * 32, 1_700_000_000
        with tempfile.TemporaryDirectory() as tmp:
            db_path = os.path.join(tmp, "head_tamper.sqlite")
            self._setup_three_uses(db_path, signing_key, policy_key, now)
            conn = sqlite3.connect(db_path)
            try:
                conn.execute("UPDATE irreversible_usage_heads SET usage_count = 0 WHERE scope = 'global'")
                conn.commit()
            finally:
                conn.close()
            self._assert_tampered_fails_python_and_rust(db_path, signing_key, policy_key, now)

        with tempfile.TemporaryDirectory() as tmp:
            db_path = os.path.join(tmp, "head_delete.sqlite")
            self._setup_three_uses(db_path, signing_key, policy_key, now)
            conn = sqlite3.connect(db_path)
            try:
                conn.execute("DELETE FROM irreversible_usage_heads WHERE scope = 'global'")
                conn.commit()
            finally:
                conn.close()
            self._assert_tampered_fails_python_and_rust(db_path, signing_key, policy_key, now)


class TestV05FailClosedRestartAndReplenishment(unittest.TestCase):
    """Persisted stock_policy_state, pinned authorities, fail-closed restart, and replenishments."""

    def test_restart_without_reapplying_policy_rejects_exhausted_irreversible_action(self):
        alice = HumanAuthoritySigner.from_seed_bytes("human-cfo-alice", bytes([0x11] * 32))
        signing_key, policy_key, now = b"k" * 32, b"p" * 32, 1_700_000_000

        with tempfile.TemporaryDirectory() as tmp:
            db_path = os.path.join(tmp, "restart_failclosed.sqlite")
            with VerboundKernel(
                _v05_policy(),
                _v05_state(),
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
                _exec_wire(k1, approver, cap, "200")

            # Restart WITHOUT calling set_irreversible_stock!
            with VerboundKernel(
                _v05_policy(),
                _v05_state(),
                db_path=db_path,
                signing_key=signing_key,
                policy_authority_key=policy_key,
                budget_clock_fn=lambda: float(now + 100),
            ) as k2:
                _register_handlers(k2)
                approver = k2.register_principal("approver-1")
                cap = k2.verifier.issue_capability(
                    holder="agent-1",
                    actions=["wire_settlement"],
                    resources=["treasury"],
                    recipients=["vendor_a"],
                    max_amount="500",
                    single_use=False,
                )
                with self.assertRaises(ExecutionRejected) as cm:
                    _exec_wire(k2, approver, cap, "50")
                self.assertTrue(any("exhausted" in r for r in cm.exception.reasons))

                # Signed replenishment using the persisted pinned authority works when chain is intact!
                next_seq, prev_hash = k2.budgets.stock_head()
                repl = alice.sign_replenishment(
                    seq=next_seq,
                    prev_hash=prev_hash,
                    add_calls=1,
                    add_amount="150",
                    reason="CFO approved post-restart replenishment",
                    issued_at=now + 50,
                    ttl_seconds=3600,
                )
                k2.apply_stock_replenishment(repl, now=now + 100)

                # Now the irreversible call succeeds and extends the sealed usage chain cleanly.
                _exec_wire(k2, approver, cap, "100")

                # Exported state passes both Python and Rust verifiers!
                exported = k2.budgets.export_stock_state(proposed_calls=0, proposed_amount=Decimal("0"))
                ok_py, py_errs = verify_stock_ledger(
                    initial_max_calls=exported["initial_max_calls"],
                    initial_max_amount=exported["initial_max_amount"],
                    scope=exported["scope"],
                    usage_records=exported["usage_records"],
                    replenishments=exported["replenishments"],
                    trusted_authorities=exported["trusted_authorities"],
                    proposed_calls=0,
                    proposed_amount=Decimal("0"),
                    usage_head=exported["usage_head"],
                    usage_seal_key_hex=exported["usage_seal_key_hex"],
                    require_usage_chain=True,
                    stock_policy=exported["stock_policy"],
                )
                ok_rs, rs_errs = verify_stock_with_rust(exported)
                self.assertTrue(ok_py, py_errs)
                self.assertTrue(ok_rs, rs_errs)
                self.assertEqual(exported["usage_head"]["usage_count"], 2)

    def test_restart_with_wrong_signing_key_fails_closed(self):
        signing_key, wrong_key, policy_key, now = b"k" * 32, b"x" * 32, b"p" * 32, 1_700_000_000
        with tempfile.TemporaryDirectory() as tmp:
            db_path = os.path.join(tmp, "wrong_key.sqlite")
            with VerboundKernel(
                _v05_policy(),
                _v05_state(),
                db_path=db_path,
                signing_key=signing_key,
                policy_authority_key=policy_key,
                budget_clock_fn=lambda: float(now),
            ) as k1:
                _register_handlers(k1)
                k1.budgets.set_irreversible_stock(
                    IrreversibleStockPolicy(max_irreversible_calls=5, max_irreversible_amount=Decimal("500")),
                )

            with VerboundKernel(
                _v05_policy(),
                _v05_state(),
                db_path=db_path,
                signing_key=wrong_key,
                policy_authority_key=policy_key,
                budget_clock_fn=lambda: float(now + 10),
            ) as k2:
                _register_handlers(k2)
                errs = k2.budgets.check_irreversible_stock(Decimal("10"))
                self.assertTrue(any("seal_mac mismatch" in e for e in errs), errs)
                approver = k2.register_principal("approver-1")
                cap = k2.verifier.issue_capability(
                    holder="agent-1",
                    actions=["wire_settlement"],
                    resources=["treasury"],
                    recipients=["vendor_a"],
                    max_amount="500",
                    single_use=False,
                )
                with self.assertRaises(ExecutionRejected):
                    _exec_wire(k2, approver, cap, "10")

    def test_deleted_or_tampered_persisted_policy_fails_closed(self):
        alice = HumanAuthoritySigner.from_seed_bytes("human-cfo-alice", bytes([0x11] * 32))
        rogue = HumanAuthoritySigner.from_seed_bytes("rogue-signer", bytes([0x99] * 32))
        signing_key, policy_key, now = b"k" * 32, b"p" * 32, 1_700_000_000

        # 1. Deleting stock_policy_state even before any usage fails closed because sealed usage_head exists.
        with tempfile.TemporaryDirectory() as tmp:
            db_path = os.path.join(tmp, "del_policy.sqlite")
            with VerboundKernel(
                _v05_policy(), _v05_state(), db_path=db_path,
                signing_key=signing_key, policy_authority_key=policy_key,
            ) as k1:
                k1.budgets.set_irreversible_stock(
                    IrreversibleStockPolicy(max_irreversible_calls=1, max_irreversible_amount=Decimal("200")),
                    trusted_authorities={alice.authority_id: alice.public_key_hex},
                )
            conn = sqlite3.connect(db_path)
            try:
                conn.execute("DELETE FROM stock_policy_state")
                conn.commit()
            finally:
                conn.close()
            with VerboundKernel(
                _v05_policy(), _v05_state(), db_path=db_path,
                signing_key=signing_key, policy_authority_key=policy_key,
            ) as k2:
                errs = k2.budgets.check_irreversible_stock(Decimal("10"))
                self.assertTrue(any("stock_policy_state is missing" in e for e in errs), errs)

        # 2. Tampering with max_irreversible_calls or trusted_authorities_json fails closed in Python & Rust.
        with tempfile.TemporaryDirectory() as tmp:
            db_path = os.path.join(tmp, "tamper_policy.sqlite")
            with VerboundKernel(
                _v05_policy(), _v05_state(), db_path=db_path,
                signing_key=signing_key, policy_authority_key=policy_key,
            ) as k1:
                k1.budgets.set_irreversible_stock(
                    IrreversibleStockPolicy(max_irreversible_calls=1, max_irreversible_amount=Decimal("200")),
                    trusted_authorities={alice.authority_id: alice.public_key_hex},
                )
            conn = sqlite3.connect(db_path)
            try:
                conn.execute(
                    "UPDATE stock_policy_state SET max_irreversible_calls = 999, trusted_authorities_json = ?",
                    (json.dumps({rogue.authority_id: rogue.public_key_hex}),),
                )
                conn.commit()
            finally:
                conn.close()
            with VerboundKernel(
                _v05_policy(), _v05_state(), db_path=db_path,
                signing_key=signing_key, policy_authority_key=policy_key,
            ) as k2:
                errs = k2.budgets.check_irreversible_stock(Decimal("10"))
                self.assertTrue(errs)
                exported = k2.budgets.export_stock_state(proposed_calls=1, proposed_amount=Decimal("10"))
                ok_rs, rs_errs = verify_stock_with_rust(exported)
                self.assertFalse(ok_rs)
                self.assertTrue(rs_errs)

    def test_replenishment_rejected_when_usage_chain_tampered(self):
        alice = HumanAuthoritySigner.from_seed_bytes("human-cfo-alice", bytes([0x11] * 32))
        signing_key, policy_key, now = b"k" * 32, b"p" * 32, 1_700_000_000

        with tempfile.TemporaryDirectory() as tmp:
            db_path = os.path.join(tmp, "tamper_before_repl.sqlite")
            with VerboundKernel(
                _v05_policy(), _v05_state(), db_path=db_path,
                signing_key=signing_key, policy_authority_key=policy_key,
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
                _exec_wire(k1, approver, cap, "200")

            conn = sqlite3.connect(db_path)
            try:
                conn.execute("DELETE FROM irreversible_usage")
                conn.commit()
            finally:
                conn.close()

            with VerboundKernel(
                _v05_policy(), _v05_state(), db_path=db_path,
                signing_key=signing_key, policy_authority_key=policy_key,
                budget_clock_fn=lambda: float(now + 10),
            ) as k2:
                repl = alice.sign_replenishment(
                    seq=0,
                    prev_hash=GENESIS_HASH,
                    add_calls=1,
                    add_amount="200",
                    reason="replenishment on tampered chain",
                    issued_at=now,
                    ttl_seconds=3600,
                )
                with self.assertRaises(InvariantViolation):
                    k2.apply_stock_replenishment(repl, now=now + 10)

    def test_backward_compatible_when_no_stock_policy_or_usage_configured(self):
        signing_key, policy_key = b"k" * 32, b"p" * 32
        with tempfile.TemporaryDirectory() as tmp:
            db_path = os.path.join(tmp, "no_stock.sqlite")
            with VerboundKernel(
                _v05_policy(), _v05_state(), db_path=db_path,
                signing_key=signing_key, policy_authority_key=policy_key,
            ) as k1:
                _register_handlers(k1)
                approver = k1.register_principal("approver-1")
                cap = k1.verifier.issue_capability(
                    holder="agent-1",
                    actions=["wire_settlement"],
                    resources=["treasury"],
                    recipients=["vendor_a"],
                    max_amount="500",
                    single_use=False,
                )
                _exec_wire(k1, approver, cap, "50")
                _exec_wire(k1, approver, cap, "50")

            with VerboundKernel(
                _v05_policy(), _v05_state(), db_path=db_path,
                signing_key=signing_key, policy_authority_key=policy_key,
            ) as k2:
                _register_handlers(k2)
                self.assertEqual(k2.budgets.check_irreversible_stock(Decimal("50")), [])
                approver = k2.register_principal("approver-1")
                cap = k2.verifier.issue_capability(
                    holder="agent-1",
                    actions=["wire_settlement"],
                    resources=["treasury"],
                    recipients=["vendor_a"],
                    max_amount="500",
                    single_use=False,
                )
                _exec_wire(k2, approver, cap, "50")

    def test_expiry_semantics_preserved(self):
        alice = HumanAuthoritySigner.from_seed_bytes("human-cfo-alice", bytes([0x11] * 32))
        now = 1_700_000_000
        expired_repl = alice.sign_replenishment(
            seq=0,
            prev_hash=GENESIS_HASH,
            add_calls=1,
            add_amount="100",
            reason="short-lived",
            issued_at=now,
            ttl_seconds=60,
        )
        # verify_stock_ledger skips expiry when check_expiry_at is omitted, enforces when supplied.
        ok_no_exp, errs1 = verify_stock_ledger(
            initial_max_calls=0,
            initial_max_amount=Decimal("0"),
            usage_records=[],
            replenishments=[expired_repl],
            trusted_authorities={alice.authority_id: alice.public_key_hex},
            proposed_calls=1,
            proposed_amount=Decimal("50"),
            check_expiry_at=None,
        )
        self.assertTrue(ok_no_exp, errs1)
        ok_with_exp, _ = verify_stock_ledger(
            initial_max_calls=0,
            initial_max_amount=Decimal("0"),
            usage_records=[],
            replenishments=[expired_repl],
            trusted_authorities={alice.authority_id: alice.public_key_hex},
            proposed_calls=1,
            proposed_amount=Decimal("50"),
            check_expiry_at=now + 61,
        )
        self.assertFalse(ok_with_exp)

        # apply_stock_replenishment checks expiry against current clock when now is omitted.
        with VerboundKernel(
            _v05_policy(), _v05_state(), budget_clock_fn=lambda: float(now + 61)
        ) as k:
            k.budgets.set_irreversible_stock(
                IrreversibleStockPolicy(max_irreversible_calls=0, max_irreversible_amount=Decimal("0")),
                trusted_authorities={alice.authority_id: alice.public_key_hex},
            )
            with self.assertRaises(InvariantViolation):
                k.apply_stock_replenishment(expired_repl)


class TestV05MCPPathAndParityVectors(unittest.TestCase):
    """MCP path across restart, signed replenishment, and SQL tamper; plus parity vectors."""

    def test_mcp_path_restart_without_reapply_replenishment_and_usage_tamper(self):
        alice = HumanAuthoritySigner.from_seed_bytes("human-cfo-alice", bytes([0x11] * 32))
        signing_key, policy_key = b"m" * 32, b"q" * 32
        clock = [1_700_000_000.0]

        mcp_policy = Policy(
            allowed_actions=frozenset({"send_wire"}),
            resource_allowlist=frozenset({"treasury"}),
            recipient_allowlist=frozenset({"vendor_a"}),
            amount_min=Decimal("1"),
            amount_max=Decimal("1000"),
            amount_actions=frozenset({"send_wire"}),
            privileged_args=frozenset({"resource", "recipient", "amount"}),
        )

        with tempfile.TemporaryDirectory() as tmp:
            db_path = os.path.join(tmp, "mcp_v05.sqlite")

            # Session 1: configure stock policy (1 call, $200) and execute 1 MCP irreversible wire.
            with MCPUpstreamClient([sys.executable, "-m", "verbound_kernel.mcp_proxy", "--mock-server"]) as upstream1:
                with VerboundKernel(
                    mcp_policy,
                    WorldState(accounts={"treasury": "10000", "vendor_a": "0"}),
                    db_path=db_path,
                    signing_key=signing_key,
                    policy_authority_key=policy_key,
                    budget_clock_fn=lambda: clock[0],
                ) as k1:
                    k1.budgets.set_irreversible_stock(
                        IrreversibleStockPolicy(max_irreversible_calls=1, max_irreversible_amount=Decimal("200")),
                        trusted_authorities={alice.authority_id: alice.public_key_hex},
                    )
                    proxy1 = MCPProxyServer(
                        upstream1, k1, tool_effects={"send_wire": EffectClass.IRREVERSIBLE}
                    )
                    approver1 = k1.register_principal("approver-1")
                    cap1 = _cap_to_dict(
                        k1.verifier.issue_capability(
                            holder="agent-1",
                            actions=["send_wire"],
                            resources=["treasury"],
                            recipients=["vendor_a"],
                            max_amount="500",
                            single_use=False,
                        )
                    )
                    wire_args1 = {
                        "resource": k1.provenance.mint_trusted("treasury", "op").to_dict(),
                        "recipient": k1.provenance.mint_trusted("vendor_a", "op").to_dict(),
                        "amount": k1.provenance.mint_trusted("150", "op").to_dict(),
                    }
                    apr1 = k1.approve_irreversible(
                        approver1, "send_wire", {"resource": "treasury", "recipient": "vendor_a", "amount": "150"}
                    )
                    r1 = proxy1.handle({
                        "jsonrpc": "2.0", "id": 1, "method": "tools/call",
                        "params": {
                            "name": "send_wire",
                            "arguments": wire_args1,
                            "_verbound": {"agent_id": "agent-1", "capability": cap1, "approval": _apr_to_dict(apr1)},
                        },
                    })
                    self.assertNotIn("error", r1, r1)
                    self.assertEqual(r1["result"]["structuredContent"]["upstream_wire_calls"], 1)

            # Session 2: restart WITHOUT calling set_irreversible_stock!
            clock[0] += 120.0
            with MCPUpstreamClient([sys.executable, "-m", "verbound_kernel.mcp_proxy", "--mock-server"]) as upstream2:
                with VerboundKernel(
                    mcp_policy,
                    WorldState(accounts={"treasury": "9850", "vendor_a": "150"}),
                    db_path=db_path,
                    signing_key=signing_key,
                    policy_authority_key=policy_key,
                    budget_clock_fn=lambda: clock[0],
                ) as k2:
                    proxy2 = MCPProxyServer(
                        upstream2, k2, tool_effects={"send_wire": EffectClass.IRREVERSIBLE}
                    )
                    approver2 = k2.register_principal("approver-1")
                    cap2 = _cap_to_dict(
                        k2.verifier.issue_capability(
                            holder="agent-1",
                            actions=["send_wire"],
                            resources=["treasury"],
                            recipients=["vendor_a"],
                            max_amount="500",
                            single_use=False,
                        )
                    )
                    wire_args2 = {
                        "resource": k2.provenance.mint_trusted("treasury", "op").to_dict(),
                        "recipient": k2.provenance.mint_trusted("vendor_a", "op").to_dict(),
                        "amount": k2.provenance.mint_trusted("100", "op").to_dict(),
                    }
                    apr2 = k2.approve_irreversible(
                        approver2, "send_wire", {"resource": "treasury", "recipient": "vendor_a", "amount": "100"}
                    )
                    r_blocked = proxy2.handle({
                        "jsonrpc": "2.0", "id": 2, "method": "tools/call",
                        "params": {
                            "name": "send_wire",
                            "arguments": wire_args2,
                            "_verbound": {"agent_id": "agent-1", "capability": cap2, "approval": _apr_to_dict(apr2)},
                        },
                    })
                    self.assertIn("error", r_blocked)
                    self.assertEqual(r_blocked["error"]["code"], -32001)

                    # Apply signed replenishment using persisted pinned authority.
                    next_seq, prev_hash = k2.budgets.stock_head()
                    repl = alice.sign_replenishment(
                        seq=next_seq,
                        prev_hash=prev_hash,
                        add_calls=1,
                        add_amount="200",
                        reason="MCP post-restart replenishment",
                        issued_at=int(clock[0]),
                        ttl_seconds=3600,
                    )
                    k2.apply_stock_replenishment(repl, now=int(clock[0]))

                    apr3 = k2.approve_irreversible(
                        approver2, "send_wire", {"resource": "treasury", "recipient": "vendor_a", "amount": "100"}
                    )
                    r_ok = proxy2.handle({
                        "jsonrpc": "2.0", "id": 3, "method": "tools/call",
                        "params": {
                            "name": "send_wire",
                            "arguments": wire_args2,
                            "_verbound": {"agent_id": "agent-1", "capability": cap2, "approval": _apr_to_dict(apr3)},
                        },
                    })
                    self.assertNotIn("error", r_ok, r_ok)
                    self.assertEqual(r_ok["result"]["structuredContent"]["upstream_wire_calls"], 1)

                    # Now delete a usage row directly in SQLite and confirm MCP path fails closed.
                    k2.ledger._conn.execute("DELETE FROM irreversible_usage WHERE seq = 0")
                    k2.ledger._conn.commit()
                    apr4 = k2.approve_irreversible(
                        approver2, "send_wire", {"resource": "treasury", "recipient": "vendor_a", "amount": "100"}
                    )
                    r_tamper = proxy2.handle({
                        "jsonrpc": "2.0", "id": 4, "method": "tools/call",
                        "params": {
                            "name": "send_wire",
                            "arguments": wire_args2,
                            "_verbound": {"agent_id": "agent-1", "capability": cap2, "approval": _apr_to_dict(apr4)},
                        },
                    })
                    self.assertIn("error", r_tamper)
                    self.assertEqual(r_tamper["error"]["code"], -32001)

    def test_committed_stock_parity_vectors_match_python_and_rust(self):
        vec_path = Path(__file__).resolve().parent.parent / "tcb-rs" / "tests" / "stock_parity_vectors.json"
        vectors = json.loads(vec_path.read_text(encoding="utf-8"))
        self.assertGreaterEqual(len(vectors), 28)
        for v in vectors:
            req = v["request"]
            ok_py, py_errs = verify_stock_ledger(
                initial_max_calls=req.get("initial_max_calls"),
                initial_max_amount=req.get("initial_max_amount"),
                scope=req.get("scope", "global"),
                usage_records=req.get("usage_records", []),
                replenishments=req.get("replenishments", []),
                trusted_authorities=req.get("trusted_authorities", {}),
                proposed_calls=req.get("proposed_calls", 0),
                proposed_amount=req.get("proposed_amount", "0"),
                check_expiry_at=req.get("check_expiry_at"),
                usage_head=req.get("usage_head"),
                usage_seal_key_hex=req.get("usage_seal_key_hex"),
                require_usage_chain=bool(req.get("require_usage_chain", False)),
                stock_policy=req.get("stock_policy"),
            )
            ok_rs, rs_errs = verify_stock_with_rust(req)