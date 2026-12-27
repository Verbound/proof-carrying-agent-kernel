"""Tests for Verbound v0.6 stdio MCP attack traces and overhead harness."""
from __future__ import annotations

import unittest

from examples.bench_overhead import run_measurements
from examples.mcp_attack_traces import run_all_traces


class TestV06Examples(unittest.TestCase):
    def test_all_five_mcp_attack_traces(self) -> None:
        results = run_all_traces()
        self.assertEqual(len(results), 5)
        self.assertTrue(results[0]["blocked"])
        self.assertTrue(results[1]["amount_widening_blocked"])
        self.assertTrue(results[1]["action_widening_blocked"])
        self.assertTrue(results[1]["valid_attenuated_call_ok"])
        self.assertTrue(results[1]["post_root_revocation_blocked"])
        self.assertTrue(results[2]["session2_post_restart_blocked"])
        self.assertTrue(results[2]["session2_post_ed25519_replenishment_ok"])
        self.assertEqual(results[3]["issue_capability_rejected_code"], -32003)
        self.assertEqual(results[3]["mint_trusted_rejected_code"], -32003)
        self.assertEqual(results[4]["rust_verdicts_valid_then_consumed"], [True, False])
        self.assertEqual(results[4]["lean_verdicts_valid_then_consumed"], [True, False])
        self.assertTrue(results[4]["ed25519_cert_verified_by_rust"])

    def test_overhead_harness_smoke(self) -> None:
        res = run_measurements(n_kernel=5, n_mcp=5, n_cli=3)
        self.assertIn("mcp_stdio_direct", res)
        self.assertIn("mcp_stdio_proxy_sqlite_wal", res)
        self.assertIn("rust_tcb_parity_batch_41", res)
        self.assertIn("lean_decide_l1_batch_34", res)


if __name__ == "__main__":
    unittest.main()
