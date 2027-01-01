"""Tests for the prototype verbound wrap and verbound verify-cert CLI."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from verbound_kernel.test_certificates import build_parity_vectors

REPO_ROOT = Path(__file__).resolve().parent.parent


class TestVerboundCLI(unittest.TestCase):
    def test_wrap_launches_proxy_around_child_mcp_command(self) -> None:
        child = [sys.executable, "-m", "verbound_kernel.mcp_proxy", "--mock-server"]
        proc = subprocess.Popen(
            [sys.executable, "-m", "verbound_kernel", "wrap", "--", *child],
            cwd=str(REPO_ROOT),
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        assert proc.stdin is not None and proc.stdout is not None
        try:
            proc.stdin.write(json.dumps({"jsonrpc": "2.0", "id": 1, "method": "initialize"}) + "\n")
            proc.stdin.flush()
            init_resp = json.loads(proc.stdout.readline())
            self.assertEqual(init_resp["id"], 1)
            self.assertIn("result", init_resp)

            proc.stdin.write(json.dumps({"jsonrpc": "2.0", "id": 2, "method": "tools/list"}) + "\n")
            proc.stdin.flush()
            list_resp = json.loads(proc.stdout.readline())
            tool_names = {t["name"] for t in list_resp["result"]["tools"]}
            self.assertIn("send_wire", tool_names)

            proc.stdin.write(
                json.dumps(
                    {
                        "jsonrpc": "2.0",
                        "id": 3,
                        "method": "tools/call",
                        "params": {
                            "name": "send_wire",
                            "arguments": {"resource": "treasury", "recipient": "vendor_a", "amount": "100"},
                        },
                    }
                ) + "\n"
            )
            proc.stdin.flush()
            call_resp = json.loads(proc.stdout.readline())
            self.assertIn("error", call_resp)
            self.assertEqual(call_resp["error"]["message"], "verbound_rejected")
        finally:
            proc.stdin.close()
            proc.stdout.close()
            if proc.stderr:
                proc.stderr.close()
            proc.wait(timeout=5)
        self.assertEqual(proc.returncode, 0)

    def test_verify_cert_cli_python_and_rust(self) -> None:
        vecs = {v["name"]: v for v in build_parity_vectors()}
        valid_req = vecs["valid_cross_org_certificate"]["request"]
        tampered_req = vecs["reject_tampered_action"]["request"]
        tcb_bin = REPO_ROOT / "tcb-rs" / "target" / "debug" / "verbound-tcb"

        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            cert_ok = td_p / "cert_ok.json"
            cert_bad = td_p / "cert_bad.json"
            trusted = td_p / "trusted.json"
            cert_ok.write_text(json.dumps(valid_req["certificate"]), encoding="utf-8")
            cert_bad.write_text(json.dumps(tampered_req["certificate"]), encoding="utf-8")
            trusted.write_text(json.dumps(valid_req["trusted_issuers"]), encoding="utf-8")

            p_ok = subprocess.run(
                [sys.executable, "-m", "verbound_kernel", "verify-cert", "--cert", str(cert_ok),
                 "--trusted-issuers", str(trusted), "--now", str(valid_req["now"])],
                cwd=str(REPO_ROOT), text=True, capture_output=True, check=False,
            )
            self.assertEqual(p_ok.returncode, 0, p_ok.stdout + p_ok.stderr)
            self.assertTrue(json.loads(p_ok.stdout)["ok"])

            p_bad = subprocess.run(
                [sys.executable, "-m", "verbound_kernel", "verify-cert", "--cert", str(cert_bad),
                 "--trusted-issuers", str(trusted), "--now", str(tampered_req["now"])],
                cwd=str(REPO_ROOT), text=True, capture_output=True, check=False,
            )
            self.assertEqual(p_bad.returncode, 1)
            self.assertFalse(json.loads(p_bad.stdout)["ok"])

            # Unpinned verify-cert MUST fail closed
            p_unpinned = subprocess.run(
                [sys.executable, "-m", "verbound_kernel", "verify-cert", "--cert", str(cert_ok),
                 "--now", str(valid_req["now"])],
                cwd=str(REPO_ROOT), text=True, capture_output=True, check=False,
            )
            self.assertEqual(p_unpinned.returncode, 1)
            unpinned_resp = json.loads(p_unpinned.stdout)
            self.assertFalse(unpinned_resp["ok"])
            self.assertTrue(any("trust anchor" in e for e in unpinned_resp["errors"]))

            # Omitting --now on a historical (expired) cert MUST fail closed using current Unix time
            p_expired = subprocess.run(
                [sys.executable, "-m", "verbound_kernel", "verify-cert", "--cert", str(cert_ok),
                 "--trusted-issuers", str(trusted)],
                cwd=str(REPO_ROOT), text=True, capture_output=True, check=False,
            )
            self.assertEqual(p_expired.returncode, 1)
            expired_resp = json.loads(p_expired.stdout)
            self.assertFalse(expired_resp["ok"])
            self.assertTrue(any("expired" in e for e in expired_resp["errors"]))

            if tcb_bin.exists():
                r_ok = subprocess.run(
                    [sys.executable, "-m", "verbound_kernel", "verify-cert", "--cert", str(cert_ok),
                     "--trusted-issuers", str(trusted), "--now", str(valid_req["now"]),
                     "--rust-bin", str(tcb_bin)],
                    cwd=str(REPO_ROOT), text=True, capture_output=True, check=False,
                )
                self.assertEqual(r_ok.returncode, 0, r_ok.stdout + r_ok.stderr)
                self.assertTrue(json.loads(r_ok.stdout)["ok"])

                r_unpinned = subprocess.run(
                    [sys.executable, "-m", "verbound_kernel", "verify-cert", "--cert", str(cert_ok),
                     "--now", str(valid_req["now"]), "--rust-bin", str(tcb_bin)],
                    cwd=str(REPO_ROOT), text=True, capture_output=True, check=False,
                )
                self.assertEqual(r_unpinned.returncode, 1)
                self.assertFalse(json.loads(r_unpinned.stdout)["ok"])

                r_expired = subprocess.run(
                    [sys.executable, "-m", "verbound_kernel", "verify-cert", "--cert", str(cert_ok),
                     "--trusted-issuers", str(trusted), "--rust-bin", str(tcb_bin)],
                    cwd=str(REPO_ROOT), text=True, capture_output=True, check=False,
                )
                self.assertEqual(r_expired.returncode, 1)
                self.assertFalse(json.loads(r_expired.stdout)["ok"])


    def test_wrap_custom_policy_loads_anchors_and_blocks_agent_replacement(self) -> None:
        import sqlite3
        from decimal import Decimal
        from verbound_kernel.capabilities import Policy

        custom_policy = Policy(
            allowed_actions=frozenset({"query_balance"}),
            resource_allowlist=frozenset({"treasury"}),
            recipient_allowlist=frozenset({"vendor_a"}),
            amount_min=Decimal("1"),
            amount_max=Decimal("50"),
            amount_actions=frozenset({"send_wire"}),
            privileged_args=frozenset({"resource", "recipient", "amount"}),
        )
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            pol_path = td_p / "custom_policy.json"
            db_path = td_p / "wrap.db"
            pol_path.write_text(json.dumps(custom_policy.to_dict()), encoding="utf-8")

            child = [sys.executable, "-m", "verbound_kernel.mcp_proxy", "--mock-server"]
            proc = subprocess.Popen(
                [
                    sys.executable, "-m", "verbound_kernel", "wrap",
                    "--db", str(db_path),
                    "--policy", str(pol_path),
                    "--", *child,
                ],
                cwd=str(REPO_ROOT),
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            assert proc.stdin is not None and proc.stdout is not None
            try:
                # 1. Initialize works
                proc.stdin.write(json.dumps({"jsonrpc": "2.0", "id": 1, "method": "initialize"}) + "\n")
                proc.stdin.flush()
                init_resp = json.loads(proc.stdout.readline())
                self.assertIn("result", init_resp)

                # 2. Wrapped agent cannot replace policy via control RPC
                for mid, method in [(2, "verbound/set_policy"), (3, "verbound/apply_policy_update")]:
                    proc.stdin.write(
                        json.dumps({
                            "jsonrpc": "2.0",
                            "id": mid,
                            "method": method,
                            "params": {"policy": {"allowed_actions": ["send_wire"]}},
                        }) + "\n"
                    )
                    proc.stdin.flush()
                    resp = json.loads(proc.stdout.readline())
                    self.assertIn("error", resp)

                # 3. Wrapped agent cannot bypass policy via tools/call
                proc.stdin.write(
                    json.dumps({
                        "jsonrpc": "2.0",
                        "id": 4,
                        "method": "tools/call",
                        "params": {
                            "name": "send_wire",
                            "arguments": {"resource": "treasury", "recipient": "vendor_a", "amount": "10"},
                        },
                    }) + "\n"
                )
                proc.stdin.flush()
                call_resp = json.loads(proc.stdout.readline())
                self.assertIn("error", call_resp)
                self.assertEqual(call_resp["error"]["message"], "verbound_rejected")
            finally:
                proc.stdin.close()
                proc.stdout.close()
                if proc.stderr:
                    proc.stderr.close()
                proc.wait(timeout=5)
            self.assertEqual(proc.returncode, 0)

            # 4. Initial policy anchor (seq 0) in SQLite WAL records custom_policy.digest()
            conn = sqlite3.connect(str(db_path))
            try:
                rows = conn.execute("SELECT seq, policy_digest FROM policy_anchors ORDER BY seq").fetchall()
            finally:
                conn.close()
            self.assertEqual(len(rows), 1)
            self.assertEqual(rows[0][0], 0)
            self.assertEqual(rows[0][1], custom_policy.digest())

    def test_wrap_custom_policy_fails_closed_on_missing_or_malformed_file(self) -> None:
        child = [sys.executable, "-m", "verbound_kernel.mcp_proxy", "--mock-server"]
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            # Missing file
            p_missing = subprocess.run(
                [sys.executable, "-m", "verbound_kernel", "wrap", "--policy", str(td_p / "nope.json"), "--", *child],
                cwd=str(REPO_ROOT), capture_output=True, text=True, check=False,
            )
            self.assertEqual(p_missing.returncode, 2)
            self.assertIn("failed to load --policy", p_missing.stderr)

            # Malformed cases: invalid JSON, non-object, missing required key, unknown key, wrong type, NaN bound
            bad_cases = [
                ("bad_json.json", "{not json"),
                ("non_obj.json", "[1, 2, 3]"),
                ("missing_key.json", json.dumps({"allowed_actions": ["query_balance"]})),
                ("unknown_key.json", json.dumps({
                    "allowed_actions": ["query_balance"],
                    "resource_allowlist": ["treasury"],
                    "recipient_allowlist": ["vendor_a"],
                    "amount_min": "1",
                    "amount_max": "10",
                    "extra_evil_key": True,
                })),
                ("bad_type.json", json.dumps({
                    "allowed_actions": "query_balance",
                    "resource_allowlist": ["treasury"],
                    "recipient_allowlist": ["vendor_a"],
                    "amount_min": "1",
                    "amount_max": "10",
                })),
                ("nan_bound.json", json.dumps({
                    "allowed_actions": ["query_balance"],
                    "resource_allowlist": ["treasury"],
                    "recipient_allowlist": ["vendor_a"],
                    "amount_min": "NaN",
                    "amount_max": "10",
                })),
            ]
            for fname, body in bad_cases:
                fp = td_p / fname
                fp.write_text(body, encoding="utf-8")
                res = subprocess.run(
                    [sys.executable, "-m", "verbound_kernel", "wrap", "--policy", str(fp), "--", *child],
                    cwd=str(REPO_ROOT), capture_output=True, text=True, check=False,
                )
                self.assertEqual(res.returncode, 2, f"case {fname} did not fail closed: {res.stdout} {res.stderr}")
                self.assertIn("failed to load --policy", res.stderr)

    def test_policy_non_decimal_bounds_raise_type_error(self) -> None:
        import dataclasses
        from decimal import Decimal
        from verbound_kernel.capabilities import Policy

        base = {
            "allowed_actions": frozenset({"send_wire"}),
            "resource_allowlist": frozenset({"treasury"}),
            "recipient_allowlist": frozenset({"vendor_a"}),
            "amount_min": Decimal("1"),
            "amount_max": Decimal("50"),
        }
        policy = Policy(**base)
        for bound in ("amount_min", "amount_max"):
            for value in (5, 5.5, "5", True, False, None):
                with self.subTest(bound=bound, value=value, construction="direct"):
                    with self.assertRaises(TypeError) as direct:
                        Policy(**{**base, bound: value})
                    self.assertEqual(str(direct.exception), "Policy amount bounds must be Decimal instances")
                with self.subTest(bound=bound, value=value, construction="replace"):
                    with self.assertRaises(TypeError) as copied:
                        dataclasses.replace(policy, **{bound: value})
                    self.assertEqual(str(copied.exception), "Policy amount bounds must be Decimal instances")

        decimal_copy = dataclasses.replace(policy, amount_min=Decimal("2"), amount_max=Decimal("40"))
        self.assertEqual((decimal_copy.amount_min, decimal_copy.amount_max), (Decimal("2"), Decimal("40")))
        for value, expected in ((5, Decimal("5")), (5.5, Decimal("5.5")), ("5", Decimal("5"))):
            with self.subTest(converted=value):
                data = policy.to_dict()
                data["amount_min"] = value
                data["amount_max"] = value
                converted = Policy.from_dict(data)
                self.assertIsInstance(converted.amount_min, Decimal)
                self.assertIsInstance(converted.amount_max, Decimal)
                self.assertEqual((converted.amount_min, converted.amount_max), (expected, expected))

    def test_wrap_custom_policy_duplicate_keys_last_occurrence_wins(self) -> None:
        import contextlib
        import sqlite3
        from verbound_kernel.capabilities import Policy
        from verbound_kernel.cli import _load_policy_file

        restricted = {
            "allowed_actions": ["query_balance"],
            "resource_allowlist": ["treasury"],
            "recipient_allowlist": ["vendor_a"],
            "amount_min": "1",
            "amount_max": "10",
        }
        expanded = dict(restricted, allowed_actions=["query_balance", "send_wire"], amount_max="50")
        orders = ((restricted, expanded), (expanded, restricted))
        with tempfile.TemporaryDirectory() as td:
            for i, (first, last) in enumerate(orders):
                with self.subTest(order=i, last_allowed_actions=last["allowed_actions"]):
                    pol_path = Path(td) / f"policy-{i}.json"
                    db_path = Path(td) / f"wrap-{i}.db"
                    text = json.dumps(first)
                    text = (
                        text[:-1]
                        + ', "allowed_actions": ' + json.dumps(last["allowed_actions"])
                        + ', "amount_max": ' + json.dumps(last["amount_max"])
                        + "}"
                    )
                    self.assertEqual(text.count('"allowed_actions"'), 2)
                    self.assertEqual(text.count('"amount_max"'), 2)
                    pol_path.write_text(text, encoding="utf-8")

                    expected = Policy.from_dict(last)
                    earlier = Policy.from_dict(first)
                    loaded = _load_policy_file(str(pol_path))
                    self.assertEqual(loaded, expected)
                    self.assertNotEqual(loaded, earlier)

                    proc = subprocess.run(
                        [
                            sys.executable, "-m", "verbound_kernel", "wrap",
                            "--db", str(db_path), "--policy", str(pol_path), "--mock-upstream",
                        ],
                        cwd=str(REPO_ROOT),
                        input=json.dumps({"jsonrpc": "2.0", "id": 1, "method": "initialize"}) + "\n",
                        text=True, capture_output=True, check=False, timeout=15,
                    )
                    self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
                    with contextlib.closing(sqlite3.connect(db_path)) as conn:
                        rows = conn.execute("SELECT seq, policy_digest FROM policy_anchors").fetchall()
                    self.assertEqual(rows, [(0, expected.digest())])
                    self.assertNotEqual(rows, [(0, earlier.digest())])


if __name__ == "__main__":
    unittest.main()
