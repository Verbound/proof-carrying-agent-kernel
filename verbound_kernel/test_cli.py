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


if __name__ == "__main__":
    unittest.main()
