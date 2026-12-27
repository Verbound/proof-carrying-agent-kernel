#!/usr/bin/env python3
"""Verbound v0.6 — Rough Local Overhead Measurement Harness.

Measures local single-machine latency for:
- Python VerboundKernel prove()+execute() (:memory: and SQLite WAL)
- Direct stdio MCP tools/call vs MCPProxyServer (:memory: and SQLite WAL)
- Rust verbound-tcb CLI (single request spawn + batch parity/cert/stock vectors)
- Lean verbound-decide-lean CLI (single request spawn + 34-vector Layer 1 batch)

Framing note:
These are ROUGH LOCAL MEASUREMENTS on a single developer machine, NOT production
latency benchmarks or SLAs.
"""
from __future__ import annotations

import json
import os
import statistics
import subprocess
import sys
import tempfile
import time
from decimal import Decimal
from pathlib import Path
from typing import Any

REPO = Path(__file__).resolve().parent.parent
if str(REPO) not in sys.path:
    sys.path.insert(0, str(REPO))

from verbound_kernel import ActionRequest, EffectClass
from verbound_kernel.mcp_proxy import MCPProxyClient, MCPUpstreamClient, _default_mcp_kernel
from verbound_kernel.test_lean_differential import _translate_parity_request_to_lean

TCB_BIN = REPO / "tcb-rs" / "target" / "release" / "verbound-tcb"
LEAN_BIN = REPO / "spec-lean" / ".lake" / "build" / "bin" / "verbound-decide-lean"


def stats_ms(samples_s: list[float]) -> dict[str, Any]:
    ms = sorted(s * 1000.0 for s in samples_s)
    n = len(ms)
    return {
        "n": n,
        "median_ms": round(statistics.median(ms), 3),
        "p95_ms": round(ms[int(0.95 * (n - 1))], 3),
        "mean_ms": round(statistics.mean(ms), 3),
    }


def bench_python_kernel(db_path: str, n: int = 100) -> dict[str, Any]:
    with _default_mcp_kernel(db_path=db_path) as k:
        k.register_handler(
            "send_wire",
            lambda st, args: {"ok": True, "amt": str(args["amount"])},
            effect_class=EffectClass.COMPENSATABLE,
            compensator=lambda st, args, res: None,
        )
        cap = k.verifier.issue_capability(
            holder="agent-1",
            actions=frozenset({"send_wire"}),
            resources=frozenset({"treasury"}),
            recipients=frozenset({"vendor_a"}),
            max_amount=Decimal("1000"),
            single_use=False,
        )
        trusted_rec = k.provenance.mint_trusted("vendor_a", origin="bench")
        trusted_res = k.provenance.mint_trusted("treasury", origin="bench")
        trusted_amt = k.provenance.mint_trusted(Decimal("1"), origin="bench")
        samples = []
        for _ in range(n):
            t0 = time.perf_counter()
            req = ActionRequest(
                action="send_wire",
                agent_id="agent-1",
                capability=cap,
                args={"resource": trusted_res, "recipient": trusted_rec, "amount": trusted_amt},
                resource=trusted_res,
                recipient=trusted_rec,
                amount=trusted_amt,
            )
            proof = k.prove(req)
            k.execute(proof)
            samples.append(time.perf_counter() - t0)
        return stats_ms(samples)


def bench_mcp_direct(n: int = 60) -> dict[str, Any]:
    cmd = [sys.executable, "-m", "verbound_kernel.mcp_proxy", "--mock-server"]
    old_pp = os.environ.get("PYTHONPATH")
    os.environ["PYTHONPATH"] = str(REPO)
    try:
        with MCPUpstreamClient(cmd) as up:
            up.request("initialize", {"protocolVersion": "2024-11-05"})
            for _ in range(5):
                r = up.call_tool("query_balance", {"resource": "treasury"})
                assert not r.get("isError"), r
            samples = []
            for _ in range(n):
                t0 = time.perf_counter()
                resp = up.call_tool("query_balance", {"resource": "treasury"})
                assert not resp.get("isError"), resp
                samples.append(time.perf_counter() - t0)
        return stats_ms(samples)
    finally:
        if old_pp is None:
            os.environ.pop("PYTHONPATH", None)
        else:
            os.environ["PYTHONPATH"] = old_pp


def bench_mcp_proxy(db_path: str, n: int = 60) -> dict[str, Any]:
    old_pp = os.environ.get("PYTHONPATH")
    os.environ["PYTHONPATH"] = str(REPO)
    token = "bench-control-token"
    try:
        with MCPProxyClient(
            upstream_cmd=[sys.executable, "-m", "verbound_kernel.mcp_proxy", "--mock-server"],
            db_path=db_path,
            control_token=token,
        ) as proxy:
            proxy.request("initialize", {"protocolVersion": "2024-11-05"})
            cap = proxy.request(
                "verbound/issue_capability",
                {
                    "control_token": token,
                    "holder": "agent-1",
                    "actions": ["query_balance"],
                    "resources": ["treasury"],
                    "recipients": ["vendor_a"],
                    "single_use": False,
                },
            )["result"]["capability"]
            res_env = proxy.request(
                "verbound/mint_trusted",
                {"control_token": token, "value": "treasury", "origin": "bench"},
            )["result"]["tracked"]
            params = {
                "name": "query_balance",
                "arguments": {"resource": res_env},
                "_verbound": {"agent_id": "agent-1", "capability": cap},
            }
            for _ in range(5):
                r = proxy.request("tools/call", params)
                assert "error" not in r, r
            samples = []
            for _ in range(n):
                t0 = time.perf_counter()
                resp = proxy.request("tools/call", params)
                assert "error" not in resp, resp
                samples.append(time.perf_counter() - t0)
        return stats_ms(samples)
    finally:
        if old_pp is None:
            os.environ.pop("PYTHONPATH", None)
        else:
            os.environ["PYTHONPATH"] = old_pp


def _bench_cli(binary: Path, payload: bytes, n: int = 20) -> dict[str, Any]:
    for _ in range(3):
        subprocess.run([str(binary)], input=payload, capture_output=True)
    samples = []
    for _ in range(n):
        t0 = time.perf_counter()
        proc = subprocess.run([str(binary)], input=payload, capture_output=True)
        assert proc.returncode in (0, 1, 2), proc.stderr.decode()
        json.loads(proc.stdout.decode("utf-8"))
        samples.append(time.perf_counter() - t0)
    return stats_ms(samples)


def run_measurements(n_kernel: int = 100, n_mcp: int = 60, n_cli: int = 20) -> dict[str, Any]:
    parity = json.loads((REPO / "tcb-rs" / "tests" / "parity_vectors.json").read_text(encoding="utf-8"))
    certs = json.loads((REPO / "tcb-rs" / "tests" / "cert_parity_vectors.json").read_text(encoding="utf-8"))
    stock = json.loads((REPO / "tcb-rs" / "tests" / "stock_parity_vectors.json").read_text(encoding="utf-8"))

    l1_ops = {"verify_capability_chain", "verify_proof", "verify_policy_lineage"}
    l1_reqs = [_translate_parity_request_to_lean(v["request"]) for v in parity["vectors"] if v["request"]["op"] in l1_ops]

    with tempfile.TemporaryDirectory() as tmp:
        out: dict[str, Any] = {
            "note": "Rough local single-machine measurements only; not production latency.",
            "python_kernel_memory": bench_python_kernel(":memory:", n=n_kernel),
            "python_kernel_sqlite_wal": bench_python_kernel(os.path.join(tmp, "k.sqlite"), n=n_kernel),
            "mcp_stdio_direct": bench_mcp_direct(n=n_mcp),
            "mcp_stdio_proxy_memory": bench_mcp_proxy(":memory:", n=n_mcp),
            "mcp_stdio_proxy_sqlite_wal": bench_mcp_proxy(os.path.join(tmp, "m.sqlite"), n=n_mcp),
        }
        if TCB_BIN.exists():
            single_tcb = _bench_cli(TCB_BIN, json.dumps(parity["vectors"][0]["request"]).encode(), n=n_cli)
            batch_parity = _bench_cli(TCB_BIN, json.dumps([v["request"] for v in parity["vectors"]]).encode(), n=n_cli)
            cert_list = certs if isinstance(certs, list) else certs["vectors"]
            stock_list = stock if isinstance(stock, list) else stock["vectors"]
            batch_certs = _bench_cli(TCB_BIN, json.dumps([v["request"] for v in cert_list]).encode(), n=n_cli)
            batch_stock = _bench_cli(TCB_BIN, json.dumps([v["request"] for v in stock_list]).encode(), n=n_cli)
            out["rust_tcb_single_spawn"] = single_tcb
            out["rust_tcb_parity_batch_41"] = batch_parity
            out["rust_tcb_cert_batch_17"] = batch_certs
            out["rust_tcb_stock_batch_28"] = batch_stock
        if LEAN_BIN.exists():
            single_lean = _bench_cli(LEAN_BIN, json.dumps(l1_reqs[0]).encode(), n=n_cli)
            batch_lean = _bench_cli(LEAN_BIN, json.dumps(l1_reqs).encode(), n=n_cli)
            out["lean_decide_single_spawn"] = single_lean
            out["lean_decide_l1_batch_34"] = batch_lean
        return out


if __name__ == "__main__":
    print(json.dumps(run_measurements(), indent=2))
