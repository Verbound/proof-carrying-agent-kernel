"""Prototype Verbound CLI (verbound wrap and verbound verify-cert).

Thin prototype stdio MCP wrapper over verbound_kernel.mcp_proxy and
verbound_kernel.certificates. `verbound wrap` uses the built-in demo policy
and requires Verbound metadata (`_verbound.agent_id` and `_verbound.capability`)
on `tools/call` requests:

  # Wrap a child stdio JSON-RPC 2.0 MCP server process (built-in demo policy):
  python3 -m verbound_kernel wrap -- <child_mcp_command ...>

  # Wrap the built-in mock MCP server for local smoke testing:
  python3 -m verbound_kernel wrap --mock-upstream

  # Verify a portable Ed25519 action certificate (Python or Rust tcb-rs):
  python3 -m verbound_kernel verify-cert --cert cert.json --pubkey-hex <hex>
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Sequence

from .certificates import verify_certificate_with_rust, verify_ed25519_certificate
from .mcp_proxy import MCPProxyServer, MCPUpstreamClient, _default_mcp_kernel


def _cmd_wrap(args: argparse.Namespace) -> int:
    child_cmd = list(args.child_cmd or [])
    if child_cmd and child_cmd[0] == "--":
        child_cmd = child_cmd[1:]

    if args.mock_upstream:
        if child_cmd:
            sys.stderr.write("verbound wrap: specify either --mock-upstream or -- <child_cmd>, not both\n")
            return 2
        child_cmd = [sys.executable, "-m", "verbound_kernel.mcp_proxy", "--mock-server"]
    elif not child_cmd:
        sys.stderr.write("verbound wrap: missing child command (use `-- <cmd ...>` or `--mock-upstream`)\n")
        return 2

    upstream = MCPUpstreamClient(child_cmd)
    kernel = _default_mcp_kernel(db_path=args.db)
    proxy = MCPProxyServer(
        upstream,
        kernel,
        control_token=args.control_token,
    )
    try:
        proxy.serve_stdio()
    finally:
        proxy.close()
    return 0


def _load_json(path_str: str) -> object:
    if path_str == "-":
        return json.loads(sys.stdin.read())
    return json.loads(Path(path_str).read_text(encoding="utf-8"))


def _cmd_verify_cert(args: argparse.Namespace) -> int:
    cert = _load_json(args.cert)
    if not isinstance(cert, dict):
        sys.stdout.write(json.dumps({"ok": False, "errors": ["certificate must be a JSON object"]}) + "\n")
        return 2

    trusted_issuers = None
    if args.trusted_issuers:
        raw_ti = _load_json(args.trusted_issuers)
        if not isinstance(raw_ti, dict):
            sys.stdout.write(json.dumps({"ok": False, "errors": ["trusted_issuers must be a JSON object"]}) + "\n")
            return 2
        trusted_issuers = {str(k): str(v) for k, v in raw_ti.items()}

    proof = _load_json(args.proof) if args.proof else None
    anchors = _load_json(args.policy_anchors) if args.policy_anchors else None
    authority_key = bytes.fromhex(args.authority_key_hex) if args.authority_key_hex else None

    if args.rust_bin:
        ok, errs = verify_certificate_with_rust(
            cert,
            tcb_binary=args.rust_bin,
            expected_pubkey_hex=args.pubkey_hex,
            trusted_issuers=trusted_issuers,
            now=args.now,
            proof=proof,  # type: ignore[arg-type]
            policy_anchors=anchors,  # type: ignore[arg-type]
            authority_key=authority_key,
        )
    else:
        ok, errs = verify_ed25519_certificate(
            cert,
            expected_pubkey_hex=args.pubkey_hex,
            trusted_issuers=trusted_issuers,
            now=args.now,
            proof=proof,  # type: ignore[arg-type]
            policy_anchors=anchors,  # type: ignore[arg-type]
            authority_key=authority_key,
        )

    sys.stdout.write(json.dumps({"ok": ok, "errors": errs}) + "\n")
    return 0 if ok else 1


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="verbound",
        description="Verbound Proof-Carrying Agent Kernel CLI (v0.3 prototype)",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_wrap = sub.add_parser(
        "wrap",
        help="Prototype stdio MCP wrapper using the built-in demo policy (requires _verbound metadata on tools/call)",
    )
    p_wrap.add_argument("--db", default=":memory:", help="SQLite WAL path (default: :memory:)")
    p_wrap.add_argument("--control-token", default=None, help="Operator control token for verbound/* RPCs")
    p_wrap.add_argument("--mock-upstream", action="store_true", help="Wrap built-in mock MCP tool server")
    p_wrap.add_argument("child_cmd", nargs=argparse.REMAINDER, help="Child MCP server command after --")
    p_wrap.set_defaults(func=_cmd_wrap)

    p_vc = sub.add_parser(
        "verify-cert",
        help="Verify a portable Ed25519 action certificate offline (requires --pubkey-hex or non-empty --trusted-issuers)",
    )
    p_vc.add_argument("--cert", required=True, help="Path to certificate JSON (or - for stdin)")
    p_vc.add_argument(
        "--pubkey-hex",
        default=None,
        help="Expected 32-byte issuer Ed25519 public key (hex); required unless --trusted-issuers is supplied",
    )
    p_vc.add_argument(
        "--trusted-issuers",
        default=None,
        help="Path to non-empty JSON map {issuer_id: pubkey_hex}; required unless --pubkey-hex is supplied",
    )
    p_vc.add_argument("--proof", default=None, help="Optional path to ActionProof JSON to cross-check")
    p_vc.add_argument("--policy-anchors", default=None, help="Optional path to PolicyAnchorChain JSON array")
    p_vc.add_argument("--authority-key-hex", default=None, help="Optional hex authority key for anchor HMACs")
    p_vc.add_argument(
        "--now",
        type=int,
        default=None,
        help="Unix timestamp for expiry/not-before checks (defaults to current Unix time when omitted)",
    )
    p_vc.add_argument("--rust-bin", default=None, help="Path to compiled verbound-tcb binary for Rust verification")
    p_vc.set_defaults(func=_cmd_verify_cert)

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(list(argv) if argv is not None else None)
    return int(args.func(args))


if __name__ == "__main__":
    raise SystemExit(main())
