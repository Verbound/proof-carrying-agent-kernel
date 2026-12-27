"""Differential tests comparing the compiled Lean 4 Layer 1 decision core
(verbound-decide-lean) against the Rust verifier (tcb-rs) and the Python
reference kernel (verbound_kernel).

Scope note:
- Lean 4 machine-checks the executable Lean functions in
  spec-lean/VerboundSpec/DecisionCore.lean.
- Cryptographic MAC, digest, hash, and signature checks are computed outside
  Lean (trusted crypto boundary) and passed as boolean flags to
  verbound-decide-lean.
- Differential agreement across parity vectors, adversarial edge cases, and
  randomized inputs is testing evidence, NOT a formal proof that the Rust or
  Python implementations match Lean.
"""
from __future__ import annotations

import hashlib
import hmac
import json
import random
import subprocess
import unittest
from decimal import Decimal
from pathlib import Path
from typing import Any

from verbound_kernel.capabilities import Policy, canonical_json, sha256_hex
from verbound_kernel.causal import GENESIS_HASH
from verbound_kernel.test_kernel import (
    _PARITY_PATH,
    _pkey,
    _py_verify_caps,
    _py_verify_policy_lineage,
    _py_verify_proof,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
RUST_BIN = REPO_ROOT / "tcb-rs" / "target" / "release" / "verbound-tcb"
LEAN_BIN = REPO_ROOT / "spec-lean" / ".lake" / "build" / "bin" / "verbound-decide-lean"


def _run_rust_batch(requests: list[dict[str, Any]]) -> list[bool]:
    proc = subprocess.run(
        [str(RUST_BIN)],
        input=json.dumps(requests).encode("utf-8"),
        capture_output=True,
    )
    if proc.returncode not in (0, 1):
        raise RuntimeError(f"verbound-tcb failed (rc={proc.returncode}): {proc.stderr.decode()}")
    out = json.loads(proc.stdout.decode("utf-8"))
    return [bool(item["ok"]) for item in out]


def _run_lean_batch(requests: list[dict[str, Any]]) -> list[bool]:
    proc = subprocess.run(
        [str(LEAN_BIN)],
        input=json.dumps(requests).encode("utf-8"),
        capture_output=True,
        check=True,
    )
    out = json.loads(proc.stdout.decode("utf-8"))
    return [bool(item["ok"]) for item in out]


def _cap_digest(cap: dict[str, Any]) -> str:
    claims = {k: v for k, v in cap.items() if k != "mac"}
    return sha256_hex(canonical_json(claims))


def _cap_mac(secret: bytes, cap: dict[str, Any]) -> str:
    return hmac.new(secret, b"cap:" + _cap_digest(cap).encode(), hashlib.sha256).hexdigest()


def _proof_digest(proof: dict[str, Any]) -> str:
    claims = {k: v for k, v in proof.items() if k != "mac"}
    return sha256_hex(canonical_json(claims))


def _proof_mac(secret: bytes, proof: dict[str, Any]) -> str:
    return hmac.new(secret, b"proof:" + _proof_digest(proof).encode(), hashlib.sha256).hexdigest()


def _anchor_hash(anchor: dict[str, Any]) -> str:
    body = {k: anchor[k] for k in ("seq", "author_id", "policy_digest", "policy", "prev_hash") if k in anchor}
    return sha256_hex(canonical_json(body))


def _anchor_sig(key: bytes, seq: int, h: str) -> str:
    return hmac.new(key, f"policy_anchor:{seq}:{h}".encode(), hashlib.sha256).hexdigest()


def _normalize_policy_for_lean(pol: dict[str, Any]) -> dict[str, Any]:
    return {
        "allowed_actions": list(pol.get("allowed_actions", [])),
        "resource_allowlist": list(pol.get("resource_allowlist", [])),
        "recipient_allowlist": list(pol.get("recipient_allowlist", [])),
        "amount_min": str(pol.get("amount_min", "0")),
        "amount_max": str(pol.get("amount_max", "0")),
        "amount_actions": list(pol.get("amount_actions", [])),
        "privileged_args": list(pol.get("privileged_args", [])),
        "action_privileged_args": list(pol.get("action_privileged_args", [])),
        "require_trusted_provenance": bool(pol.get("require_trusted_provenance", True)),
    }


def _to_lean_cap(cap: dict[str, Any], secret: bytes | None) -> dict[str, Any]:
    if secret is None:
        mac_ok = True
    else:
        mac_str = cap.get("mac")
        mac_ok = isinstance(mac_str, str) and hmac.compare_digest(mac_str, _cap_mac(secret, cap))
    return {
        "token_id": cap["token_id"],
        "parent_token_id": cap.get("parent_token_id"),
        "holder": cap["holder"],
        "actions": list(cap.get("actions", [])),
        "resources": list(cap.get("resources", [])),
        "recipients": list(cap.get("recipients", [])),
        "max_amount": None if cap.get("max_amount") is None else str(cap["max_amount"]),
        "expires_at": cap.get("expires_at"),
        "single_use": bool(cap.get("single_use", False)),
        "mac_valid": mac_ok,
    }


def _translate_parity_request_to_lean(req: dict[str, Any]) -> dict[str, Any]:
    op = req["op"]
    if op == "verify_capability_chain":
        secret = _pkey(req, "verifier_secret")
        return {
            "op": "decide_capability_chain",
            "capabilities": [_to_lean_cap(c, secret) for c in req["capabilities"]],
            "leaf_token_id": req.get("leaf_token_id"),
            "now": int(req.get("now", 0)),
            "revoked": list(req.get("revoked", [])),
            "consumed": list(req.get("consumed", [])),
        }
    if op == "verify_proof":
        secret = _pkey(req, "verifier_secret")
        p = req["proof"]
        if secret is None or not isinstance(p.get("mac"), str):
            proof_mac_ok = False
        else:
            proof_mac_ok = hmac.compare_digest(p["mac"], _proof_mac(secret, p))
        pol_match = ("policy_digest" not in req) or (p.get("policy_digest") == req["policy_digest"])
        sr_match = ("state_root" not in req) or (p.get("state_root") == req["state_root"])
        hh_match = ("history_hash" not in req) or (p.get("history_hash") == req["history_hash"])
        caps_by_id = {c["token_id"]: c for c in req.get("capabilities", [])}
        leaf_cap = caps_by_id.get(p.get("capability_id", ""))
        cap_dig_match = leaf_cap is not None and (_cap_digest(leaf_cap) == p.get("capability_digest"))
        return {
            "op": "decide_action_proof",
            "proof": {
                "action": p["action"],
                "agent_id": p["agent_id"],
                "capability_id": p["capability_id"],
                "proof_mac_valid": proof_mac_ok,
                "policy_digest_match": pol_match,
                "state_root_match": sr_match,
                "history_hash_match": hh_match,
                "cap_digest_match": cap_dig_match,
            },
            "capabilities": [_to_lean_cap(c, secret) for c in req.get("capabilities", [])],
            "now": int(req.get("now", 0)),
            "revoked": list(req.get("revoked", [])),
            "consumed": list(req.get("consumed", [])),
        }
    if op == "verify_policy_lineage":
        key = _pkey(req, "authority_key")
        prev = GENESIS_HASH
        lean_anchors = []
        for i, anc in enumerate(req["anchors"]):
            seq_ok = anc.get("seq") == i
            prev_ok = anc.get("prev_hash") == prev
            pol_obj = Policy.from_dict(anc["policy"])
            pol_dig_ok = anc.get("policy_digest") == pol_obj.digest()
            computed_h = _anchor_hash(anc)
            hash_ok = pol_dig_ok and (anc.get("anchor_hash") == computed_h)
            if key is None or not isinstance(anc.get("signature"), str):
                sig_ok = False
            else:
                expected_sig = _anchor_sig(key, int(anc.get("seq", -1)), computed_h)
                sig_ok = hmac.compare_digest(anc["signature"], expected_sig)
            lean_anchors.append({
                "policy": _normalize_policy_for_lean(pol_obj.to_dict()),
                "sig_valid": sig_ok,
                "hash_valid": hash_ok,
                "prev_hash_valid": prev_ok,
                "seq_valid": seq_ok,
            })
            prev = anc.get("anchor_hash", "")
        return {
            "op": "decide_policy_lineage",
            "anchors": lean_anchors,
        }
    raise ValueError(f"Unsupported Layer 1 op: {op}")


def _py_verify_layer1(req: dict[str, Any]) -> bool:
    op = req["op"]
    if op == "verify_capability_chain":
        return _py_verify_caps(req)
    if op == "verify_proof":
        return _py_verify_proof(req)
    if op == "verify_policy_lineage":
        return _py_verify_policy_lineage(req)
    raise ValueError(f"Unsupported Layer 1 op: {op}")


def _make_signed_cap(
    secret: bytes,
    token_id: str,
    parent_token_id: str | None,
    holder: str = "agent-1",
    actions: list[str] | None = None,
    resources: list[str] | None = None,
    recipients: list[str] | None = None,
    max_amount: str | None = "100",
    expires_at: int | None = 100,
    single_use: bool = False,
) -> dict[str, Any]:
    cap: dict[str, Any] = {
        "token_id": token_id,
        "parent_token_id": parent_token_id,
        "holder": holder,
        "issuer_agent": "root" if parent_token_id is None else "orch",
        "actions": sorted(actions if actions is not None else ["read_record", "transfer"]),
        "resources": sorted(resources if resources is not None else ["ops", "treasury"]),
        "recipients": sorted(recipients if recipients is not None else ["vendor_a", "vendor_b"]),
        "max_amount": max_amount,
        "expires_at": expires_at,
        "single_use": single_use,
        "state_root": "be1a7962e859a4b272d5cc422ff5da8f24b80991cd7caaeb6ba3ae3c68b9f4c3",
    }
    cap["mac"] = _cap_mac(secret, cap)
    return cap


def _make_signed_anchor(key: bytes, seq: int, prev_hash: str, pol: Policy) -> dict[str, Any]:
    anc: dict[str, Any] = {
        "seq": seq,
        "author_id": "authority",
        "policy_digest": pol.digest(),
        "policy": pol.to_dict(),
        "prev_hash": prev_hash,
    }
    h = _anchor_hash(anc)
    anc["anchor_hash"] = h
    anc["signature"] = _anchor_sig(key, seq, h)
    return anc


class TestLeanDifferentialParity(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        if not RUST_BIN.exists():
            raise unittest.SkipTest(f"Rust verifier not built at {RUST_BIN}")
        if not LEAN_BIN.exists():
            raise unittest.SkipTest(f"Lean decision core not built at {LEAN_BIN}")

    def test_committed_layer1_parity_vectors_lean_rust_python(self) -> None:
        data = json.loads(_PARITY_PATH.read_text(encoding="utf-8"))
        l1_ops = {"verify_capability_chain", "verify_proof", "verify_policy_lineage"}
        vectors = [v for v in data["vectors"] if v["request"]["op"] in l1_ops]
        self.assertEqual(len(vectors), 34)

        rust_reqs = [v["request"] for v in vectors]
        lean_reqs = [_translate_parity_request_to_lean(v["request"]) for v in vectors]

        rust_res = _run_rust_batch(rust_reqs)
        lean_res = _run_lean_batch(lean_reqs)
        py_res = [_py_verify_layer1(v["request"]) for v in vectors]

        for v, r_ok, l_ok, p_ok in zip(vectors, rust_res, lean_res, py_res):
            exp = bool(v["expected_ok"])
            self.assertEqual(
                (l_ok, r_ok, p_ok),
                (exp, exp, exp),
                msg=f"Mismatch on parity vector {v['name']}: lean={l_ok} rust={r_ok} py={p_ok} expected={exp}",
            )

    def test_adversarial_layer1_edge_cases_lean_rust_python(self) -> None:
        secret = bytes.fromhex("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f")
        auth_key = bytes.fromhex("1f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100")
        secret_hex = secret.hex()
        auth_hex = auth_key.hex()

        cases: list[tuple[str, dict[str, Any], bool]] = []

        # 1. Self-cycle
        cyc_self = _make_signed_cap(secret, "c1", "c1")
        cases.append(("cap_self_cycle", {
            "op": "verify_capability_chain", "capabilities": [cyc_self],
            "leaf_token_id": "c1", "now": 10, "revoked": [], "consumed": [],
            "verifier_secret_hex": secret_hex,
        }, False))

        # 2. 2-node cycle
        cyc_a = _make_signed_cap(secret, "ca", "cb")
        cyc_b = _make_signed_cap(secret, "cb", "ca")
        cases.append(("cap_two_cycle", {
            "op": "verify_capability_chain", "capabilities": [cyc_a, cyc_b],
            "leaf_token_id": "ca", "now": 10, "revoked": [], "consumed": [],
            "verifier_secret_hex": secret_hex,
        }, False))

        # 3. Duplicate token IDs
        dup1 = _make_signed_cap(secret, "dup", None)
        dup2 = _make_signed_cap(secret, "dup", None, max_amount="50")
        cases.append(("cap_duplicate_id", {
            "op": "verify_capability_chain", "capabilities": [dup1, dup2],
            "leaf_token_id": "dup", "now": 10, "revoked": [], "consumed": [],
            "verifier_secret_hex": secret_hex,
        }, False))

        # 4. Missing parent
        orphan = _make_signed_cap(secret, "child", "missing_parent")
        cases.append(("cap_missing_parent", {
            "op": "verify_capability_chain", "capabilities": [orphan],
            "leaf_token_id": "child", "now": 10, "revoked": [], "consumed": [],
            "verifier_secret_hex": secret_hex,
        }, False))

        # 5. Exact decimal equality (100.50 <= 100.5)
        r_dec = _make_signed_cap(secret, "r", None, max_amount="100.5")
        c_dec_eq = _make_signed_cap(secret, "c", "r", max_amount="100.50")
        cases.append(("cap_decimal_equal", {
            "op": "verify_capability_chain", "capabilities": [r_dec, c_dec_eq],
            "leaf_token_id": "c", "now": 10, "revoked": [], "consumed": [],
            "verifier_secret_hex": secret_hex,
        }, True))

        # 6. Exact decimal escalation (100.5001 > 100.5)
        c_dec_esc = _make_signed_cap(secret, "c", "r", max_amount="100.5001")
        cases.append(("cap_decimal_escalation", {
            "op": "verify_capability_chain", "capabilities": [r_dec, c_dec_esc],
            "leaf_token_id": "c", "now": 10, "revoked": [], "consumed": [],
            "verifier_secret_hex": secret_hex,
        }, False))

        # 7. Negative child max_amount
        c_neg = _make_signed_cap(secret, "c", "r", max_amount="-0.01")
        cases.append(("cap_negative_child_amount", {
            "op": "verify_capability_chain", "capabilities": [r_dec, c_neg],
            "leaf_token_id": "c", "now": 10, "revoked": [], "consumed": [],
            "verifier_secret_hex": secret_hex,
        }, False))

        # 8. Unbounded child from bounded parent
        c_unb = _make_signed_cap(secret, "c", "r", max_amount=None)
        cases.append(("cap_unbounded_child_from_bounded", {
            "op": "verify_capability_chain", "capabilities": [r_dec, c_unb],
            "leaf_token_id": "c", "now": 10, "revoked": [], "consumed": [],
            "verifier_secret_hex": secret_hex,
        }, False))

        # 9. single_use widening (parent=True -> child=False) rejected
        r_su = _make_signed_cap(secret, "r", None, single_use=True)
        c_mu = _make_signed_cap(secret, "c", "r", single_use=False)
        cases.append(("cap_single_use_widening", {
            "op": "verify_capability_chain", "capabilities": [r_su, c_mu],
            "leaf_token_id": "c", "now": 10, "revoked": [], "consumed": [],
            "verifier_secret_hex": secret_hex,
        }, False))

        # 10. single_use narrowing (parent=False -> child=True) accepted
        r_mu = _make_signed_cap(secret, "r", None, single_use=False)
        c_su = _make_signed_cap(secret, "c", "r", single_use=True)
        cases.append(("cap_single_use_narrowing", {
            "op": "verify_capability_chain", "capabilities": [r_mu, c_su],
            "leaf_token_id": "c", "now": 10, "revoked": [], "consumed": [],
            "verifier_secret_hex": secret_hex,
        }, True))

        # 11. Expiry boundary: now == expires_at valid; now == expires_at + 1 expired
        r_exp = _make_signed_cap(secret, "r", None, expires_at=50)
        cases.append(("cap_expiry_exact_boundary", {
            "op": "verify_capability_chain", "capabilities": [r_exp],
            "leaf_token_id": "r", "now": 50, "revoked": [], "consumed": [],
            "verifier_secret_hex": secret_hex,
        }, True))
        cases.append(("cap_expiry_one_past", {
            "op": "verify_capability_chain", "capabilities": [r_exp],
            "leaf_token_id": "r", "now": 51, "revoked": [], "consumed": [],
            "verifier_secret_hex": secret_hex,
        }, False))

        # 12. Expiry widening (parent=50 -> child=None) rejected
        c_noexp = _make_signed_cap(secret, "c", "r", expires_at=None)
        cases.append(("cap_expiry_widened_to_none", {
            "op": "verify_capability_chain", "capabilities": [r_exp, c_noexp],
            "leaf_token_id": "c", "now": 10, "revoked": [], "consumed": [],
            "verifier_secret_hex": secret_hex,
        }, False))

        # 13. Policy lineage: dropping amount_actions rejected
        p_base = Policy(
            allowed_actions=frozenset({"transfer", "read"}),
            resource_allowlist=frozenset({"treasury", "ops"}),
            recipient_allowlist=frozenset({"vendor_a", "vendor_b"}),
            amount_min=Decimal("0"),
            amount_max=Decimal("100.50"),
            amount_actions=frozenset({"transfer"}),
            privileged_args=frozenset({"recipient", "resource"}),
            action_privileged_args=(("transfer", frozenset({"amount"})),),
            require_trusted_provenance=True,
        )
        p_drop_amt = Policy(
            allowed_actions=frozenset({"transfer"}),
            resource_allowlist=frozenset({"treasury"}),
            recipient_allowlist=frozenset({"vendor_a"}),
            amount_min=Decimal("0"),
            amount_max=Decimal("50"),
            amount_actions=frozenset(),
            privileged_args=frozenset({"recipient", "resource"}),
            action_privileged_args=(("transfer", frozenset({"amount"})),),
            require_trusted_provenance=True,
        )
        a0 = _make_signed_anchor(auth_key, 0, GENESIS_HASH, p_base)
        a1_drop_amt = _make_signed_anchor(auth_key, 1, a0["anchor_hash"], p_drop_amt)
        cases.append(("policy_drop_amount_actions", {
            "op": "verify_policy_lineage",
            "anchors": [a0, a1_drop_amt],
            "authority_key_hex": auth_hex,
        }, False))

        # 14. Policy lineage: dropping action_privileged_args rejected
        p_drop_apa = Policy(
            allowed_actions=frozenset({"transfer"}),
            resource_allowlist=frozenset({"treasury"}),
            recipient_allowlist=frozenset({"vendor_a"}),
            amount_min=Decimal("0"),
            amount_max=Decimal("50"),
            amount_actions=frozenset({"transfer"}),
            privileged_args=frozenset({"recipient", "resource"}),
            action_privileged_args=(),
            require_trusted_provenance=True,
        )
        a1_drop_apa = _make_signed_anchor(auth_key, 1, a0["anchor_hash"], p_drop_apa)
        cases.append(("policy_drop_action_privileged_args", {
            "op": "verify_policy_lineage",
            "anchors": [a0, a1_drop_apa],
            "authority_key_hex": auth_hex,
        }, False))

        # 15. Policy lineage: exact decimal tightening accepted
        p_tight = Policy(
            allowed_actions=frozenset({"transfer"}),
            resource_allowlist=frozenset({"treasury"}),
            recipient_allowlist=frozenset({"vendor_a"}),
            amount_min=Decimal("0.01"),
            amount_max=Decimal("100.499"),
            amount_actions=frozenset({"transfer"}),
            privileged_args=frozenset({"recipient", "resource", "amount"}),
            action_privileged_args=(("transfer", frozenset({"amount"})),),
            require_trusted_provenance=True,
        )
        a1_tight = _make_signed_anchor(auth_key, 1, a0["anchor_hash"], p_tight)
        cases.append(("policy_exact_decimal_tightening", {
            "op": "verify_policy_lineage",
            "anchors": [a0, a1_tight],
            "authority_key_hex": auth_hex,
        }, True))

        # 16. Policy lineage: vacuous refinement (empty live actions via min > max)
        p_vac = Policy(
            allowed_actions=frozenset({"transfer"}),
            resource_allowlist=frozenset({"treasury", "extra_unreached"}),
            recipient_allowlist=frozenset({"vendor_a"}),
            amount_min=Decimal("200"),
            amount_max=Decimal("100"),
            amount_actions=frozenset({"transfer"}),
            privileged_args=frozenset(),
            action_privileged_args=(),
            require_trusted_provenance=False,
        )
        a1_vac = _make_signed_anchor(auth_key, 1, a0["anchor_hash"], p_vac)
        cases.append(("policy_vacuous_empty_interval", {
            "op": "verify_policy_lineage",
            "anchors": [a0, a1_vac],
            "authority_key_hex": auth_hex,
        }, True))

        rust_reqs = [c[1] for c in cases]
        lean_reqs = [_translate_parity_request_to_lean(c[1]) for c in cases]
        rust_res = _run_rust_batch(rust_reqs)
        lean_res = _run_lean_batch(lean_reqs)
        py_res = [_py_verify_layer1(c[1]) for c in cases]

        for (name, _, exp), r_ok, l_ok, p_ok in zip(cases, rust_res, lean_res, py_res):
            self.assertEqual(
                (l_ok, r_ok, p_ok),
                (exp, exp, exp),
                msg=f"Mismatch on adversarial case {name}: lean={l_ok} rust={r_ok} py={p_ok} expected={exp}",
            )

    def test_seeded_randomized_differential_capability_chains_and_policies(self) -> None:
        rng = random.Random(20261227)
        secret = bytes.fromhex("aa" * 32)
        auth_key = bytes.fromhex("bb" * 32)
        secret_hex = secret.hex()
        auth_hex = auth_key.hex()

        all_actions = ["transfer", "read", "audit", "refund"]
        all_resources = ["treasury", "ops", "archive"]
        all_recipients = ["vendor_a", "vendor_b", "vendor_c"]
        all_priv = ["recipient", "resource", "amount"]

        rust_reqs: list[dict[str, Any]] = []
        names: list[str] = []

        # 50 randomized 2-to-4-hop capability chains
        for i in range(50):
            depth = rng.randint(1, 4)
            caps: list[dict[str, Any]] = []
            parent_id: str | None = None
            cur_actions = rng.sample(all_actions, rng.randint(1, len(all_actions)))
            cur_res = rng.sample(all_resources, rng.randint(1, len(all_resources)))
            cur_rec = rng.sample(all_recipients, rng.randint(1, len(all_recipients)))
            cur_amt: str | None = rng.choice([None, "500", "250.50", "100.25"])
            cur_exp: int | None = rng.choice([None, 100, 50])
            cur_su = rng.choice([False, True])
            for hop in range(depth):
                tid = f"cap-{i}-{hop}"
                if hop > 0:
                    # Sometimes attenuate, sometimes inject an escalation
                    if rng.random() < 0.35:
                        cur_actions = rng.sample(all_actions, rng.randint(1, len(all_actions)))
                    else:
                        cur_actions = rng.sample(cur_actions, rng.randint(1, len(cur_actions)))
                    if rng.random() < 0.25:
                        cur_amt = rng.choice([None, "600", "250.51", "99.99", "0"])
                    elif cur_amt is not None:
                        cur_amt = str((Decimal(cur_amt) - Decimal(rng.choice(["0", "0.25", "10"]))).max(Decimal("0")))
                    if rng.random() < 0.25:
                        cur_exp = rng.choice([None, 120, 40])
                    elif cur_exp is not None:
                        cur_exp = max(1, cur_exp - rng.randint(0, 10))
                    if rng.random() < 0.2:
                        cur_su = rng.choice([False, True])
                    else:
                        cur_su = cur_su or rng.choice([False, True])
                cap = _make_signed_cap(
                    secret, tid, parent_id,
                    actions=cur_actions, resources=cur_res, recipients=cur_rec,
                    max_amount=cur_amt, expires_at=cur_exp, single_use=cur_su,
                )
                caps.append(cap)
                parent_id = tid
            revoked = [caps[rng.randrange(depth)]["token_id"]] if rng.random() < 0.15 else []
            consumed = [caps[-1]["token_id"]] if rng.random() < 0.15 else []
            now = rng.choice([10, 50, 60, 110])
            rust_reqs.append({
                "op": "verify_capability_chain",
                "capabilities": caps,
                "leaf_token_id": caps[-1]["token_id"],
                "now": now,
                "revoked": revoked,
                "consumed": consumed,
                "verifier_secret_hex": secret_hex,
            })
            names.append(f"rand_cap_{i}")

        # 50 randomized 2-anchor policy lineages
        for i in range(50):
            def rand_pol() -> Policy:
                lo = Decimal(rng.choice(["0", "1.50", "10", "25.25"]))
                hi = Decimal(rng.choice(["10", "50.5", "100", "200.75"]))
                acts = frozenset(rng.sample(all_actions, rng.randint(1, len(all_actions))))
                amt_acts = frozenset(a for a in acts if rng.random() < 0.6)
                priv = frozenset(rng.sample(all_priv, rng.randint(0, len(all_priv))))
                return Policy(
                    allowed_actions=acts,
                    resource_allowlist=frozenset(rng.sample(all_resources, rng.randint(1, len(all_resources)))),
                    recipient_allowlist=frozenset(rng.sample(all_recipients, rng.randint(1, len(all_recipients)))),
                    amount_min=lo,
                    amount_max=hi,
                    amount_actions=amt_acts,
                    privileged_args=priv,
                    action_privileged_args=(),
                    require_trusted_provenance=rng.choice([True, False]),
                )

            p0 = rand_pol()
            p1 = rand_pol()
            a0 = _make_signed_anchor(auth_key, 0, GENESIS_HASH, p0)
            a1 = _make_signed_anchor(auth_key, 1, a0["anchor_hash"], p1)
            rust_reqs.append({
                "op": "verify_policy_lineage",
                "anchors": [a0, a1],
                "authority_key_hex": auth_hex,
            })
            names.append(f"rand_pol_{i}")

        lean_reqs = [_translate_parity_request_to_lean(r) for r in rust_reqs]
        rust_res = _run_rust_batch(rust_reqs)
        lean_res = _run_lean_batch(lean_reqs)
        py_res = [_py_verify_layer1(r) for r in rust_reqs]

        # Sanity check: randomized suite must include both accepts and rejects
        self.assertTrue(any(lean_res), "Randomized suite had no passing cases")
        self.assertTrue(any(not x for x in lean_res), "Randomized suite had no failing cases")

        for name, r_ok, l_ok, p_ok in zip(names, rust_res, lean_res, py_res):
            self.assertEqual(
                (l_ok, r_ok),
                (p_ok, p_ok),
                msg=f"Differential mismatch on {name}: lean={l_ok} rust={r_ok} py={p_ok}",
            )


if __name__ == "__main__":
    unittest.main()
