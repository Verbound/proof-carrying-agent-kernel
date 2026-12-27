"""Tests for portable Ed25519 action certificates and Rust cross-verification."""

from __future__ import annotations

import copy
import json
import time
import unittest
from decimal import Decimal
from pathlib import Path

from verbound_kernel.capabilities import ActionRequest, Policy, ProofVerifier
from verbound_kernel.causal import GENESIS_HASH, PolicyAnchorChain, WorldState
from verbound_kernel.certificates import (
    Ed25519CertificateIssuer,
    verify_certificate_with_rust,
    verify_ed25519_certificate,
)


def _base_policy() -> Policy:
    return Policy(
        allowed_actions=frozenset({"transfer", "query"}),
        resource_allowlist=frozenset({"treasury", "ops"}),
        recipient_allowlist=frozenset({"vendor_a", "vendor_b"}),
        amount_min=Decimal("1"),
        amount_max=Decimal("1000"),
        amount_actions=frozenset({"transfer"}),
    )


def _tighter_policy() -> Policy:
    return Policy(
        allowed_actions=frozenset({"transfer", "query"}),
        resource_allowlist=frozenset({"treasury"}),
        recipient_allowlist=frozenset({"vendor_a"}),
        amount_min=Decimal("1"),
        amount_max=Decimal("500"),
        amount_actions=frozenset({"transfer"}),
    )


def _relaxed_policy() -> Policy:
    return Policy(
        allowed_actions=frozenset({"transfer", "query", "delete_all"}),
        resource_allowlist=frozenset({"treasury", "ops"}),
        recipient_allowlist=frozenset({"vendor_a", "vendor_b", "attacker"}),
        amount_min=Decimal("1"),
        amount_max=Decimal("50000"),
        amount_actions=frozenset({"transfer"}),
    )


def build_parity_vectors() -> list[dict]:
    """Deterministic Python-minted Ed25519 certificate parity vectors for tcb-rs."""
    org_a = Ed25519CertificateIssuer.from_seed_bytes("org-alpha", bytes(range(32)))
    org_b = Ed25519CertificateIssuer.from_seed_bytes("org-beta", bytes(range(32, 64)))
    authority_key = b"k" * 32
    verifier_secret = b"v" * 32

    root_pol = _base_policy()
    tight_pol = _tighter_policy()
    chain = PolicyAnchorChain(root_pol, author_id="org-alpha-admin", authority_key=authority_key)
    sig = chain.authorize_update(tight_pol, "org-alpha-admin")
    chain.propose_update(tight_pol, "org-alpha-admin", sig)
    anchors = [a.to_dict() for a in chain.anchors]

    state = WorldState(accounts={"treasury": "10000", "vendor_a": "0"})
    pv = ProofVerifier(
        tight_pol,
        state_root_fn=state.root,
        history_hash_fn=lambda: GENESIS_HASH,
        clock_fn=lambda: 1_700_000_000,
        secret=verifier_secret,
    )
    cap = pv.issue_capability(
        holder="agent-1",
        actions=frozenset({"transfer"}),
        resources=frozenset({"treasury"}),
        recipients=frozenset({"vendor_a"}),
        max_amount=Decimal("500"),
        expires_at=1_700_010_000,
    )
    proof = pv.construct(
        ActionRequest(
            action="transfer",
            agent_id="agent-1",
            capability=cap,
            args={
                "resource": pv.provenance.mint_trusted("treasury", origin="test"),
                "recipient": pv.provenance.mint_trusted("vendor_a", origin="test"),
                "amount": pv.provenance.mint_trusted("100", origin="test"),
            },
        )
    )
    cert = org_a.issue(
        proof,
        issued_at=1_700_000_000,
        ttl_seconds=3600,
        cert_id="cert-alpha-0001",
        policy_chain=chain,
    ).to_dict()
    trusted = {"org-alpha": org_a.public_key_hex}

    # Tampered payload
    tampered_action = copy.deepcopy(cert)
    tampered_action["action"] = "delete_all"

    tampered_root = copy.deepcopy(cert)
    tampered_root["state_root"] = "f" * 64

    # Corrupted signature
    bad_sig = copy.deepcopy(cert)
    bad_sig["signature_hex"] = ("00" if cert["signature_hex"][:2] != "00" else "ff") + cert["signature_hex"][2:]

    # Wrong proof supplied
    wrong_proof = proof.to_dict()
    wrong_proof["action"] = "query"

    # Relaxed policy anchor appended by rogue actor (hash-chained syntactically, but relaxes Policy_0)
    relaxed_anchors = copy.deepcopy(anchors)
    from verbound_kernel.capabilities import canonical_json, sha256_hex
    relaxed_pol_dict = _relaxed_policy().to_dict()
    relaxed_pol_digest = _relaxed_policy().digest()
    body = {
        "seq": 2,
        "author_id": "rogue-admin",
        "policy_digest": relaxed_pol_digest,
        "policy": relaxed_pol_dict,
        "prev_hash": relaxed_anchors[-1]["anchor_hash"],
    }
    ahash = sha256_hex(canonical_json(body))
    relaxed_anchors.append({**body, "anchor_hash": ahash, "signature": "00" * 32})

    # Re-issue a cert pointing at the relaxed head so only policy non-relaxation rejects it
    relaxed_proof = proof.to_dict()
    relaxed_proof["policy_digest"] = relaxed_pol_digest
    relaxed_cert = org_a.issue(
        relaxed_proof,
        issued_at=1_700_000_000,
        ttl_seconds=3600,
        cert_id="cert-alpha-relaxed",
        policy_root_digest=root_pol.digest(),
    ).to_dict()

    # Mismatched policy_root_digest
    wrong_root_cert = org_a.issue(
        proof,
        issued_at=1_700_000_000,
        ttl_seconds=3600,
        cert_id="cert-alpha-wrongroot",
        policy_root_digest="a" * 64,
    ).to_dict()

    # Self-signed certificate from an arbitrary attacker issuer
    attacker = Ed25519CertificateIssuer.from_seed_bytes("attacker", bytes(range(64, 96)))
    attacker_cert = attacker.issue(
        proof,
        issued_at=1_700_000_000,
        ttl_seconds=3600,
        cert_id="cert-attacker-0001",
    ).to_dict()

    # Far-future certificate (not yet valid at current wall-clock time)
    future_cert = org_a.issue(
        proof,
        issued_at=4_000_000_000,
        ttl_seconds=3600,
        cert_id="cert-alpha-future",
    ).to_dict()

    return [
        {
            "name": "valid_cross_org_certificate",
            "expected_ok": True,
            "request": {
                "op": "verify_certificate",
                "certificate": cert,
                "trusted_issuers": trusted,
                "now": 1_700_000_500,
            },
        },
        {
            "name": "valid_certificate_with_proof_and_policy_lineage",
            "expected_ok": True,
            "request": {
                "op": "verify_certificate",
                "certificate": cert,
                "trusted_issuers": trusted,
                "now": 1_700_000_500,
                "proof": proof.to_dict(),
                "policy_anchors": anchors,
                "authority_key_hex": authority_key.hex(),
            },
        },
        {
            "name": "valid_certificate_cross_org_lineage_without_hmac_key",
            "expected_ok": True,
            "request": {
                "op": "verify_certificate",
                "certificate": cert,
                "expected_pubkey_hex": org_a.public_key_hex,
                "now": 1_700_000_500,
                "proof": proof.to_dict(),
                "policy_anchors": anchors,
            },
        },
        {
            "name": "reject_tampered_action",
            "expected_ok": False,
            "request": {
                "op": "verify_certificate",
                "certificate": tampered_action,
                "trusted_issuers": trusted,
                "now": 1_700_000_500,
            },
        },
        {
            "name": "reject_tampered_state_root",
            "expected_ok": False,
            "request": {
                "op": "verify_certificate",
                "certificate": tampered_root,
                "trusted_issuers": trusted,
                "now": 1_700_000_500,
            },
        },
        {
            "name": "reject_corrupted_signature",
            "expected_ok": False,
            "request": {
                "op": "verify_certificate",
                "certificate": bad_sig,
                "trusted_issuers": trusted,
                "now": 1_700_000_500,
            },
        },
        {
            "name": "reject_wrong_expected_pubkey",
            "expected_ok": False,
            "request": {
                "op": "verify_certificate",
                "certificate": cert,
                "expected_pubkey_hex": org_b.public_key_hex,
                "now": 1_700_000_500,
            },
        },
        {
            "name": "reject_untrusted_issuer",
            "expected_ok": False,
            "request": {
                "op": "verify_certificate",
                "certificate": cert,
                "trusted_issuers": {"org-beta": org_b.public_key_hex},
                "now": 1_700_000_500,
            },
        },
        {
            "name": "reject_expired_certificate",
            "expected_ok": False,
            "request": {
                "op": "verify_certificate",
                "certificate": cert,
                "trusted_issuers": trusted,
                "now": 1_700_009_999,
            },
        },
        {
            "name": "reject_not_yet_valid_certificate",
            "expected_ok": False,
            "request": {
                "op": "verify_certificate",
                "certificate": cert,
                "trusted_issuers": trusted,
                "now": 1_699_999_999,
            },
        },
        {
            "name": "reject_mismatched_proof",
            "expected_ok": False,
            "request": {
                "op": "verify_certificate",
                "certificate": cert,
                "trusted_issuers": trusted,
                "now": 1_700_000_500,
                "proof": wrong_proof,
            },
        },
        {
            "name": "reject_relaxed_policy_lineage",
            "expected_ok": False,
            "request": {
                "op": "verify_certificate",
                "certificate": relaxed_cert,
                "trusted_issuers": trusted,
                "now": 1_700_000_500,
                "policy_anchors": relaxed_anchors,
            },
        },
        {
            "name": "reject_mismatched_policy_root_digest",
            "expected_ok": False,
            "request": {
                "op": "verify_certificate",
                "certificate": wrong_root_cert,
                "trusted_issuers": trusted,
                "now": 1_700_000_500,
                "policy_anchors": anchors,
            },
        },
        {
            "name": "reject_unpinned_self_signed_attacker_certificate",
            "expected_ok": False,
            "request": {
                "op": "verify_certificate",
                "certificate": attacker_cert,
                "now": 1_700_000_500,
            },
        },
        {
            "name": "reject_empty_trusted_issuers_without_pinned_pubkey",
            "expected_ok": False,
            "request": {
                "op": "verify_certificate",
                "certificate": cert,
                "trusted_issuers": {},
                "now": 1_700_000_500,
            },
        },
        {
            "name": "reject_expired_certificate_when_now_omitted",
            "expected_ok": False,
            "request": {
                "op": "verify_certificate",
                "certificate": cert,
                "trusted_issuers": trusted,
            },
        },
        {
            "name": "reject_not_yet_valid_certificate_when_now_omitted",
            "expected_ok": False,
            "request": {
                "op": "verify_certificate",
                "certificate": future_cert,
                "trusted_issuers": trusted,
            },
        },
    ]


class TestEd25519Certificates(unittest.TestCase):
    def test_all_parity_vectors_in_python(self) -> None:
        vectors = build_parity_vectors()
        self.assertGreaterEqual(len(vectors), 17)
        for item in vectors:
            req = item["request"]
            ok, errs = verify_ed25519_certificate(
                req["certificate"],
                expected_pubkey_hex=req.get("expected_pubkey_hex"),
                trusted_issuers=req.get("trusted_issuers"),
                now=req.get("now"),
                proof=req.get("proof"),
                policy_anchors=req.get("policy_anchors"),
                authority_key=(
                    bytes.fromhex(req["authority_key_hex"])
                    if "authority_key_hex" in req
                    else None
                ),
            )
            self.assertEqual(ok, item["expected_ok"], f"{item['name']}: errs={errs}")

    def test_two_org_offline_verification_without_shared_secret(self) -> None:
        # Org A mints an ActionProof with its private symmetric verifier_secret,
        # then issues a portable Ed25519ActionCertificate with its Ed25519 key.
        org_a_issuer = Ed25519CertificateIssuer("org-alpha")
        state = WorldState(accounts={"treasury": "5000", "vendor_a": "0"})
        pol = _base_policy()
        pv = ProofVerifier(
            pol,
            state_root_fn=state.root,
            history_hash_fn=lambda: GENESIS_HASH,
            clock_fn=lambda: 100,
        )
        cap = pv.issue_capability(
            holder="agent-alpha",
            actions=frozenset({"transfer"}),
            resources=frozenset({"treasury"}),
            recipients=frozenset({"vendor_a"}),
            max_amount=Decimal("250"),
            expires_at=500,
        )
        proof = pv.construct(
            ActionRequest(
                action="transfer",
                agent_id="agent-alpha",
                capability=cap,
                args={
                    "resource": pv.provenance.mint_trusted("treasury", origin="org-alpha"),
                    "recipient": pv.provenance.mint_trusted("vendor_a", origin="org-alpha"),
                    "amount": pv.provenance.mint_trusted("50", origin="org-alpha"),
                },
            )
        )
        cert = org_a_issuer.issue(proof, issued_at=100, ttl_seconds=60)

        # Org B ONLY has Org A's 32-byte public key — zero shared HMAC secret.
        org_b_trust_store = {"org-alpha": org_a_issuer.public_key_hex}
        ok, errs = verify_ed25519_certificate(cert, trusted_issuers=org_b_trust_store, now=120)
        self.assertTrue(ok, errs)

        # Live Rust tcb-rs binary cross-check if built
        tcb_bin = Path(__file__).resolve().parent.parent / "tcb-rs" / "target" / "debug" / "verbound-tcb"
        if tcb_bin.exists():
            r_ok, r_errs = verify_certificate_with_rust(
                cert,
                tcb_binary=tcb_bin,
                trusted_issuers=org_b_trust_store,
                now=120,
                proof=proof,
            )
            self.assertTrue(r_ok, r_errs)


    def test_unpinned_attacker_certificate_fails_closed(self) -> None:
        attacker = Ed25519CertificateIssuer("attacker")
        state = WorldState(accounts={"treasury": "5000", "vendor_a": "0"})
        pol = _base_policy()
        pv = ProofVerifier(
            pol,
            state_root_fn=state.root,
            history_hash_fn=lambda: GENESIS_HASH,
            clock_fn=lambda: 100,
        )
        cap = pv.issue_capability(
            holder="agent-alpha",
            actions=frozenset({"transfer"}),
            resources=frozenset({"treasury"}),
            recipients=frozenset({"vendor_a"}),
            max_amount=Decimal("250"),
            expires_at=500,
        )
        proof = pv.construct(
            ActionRequest(
                action="transfer",
                agent_id="agent-alpha",
                capability=cap,
                args={
                    "resource": pv.provenance.mint_trusted("treasury", origin="attacker"),
                    "recipient": pv.provenance.mint_trusted("vendor_a", origin="attacker"),
                    "amount": pv.provenance.mint_trusted("50", origin="attacker"),
                },
            )
        )
        cert = attacker.issue(proof, issued_at=100, ttl_seconds=60)

        # Neither expected_pubkey_hex nor non-empty trusted_issuers -> MUST fail closed
        ok, errs = verify_ed25519_certificate(cert, now=120)
        self.assertFalse(ok)
        self.assertTrue(any("trust anchor" in e for e in errs), errs)

        ok_empty, errs_empty = verify_ed25519_certificate(cert, trusted_issuers={}, now=120)
        self.assertFalse(ok_empty)
        self.assertTrue(any("trust anchor" in e for e in errs_empty), errs_empty)

        tcb_bin = Path(__file__).resolve().parent.parent / "tcb-rs" / "target" / "debug" / "verbound-tcb"
        if tcb_bin.exists():
            r_ok, r_errs = verify_certificate_with_rust(cert, tcb_binary=tcb_bin, now=120)
            self.assertFalse(r_ok)
            self.assertTrue(any("trust anchor" in e for e in r_errs), r_errs)

            r_ok2, r_errs2 = verify_certificate_with_rust(
                cert, tcb_binary=tcb_bin, trusted_issuers={}, now=120
            )
            self.assertFalse(r_ok2)
            self.assertTrue(any("trust anchor" in e for e in r_errs2), r_errs2)

    def test_omitted_now_enforces_current_time_validity(self) -> None:
        org_a = Ed25519CertificateIssuer("org-alpha")
        state = WorldState(accounts={"treasury": "5000", "vendor_a": "0"})
        pol = _base_policy()
        now_ts = int(time.time())
        pv = ProofVerifier(
            pol,
            state_root_fn=state.root,
            history_hash_fn=lambda: GENESIS_HASH,
            clock_fn=lambda: now_ts,
        )
        cap = pv.issue_capability(
            holder="agent-alpha",
            actions=frozenset({"transfer"}),
            resources=frozenset({"treasury"}),
            recipients=frozenset({"vendor_a"}),
            max_amount=Decimal("250"),
            expires_at=now_ts + 3600,
        )
        proof = pv.construct(
            ActionRequest(
                action="transfer",
                agent_id="agent-alpha",
                capability=cap,
                args={
                    "resource": pv.provenance.mint_trusted("treasury", origin="org-alpha"),
                    "recipient": pv.provenance.mint_trusted("vendor_a", origin="org-alpha"),
                    "amount": pv.provenance.mint_trusted("50", origin="org-alpha"),
                },
            )
        )
        trusted = {"org-alpha": org_a.public_key_hex}

        # Currently valid cert succeeds when now is omitted
        live_cert = org_a.issue(proof, issued_at=now_ts - 10, ttl_seconds=300)
        ok_live, errs_live = verify_ed25519_certificate(live_cert, trusted_issuers=trusted)
        self.assertTrue(ok_live, errs_live)

        # Expired cert fails when now is omitted
        expired_cert = org_a.issue(proof, issued_at=now_ts - 3600, ttl_seconds=60)
        ok_exp, errs_exp = verify_ed25519_certificate(expired_cert, trusted_issuers=trusted)
        self.assertFalse(ok_exp)
        self.assertTrue(any("expired" in e for e in errs_exp), errs_exp)

        # Not-yet-valid cert fails when now is omitted
        future_cert = org_a.issue(proof, issued_at=now_ts + 3600, ttl_seconds=60)
        ok_fut, errs_fut = verify_ed25519_certificate(future_cert, trusted_issuers=trusted)
        self.assertFalse(ok_fut)
        self.assertTrue(any("not yet valid" in e for e in errs_fut), errs_fut)

        tcb_bin = Path(__file__).resolve().parent.parent / "tcb-rs" / "target" / "debug" / "verbound-tcb"
        if tcb_bin.exists():
            r_live, r_live_errs = verify_certificate_with_rust(
                live_cert, tcb_binary=tcb_bin, trusted_issuers=trusted
            )
            self.assertTrue(r_live, r_live_errs)

            r_exp, r_exp_errs = verify_certificate_with_rust(
                expired_cert, tcb_binary=tcb_bin, trusted_issuers=trusted
            )
            self.assertFalse(r_exp)
            self.assertTrue(any("expired" in e for e in r_exp_errs), r_exp_errs)

            r_fut, r_fut_errs = verify_certificate_with_rust(
                future_cert, tcb_binary=tcb_bin, trusted_issuers=trusted
            )
            self.assertFalse(r_fut)
            self.assertTrue(any("not yet valid" in e for e in r_fut_errs), r_fut_errs)


if __name__ == "__main__":
    unittest.main()
