"""Tests for portable Ed25519 action certificates and Rust cross-verification."""

from __future__ import annotations

import copy
import json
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
    ]


class TestEd25519Certificates(unittest.TestCase):
    def test_all_parity_vectors_in_python(self) -> None:
        vectors = build_parity_vectors()
        self.assertGreaterEqual(len(vectors), 13)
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


if __name__ == "__main__":
    unittest.main()
