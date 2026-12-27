"""Portable Ed25519 action certificates for cross-organization verification.

Uses the `cryptography` package (OpenSSL/BoringSSL Ed25519) for key
generation, signing, and verification — never hand-rolled curve arithmetic.
Certificates are canonically JSON-encoded and cross-verified by `tcb-rs`
using `ed25519-dalek`'s `VerifyingKey::verify_strict`.
"""

from __future__ import annotations

import hmac
import json
import secrets
import subprocess
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Mapping, Sequence

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric.ed25519 import (
    Ed25519PrivateKey,
    Ed25519PublicKey,
)

from .capabilities import (
    ActionProof,
    Policy,
    canonical_json,
    sha256_hex,
)
from .causal import GENESIS_HASH, PolicyAnchorChain, verify_monotonic_refinement

CERT_VERSION = "1"
CERT_DOMAIN_PREFIX = b"verbound:action-cert:v1:"


def _cert_signing_bytes(cert_dict: Mapping[str, Any]) -> bytes:
    payload = {k: v for k, v in cert_dict.items() if k != "signature_hex"}
    return CERT_DOMAIN_PREFIX + canonical_json(payload).encode("utf-8")


@dataclass(frozen=True)
class Ed25519ActionCertificate:
    """Self-contained, cross-organization verifiable Ed25519 action certificate."""

    cert_version: str
    cert_id: str
    issuer_id: str
    issuer_pubkey_hex: str
    issued_at: int
    expires_at: int
    action: str
    agent_id: str
    capability_id: str
    capability_digest: str
    proof_digest: str
    policy_digest: str
    policy_root_digest: str
    state_root: str
    history_hash: str
    signature_hex: str

    def to_dict(self) -> dict[str, Any]:
        d: dict[str, Any] = {
            "cert_version": self.cert_version,
            "cert_id": self.cert_id,
            "issuer_id": self.issuer_id,
            "issuer_pubkey_hex": self.issuer_pubkey_hex,
            "issued_at": self.issued_at,
            "expires_at": self.expires_at,
            "action": self.action,
            "agent_id": self.agent_id,
            "capability_id": self.capability_id,
            "capability_digest": self.capability_digest,
            "proof_digest": self.proof_digest,
            "policy_digest": self.policy_digest,
            "state_root": self.state_root,
            "history_hash": self.history_hash,
            "signature_hex": self.signature_hex,
        }
        if self.policy_root_digest:
            d["policy_root_digest"] = self.policy_root_digest
        return d

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> "Ed25519ActionCertificate":
        return cls(
            cert_version=str(data["cert_version"]),
            cert_id=str(data["cert_id"]),
            issuer_id=str(data["issuer_id"]),
            issuer_pubkey_hex=str(data["issuer_pubkey_hex"]),
            issued_at=int(data["issued_at"]),
            expires_at=int(data["expires_at"]),
            action=str(data["action"]),
            agent_id=str(data["agent_id"]),
            capability_id=str(data["capability_id"]),
            capability_digest=str(data["capability_digest"]),
            proof_digest=str(data["proof_digest"]),
            policy_digest=str(data["policy_digest"]),
            policy_root_digest=str(data.get("policy_root_digest", "")),
            state_root=str(data["state_root"]),
            history_hash=str(data["history_hash"]),
            signature_hex=str(data["signature_hex"]),
        )


class Ed25519CertificateIssuer:
    """Issues portable Ed25519ActionCertificates for verified ActionProofs."""

    def __init__(
        self,
        issuer_id: str,
        private_key: Ed25519PrivateKey | None = None,
    ) -> None:
        if not issuer_id or not isinstance(issuer_id, str):
            raise ValueError("issuer_id must be a non-empty string")
        self.issuer_id = issuer_id
        self._sk = private_key or Ed25519PrivateKey.generate()

    @classmethod
    def from_seed_bytes(cls, issuer_id: str, seed: bytes) -> "Ed25519CertificateIssuer":
        if len(seed) != 32:
            raise ValueError("Ed25519 seed must be exactly 32 bytes")
        return cls(issuer_id, Ed25519PrivateKey.from_private_bytes(seed))

    @property
    def public_key_bytes(self) -> bytes:
        return self._sk.public_key().public_bytes(
            encoding=serialization.Encoding.Raw,
            format=serialization.PublicFormat.Raw,
        )

    @property
    def public_key_hex(self) -> str:
        return self.public_key_bytes.hex()

    def issue(
        self,
        proof: ActionProof | Mapping[str, Any],
        *,
        issued_at: int | None = None,
        ttl_seconds: int = 3600,
        cert_id: str | None = None,
        policy_root_digest: str = "",
        policy_chain: PolicyAnchorChain | None = None,
    ) -> Ed25519ActionCertificate:
        if ttl_seconds < 0:
            raise ValueError("ttl_seconds must be non-negative")
        now = int(time.time()) if issued_at is None else int(issued_at)
        if isinstance(proof, ActionProof):
            claims = proof.claims()
            p_digest = proof.digest()
        else:
            claims = {k: v for k, v in proof.items() if k != "mac"}
            p_digest = sha256_hex(canonical_json(claims))

        root_digest = policy_root_digest
        if policy_chain is not None and not root_digest:
            anchors = policy_chain.anchors
            if anchors:
                root_digest = anchors[0].policy_digest

        cid = cert_id or f"cert-{secrets.token_hex(8)}"
        unsigned: dict[str, Any] = {
            "cert_version": CERT_VERSION,
            "cert_id": cid,
            "issuer_id": self.issuer_id,
            "issuer_pubkey_hex": self.public_key_hex,
            "issued_at": now,
            "expires_at": now + int(ttl_seconds),
            "action": str(claims["action"]),
            "agent_id": str(claims["agent_id"]),
            "capability_id": str(claims["capability_id"]),
            "capability_digest": str(claims["capability_digest"]),
            "proof_digest": p_digest,
            "policy_digest": str(claims["policy_digest"]),
            "state_root": str(claims["state_root"]),
            "history_hash": str(claims["history_hash"]),
        }
        if root_digest:
            unsigned["policy_root_digest"] = root_digest

        sig_bytes = self._sk.sign(_cert_signing_bytes(unsigned))
        unsigned["signature_hex"] = sig_bytes.hex()
        return Ed25519ActionCertificate.from_dict(unsigned)


def _verify_policy_anchors_structural(
    anchors: Sequence[Mapping[str, Any]],
    authority_key: bytes | None = None,
) -> tuple[list[str], str | None, str | None]:
    errors: list[str] = []
    if not anchors:
        return (["policy anchor chain is empty"], None, None)

    prev = GENESIS_HASH
    root_pol: Policy | None = None
    prev_pol: Policy | None = None
    root_digest: str | None = None
    head_digest: str | None = None

    for i, a in enumerate(anchors):
        if not isinstance(a, Mapping):
            errors.append(f"anchor {i}: not an object")
            continue
        seq = a.get("seq")
        if not isinstance(seq, int) or isinstance(seq, bool) or seq != i:
            errors.append(f"anchor {i}: sequence gap (got {seq})")
        if a.get("prev_hash") != prev:
            errors.append(f"anchor {i}: prev_hash mismatch")

        pol_obj: Policy | None = None
        raw_pol = a.get("policy")
        if not isinstance(raw_pol, Mapping):
            errors.append(f"anchor {i}: missing policy")
        else:
            try:
                pol_obj = Policy.from_dict(raw_pol)
            except Exception as exc:
                errors.append(f"anchor {i}: invalid policy ({exc})")

        if pol_obj is not None:
            d = pol_obj.digest()
            if a.get("policy_digest") != d:
                errors.append(f"anchor {i}: policy_digest mismatch")
            if root_digest is None:
                root_digest = d
            head_digest = d

        body = {
            k: a[k]
            for k in ("seq", "author_id", "policy_digest", "policy", "prev_hash")
            if k in a
        }
        recomputed_hash = sha256_hex(canonical_json(body))
        stored_hash = str(a.get("anchor_hash", ""))
        if not hmac.compare_digest(recomputed_hash, stored_hash):
            errors.append(f"anchor {i}: anchor_hash mismatch (tampered)")

        if authority_key is not None:
            expected_sig = hmac.new(
                authority_key,
                f"policy_anchor:{seq}:{stored_hash}".encode("utf-8"),
                "sha256",
            ).hexdigest()
            if not hmac.compare_digest(str(a.get("signature", "")), expected_sig):
                errors.append(f"anchor {i}: HMAC signature invalid (tampered or foreign)")

        if pol_obj is not None:
            if root_pol is None:
                root_pol = pol_obj
            else:
                res_root = verify_monotonic_refinement(root_pol, pol_obj)
                if not res_root.is_refinement:
                    errors.append(f"anchor {i}: relaxes root policy ({res_root.reason})")
                if prev_pol is not None:
                    res_prev = verify_monotonic_refinement(prev_pol, pol_obj)
                    if not res_prev.is_refinement:
                        errors.append(f"anchor {i}: relaxes previous policy ({res_prev.reason})")
            prev_pol = pol_obj

        prev = stored_hash

    return (errors, root_digest, head_digest)


def verify_ed25519_certificate(
    cert: Ed25519ActionCertificate | Mapping[str, Any],
    *,
    expected_pubkey_hex: str | None = None,
    trusted_issuers: Mapping[str, str] | None = None,
    now: int | None = None,
    proof: ActionProof | Mapping[str, Any] | None = None,
    policy_anchors: Sequence[Mapping[str, Any]] | None = None,
    authority_key: bytes | None = None,
) -> tuple[bool, list[str]]:
    """Verify a portable Ed25519 action certificate. Returns (ok, errors).

    The Ed25519 signature authenticates the certificate fields (including the
    committed action, policy, capability, and proof digests) using the issuer's
    public key. Optional `proof` and `policy_anchors` cross-checks verify digest
    consistency and chain non-relaxation when supplied; they do not authenticate
    the proof MAC or policy-anchor HMACs unless the corresponding material and
    `authority_key` are also supplied.

    Fails closed unless the caller pins expected_pubkey_hex or supplies a
    non-empty trusted_issuers mapping. When now is omitted (None),
    the current Unix timestamp (int(time.time())) is used so expiry and
    not-yet-valid checks are always enforced.
    """
    d = cert.to_dict() if isinstance(cert, Ed25519ActionCertificate) else dict(cert)
    errors: list[str] = []

    required_str = (
        "cert_version",
        "cert_id",
        "issuer_id",
        "issuer_pubkey_hex",
        "action",
        "agent_id",
        "capability_id",
        "capability_digest",
        "proof_digest",
        "policy_digest",
        "state_root",
        "history_hash",
        "signature_hex",
    )
    for field in required_str:
        val = d.get(field)
        if not isinstance(val, str) or not val:
            errors.append(f"certificate missing or empty string field {field}")

    if d.get("cert_version") not in (None, CERT_VERSION):
        errors.append(f"unsupported cert_version {d.get('cert_version')!r} (expected {CERT_VERSION!r})")

    iat = d.get("issued_at")
    exp = d.get("expires_at")
    if not isinstance(iat, int) or isinstance(iat, bool):
        errors.append("issued_at must be an integer")
        iat = None
    if not isinstance(exp, int) or isinstance(exp, bool):
        errors.append("expires_at must be an integer")
        exp = None
    effective_now: int | None = None
    if now is None:
        effective_now = int(time.time())
    elif isinstance(now, bool) or not isinstance(now, int):
        errors.append("now must be an integer Unix timestamp")
    else:
        effective_now = now

    if iat is not None and exp is not None:
        if exp < iat:
            errors.append("certificate expires_at precedes issued_at")
        if effective_now is not None:
            if effective_now < iat:
                errors.append("certificate is not yet valid (now < issued_at)")
            if effective_now > exp:
                errors.append("certificate has expired (now > expires_at)")

    issuer_id = str(d.get("issuer_id", ""))
    pk_hex = str(d.get("issuer_pubkey_hex", "")).lower()

    has_expected_pk = isinstance(expected_pubkey_hex, str) and bool(expected_pubkey_hex.strip())
    has_trusted_issuers = bool(trusted_issuers)
    if not has_expected_pk and not has_trusted_issuers:
        errors.append(
            "missing trust anchor: caller must pin expected_pubkey_hex or supply a non-empty trusted_issuers map"
        )

    if expected_pubkey_hex is not None:
        if not hmac.compare_digest(pk_hex, expected_pubkey_hex.strip().lower()):
            errors.append("certificate issuer_pubkey_hex does not match expected public key")

    if trusted_issuers:
        if issuer_id not in trusted_issuers:
            errors.append(f"certificate issuer {issuer_id!r} is not in trusted_issuers")
        elif not hmac.compare_digest(pk_hex, trusted_issuers[issuer_id].strip().lower()):
            errors.append(
                f"certificate issuer_pubkey_hex does not match trusted key for issuer {issuer_id!r}"
            )

    pk_bytes: bytes | None = None
    try:
        raw_pk = bytes.fromhex(pk_hex)
        if len(raw_pk) != 32:
            errors.append("issuer_pubkey_hex must be 32 bytes (64 hex chars)")
        else:
            pk_bytes = raw_pk
    except ValueError:
        errors.append("issuer_pubkey_hex must be 32 bytes (64 hex chars)")

    sig_bytes: bytes | None = None
    try:
        raw_sig = bytes.fromhex(str(d.get("signature_hex", "")))
        if len(raw_sig) != 64:
            errors.append("signature_hex must be 64 bytes (128 hex chars)")
        else:
            sig_bytes = raw_sig
    except ValueError:
        errors.append("signature_hex must be 64 bytes (128 hex chars)")

    if pk_bytes is not None and sig_bytes is not None:
        try:
            pk = Ed25519PublicKey.from_public_bytes(pk_bytes)
            pk.verify(sig_bytes, _cert_signing_bytes(d))
        except (ValueError, InvalidSignature):
            errors.append("Ed25519 signature verification failed")

    if proof is not None:
        p_dict = proof.to_dict() if isinstance(proof, ActionProof) else dict(proof)
        p_claims = {k: v for k, v in p_dict.items() if k != "mac"}
        recomputed = sha256_hex(canonical_json(p_claims))
        if not hmac.compare_digest(recomputed, str(d.get("proof_digest", ""))):
            errors.append("certificate proof_digest does not match supplied ActionProof")
        for field in (
            "action",
            "agent_id",
            "capability_id",
            "capability_digest",
            "policy_digest",
            "state_root",
            "history_hash",
        ):
            if d.get(field) != p_dict.get(field):
                errors.append(f"certificate field {field} does not match supplied ActionProof")

    if policy_anchors is not None:
        lin_errors, root_d, head_d = _verify_policy_anchors_structural(
            policy_anchors, authority_key=authority_key
        )
        errors.extend(lin_errors)
        cert_root = d.get("policy_root_digest")
        if isinstance(cert_root, str) and cert_root:
            if root_d != cert_root:
                errors.append("certificate policy_root_digest does not match PolicyAnchorChain root")
        if head_d != d.get("policy_digest"):
            errors.append("certificate policy_digest does not match PolicyAnchorChain head")

    return (len(errors) == 0, errors)


def verify_certificate_with_rust(
    cert: Ed25519ActionCertificate | Mapping[str, Any],
    *,
    tcb_binary: str | Path,
    expected_pubkey_hex: str | None = None,
    trusted_issuers: Mapping[str, str] | None = None,
    now: int | None = None,
    proof: ActionProof | Mapping[str, Any] | None = None,
    policy_anchors: Sequence[Mapping[str, Any]] | None = None,
    authority_key: bytes | None = None,
) -> tuple[bool, list[str]]:
    """Invoke the compiled `verbound-tcb` Rust verifier via stdio JSON."""
    req: dict[str, Any] = {
        "op": "verify_certificate",
        "certificate": cert.to_dict() if isinstance(cert, Ed25519ActionCertificate) else dict(cert),
    }
    if expected_pubkey_hex is not None:
        req["expected_pubkey_hex"] = expected_pubkey_hex
    if trusted_issuers is not None:
        req["trusted_issuers"] = dict(trusted_issuers)
    if now is not None:
        req["now"] = int(now)
    if proof is not None:
        req["proof"] = proof.to_dict() if isinstance(proof, ActionProof) else dict(proof)
    if policy_anchors is not None:
        req["policy_anchors"] = [dict(a) for a in policy_anchors]
    if authority_key is not None:
        req["authority_key_hex"] = authority_key.hex()

    proc = subprocess.run(
        [str(tcb_binary)],
        input=json.dumps(req),
        text=True,
        capture_output=True,
        check=False,
    )
    resp = json.loads(proc.stdout)
    return (bool(resp.get("ok")), list(resp.get("errors", [])))
