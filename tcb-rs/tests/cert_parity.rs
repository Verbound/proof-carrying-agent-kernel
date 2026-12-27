//! Cross-language Ed25519 action certificate parity tests.
//!
//! Every vector in tests/cert_parity_vectors.json was minted by the Python
//! reference (`verbound_kernel.certificates`, using audited `cryptography` Ed25519).
//! The Rust verifier (`verbound_tcb`, using audited `ed25519-dalek` `verify_strict`)
//! must reproduce the recorded `expected_ok` verdict for every vector.

use std::collections::BTreeMap;
use verbound_tcb::crypto::hex_decode;
use verbound_tcb::json::{parse, JsonValue};
use verbound_tcb::verifier::{verify_ed25519_certificate, CertificateContext, Verdict};

fn evaluate(req: &JsonValue) -> Result<Verdict, String> {
    let cert = req.get("certificate").ok_or("missing certificate")?;
    let proof = req.get("proof");
    let anchors = match req.get("policy_anchors") {
        Some(JsonValue::Array(a)) => Some(a.clone()),
        _ => None,
    };
    let mut trusted_issuers = BTreeMap::new();
    if let Some(JsonValue::Object(map)) = req.get("trusted_issuers") {
        for (k, v) in map {
            let ks = String::from_utf16_lossy(k);
            if let Some(vs) = v.as_str() {
                trusted_issuers.insert(ks, vs);
            }
        }
    }
    let now = match req.get("now") {
        Some(JsonValue::Int(n)) => n.parse::<i64>().ok(),
        _ => None,
    };
    let authority_key = req
        .get("authority_key_hex")
        .and_then(|v| v.as_str())
        .and_then(|h| hex_decode(&h));
    let ctx = CertificateContext {
        expected_pubkey_hex: req.get("expected_pubkey_hex").and_then(|v| v.as_str()),
        trusted_issuers,
        now,
        authority_key,
    };
    Ok(verify_ed25519_certificate(cert, proof, anchors.as_deref(), &ctx))
}

#[test]
fn python_minted_ed25519_certificate_vectors_match_expected_verdicts() {
    let raw = include_str!("cert_parity_vectors.json");
    let doc = parse(raw).expect("cert_parity_vectors.json must parse");
    let vectors = doc.as_array().expect("top-level JSON must be an array");
    assert!(vectors.len() >= 12, "expected at least 12 Ed25519 parity vectors");

    for (idx, item) in vectors.iter().enumerate() {
        let name = item
            .get("name")
            .and_then(|v| v.as_str())
            .unwrap_or_else(|| format!("vector_{}", idx));
        let expected_ok = match item.get("expected_ok") {
            Some(JsonValue::Bool(b)) => *b,
            _ => panic!("vector {:?} missing boolean expected_ok", name),
        };
        let req = item.get("request").expect("vector missing request");
        let verdict = evaluate(req).unwrap_or_else(|e| panic!("vector {:?} errored: {}", name, e));
        assert_eq!(
            verdict.ok(),
            expected_ok,
            "vector {:?}: expected ok={}, got ok={} (errors={:?})",
            name,
            expected_ok,
            verdict.ok(),
            verdict.errors
        );
    }
}
