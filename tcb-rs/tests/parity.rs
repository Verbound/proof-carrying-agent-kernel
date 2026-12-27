//! Cross-language parity tests: every vector in tests/parity_vectors.json
//! was minted by the Python reference (verbound_kernel). The Rust verifier
//! must reproduce the recorded expected_ok verdict for every vector.
//!
//! Zero external dependencies: uses only verbound_tcb::{json, verifier, crypto}.

use std::collections::BTreeSet;
use verbound_tcb::crypto::hex_decode;
use verbound_tcb::json::{parse, JsonValue};
use verbound_tcb::verifier::{
    verify_action_proof, verify_capability_chain, verify_ledger_chain, verify_policy_lineage,
    CapabilityContext, ProofContext, Verdict,
};

fn key_from(req: &JsonValue, base: &str) -> Option<Vec<u8>> {
    if let Some(h) = req.get(&format!("{}_hex", base)) {
        return h.as_str().and_then(|s| hex_decode(&s));
    }
    if let Some(u) = req.get(&format!("{}_utf8", base)) {
        return u.as_str().map(|s| s.into_bytes());
    }
    None
}

fn u16_set(req: &JsonValue, k: &str) -> BTreeSet<Vec<u16>> {
    let mut s = BTreeSet::new();
    if let Some(JsonValue::Array(a)) = req.get(k) {
        for x in a {
            if let Some(t) = x.as_u16() {
                s.insert(t.to_vec());
            }
        }
    }
    s
}

fn now_of(req: &JsonValue) -> i64 {
    match req.get("now") {
        Some(JsonValue::Int(n)) => n.parse().unwrap_or(0),
        _ => 0,
    }
}

fn cap_ctx(req: &JsonValue) -> CapabilityContext {
    CapabilityContext {
        secret: key_from(req, "verifier_secret"),
        revoked: u16_set(req, "revoked"),
        consumed: u16_set(req, "consumed"),
        now: now_of(req),
    }
}

fn arr(req: &JsonValue, k: &str) -> Vec<JsonValue> {
    match req.get(k) {
        Some(JsonValue::Array(a)) => a.clone(),
        _ => Vec::new(),
    }
}

fn evaluate(req: &JsonValue) -> Result<Verdict, String> {
    let op = req.get("op").and_then(|v| v.as_str()).ok_or("missing op")?;
    match op.as_str() {
        "verify_ledger" => Ok(verify_ledger_chain(&arr(req, "entries"), key_from(req, "signing_key").as_deref())),
        "verify_policy_lineage" => Ok(verify_policy_lineage(
            &arr(req, "anchors"),
            key_from(req, "authority_key").as_deref(),
        )),
        "verify_capability_chain" => {
            let ctx = cap_ctx(req);
            let leaf = req.get("leaf_token_id").and_then(|v| v.as_u16()).map(|s| s.to_vec());
            Ok(verify_capability_chain(&arr(req, "capabilities"), leaf.as_deref(), &ctx))
        }
        "verify_proof" => {
            let proof = req.get("proof").ok_or("missing proof")?;
            let ctx = ProofContext {
                secret: key_from(req, "verifier_secret"),
                policy_digest: req.get("policy_digest").and_then(|v| v.as_u16()).map(|s| s.to_vec()),
                state_root: req.get("state_root").and_then(|v| v.as_u16()).map(|s| s.to_vec()),
                history_hash: req.get("history_hash").and_then(|v| v.as_u16()).map(|s| s.to_vec()),
                caps: cap_ctx(req),
            };
            Ok(verify_action_proof(proof, &arr(req, "capabilities"), &ctx))
        }
        other => Err(format!("unknown op {:?}", other)),
    }
}

#[test]
fn python_minted_parity_vectors_match_expected_verdicts() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/parity_vectors.json");
    let text = std::fs::read_to_string(path).expect("read tests/parity_vectors.json");
    let doc = parse(&text).expect("parity_vectors.json parses");
    let vectors = match doc.get("vectors") {
        Some(JsonValue::Array(v)) => v.clone(),
        _ => panic!("parity_vectors.json must contain a \"vectors\" array"),
    };
    assert!(vectors.len() >= 30, "expected a broad vector set, got {}", vectors.len());

    let mut ops_seen: BTreeSet<String> = BTreeSet::new();
    let mut positives = 0usize;
    let mut negatives = 0usize;
    let mut failures: Vec<String> = Vec::new();

    for (i, v) in vectors.iter().enumerate() {
        let name = v.get("name").and_then(|n| n.as_str()).unwrap_or_else(|| format!("vector {}", i));
        let expected = match v.get("expected_ok") {
            Some(JsonValue::Bool(b)) => *b,
            _ => panic!("{}: missing boolean expected_ok", name),
        };
        let req = v.get("request").unwrap_or_else(|| panic!("{}: missing request", name));
        if let Some(op) = req.get("op").and_then(|o| o.as_str()) {
            ops_seen.insert(op);
        }
        if expected {
            positives += 1;
        } else {
            negatives += 1;
        }
        match evaluate(req) {
            Ok(verdict) => {
                if verdict.ok() != expected {
                    failures.push(format!(
                        "{}: expected_ok={} rust_ok={} errors={:?}",
                        name,
                        expected,
                        verdict.ok(),
                        verdict.errors
                    ));
                }
            }
            Err(e) => failures.push(format!("{}: malformed request: {}", name, e)),
        }
    }

    for op in ["verify_capability_chain", "verify_proof", "verify_ledger", "verify_policy_lineage"] {
        assert!(ops_seen.contains(op), "parity vectors do not cover op {}", op);
    }
    assert!(positives > 0 && negatives > 0, "vectors must include valid and adversarial cases");
    assert!(failures.is_empty(), "parity mismatches:\n{}", failures.join("\n"));
}
