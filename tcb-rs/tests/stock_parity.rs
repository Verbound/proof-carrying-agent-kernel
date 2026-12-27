//! Cross-language durable irreversible-action stock ledger parity tests.
//!
//! Every vector in tests/stock_parity_vectors.json was minted by the Python
//! reference (`verbound_kernel.stock_budget`, using `cryptography` Ed25519).
//! The Rust verifier (`verbound_tcb`, using `ed25519-dalek` `verify_strict`)
//! must reproduce the recorded `expected_ok` verdict for every vector.

use verbound_tcb::json::{parse, JsonValue};
use verbound_tcb::verifier::verify_stock_ledger;

#[test]
fn python_minted_stock_ledger_vectors_match_expected_verdicts() {
    let raw = include_str!("stock_parity_vectors.json");
    let doc = parse(raw).expect("stock_parity_vectors.json must parse");
    let vectors = doc.as_array().expect("top-level JSON must be an array");
    assert!(vectors.len() >= 16, "expected at least 16 stock ledger parity vectors");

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
        let verdict = verify_stock_ledger(req);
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
