//! stdin -> stdout JSON CLI for the Verbound Rust Layer 1 verifier.
//!
//! Request: one JSON object (or a JSON array of request objects) on stdin.
//! ```text
//! {"op":"verify_ledger","entries":[...],"signing_key_hex":"..."}
//! {"op":"verify_proof","proof":{...},"capabilities":[...],"verifier_secret_hex":"...",
//!  "policy_digest":"...","state_root":"...","history_hash":"...","revoked":[],"consumed":[],"now":0}
//! {"op":"verify_capability_chain","capabilities":[...],"leaf_token_id":"...",
//!  "verifier_secret_hex":"...","revoked":[],"consumed":[],"now":0}
//! {"op":"verify_policy_lineage","anchors":[...],"authority_key_hex":"..."}
//! ```
//! Keys may also be given as `*_utf8` strings. Response: `{"ok":bool,"errors":[...]}`
//! (or an array of responses). Exit code 0 if every request verified, 1 otherwise,
//! 2 on malformed input.

use std::collections::{BTreeMap, BTreeSet};
use std::io::{Read, Write};
use verbound_tcb::crypto::hex_decode;
use verbound_tcb::decision_core::{extract_ledger_request_entries, LedgerRequestError};
use verbound_tcb::json::{json_quote, parse, JsonValue};
use verbound_tcb::verifier::{
    verify_action_proof, verify_capability_chain, verify_ed25519_certificate, verify_ledger_chain_vec,
    verify_policy_lineage, verify_stock_ledger, CapabilityContext, CertificateContext,
    ProofContext, Verdict,
};

fn key_from(req: &JsonValue, base: &str) -> Result<Option<Vec<u8>>, String> {
    if let Some(h) = req.get(&format!("{}_hex", base)) {
        let s = h.as_str().ok_or_else(|| format!("{}_hex must be a hex string", base))?;
        return hex_decode(&s).map(Some).ok_or_else(|| format!("{}_hex is not valid hex", base));
    }
    if let Some(u) = req.get(&format!("{}_utf8", base)) {
        let s = u.as_str().ok_or_else(|| format!("{}_utf8 must be a string", base))?;
        return Ok(Some(s.into_bytes()));
    }
    Ok(None)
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

fn cap_ctx(req: &JsonValue) -> Result<CapabilityContext, String> {
    Ok(CapabilityContext {
        secret: key_from(req, "verifier_secret")?,
        revoked: u16_set(req, "revoked"),
        consumed: u16_set(req, "consumed"),
        now: now_of(req),
    })
}

fn arr(req: &JsonValue, k: &str) -> Result<Vec<JsonValue>, String> {
    match req.get(k) {
        Some(JsonValue::Array(a)) => Ok(a.clone()),
        Some(_) => Err(format!("field {:?} must be an array", k)),
        None => Err(format!("missing field {:?}", k)),
    }
}

fn opt_str(req: &JsonValue, k: &str) -> Option<String> {
    req.get(k).and_then(|v| v.as_str())
}

fn opt_u16(req: &JsonValue, k: &str) -> Option<Vec<u16>> {
    req.get(k).and_then(|v| v.as_u16()).map(|s| s.to_vec())
}

fn handle(req: &JsonValue) -> Result<Verdict, String> {
    if req.as_object().is_none() {
        return Err("request must be a JSON object".into());
    }
    let op = opt_str(req, "op").ok_or("missing field \"op\"")?;
    match op.as_str() {
        "verify_ledger" => {
            let entries = extract_ledger_request_entries(req).map_err(|e| match e {
                LedgerRequestError::RequestNotObject => "request must be a JSON object".to_string(),
                LedgerRequestError::MissingEntries => "missing field \"entries\"".to_string(),
                LedgerRequestError::EntriesNotArray => "field \"entries\" must be an array".to_string(),
            })?;
            let key = key_from(req, "signing_key")?;
            Ok(verify_ledger_chain_vec(entries, key.as_deref()))
        }
        "verify_policy_lineage" => {
            let anchors = arr(req, "anchors")?;
            let key = key_from(req, "authority_key")?;
            Ok(verify_policy_lineage(&anchors, key.as_deref()))
        }
        "verify_capability_chain" => {
            let caps = arr(req, "capabilities")?;
            let ctx = cap_ctx(req)?;
            let leaf = opt_u16(req, "leaf_token_id");
            Ok(verify_capability_chain(&caps, leaf.as_deref(), &ctx))
        }
        "verify_proof" => {
            let proof = req.get("proof").ok_or("missing field \"proof\"")?;
            let caps = match req.get("capabilities") {
                Some(JsonValue::Array(a)) => a.clone(),
                Some(_) => return Err("field \"capabilities\" must be an array".into()),
                None => Vec::new(),
            };
            let ctx = ProofContext {
                secret: key_from(req, "verifier_secret")?,
                policy_digest: opt_u16(req, "policy_digest"),
                state_root: opt_u16(req, "state_root"),
                history_hash: opt_u16(req, "history_hash"),
                caps: cap_ctx(req)?,
            };
            Ok(verify_action_proof(proof, &caps, &ctx))
        }
        "verify_certificate" => {
            let cert = req.get("certificate").ok_or("missing field \"certificate\"")?;
            let proof = req.get("proof");
            let anchors = match req.get("policy_anchors") {
                Some(JsonValue::Array(a)) => Some(a.clone()),
                Some(_) => return Err("field \"policy_anchors\" must be an array".into()),
                None => None,
            };
            let mut trusted_issuers = BTreeMap::new();
            if let Some(val) = req.get("trusted_issuers") {
                match val {
                    JsonValue::Object(map) => {
                        for (k, v) in map {
                            if let Some(vs) = v.as_str() {
                                trusted_issuers.insert(k.0.clone(), vs);
                            }
                        }
                    }
                    JsonValue::Null => {}
                    _ => return Err("field \"trusted_issuers\" must be an object".into()),
                }
            }
            let now = match req.get("now") {
                None | Some(JsonValue::Null) => None,
                Some(JsonValue::Int(n)) => {
                    Some(n.parse::<i64>().map_err(|_| "field \"now\" must be an integer")?)
                }
                Some(_) => return Err("field \"now\" must be an integer".into()),
            };
            let ctx = CertificateContext {
                expected_pubkey_hex: opt_str(req, "expected_pubkey_hex"),
                trusted_issuers,
                now,
                authority_key: key_from(req, "authority_key")?,
            };
            Ok(verify_ed25519_certificate(cert, proof, anchors.as_deref(), &ctx))
        }
        "verify_stock_ledger" => Ok(verify_stock_ledger(req)),
        other => Err(format!("unknown op {:?}", other)),
    }
}

fn render(v: &Verdict) -> String {
    let errs: Vec<String> = v.errors.iter().map(|e| json_quote(e)).collect();
    format!("{{\"ok\":{},\"errors\":[{}]}}", v.ok(), errs.join(","))
}

fn render_err(e: &str) -> String {
    format!("{{\"ok\":false,\"errors\":[{}]}}", json_quote(e))
}

fn main() {
    let mut input = String::new();
    if std::io::stdin().read_to_string(&mut input).is_err() {
        println!("{}", render_err("stdin is not valid UTF-8"));
        std::process::exit(2);
    }
    let parsed = match parse(input.trim_start_matches('\u{feff}')) {
        Ok(v) => v,
        Err(e) => {
            println!("{}", render_err(&format!("invalid JSON request: {}", e)));
            std::process::exit(2);
        }
    };
    let mut all_ok = true;
    let mut bad_input = false;
    let output = match &parsed {
        JsonValue::Array(reqs) => {
            let mut outs = Vec::new();
            for r in reqs {
                match handle(r) {
                    Ok(v) => {
                        all_ok &= v.ok();
                        outs.push(render(&v));
                    }
                    Err(e) => {
                        all_ok = false;
                        bad_input = true;
                        outs.push(render_err(&e));
                    }
                }
            }
            format!("[{}]", outs.join(","))
        }
        single => match handle(single) {
            Ok(v) => {
                all_ok &= v.ok();
                render(&v)
            }
            Err(e) => {
                all_ok = false;
                bad_input = true;
                render_err(&e)
            }
        },
    };
    let mut out = std::io::stdout();
    let _ = writeln!(out, "{}", output);
    if bad_input {
        std::process::exit(2);
    } else if !all_ok {
        std::process::exit(1);
    }
}
