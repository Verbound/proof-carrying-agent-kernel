//! Verbound Layer 1 verifier (Rust prototype).
//!
//! Re-verifies, out of process and without trusting the Python runtime:
//! * capability token MACs and attenuate-only delegation chains,
//! * sealed `ActionProof` MACs and their policy / state-root / history bindings,
//! * the `CausalLedger` SHA-256 hash chain and per-entry HMAC signatures,
//! * the `PolicyAnchorChain` lineage, signatures, and monotonic non-relaxation.
//!
//! Every digest and MAC input is byte-identical to the Python reference
//! (`verbound_kernel.capabilities`, `verbound_kernel.causal`).

use crate::crypto::{ct_eq, hmac_sha256_hex, sha256_hex};
use crate::decision_core::{
    decide_action_proof, decide_capability_chain, decide_ledger_chain, decide_policy_lineage,
    ActionPrivEntry, ActionProofInput, CapReason, CapTokenInput, ExtDec, FiniteDec,
    LedgerEntryInput, LedgerReason, LineageReason, PolicyAnchorInput, PolicyViewInput, ProofReason,
    RefinementError,
};
use crate::json::{
    cmp_code_points, display_from_u16_le_bytes, has_unpaired_surrogate, str_from_u16, u16_from_str,
    u16_to_le_bytes,
    JsonValue, Num,
};
use std::collections::{BTreeMap, BTreeSet};

pub const GENESIS_HASH: &str = "0000000000000000000000000000000000000000000000000000000000000000";

pub type Obj = BTreeMap<Vec<u16>, JsonValue>;

#[derive(Debug, Clone, Default)]
pub struct Verdict {
    pub errors: Vec<String>,
}

impl Verdict {
    pub fn ok(&self) -> bool {
        self.errors.is_empty()
    }
    fn push(&mut self, s: impl Into<String>) {
        self.errors.push(s.into());
    }
}

// ---------------------------------------------------------------------------
// Small accessors
// ---------------------------------------------------------------------------

fn get<'a>(o: &'a Obj, k: &str) -> Option<&'a JsonValue> {
    o.get(&u16_from_str(k))
}

fn get_str(o: &Obj, k: &str) -> Option<String> {
    get(o, k).and_then(|v| v.as_str())
}

fn get_u16<'a>(o: &'a Obj, k: &str) -> Option<&'a [u16]> {
    get(o, k).and_then(|v| v.as_u16())
}

fn mac_eq(a: &str, b: &str) -> bool {
    ct_eq(a.as_bytes(), b.as_bytes())
}

/// Object without the named keys (Python signs claims that exclude `mac`).
fn without(o: &Obj, keys: &[&str]) -> Obj {
    let drop: Vec<Vec<u16>> = keys.iter().map(|k| u16_from_str(k)).collect();
    o.iter().filter(|(k, _)| !drop.contains(k)).map(|(k, v)| (k.clone(), v.clone())).collect()
}

fn canonical_of(o: &Obj) -> String {
    JsonValue::Object(o.clone()).canonical()
}

fn u16_set(v: Option<&JsonValue>) -> BTreeSet<Vec<u16>> {
    let mut s = BTreeSet::new();
    if let Some(JsonValue::Array(a)) = v {
        for x in a {
            if let Some(t) = x.as_u16() {
                s.insert(t.to_vec());
            }
        }
    }
    s
}

/// Numeric field that may be a JSON string (kernel emits Decimal via
/// `format(d, "f")`), a JSON number, or null.
fn num_field(v: Option<&JsonValue>) -> Result<Option<Num>, String> {
    match v {
        None | Some(JsonValue::Null) => Ok(None),
        Some(JsonValue::Str(s)) => Num::parse(&str_from_u16(s)).map(Some).ok_or_else(|| format!("invalid decimal {:?}", str_from_u16(s))),
        Some(JsonValue::Int(n)) => Num::parse(n).map(Some).ok_or_else(|| "invalid number".to_string()),
        Some(JsonValue::Float(f)) => Num::parse(&crate::json::python_float_repr(*f)).map(Some).ok_or_else(|| "invalid number".to_string()),
        Some(_) => Err("expected decimal string, number, or null".to_string()),
    }
}

fn show_num(v: Option<&JsonValue>) -> String {
    match v {
        None | Some(JsonValue::Null) => "None".to_string(),
        Some(x) => x.as_str().unwrap_or_else(|| x.canonical()),
    }
}

// ---------------------------------------------------------------------------
// Capabilities
// ---------------------------------------------------------------------------

/// `CapabilityToken.claims()` -> canonical JSON, exactly as Python builds it
/// from the wire object (sets are sorted lists; `mac` is excluded).
fn capability_claims_canonical(o: &Obj) -> String {
    canonical_of(&without(o, &["mac"]))
}

pub fn capability_digest(o: &Obj) -> String {
    sha256_hex(capability_claims_canonical(o).as_bytes())
}

/// `ProofVerifier._mac(b"cap", digest)` = HMAC(secret, b"cap:" + digest).
pub fn capability_mac(secret: &[u8], o: &Obj) -> String {
    let mut msg = b"cap:".to_vec();
    msg.extend_from_slice(capability_digest(o).as_bytes());
    hmac_sha256_hex(secret, &msg)
}

#[derive(Debug, Clone, Default)]
pub struct CapabilityContext {
    /// If present, every capability carrying a `mac` must verify under it, and
    /// capabilities without a `mac` are rejected.
    pub secret: Option<Vec<u8>>,
    pub revoked: BTreeSet<Vec<u16>>,
    pub consumed: BTreeSet<Vec<u16>>,
    pub now: i64,
}

fn cap_id_u16<'a>(o: &'a Obj) -> Option<&'a [u16]> {
    get_u16(o, "token_id")
}

fn parent_of_u16<'a>(o: &'a Obj) -> Option<&'a [u16]> {
    get_u16(o, "parent_token_id")
}

fn expires_of(o: &Obj) -> Result<Option<i64>, String> {
    match get(o, "expires_at") {
        None | Some(JsonValue::Null) => Ok(None),
        Some(JsonValue::Int(n)) => n.parse::<i64>().map(Some).map_err(|_| "expires_at out of range".to_string()),
        Some(_) => Err("expires_at must be an integer or null".to_string()),
    }
}

fn num_to_ext_dec(n: &Num) -> ExtDec {
    match n {
        Num::NegInf => ExtDec::NegInf,
        Num::PosInf => ExtDec::PosInf,
        Num::Finite(d) => ExtDec::Finite(FiniteDec {
            neg: d.neg,
            digits: d.digits.as_bytes().to_vec(),
            exp: d.exp,
        }),
    }
}

fn set_to_bytes(s: &BTreeSet<Vec<u16>>) -> Vec<Vec<u8>> {
    s.iter().map(|x| u16_to_le_bytes(x)).collect()
}

fn bytes_to_str(b: &[u8]) -> String {
    display_from_u16_le_bytes(b)
}

struct CapInputBundle {
    inputs: Vec<CapTokenInput>,
    ids: Vec<String>,
    raw_indices: Vec<usize>,
    max_amount_displays: Vec<String>,
}

/// Adapter: parse JSON capability objects into typed `CapTokenInput` structs and
/// compute cryptographic MAC flags and SHA-256 digests for `decision_core`.
fn build_cap_inputs(caps: &[JsonValue], ctx: &CapabilityContext, vd: &mut Verdict) -> CapInputBundle {
    let mut inputs = Vec::new();
    let mut ids = Vec::new();
    let mut raw_indices = Vec::new();
    let mut max_amount_displays = Vec::new();

    for (i, c) in caps.iter().enumerate() {
        let o = match c.as_object() {
            Some(o) => o,
            None => {
                vd.push(format!("capability {}: not an object", i));
                continue;
            }
        };
        let id_u16 = match cap_id_u16(o) {
            Some(id) => id,
            None => {
                vd.push(format!("capability {}: missing token_id", i));
                continue;
            }
        };
        let id_display = str_from_u16(id_u16);
        let max_amount = match num_field(get(o, "max_amount")) {
            Ok(Some(n)) => Some(num_to_ext_dec(&n)),
            Ok(None) => None,
            Err(e) => {
                vd.push(format!("capability {}: {}", id_display, e));
                None
            }
        };
        let expires_at = match expires_of(o) {
            Ok(e) => e,
            Err(e) => {
                vd.push(format!("capability {}: {}", id_display, e));
                None
            }
        };
        let (has_mac, mac_valid) = match &ctx.secret {
            None => (true, true),
            Some(secret) => match get_str(o, "mac") {
                Some(m) => (true, mac_eq(&m, &capability_mac(secret, o))),
                None => (false, false),
            },
        };
        let single_use = matches!(get(o, "single_use"), Some(JsonValue::Bool(true)));
        let cap_digest = u16_to_le_bytes(&u16_from_str(&capability_digest(o)));

        inputs.push(CapTokenInput {
            token_id: u16_to_le_bytes(id_u16),
            parent_token_id: parent_of_u16(o).map(u16_to_le_bytes),
            holder: get_u16(o, "holder").map(u16_to_le_bytes).unwrap_or_default(),
            actions: set_to_bytes(&u16_set(get(o, "actions"))),
            resources: set_to_bytes(&u16_set(get(o, "resources"))),
            recipients: set_to_bytes(&u16_set(get(o, "recipients"))),
            max_amount,
            expires_at,
            single_use,
            cap_digest,
            mac_valid,
            has_mac,
        });
        ids.push(id_display);
        raw_indices.push(i);
        max_amount_displays.push(show_num(get(o, "max_amount")));
    }

    CapInputBundle {
        inputs,
        ids,
        raw_indices,
        max_amount_displays,
    }
}

fn format_cap_reason(
    r: &CapReason,
    bundle: &CapInputBundle,
    leaf_hint: &str,
    now: i64,
) -> String {
    match r {
        CapReason::DuplicateTokenId { idx } => format!(
            "capability {}: duplicate token_id {}",
            bundle.raw_indices[*idx], bundle.ids[*idx]
        ),
        CapReason::UnknownLeaf => format!(
            "capability {} was not issued by this verifier (unknown capability)",
            leaf_hint
        ),
        CapReason::InvalidMac { idx, is_leaf, has_mac } => {
            if !has_mac {
                format!("capability {} has no MAC", bundle.ids[*idx])
            } else if *is_leaf {
                "capability MAC invalid (tampered or foreign)".to_string()
            } else {
                format!("capability {} MAC invalid", bundle.ids[*idx])
            }
        }
        CapReason::Consumed => "capability has already been consumed".to_string(),
        CapReason::Cycle => "capability ancestry contains a cycle".to_string(),
        CapReason::Revoked { idx, is_leaf } => {
            if *is_leaf {
                "capability has been revoked".to_string()
            } else {
                format!("ancestor capability {} has been revoked", bundle.ids[*idx])
            }
        }
        CapReason::Expired { idx, expires_at } => format!(
            "capability {} expired at tick {} (now={})",
            bundle.ids[*idx], expires_at, now
        ),
        CapReason::MissingParent { child_idx } => {
            let pid = bundle.inputs[*child_idx]
                .parent_token_id
                .as_ref()
                .map(|b| bytes_to_str(b))
                .unwrap_or_default();
            format!("missing parent capability {}", pid)
        }
        CapReason::ActionsExceedParent { child_idx, parent_idx } => format!(
            "capability {} actions exceed parent {}",
            bundle.ids[*child_idx], bundle.ids[*parent_idx]
        ),
        CapReason::ResourcesExceedParent { child_idx, parent_idx } => format!(
            "capability {} resources exceed parent {}",
            bundle.ids[*child_idx], bundle.ids[*parent_idx]
        ),
        CapReason::RecipientsExceedParent { child_idx, parent_idx } => format!(
            "capability {} recipients exceed parent {}",
            bundle.ids[*child_idx], bundle.ids[*parent_idx]
        ),
        CapReason::MaxAmountExceedsParent { child_idx, parent_idx } => format!(
            "capability {} max_amount ({}) exceeds parent {} max_amount ({})",
            bundle.ids[*child_idx],
            bundle.max_amount_displays[*child_idx],
            bundle.ids[*parent_idx],
            bundle.max_amount_displays[*parent_idx]
        ),
        CapReason::NegativeMaxAmount { idx } => {
            format!("capability {} max_amount cannot be negative", bundle.ids[*idx])
        }
        CapReason::ExpiresExceedsParent { child_idx, parent_idx } => {
            let ce = bundle.inputs[*child_idx]
                .expires_at
                .map(|x| x.to_string())
                .unwrap_or_else(|| "None".into());
            let pe = bundle.inputs[*parent_idx].expires_at.unwrap_or(0);
            format!(
                "capability {} expires_at ({}) exceeds parent {} expires_at ({})",
                bundle.ids[*child_idx], ce, bundle.ids[*parent_idx], pe
            )
        }
        CapReason::WidensSingleUse { child_idx, parent_idx } => format!(
            "capability {} widens single_use parent {} to multi-use",
            bundle.ids[*child_idx], bundle.ids[*parent_idx]
        ),
    }
}

/// Verify a set of capability tokens and the ancestry of `leaf` (or of every
/// token if `leaf` is None). Delegates the Layer 1 acceptance decision solely
/// to `decision_core::decide_capability_chain`. Adapter-side JSON and parse
/// errors fail closed before or alongside the core check.
pub fn verify_capability_chain(
    caps: &[JsonValue],
    leaf: Option<&[u16]>,
    ctx: &CapabilityContext,
) -> Verdict {
    let mut vd = Verdict::default();
    let bundle = build_cap_inputs(caps, ctx, &mut vd);
    let leaf_bytes = leaf.map(u16_to_le_bytes);
    let revoked = set_to_bytes(&ctx.revoked);
    let consumed = set_to_bytes(&ctx.consumed);

    let reasons = decide_capability_chain(
        &bundle.inputs,
        leaf_bytes.as_ref(),
        ctx.now,
        &revoked,
        &consumed,
    );
    let leaf_hint = leaf.map(str_from_u16).unwrap_or_default();
    for r in &reasons {
        vd.push(format_cap_reason(r, &bundle, &leaf_hint, ctx.now));
    }
    vd
}

// ---------------------------------------------------------------------------
// Action proofs
// ---------------------------------------------------------------------------

pub fn proof_digest(o: &Obj) -> String {
    sha256_hex(canonical_of(&without(o, &["mac"])).as_bytes())
}

/// `ProofVerifier._mac(b"proof", proof.digest())`.
pub fn proof_mac(secret: &[u8], o: &Obj) -> String {
    let mut msg = b"proof:".to_vec();
    msg.extend_from_slice(proof_digest(o).as_bytes());
    hmac_sha256_hex(secret, &msg)
}

#[derive(Debug, Clone, Default)]
pub struct ProofContext {
    pub secret: Option<Vec<u8>>,
    pub policy_digest: Option<Vec<u16>>,
    pub state_root: Option<Vec<u16>>,
    pub history_hash: Option<Vec<u16>>,
    pub caps: CapabilityContext,
}

/// Verify an `ActionProof` and its capability chain. Delegates the Layer 1
/// acceptance decision solely to `decision_core::decide_action_proof`.
/// Adapter-side JSON and parse errors fail closed before or alongside the core check.
pub fn verify_action_proof(proof: &JsonValue, caps: &[JsonValue], ctx: &ProofContext) -> Verdict {
    let mut vd = Verdict::default();
    let o = match proof.as_object() {
        Some(o) => o,
        None => {
            vd.push("execution requires a verifier-constructed ActionProof");
            return vd;
        }
    };
    for req in ["action", "agent_id", "capability_id", "capability_digest", "state_root", "history_hash", "policy_digest"] {
        if get(o, req).is_none() {
            vd.push(format!("proof missing field {}", req));
        }
    }

    let (secret_provided, proof_has_mac, proof_mac_valid) = match &ctx.secret {
        Some(secret) => match get_str(o, "mac") {
            Some(m) => (true, true, mac_eq(&m, &proof_mac(secret, o))),
            None => (true, false, false),
        },
        None => (false, false, false),
    };
    let policy_digest_match = match &ctx.policy_digest {
        Some(pd) => get_u16(o, "policy_digest") == Some(pd.as_slice()),
        None => true,
    };
    let state_root_match = match &ctx.state_root {
        Some(sr) => get_u16(o, "state_root") == Some(sr.as_slice()),
        None => true,
    };
    let history_hash_match = match &ctx.history_hash {
        Some(hh) => get_u16(o, "history_hash") == Some(hh.as_slice()),
        None => true,
    };

    let action_opt_u16 = get_u16(o, "action");
    let agent_id_u16 = get_u16(o, "agent_id");
    let cap_id_u16 = get_u16(o, "capability_id");
    let cap_digest_u16 = get_u16(o, "capability_digest");

    let action_opt = action_opt_u16.map(str_from_u16);
    let agent_id_s = agent_id_u16.map(str_from_u16).unwrap_or_default();
    let cap_id_s = cap_id_u16.map(str_from_u16).unwrap_or_default();

    let proof_input = ActionProofInput {
        has_action: action_opt_u16.is_some(),
        action: action_opt_u16.map(u16_to_le_bytes).unwrap_or_default(),
        agent_id: agent_id_u16.map(u16_to_le_bytes).unwrap_or_default(),
        capability_id: cap_id_u16.map(u16_to_le_bytes).unwrap_or_default(),
        capability_digest: cap_digest_u16.map(u16_to_le_bytes).unwrap_or_default(),
        secret_provided,
        proof_has_mac,
        proof_mac_valid,
        policy_digest_match,
        state_root_match,
        history_hash_match,
    };

    let bundle = build_cap_inputs(caps, &ctx.caps, &mut vd);
    let revoked = set_to_bytes(&ctx.caps.revoked);
    let consumed = set_to_bytes(&ctx.caps.consumed);

    let reasons = decide_action_proof(
        &proof_input,
        &bundle.inputs,
        ctx.caps.now,
        &revoked,
        &consumed,
    );
    for r in &reasons {
        match r {
            ProofReason::SecretNotProvided => {
                vd.push("verifier secret not provided; proof seal cannot be checked");
            }
            ProofReason::MissingMac => {
                vd.push("proof seal invalid (proof carries no MAC)");
            }
            ProofReason::InvalidMac => {
                vd.push("proof seal invalid (proof was not minted by this verifier or was altered)");
            }
            ProofReason::PolicyDigestMismatch => {
                vd.push("policy changed since proof construction");
            }
            ProofReason::StateRootMismatch => {
                vd.push("proof was constructed against a stale state root");
            }
            ProofReason::HistoryHashMismatch => {
                vd.push("proof was constructed against a stale history hash");
            }
            ProofReason::UnknownCapability => {
                vd.push("proof references unknown capability");
            }
            ProofReason::Cap(cr) => {
                vd.push(format_cap_reason(cr, &bundle, &cap_id_s, ctx.caps.now));
            }
            ProofReason::HolderMismatch { cap_idx } => {
                let holder = bytes_to_str(&bundle.inputs[*cap_idx].holder);
                vd.push(format!(
                    "capability holder mismatch: token belongs to {:?}, not {:?}",
                    holder, agent_id_s
                ));
            }
            ProofReason::ActionNotGranted => {
                vd.push(format!(
                    "action {:?} is not granted by capability",
                    action_opt.clone().unwrap_or_default()
                ));
            }
            ProofReason::CapabilityDigestMismatch => {
                vd.push("capability changed since proof construction");
            }
        }
    }
    vd
}

// ---------------------------------------------------------------------------
// Causal ledger
// ---------------------------------------------------------------------------

const LEDGER_BODY_FIELDS: [&str; 11] = [
    "seq", "tx_id", "kind", "agent_id", "action", "proof_digest", "state_before", "state_after",
    "counterfactual", "detail", "parent_hash",
];

pub fn ledger_entry_hash(o: &Obj) -> String {
    let body: Obj = LEDGER_BODY_FIELDS
        .iter()
        .filter_map(|f| get(o, f).map(|v| (u16_from_str(f), v.clone())))
        .collect();
    sha256_hex(canonical_of(&body).as_bytes())
}

/// `CausalLedger._sign_hash`: HMAC(key, "ledger:{seq}:{entry_hash}").
pub fn ledger_signature(key: &[u8], seq: &str, entry_hash: &str) -> String {
    hmac_sha256_hex(key, format!("ledger:{}:{}", seq, entry_hash).as_bytes())
}

fn seq_string(o: &Obj) -> Option<String> {
    match get(o, "seq") {
        Some(JsonValue::Int(n)) => Some(n.clone()),
        _ => None,
    }
}

pub fn verify_ledger_chain(entries: &[JsonValue], signing_key: Option<&[u8]>) -> Verdict {
    let mut parent = u16_from_str(GENESIS_HASH);
    let mut inputs: Vec<LedgerEntryInput> = Vec::with_capacity(entries.len());
    let mut seqs: Vec<Option<String>> = Vec::with_capacity(entries.len());

    for (i, e) in entries.iter().enumerate() {
        let o = match e.as_object() {
            Some(o) => o,
            None => {
                seqs.push(None);
                inputs.push(LedgerEntryInput {
                    is_object: false,
                    seq_is_integer: false,
                    seq_matches_index: false,
                    parent_hash_valid: false,
                    missing_seq: false,
                    missing_tx_id: false,
                    missing_kind: false,
                    missing_agent_id: false,
                    missing_action: false,
                    missing_proof_digest: false,
                    missing_state_before: false,
                    missing_state_after: false,
                    missing_counterfactual: false,
                    missing_detail: false,
                    missing_parent_hash: false,
                    content_hash_valid: false,
                    signature_valid: false,
                });
                continue;
            }
        };

        let seq = seq_string(o);
        let seq_is_integer = seq.is_some();
        let seq_matches_index = seq.as_deref() == Some(i.to_string().as_str());
        let parent_hash_valid = get_u16(o, "parent_hash") == Some(parent.as_slice());

        let recomputed = ledger_entry_hash(o);
        let stored = get_str(o, "entry_hash").unwrap_or_default();
        let content_hash_valid = mac_eq(&recomputed, &stored);

        let signature_valid = match (signing_key, &seq) {
            (Some(key), Some(s)) => {
                let expected = ledger_signature(key, s, &stored);
                let sig = get_str(o, "signature").unwrap_or_default();
                mac_eq(&sig, &expected)
            }
            _ => false,
        };

        parent = get_u16(o, "entry_hash").map(|s| s.to_vec()).unwrap_or_default();
        seqs.push(seq);
        inputs.push(LedgerEntryInput {
            is_object: true,
            seq_is_integer,
            seq_matches_index,
            parent_hash_valid,
            missing_seq: get(o, "seq").is_none(),
            missing_tx_id: get(o, "tx_id").is_none(),
            missing_kind: get(o, "kind").is_none(),
            missing_agent_id: get(o, "agent_id").is_none(),
            missing_action: get(o, "action").is_none(),
            missing_proof_digest: get(o, "proof_digest").is_none(),
            missing_state_before: get(o, "state_before").is_none(),
            missing_state_after: get(o, "state_after").is_none(),
            missing_counterfactual: get(o, "counterfactual").is_none(),
            missing_detail: get(o, "detail").is_none(),
            missing_parent_hash: get(o, "parent_hash").is_none(),
            content_hash_valid,
            signature_valid,
        });
    }

    let reasons = decide_ledger_chain(&inputs, signing_key.is_some());
    let mut vd = Verdict::default();
    for r in reasons {
        let msg = match r {
            LedgerReason::MissingSigningKey => {
                "signing key not provided; ledger HMAC signatures cannot be checked".to_string()
            }
            LedgerReason::NotObject { idx } => format!("entry {}: not an object", idx),
            LedgerReason::SeqOutOfOrder { idx } => format!(
                "entry {}: sequence number {} out of order (deletion or reorder)",
                idx,
                seqs[idx].as_deref().unwrap_or("")
            ),
            LedgerReason::SeqMissingOrNonInteger { idx } => {
                format!("entry {}: missing or non-integer seq", idx)
            }
            LedgerReason::ParentHashMismatch { idx } => {
                format!("entry {}: parent hash does not match predecessor", idx)
            }
            LedgerReason::MissingBodyField { idx, field } => {
                format!("entry {}: missing field {}", idx, LEDGER_BODY_FIELDS[field])
            }
            LedgerReason::ContentHashMismatch { idx } => {
                format!("entry {}: content hash mismatch (entry altered)", idx)
            }
            LedgerReason::SignatureInvalid { idx } => {
                format!("entry {}: HMAC signature invalid (forged or re-written chain)", idx)
            }
            LedgerReason::SignatureMissingSeq { idx } => {
                format!("entry {}: HMAC signature invalid (missing seq)", idx)
            }
        };
        vd.push(msg);
    }
    vd
}

// ---------------------------------------------------------------------------
// Policy lineage
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct PolicyView {
    allowed_actions: BTreeSet<Vec<u16>>,
    resource_allowlist: BTreeSet<Vec<u16>>,
    recipient_allowlist: BTreeSet<Vec<u16>>,
    amount_min: Num,
    amount_max: Num,
    amount_actions: BTreeSet<Vec<u16>>,
    privileged_args: BTreeSet<Vec<u16>>,
    action_privileged_args: Vec<(Vec<u16>, BTreeSet<Vec<u16>>)>,
    require_trusted_provenance: bool,
    normalized: Obj,
}

fn set_json(s: &BTreeSet<Vec<u16>>) -> JsonValue {
    let mut v: Vec<&Vec<u16>> = s.iter().collect();
    v.sort_by(|a, b| cmp_code_points(a, b));
    JsonValue::Array(v.into_iter().map(|x| JsonValue::Str(x.clone())).collect())
}

fn decimal_text(v: Option<&JsonValue>, default: &str) -> Result<String, String> {
    match v {
        None => Ok(default.to_string()),
        Some(JsonValue::Str(s)) => Ok(str_from_u16(s)),
        Some(JsonValue::Int(n)) => Ok(n.clone()),
        Some(_) => Err("amount bound must be a decimal string".to_string()),
    }
}

/// Mirror `Policy.from_dict` + `Policy.to_dict`.
fn parse_policy(p: &JsonValue) -> Result<PolicyView, String> {
    let o = p.as_object().ok_or("policy must be an object")?;
    for req in ["allowed_actions", "resource_allowlist", "recipient_allowlist", "amount_min", "amount_max"] {
        if get(o, req).is_none() {
            return Err(format!("policy missing field {}", req));
        }
    }
    let allowed_actions = u16_set(get(o, "allowed_actions"));
    let resource_allowlist = u16_set(get(o, "resource_allowlist"));
    let recipient_allowlist = u16_set(get(o, "recipient_allowlist"));
    let min_s = decimal_text(get(o, "amount_min"), "0")?;
    let max_s = decimal_text(get(o, "amount_max"), "Infinity")?;
    let amount_min = Num::parse(&min_s).ok_or_else(|| format!("invalid amount_min {:?}", min_s))?;
    let amount_max = Num::parse(&max_s).ok_or_else(|| format!("invalid amount_max {:?}", max_s))?;
    let amount_actions = match get(o, "amount_actions") {
        None => [u16_from_str("transfer")].into_iter().collect(),
        Some(v) => u16_set(Some(v)),
    };
    let privileged_args = match get(o, "privileged_args") {
        None => ["recipient", "resource", "amount"].iter().map(|s| u16_from_str(s)).collect(),
        Some(v) => u16_set(Some(v)),
    };
    let mut action_privileged_args: Vec<(Vec<u16>, BTreeSet<Vec<u16>>)> = Vec::new();
    if let Some(JsonValue::Array(pairs)) = get(o, "action_privileged_args") {
        for pair in pairs {
            let a = pair.as_array().ok_or("action_privileged_args entries must be pairs")?;
            if a.len() != 2 {
                return Err("action_privileged_args entries must be pairs".into());
            }
            let act = a[0]
                .as_u16()
                .ok_or("action_privileged_args action must be a string")?
                .to_vec();
            action_privileged_args.push((act, u16_set(Some(&a[1]))));
        }
    }
    let require_trusted_provenance = match get(o, "require_trusted_provenance") {
        None => true,
        Some(JsonValue::Bool(b)) => *b,
        Some(JsonValue::Null) => false,
        Some(JsonValue::Int(n)) => n != "0",
        Some(_) => true,
    };

    // Normalized to_dict()
    let mut n = Obj::new();
    n.insert(u16_from_str("allowed_actions"), set_json(&allowed_actions));
    n.insert(u16_from_str("resource_allowlist"), set_json(&resource_allowlist));
    n.insert(u16_from_str("recipient_allowlist"), set_json(&recipient_allowlist));
    n.insert(u16_from_str("amount_min"), JsonValue::Str(u16_from_str(&min_s)));
    n.insert(u16_from_str("amount_max"), JsonValue::Str(u16_from_str(&max_s)));
    n.insert(u16_from_str("amount_actions"), set_json(&amount_actions));
    n.insert(u16_from_str("privileged_args"), set_json(&privileged_args));
    let mut sorted_apa = action_privileged_args.clone();
    sorted_apa.sort_by(|a, b| cmp_code_points(&a.0, &b.0));
    n.insert(
        u16_from_str("action_privileged_args"),
        JsonValue::Array(
            sorted_apa
                .iter()
                .map(|(a, f)| JsonValue::Array(vec![JsonValue::Str(a.clone()), set_json(f)]))
                .collect(),
        ),
    );
    n.insert(u16_from_str("require_trusted_provenance"), JsonValue::Bool(require_trusted_provenance));

    Ok(PolicyView {
        allowed_actions,
        resource_allowlist,
        recipient_allowlist,
        amount_min,
        amount_max,
        amount_actions,
        privileged_args,
        action_privileged_args,
        require_trusted_provenance,
        normalized: n,
    })
}

impl PolicyView {
    fn digest(&self) -> String {
        sha256_hex(canonical_of(&self.normalized).as_bytes())
    }

    fn to_decision_input(&self) -> PolicyViewInput {
        PolicyViewInput {
            allowed_actions: set_to_bytes(&self.allowed_actions),
            resource_allowlist: set_to_bytes(&self.resource_allowlist),
            recipient_allowlist: set_to_bytes(&self.recipient_allowlist),
            amount_min: num_to_ext_dec(&self.amount_min),
            amount_max: num_to_ext_dec(&self.amount_max),
            amount_actions: set_to_bytes(&self.amount_actions),
            privileged_args: set_to_bytes(&self.privileged_args),
            action_privileged_args: self
                .action_privileged_args
                .iter()
                .map(|(a, args)| ActionPrivEntry {
                    action: u16_to_le_bytes(a),
                    args: set_to_bytes(args),
                })
                .collect(),
            require_trusted_provenance: self.require_trusted_provenance,
        }
    }
}

fn format_refinement_error(
    base: &PolicyViewInput,
    refined: &PolicyViewInput,
    err: &RefinementError,
) -> String {
    match err {
        RefinementError::ExtraAction { refined_action_idx } => format!(
            "refined policy admits extra action {:?}",
            bytes_to_str(&refined.allowed_actions[*refined_action_idx])
        ),
        RefinementError::WidensResource { refined_resource_idx } => format!(
            "refined policy widens resource_allowlist with {:?}",
            bytes_to_str(&refined.resource_allowlist[*refined_resource_idx])
        ),
        RefinementError::WidensRecipient { refined_recipient_idx } => format!(
            "refined policy widens recipient_allowlist with {:?}",
            bytes_to_str(&refined.recipient_allowlist[*refined_recipient_idx])
        ),
        RefinementError::DropsAmountRequirement { refined_action_idx } => format!(
            "refined policy drops amount requirement for action {:?}",
            bytes_to_str(&refined.allowed_actions[*refined_action_idx])
        ),
        RefinementError::BaseAdmitsNoAmount { refined_action_idx } => format!(
            "base policy admits no amount for {:?}, but refined policy does",
            bytes_to_str(&refined.allowed_actions[*refined_action_idx])
        ),
        RefinementError::LowersAmountMin { refined_action_idx } => format!(
            "refined policy lowers amount_min for {:?}",
            bytes_to_str(&refined.allowed_actions[*refined_action_idx])
        ),
        RefinementError::RaisesAmountMax { refined_action_idx } => format!(
            "refined policy raises amount_max for {:?}",
            bytes_to_str(&refined.allowed_actions[*refined_action_idx])
        ),
        RefinementError::DisablesTrustedProvenance => {
            "refined policy disables require_trusted_provenance".to_string()
        }
        RefinementError::DropsGlobalProvenanceArg {
            refined_action_idx,
            base_arg_idx,
        } => format!(
            "refined policy drops provenance check on {:?} for action {:?}",
            bytes_to_str(&base.privileged_args[*base_arg_idx]),
            bytes_to_str(&refined.allowed_actions[*refined_action_idx])
        ),
        RefinementError::DropsActionProvenanceArg {
            refined_action_idx,
            base_entry_idx,
            base_arg_idx,
        } => format!(
            "refined policy drops provenance check on {:?} for action {:?}",
            bytes_to_str(&base.action_privileged_args[*base_entry_idx].args[*base_arg_idx]),
            bytes_to_str(&refined.allowed_actions[*refined_action_idx])
        ),
    }
}

const ANCHOR_BODY_FIELDS: [&str; 5] = ["seq", "author_id", "policy_digest", "policy", "prev_hash"];

pub fn anchor_hash(o: &Obj) -> String {
    let body: Obj = ANCHOR_BODY_FIELDS
        .iter()
        .filter_map(|f| get(o, f).map(|v| (u16_from_str(f), v.clone())))
        .collect();
    sha256_hex(canonical_of(&body).as_bytes())
}

/// `PolicyAnchorChain._sign_anchor`: HMAC(key, "policy_anchor:{seq}:{anchor_hash}").
pub fn anchor_signature(key: &[u8], seq: &str, hash: &str) -> String {
    hmac_sha256_hex(key, format!("policy_anchor:{}:{}", seq, hash).as_bytes())
}

/// Verify a `PolicyAnchorChain`'s integrity and monotonic non-relaxation.
/// Delegates the Layer 1 acceptance decision solely to
/// `decision_core::decide_policy_lineage`. Adapter-side JSON and parse errors
/// fail closed before or alongside the core check.
pub fn verify_policy_lineage(anchors: &[JsonValue], authority_key: Option<&[u8]>) -> Verdict {
    verify_policy_lineage_inner(anchors, authority_key, true).0
}

pub fn find_cap<'a>(caps: &'a [JsonValue], id: &str) -> Option<&'a Obj> {
    let target = u16_from_str(id);
    caps.iter().filter_map(|c| c.as_object()).find(|o| cap_id_u16(o) == Some(target.as_slice()))
}


// ---------------------------------------------------------------------------
// Portable Ed25519 action certificates (ed25519-dalek verify_strict)
// ---------------------------------------------------------------------------

pub const CERT_DOMAIN_PREFIX: &[u8] = b"verbound:action-cert:v1:";


#[derive(Debug, Clone, Default)]
pub struct CertificateContext {
    pub expected_pubkey_hex: Option<String>,
    pub trusted_issuers: BTreeMap<Vec<u16>, String>,
    pub now: Option<i64>,
    pub authority_key: Option<Vec<u8>>,
}

fn int_field(o: &Obj, k: &str) -> Result<i64, String> {
    match get(o, k) {
        Some(JsonValue::Int(n)) => n.parse::<i64>().map_err(|_| format!("{} is not a valid i64", k)),
        Some(_) => Err(format!("{} must be an integer", k)),
        None => Err(format!("certificate missing field {}", k)),
    }
}

fn verify_policy_lineage_inner(
    anchors: &[JsonValue],
    authority_key: Option<&[u8]>,
    require_hmac: bool,
) -> (Verdict, Option<String>, Option<String>) {
    let mut vd = Verdict::default();
    let mut prev = u16_from_str(GENESIS_HASH);
    let mut root_digest: Option<String> = None;
    let mut head_digest: Option<String> = None;

    let mut anchor_inputs: Vec<PolicyAnchorInput> = Vec::with_capacity(anchors.len());
    let mut is_object: Vec<bool> = Vec::with_capacity(anchors.len());
    let mut seq_strs: Vec<Option<String>> = Vec::with_capacity(anchors.len());
    let mut policy_parse_failed: Vec<bool> = Vec::with_capacity(anchors.len());
    let mut root_policy_idx: Option<usize> = None;
    let mut prev_policy_indices: Vec<Option<usize>> = Vec::with_capacity(anchors.len());
    let mut last_policy_idx: Option<usize> = None;

    for (i, a) in anchors.iter().enumerate() {
        let o = match a.as_object() {
            Some(o) => o,
            None => {
                vd.push(format!("anchor {}: not an object", i));
                is_object.push(false);
                seq_strs.push(None);
                policy_parse_failed.push(true);
                prev_policy_indices.push(last_policy_idx);
                anchor_inputs.push(PolicyAnchorInput {
                    seq_valid: false,
                    prev_hash_valid: false,
                    policy_digest_valid: false,
                    anchor_hash_valid: false,
                    signature_valid: false,
                    policy: None,
                });
                continue;
            }
        };
        is_object.push(true);
        let seq = seq_string(o);
        let seq_valid = matches!(&seq, Some(s) if *s == i.to_string());
        seq_strs.push(seq.clone());

        let prev_hash_valid = get_u16(o, "prev_hash") == Some(prev.as_slice());

        let mut parse_err = false;
        let pol = match get(o, "policy").map(parse_policy) {
            Some(Ok(p)) => Some(p),
            Some(Err(e)) => {
                vd.push(format!("anchor {}: {}", i, e));
                parse_err = true;
                None
            }
            None => None,
        };
        policy_parse_failed.push(parse_err);

        let policy_digest_valid = match &pol {
            Some(p) => {
                let d = p.digest();
                let ok = get_u16(o, "policy_digest") == Some(u16_from_str(&d).as_slice());
                if root_digest.is_none() {
                    root_digest = Some(d.clone());
                }
                head_digest = Some(d);
                ok
            }
            None => false,
        };

        let stored = get_str(o, "anchor_hash").unwrap_or_default();
        let anchor_hash_valid = mac_eq(&anchor_hash(o), &stored);

        let signature_valid = match authority_key {
            Some(key) => {
                let s = seq.clone().unwrap_or_default();
                let expected = anchor_signature(key, &s, &stored);
                mac_eq(&get_str(o, "signature").unwrap_or_default(), &expected)
            }
            None => true,
        };

        prev_policy_indices.push(last_policy_idx);
        let pol_input = pol.as_ref().map(|p| p.to_decision_input());
        if pol_input.is_some() {
            if root_policy_idx.is_none() {
                root_policy_idx = Some(i);
            }
            last_policy_idx = Some(i);
        }

        anchor_inputs.push(PolicyAnchorInput {
            seq_valid,
            prev_hash_valid,
            policy_digest_valid,
            anchor_hash_valid,
            signature_valid,
            policy: pol_input,
        });
        prev = get_u16(o, "anchor_hash").map(|s| s.to_vec()).unwrap_or_default();
    }

    let reasons = decide_policy_lineage(&anchor_inputs, require_hmac, authority_key.is_some());
    for r in &reasons {
        match r {
            LineageReason::EmptyChain => vd.push("policy anchor chain is empty"),
            LineageReason::MissingAuthorityKey => {
                vd.push("authority key not provided; anchor HMAC signatures cannot be checked");
            }
            LineageReason::SeqInvalid { idx } => {
                if is_object[*idx] {
                    match &seq_strs[*idx] {
                        Some(s) => vd.push(format!("anchor {}: sequence gap (got {})", idx, s)),
                        None => vd.push(format!("anchor {}: missing or non-integer seq", idx)),
                    }
                }
            }
            LineageReason::PrevHashInvalid { idx } => {
                if is_object[*idx] {
                    vd.push(format!("anchor {}: prev_hash mismatch", idx));
                }
            }
            LineageReason::MissingPolicy { idx } => {
                if is_object[*idx] && !policy_parse_failed[*idx] {
                    vd.push(format!("anchor {}: missing policy", idx));
                }
            }
            LineageReason::PolicyDigestInvalid { idx } => {
                if is_object[*idx] {
                    vd.push(format!("anchor {}: policy_digest mismatch", idx));
                }
            }
            LineageReason::AnchorHashInvalid { idx } => {
                if is_object[*idx] {
                    vd.push(format!("anchor {}: anchor_hash mismatch (tampered)", idx));
                }
            }
            LineageReason::SignatureInvalid { idx } => {
                if is_object[*idx] {
                    vd.push(format!("anchor {}: HMAC signature invalid (tampered or foreign)", idx));
                }
            }
            LineageReason::RelaxesRoot { idx, err } => {
                if let (Some(ri), Some(p)) = (root_policy_idx, &anchor_inputs[*idx].policy) {
                    if let Some(rp) = &anchor_inputs[ri].policy {
                        let msg = format_refinement_error(rp, p, err);
                        vd.push(format!("anchor {}: relaxes root policy ({})", idx, msg));
                    }
                }
            }
            LineageReason::RelaxesPrev { idx, err } => {
                if let (Some(pi), Some(p)) = (prev_policy_indices[*idx], &anchor_inputs[*idx].policy) {
                    if let Some(pp) = &anchor_inputs[pi].policy {
                        let msg = format_refinement_error(pp, p, err);
                        vd.push(format!("anchor {}: relaxes previous policy ({})", idx, msg));
                    }
                }
            }
        }
    }

    (vd, root_digest, head_digest)
}

/// Verify a portable Ed25519 action certificate using `ed25519_dalek::VerifyingKey::verify_strict`.
///
/// The Ed25519 signature authenticates the certificate fields (including committed digests).
/// Optional `proof` and `policy_anchors` cross-checks verify digest consistency and chain
/// non-relaxation when supplied; they do not authenticate proof MACs or anchor HMACs unless
/// the corresponding material and `ctx.authority_key` are supplied.
///
/// Fails closed on:
/// - missing/malformed fields or unsupported `cert_version`
/// - invalid or non-canonical Ed25519 public key or signature (`verify_strict`)
/// - payload tampering
/// - missing trust anchor (neither non-empty `expected_pubkey_hex` nor non-empty `trusted_issuers`)
/// - untrusted issuer or public key mismatch against `expected_pubkey_hex` / `trusted_issuers`
/// - expired or not-yet-valid timestamps (uses current Unix time when `ctx.now` is `None`)
/// - mismatch against an optionally supplied `ActionProof` JSON object
/// - policy lineage tampering or relaxation when `policy_anchors` are supplied
pub fn verify_ed25519_certificate(
    cert: &JsonValue,
    proof: Option<&JsonValue>,
    policy_anchors: Option<&[JsonValue]>,
    ctx: &CertificateContext,
) -> Verdict {
    let mut vd = Verdict::default();
    let o = match cert.as_object() {
        Some(o) => o,
        None => {
            vd.push("certificate must be a JSON object");
            return vd;
        }
    };
    let required_str = [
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
    ];
    for req in required_str {
        match get_str(o, req) {
            Some(s) if !s.is_empty() => {}
            _ => vd.push(format!("certificate missing or empty string field {}", req)),
        }
    }
    if let Some(ver) = get_str(o, "cert_version") {
        if ver != "1" {
            vd.push(format!("unsupported cert_version {:?} (expected \"1\")", ver));
        }
    }

    let issued_at = match int_field(o, "issued_at") {
        Ok(v) => Some(v),
        Err(e) => {
            vd.push(e);
            None
        }
    };
    let expires_at = match int_field(o, "expires_at") {
        Ok(v) => Some(v),
        Err(e) => {
            vd.push(e);
            None
        }
    };
    let effective_now: Option<i64> = match ctx.now {
        Some(t) => Some(t),
        None => match std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH) {
            Ok(d) => i64::try_from(d.as_secs()).ok(),
            Err(_) => None,
        },
    };
    if let (Some(iat), Some(exp)) = (issued_at, expires_at) {
        if exp < iat {
            vd.push("certificate expires_at precedes issued_at");
        }
        match effective_now {
            Some(now) => {
                if now < iat {
                    vd.push("certificate is not yet valid (now < issued_at)");
                }
                if now > exp {
                    vd.push("certificate has expired (now > expires_at)");
                }
            }
            None => {
                vd.push("system clock unavailable for certificate validity check");
            }
        }
    }

    let issuer_id_u16 = get_u16(o, "issuer_id").unwrap_or(&[]);
    let issuer_id = str_from_u16(issuer_id_u16);
    let pubkey_hex = get_str(o, "issuer_pubkey_hex").unwrap_or_default().to_ascii_lowercase();

    let has_expected_pk = ctx
        .expected_pubkey_hex
        .as_deref()
        .map(|s| !s.trim().is_empty())
        .unwrap_or(false);
    let has_trusted_issuers = !ctx.trusted_issuers.is_empty();
    if !has_expected_pk && !has_trusted_issuers {
        vd.push("missing trust anchor: caller must pin expected_pubkey_hex or supply a non-empty trusted_issuers map");
    }

    if let Some(expected_pk) = &ctx.expected_pubkey_hex {
        if !mac_eq(&pubkey_hex, &expected_pk.trim().to_ascii_lowercase()) {
            vd.push("certificate issuer_pubkey_hex does not match expected public key");
        }
    }
    if !ctx.trusted_issuers.is_empty() {
        match ctx.trusted_issuers.get(issuer_id_u16) {
            None => vd.push(format!("certificate issuer {:?} is not in trusted_issuers", issuer_id)),
            Some(trusted_pk) => {
                if !mac_eq(&pubkey_hex, &trusted_pk.trim().to_ascii_lowercase()) {
                    vd.push(format!(
                        "certificate issuer_pubkey_hex does not match trusted key for issuer {:?}",
                        issuer_id
                    ));
                }
            }
        }
    }

    let pk_bytes = match crate::crypto::hex_decode(&pubkey_hex) {
        Some(b) if b.len() == 32 => Some(b),
        _ => {
            vd.push("issuer_pubkey_hex must be 32 bytes (64 hex chars)");
            None
        }
    };
    let sig_hex = get_str(o, "signature_hex").unwrap_or_default();
    let sig_bytes = match crate::crypto::hex_decode(&sig_hex) {
        Some(b) if b.len() == 64 => Some(b),
        _ => {
            vd.push("signature_hex must be 64 bytes (128 hex chars)");
            None
        }
    };

    if let (Some(pk_b), Some(sig_b)) = (pk_bytes, sig_bytes) {
        let mut pk_arr = [0u8; 32];
        pk_arr.copy_from_slice(&pk_b);
        let mut sig_arr = [0u8; 64];
        sig_arr.copy_from_slice(&sig_b);
        match ed25519_dalek::VerifyingKey::from_bytes(&pk_arr) {
            Err(_) => vd.push("issuer_pubkey_hex is not a valid Ed25519 public key"),
            Ok(vk) => {
                let sig = ed25519_dalek::Signature::from_bytes(&sig_arr);
                let payload = canonical_of(&without(o, &["signature_hex"]));
                let mut msg = Vec::with_capacity(CERT_DOMAIN_PREFIX.len() + payload.len());
                msg.extend_from_slice(CERT_DOMAIN_PREFIX);
                msg.extend_from_slice(payload.as_bytes());
                if vk.verify_strict(&msg, &sig).is_err() {
                    vd.push("Ed25519 signature verification failed (strict check)");
                }
            }
        }
    }

    if let Some(p_val) = proof {
        match p_val.as_object() {
            None => vd.push("supplied proof must be a JSON object"),
            Some(po) => {
                let recomputed_digest = proof_digest(po);
                let cert_pd = get_str(o, "proof_digest").unwrap_or_default();
                if !mac_eq(&recomputed_digest, &cert_pd) {
                    vd.push("certificate proof_digest does not match supplied ActionProof");
                }
                for field in [
                    "action",
                    "agent_id",
                    "capability_id",
                    "capability_digest",
                    "policy_digest",
                    "state_root",
                    "history_hash",
                ] {
                    if get_u16(o, field) != get_u16(po, field) {
                        vd.push(format!("certificate field {} does not match supplied ActionProof", field));
                    }
                }
            }
        }
    }

    if let Some(anchors) = policy_anchors {
        let (lin_vd, root_d, head_d) =
            verify_policy_lineage_inner(anchors, ctx.authority_key.as_deref(), false);
        vd.errors.extend(lin_vd.errors);
        if let Some(cert_root) = get_str(o, "policy_root_digest").filter(|s| !s.is_empty()) {
            if root_d.as_deref() != Some(cert_root.as_str()) {
                vd.push("certificate policy_root_digest does not match PolicyAnchorChain root");
            }
        }
        let cert_pol = get_str(o, "policy_digest").unwrap_or_default();
        if head_d.as_deref() != Some(cert_pol.as_str()) {
            vd.push("certificate policy_digest does not match PolicyAnchorChain head");
        }
    }

    vd
}


// ---------------------------------------------------------------------------
// Durable irreversible-action stock cap & signed human-authority replenishments
// ---------------------------------------------------------------------------

const STOCK_DOMAIN_PREFIX: &[u8] = b"verbound:stock-replenishment:v1:";

fn parse_nonneg_decimal_val(v: &JsonValue, field: &str) -> Result<crate::json::Decimal, String> {
    let parsed = match v {
        JsonValue::Str(u) => {
            let s = String::from_utf16_lossy(u);
            Num::parse(&s)
        }
        JsonValue::Int(s) => Num::parse(s),
        _ => None,
    };
    match parsed {
        Some(Num::Finite(d)) if !d.neg || d.is_zero() => Ok(d),
        Some(Num::Finite(_)) => Err(format!("{} must be >= 0", field)),
        _ => Err(format!("{} must be a finite non-negative decimal", field)),
    }
}

pub fn stock_record_hash(o: &Obj) -> String {
    sha256_hex(canonical_of(&without(o, &["record_hash", "signature_hex"])).as_bytes())
}

#[derive(Debug, Clone, Default)]
pub struct StockReplenishmentContext {
    pub trusted_authorities: BTreeMap<Vec<u16>, String>,
    pub expected_seq: Option<i64>,
    pub expected_prev_hash: Option<Vec<u16>>,
    pub seen_ids: BTreeSet<Vec<u16>>,
    pub expected_scope: Option<Vec<u16>>,
    pub now: Option<i64>,
}

/// Verify a single Ed25519-signed human-authority stock replenishment record (fail closed).
pub fn verify_stock_replenishment(
    record: &JsonValue,
    ctx: &StockReplenishmentContext,
) -> Verdict {
    let mut vd = Verdict::default();
    if ctx.trusted_authorities.is_empty() {
        vd.push("no trusted human authorities configured (fail closed)");
    }
    let o = match record.as_object() {
        Some(o) => o,
        None => {
            vd.push("replenishment record must be a JSON object");
            return vd;
        }
    };

    let required_str = [
        "record_version",
        "prev_hash",
        "replenishment_id",
        "scope",
        "authority_id",
        "authority_pubkey_hex",
        "add_amount",
        "reason",
        "record_hash",
        "signature_hex",
    ];
    for req in required_str {
        match get_str(o, req) {
            Some(s) if !s.is_empty() => {}
            _ => vd.push(format!("replenishment missing or empty string field {}", req)),
        }
    }
    if let Some(ver) = get_str(o, "record_version") {
        if ver != "1" {
            vd.push(format!("unsupported record_version {:?} (expected \"1\")", ver));
        }
    }

    let seq = match int_field(o, "seq") {
        Ok(v) => Some(v),
        Err(e) => {
            vd.push(e);
            None
        }
    };
    if let Some(s) = seq {
        if s < 0 {
            vd.push("seq must be >= 0");
        }
        if let Some(exp) = ctx.expected_seq {
            if s != exp {
                vd.push(format!("seq mismatch: got {}, expected {}", s, exp));
            }
        }
    }

    if let Some(exp_prev) = &ctx.expected_prev_hash {
        if get_u16(o, "prev_hash") != Some(exp_prev.as_slice()) {
            vd.push("prev_hash mismatch (broken replenishment chain)");
        }
    }

    if let Some(exp_scope) = &ctx.expected_scope {
        if get_u16(o, "scope") != Some(exp_scope.as_slice()) {
            vd.push("scope mismatch");
        }
    }

    if let Some(rid) = get_u16(o, "replenishment_id") {
        if ctx.seen_ids.contains(rid) {
            vd.push(format!("replayed replenishment_id {:?}", str_from_u16(rid)));
        }
    }

    let add_calls = match int_field(o, "add_calls") {
        Ok(v) if v >= 0 => Some(v),
        Ok(_) => {
            vd.push("add_calls must be >= 0");
            None
        }
        Err(e) => {
            vd.push(e);
            None
        }
    };

    let add_amount = match get(o, "add_amount") {
        Some(v) => match parse_nonneg_decimal_val(v, "add_amount") {
            Ok(d) => Some(d),
            Err(e) => {
                vd.push(e);
                None
            }
        },
        None => None,
    };

    if let (Some(ac), Some(aa)) = (add_calls, &add_amount) {
        if ac == 0 && aa.is_zero() {
            vd.push("replenishment must add positive calls or positive amount");
        }
    }

    let issued_at = match int_field(o, "issued_at") {
        Ok(v) => Some(v),
        Err(e) => {
            vd.push(e);
            None
        }
    };
    let expires_at = match int_field(o, "expires_at") {
        Ok(v) => Some(v),
        Err(e) => {
            vd.push(e);
            None
        }
    };
    if let (Some(iat), Some(exp)) = (issued_at, expires_at) {
        if exp < iat {
            vd.push("replenishment expires_at precedes issued_at");
        }
        if let Some(now) = ctx.now {
            if now < iat {
                vd.push("replenishment is not yet valid (now < issued_at)");
            }
            if now > exp {
                vd.push("replenishment has expired (now > expires_at)");
            }
        }
    }

    let auth_id_u16 = get_u16(o, "authority_id").unwrap_or(&[]);
    let auth_id = str_from_u16(auth_id_u16);
    let pubkey_hex = get_str(o, "authority_pubkey_hex")
        .unwrap_or_default()
        .to_ascii_lowercase();

    if !ctx.trusted_authorities.is_empty() {
        match ctx.trusted_authorities.get(auth_id_u16) {
            None => vd.push(format!("authority_id {:?} is not in trusted_authorities", auth_id)),
            Some(trusted_pk) => {
                if !mac_eq(&pubkey_hex, &trusted_pk.trim().to_ascii_lowercase()) {
                    vd.push(format!(
                        "authority_pubkey_hex does not match pinned key for {:?}",
                        auth_id
                    ));
                }
            }
        }
    }

    if let Some(stored_hash) = get_str(o, "record_hash") {
        let expected_hash = stock_record_hash(o);
        if !mac_eq(&stored_hash, &expected_hash) {
            vd.push("record_hash mismatch (tampered replenishment record)");
        }
    }

    let pk_bytes = match crate::crypto::hex_decode(&pubkey_hex) {
        Some(b) if b.len() == 32 => Some(b),
        _ => {
            vd.push("authority_pubkey_hex must be 32 bytes (64 hex chars)");
            None
        }
    };
    let sig_hex = get_str(o, "signature_hex").unwrap_or_default();
    let sig_bytes = match crate::crypto::hex_decode(&sig_hex) {
        Some(b) if b.len() == 64 => Some(b),
        _ => {
            vd.push("signature_hex must be 64 bytes (128 hex chars)");
            None
        }
    };

    if let (Some(pk_b), Some(sig_b)) = (pk_bytes, sig_bytes) {
        let mut pk_arr = [0u8; 32];
        pk_arr.copy_from_slice(&pk_b);
        let mut sig_arr = [0u8; 64];
        sig_arr.copy_from_slice(&sig_b);
        match ed25519_dalek::VerifyingKey::from_bytes(&pk_arr) {
            Err(_) => vd.push("authority_pubkey_hex is not a valid Ed25519 public key"),
            Ok(vk) => {
                let sig = ed25519_dalek::Signature::from_bytes(&sig_arr);
                let payload = canonical_of(&without(o, &["signature_hex"]));
                let mut msg = Vec::with_capacity(STOCK_DOMAIN_PREFIX.len() + payload.len());
                msg.extend_from_slice(STOCK_DOMAIN_PREFIX);
                msg.extend_from_slice(payload.as_bytes());
                if vk.verify_strict(&msg, &sig).is_err() {
                    vd.push("Ed25519 signature verification failed (strict check)");
                }
            }
        }
    }

    vd
}

const USAGE_RECORD_DOMAIN: &str = "verbound:usage-record:v1:";
const USAGE_ROW_SEAL_DOMAIN: &str = "verbound:usage-row:v1:";
const USAGE_HEAD_SEAL_DOMAIN: &str = "verbound:usage-head:v1:";
const STOCK_POLICY_DOMAIN: &str = "verbound:stock-policy:v1:";

fn is_hex64(s: &str) -> bool {
    s.len() == 64 && crate::crypto::hex_decode(s).is_some()
}

fn usage_record_hash(o: &BTreeMap<Vec<u16>, JsonValue>) -> String {
    let payload = canonical_of(&without(o, &["record_hash", "seal_mac"]));
    let mut msg = String::with_capacity(USAGE_RECORD_DOMAIN.len() + payload.len());
    msg.push_str(USAGE_RECORD_DOMAIN);
    msg.push_str(&payload);
    sha256_hex(msg.as_bytes())
}

fn usage_row_seal(seal_key: &[u8], scope: &str, seq: i64, record_hash: &str) -> String {
    let msg = format!("{}{}:{}:{}", USAGE_ROW_SEAL_DOMAIN, scope, seq, record_hash);
    hmac_sha256_hex(seal_key, msg.as_bytes())
}

fn usage_head_seal(seal_key: &[u8], scope: &str, usage_count: i64, head_hash: &str) -> String {
    let msg = format!("{}{}:{}:{}", USAGE_HEAD_SEAL_DOMAIN, scope, usage_count, head_hash);
    hmac_sha256_hex(seal_key, msg.as_bytes())
}

fn stock_policy_hash(o: &BTreeMap<Vec<u16>, JsonValue>) -> String {
    let mut core: BTreeMap<Vec<u16>, JsonValue> = BTreeMap::new();
    for k in [
        "scope",
        "max_irreversible_calls",
        "max_irreversible_amount",
        "trusted_authorities",
    ] {
        let ku = u16_from_str(k);
        if let Some(v) = o.get(&ku) {
            core.insert(ku, v.clone());
        }
    }
    let payload = canonical_of(&core);
    let mut msg = String::with_capacity(STOCK_POLICY_DOMAIN.len() + payload.len());
    msg.push_str(STOCK_POLICY_DOMAIN);
    msg.push_str(&payload);
    sha256_hex(msg.as_bytes())
}

fn stock_policy_seal(seal_key: &[u8], scope: &str, record_hash: &str) -> String {
    let msg = format!("{}{}:{}", STOCK_POLICY_DOMAIN, scope, record_hash);
    hmac_sha256_hex(seal_key, msg.as_bytes())
}

/// Verify a durable irreversible-action stock ledger payload (JSON object):
/// - verifies the hash-chained Ed25519-signed human-authority replenishment chain
/// - when `require_usage_chain` is true (or `usage_head`, `usage_seal_key_hex`, or chained
///   usage fields are present), verifies the SHA-256 hash chain and HMAC-SHA256 row seals on
///   `usage_records` against the HMAC-sealed `usage_head` row count and head hash
/// - when `stock_policy` is provided, verifies its SHA-256 hash, HMAC-SHA256 seal, and
///   consistency with the top-level policy and `trusted_authorities`
/// - sums ALL historical usage_records with no sliding-window cutoff
/// - enforces effective stock caps against consumed + proposed action
pub fn verify_stock_ledger(req: &JsonValue) -> Verdict {
    let mut vd = Verdict::default();
    let o = match req.as_object() {
        Some(o) => o,
        None => {
            vd.push("stock ledger request must be a JSON object");
            return vd;
        }
    };

    let scope_u16 = match get_u16(o, "scope") {
        Some(s) if !s.is_empty() => s.to_vec(),
        _ => {
            vd.push("scope must be a non-empty string");
            Vec::new()
        }
    };

    let initial_max_calls: Option<i64> = match get(o, "initial_max_calls") {
        None | Some(JsonValue::Null) => None,
        Some(JsonValue::Int(n)) => match n.parse::<i64>() {
            Ok(v) if v >= 0 => Some(v),
            _ => {
                vd.push("initial_max_calls must be a non-negative integer");
                None
            }
        },
        Some(_) => {
            vd.push("initial_max_calls must be an integer or null");
            None
        }
    };

    let initial_max_amount: Option<crate::json::Decimal> = match get(o, "initial_max_amount") {
        None | Some(JsonValue::Null) => None,
        Some(v) => match parse_nonneg_decimal_val(v, "initial_max_amount") {
            Ok(d) => Some(d),
            Err(e) => {
                vd.push(e);
                None
            }
        },
    };

    if initial_max_calls.is_none() && initial_max_amount.is_none() {
        vd.push("at least one of initial_max_calls or initial_max_amount must be set");
    }

    let proposed_calls: i64 = match get(o, "proposed_calls") {
        None | Some(JsonValue::Null) => 0,
        Some(JsonValue::Int(n)) => match n.parse::<i64>() {
            Ok(v) if v >= 0 => v,
            _ => {
                vd.push("proposed_calls must be a non-negative integer");
                0
            }
        },
        Some(_) => {
            vd.push("proposed_calls must be a non-negative integer");
            0
        }
    };

    let proposed_amount: crate::json::Decimal = match get(o, "proposed_amount") {
        None | Some(JsonValue::Null) => crate::json::Decimal::zero(),
        Some(v) => match parse_nonneg_decimal_val(v, "proposed_amount") {
            Ok(d) => d,
            Err(e) => {
                vd.push(e);
                crate::json::Decimal::zero()
            }
        },
    };

    let check_expiry_at: Option<i64> = match get(o, "check_expiry_at") {
        None | Some(JsonValue::Null) => None,
        Some(JsonValue::Int(n)) => match n.parse::<i64>() {
            Ok(v) => Some(v),
            Err(_) => {
                vd.push("check_expiry_at must be an integer");
                None
            }
        },
        Some(_) => {
            vd.push("check_expiry_at must be an integer or null");
            None
        }
    };

    let mut trusted_authorities: BTreeMap<Vec<u16>, String> = BTreeMap::new();
    match get(o, "trusted_authorities") {
        None | Some(JsonValue::Null) => {}
        Some(JsonValue::Object(map)) => {
            for (k, v) in map {
                if let Some(vs) = v.as_str() {
                    trusted_authorities.insert(k.clone(), vs);
                } else {
                    vd.push(format!(
                        "trusted_authorities[{:?}] must be a hex string",
                        str_from_u16(k)
                    ));
                }
            }
        }
        Some(_) => vd.push("trusted_authorities must be an object"),
    }

    let replenishments = match get(o, "replenishments") {
        None | Some(JsonValue::Null) => Vec::new(),
        Some(JsonValue::Array(a)) => a.clone(),
        Some(_) => {
            vd.push("replenishments must be an array");
            Vec::new()
        }
    };

    let usage_records = match get(o, "usage_records") {
        None | Some(JsonValue::Null) => Vec::new(),
        Some(JsonValue::Array(a)) => a.clone(),
        Some(_) => {
            vd.push("usage_records must be an array");
            Vec::new()
        }
    };

    let require_usage_chain = match get(o, "require_usage_chain") {
        None | Some(JsonValue::Null) => false,
        Some(JsonValue::Bool(b)) => *b,
        Some(_) => {
            vd.push("require_usage_chain must be a boolean");
            true
        }
    };

    let usage_head_val = match get(o, "usage_head") {
        None | Some(JsonValue::Null) => None,
        Some(v) => Some(v),
    };
    let seal_key_val = match get(o, "usage_seal_key_hex") {
        None | Some(JsonValue::Null) => None,
        Some(v) => Some(v),
    };
    let stock_policy_val = match get(o, "stock_policy") {
        None | Some(JsonValue::Null) => None,
        Some(v) => Some(v),
    };

    let has_chained_usage_fields = usage_records.iter().any(|u| {
        if let Some(uo) = u.as_object() {
            get(uo, "record_hash").is_some()
                || get(uo, "seal_mac").is_some()
                || get(uo, "prev_hash").is_some()
                || get(uo, "seq").is_some()
        } else {
            false
        }
    });

    let verify_chain = require_usage_chain
        || usage_head_val.is_some()
        || seal_key_val.is_some()
        || has_chained_usage_fields;

    let mut seal_key: Option<Vec<u8>> = None;
    if verify_chain || stock_policy_val.is_some() {
        match seal_key_val.and_then(|v| v.as_str()) {
            None => vd.push("usage_seal_key_hex is required when verifying sealed stock state"),
            Some(hex_s) if hex_s.is_empty() => {
                vd.push("usage_seal_key_hex is required when verifying sealed stock state");
            }
            Some(hex_s) => match crate::crypto::hex_decode(&hex_s) {
                Some(b) if b.len() >= 16 => seal_key = Some(b),
                Some(_) => vd.push("usage_seal_key_hex must decode to at least 16 bytes"),
                None => vd.push("usage_seal_key_hex is not valid hex"),
            },
        }
    }

    // Optional persisted stock_policy verification and consistency cross-check.
    if let Some(pv) = stock_policy_val {
        match pv.as_object() {
            None => vd.push("stock_policy must be an object"),
            Some(po) => {
                let mut pol_ok = true;
                let p_scope = match get_u16(po, "scope") {
                    Some(s) if !s.is_empty() => {
                        if !scope_u16.is_empty() && s != scope_u16.as_slice() {
                            vd.push("stock_policy scope mismatch");
                            pol_ok = false;
                        }
                        if has_unpaired_surrogate(s) {
                            vd.push("stock_policy scope contains an unpaired surrogate");
                            pol_ok = false;
                            String::new()
                        } else {
                            str_from_u16(s)
                        }
                    }
                    _ => {
                        vd.push("stock_policy scope must be a non-empty string");
                        pol_ok = false;
                        String::new()
                    }
                };
                let p_calls: Option<i64> = match get(po, "max_irreversible_calls") {
                    None | Some(JsonValue::Null) => None,
                    Some(JsonValue::Int(n)) => match n.parse::<i64>() {
                        Ok(v) if v >= 0 => Some(v),
                        _ => {
                            vd.push("stock_policy max_irreversible_calls must be a non-negative integer or null");
                            pol_ok = false;
                            None
                        }
                    },
                    Some(_) => {
                        vd.push("stock_policy max_irreversible_calls must be a non-negative integer or null");
                        pol_ok = false;
                        None
                    }
                };
                let p_amt: Option<crate::json::Decimal> = match get(po, "max_irreversible_amount") {
                    None | Some(JsonValue::Null) => None,
                    Some(v) => match parse_nonneg_decimal_val(v, "stock_policy max_irreversible_amount") {
                        Ok(d) => Some(d),
                        Err(e) => {
                            vd.push(e);
                            pol_ok = false;
                            None
                        }
                    },
                };
                if p_calls.is_none() && p_amt.is_none() {
                    vd.push("stock_policy must set at least one of max_irreversible_calls or max_irreversible_amount");
                    pol_ok = false;
                }
                let mut p_auths: BTreeMap<Vec<u16>, String> = BTreeMap::new();
                match get(po, "trusted_authorities") {
                    Some(JsonValue::Object(map)) => {
                        for (k, v) in map {
                            if k.is_empty() {
                                vd.push("stock_policy trusted_authorities contains empty authority_id");
                                pol_ok = false;
                                continue;
                            }
                            match v.as_str() {
                                Some(vs) if is_hex64(&vs) => {
                                    p_auths.insert(k.clone(), vs.to_ascii_lowercase());
                                }
                                _ => {
                                    vd.push(format!(
                                        "stock_policy trusted_authorities[{:?}] must be a 64-char hex pubkey",
                                        str_from_u16(k)
                                    ));
                                    pol_ok = false;
                                }
                            }
                        }
                    }
                    _ => {
                        vd.push("stock_policy trusted_authorities must be an object");
                        pol_ok = false;
                    }
                }
                let p_hash = match get_str(po, "record_hash") {
                    Some(h) if is_hex64(&h) => h,
                    _ => {
                        vd.push("stock_policy record_hash must be a 64-char hex digest");
                        pol_ok = false;
                        String::new()
                    }
                };
                let p_mac = match get_str(po, "seal_mac") {
                    Some(m) if is_hex64(&m) => m,
                    _ => {
                        vd.push("stock_policy seal_mac must be a 64-char hex digest");
                        pol_ok = false;
                        String::new()
                    }
                };
                if pol_ok {
                    if let Some(sk) = &seal_key {
                        let exp_hash = stock_policy_hash(po);
                        if !mac_eq(&p_hash.to_ascii_lowercase(), &exp_hash) {
                            vd.push("stock_policy record_hash mismatch (tampered persisted stock policy)");
                            pol_ok = false;
                        }
                        let exp_mac = stock_policy_seal(sk, &p_scope, &p_hash);
                        if !mac_eq(&p_mac.to_ascii_lowercase(), &exp_mac) {
                            vd.push("stock_policy seal_mac mismatch (tampered policy or wrong seal key)");
                            pol_ok = false;
                        }
                    }
                }
                if pol_ok {
                    if p_calls != initial_max_calls {
                        vd.push("stock_policy max_irreversible_calls does not match initial_max_calls");
                    }
                    match (&p_amt, &initial_max_amount) {
                        (None, None) => {}
                        (Some(a), Some(b)) if a.cmp_value(b) == std::cmp::Ordering::Equal => {}
                        _ => vd.push("stock_policy max_irreversible_amount does not match initial_max_amount"),
                    }
                    let req_auths: BTreeMap<Vec<u16>, String> = trusted_authorities
                        .iter()
                        .map(|(k, v)| (k.clone(), v.to_ascii_lowercase()))
                        .collect();
                    if p_auths != req_auths {
                        vd.push("stock_policy trusted_authorities does not match trusted_authorities");
                    }
                }
            }
        }
    }

    let mut total_repl_calls: i64 = 0;
    let mut total_repl_amount = crate::json::Decimal::zero();
    let mut prev_hash = u16_from_str(GENESIS_HASH);
    let mut seen_ids: BTreeSet<Vec<u16>> = BTreeSet::new();

    for (idx, rec) in replenishments.iter().enumerate() {
        let rctx = StockReplenishmentContext {
            trusted_authorities: trusted_authorities.clone(),
            expected_seq: Some(idx as i64),
            expected_prev_hash: Some(prev_hash.clone()),
            seen_ids: seen_ids.clone(),
            expected_scope: if scope_u16.is_empty() { None } else { Some(scope_u16.clone()) },
            now: check_expiry_at,
        };
        let rv = verify_stock_replenishment(rec, &rctx);
        for e in &rv.errors {
            vd.push(format!("replenishment {}: {}", idx, e));
        }
        if let Some(ro) = rec.as_object() {
            if let Some(rid) = get_u16(ro, "replenishment_id") {
                if !rid.is_empty() {
                    seen_ids.insert(rid.to_vec());
                }
            }
            prev_hash = get_u16(ro, "record_hash").map(|s| s.to_vec()).unwrap_or_default();
            if rv.ok() {
                if let Ok(ac) = int_field(ro, "add_calls") {
                    match total_repl_calls.checked_add(ac) {
                        Some(s) => total_repl_calls = s,
                        None => vd.push("replenished calls overflow"),
                    }
                }
                if let Some(av) = get(ro, "add_amount") {
                    if let Ok(ad) = parse_nonneg_decimal_val(av, "add_amount") {
                        match total_repl_amount.checked_add_nonneg(&ad) {
                            Some(s) => total_repl_amount = s,
                            None => vd.push("replenished amount arithmetic overflow"),
                        }
                    }
                }
            }
        } else {
            prev_hash = Vec::new();
        }
    }

    // Verify sealed usage_head when usage chain verification is active.
    let mut head_count: Option<i64> = None;
    let mut head_hash: Option<String> = None;
    if verify_chain {
        match usage_head_val.and_then(|v| v.as_object()) {
            None => vd.push("usage_head is required when verifying sealed usage chain (fail closed)"),
            Some(ho) => {
                let uh_scope = match get_u16(ho, "scope") {
                    Some(s) if !s.is_empty() => {
                        if !scope_u16.is_empty() && s != scope_u16.as_slice() {
                            vd.push("usage_head scope mismatch");
                        }
                        if has_unpaired_surrogate(s) {
                            vd.push("usage_head scope contains an unpaired surrogate");
                            None
                        } else {
                            Some(str_from_u16(s))
                        }
                    }
                    _ => {
                        vd.push("usage_head scope must be a non-empty string");
                        None
                    }
                };
                match int_field(ho, "usage_count") {
                    Ok(c) if c >= 0 => head_count = Some(c),
                    _ => vd.push("usage_head usage_count must be a non-negative integer"),
                }
                match get_str(ho, "head_hash") {
                    Some(h) if is_hex64(&h) => {
                        if head_count == Some(0) && h != GENESIS_HASH {
                            vd.push("usage_head head_hash must equal GENESIS_HASH when usage_count is 0");
                        }
                        head_hash = Some(h);
                    }
                    _ => vd.push("usage_head head_hash must be a 64-char hex digest"),
                }
                match get_str(ho, "seal_mac") {
                    Some(m) if is_hex64(&m) => {
                        if let (Some(sk), Some(sc), Some(hc), Some(hh)) =
                            (&seal_key, &uh_scope, head_count, &head_hash)
                        {
                            let exp_mac = usage_head_seal(sk, sc, hc, hh);
                            if !mac_eq(&m.to_ascii_lowercase(), &exp_mac) {
                                vd.push("usage_head seal_mac mismatch (tampered usage head or wrong seal key)");
                            }
                        }
                    }
                    _ => vd.push("usage_head seal_mac must be a 64-char hex digest"),
                }
            }
        }
    }

    // Sum ALL historical usage records (no sliding-window cutoff) and verify chain if active.
    let mut consumed_calls: i64 = 0;
    let mut consumed_amount = crate::json::Decimal::zero();
    let mut usage_prev_hash = GENESIS_HASH.to_string();
    let mut chained_count: i64 = 0;

    for (idx, u) in usage_records.iter().enumerate() {
        let uo = match u.as_object() {
            Some(uo) => uo,
            None => {
                vd.push(format!("usage {}: must be an object", idx));
                continue;
            }
        };

        if verify_chain {
            chained_count += 1;
            let u_scope = match get_u16(uo, "scope") {
                Some(s) if !s.is_empty() => {
                    if !scope_u16.is_empty() && s != scope_u16.as_slice() {
                        vd.push(format!("usage {}: scope mismatch", idx));
                    }
                    if has_unpaired_surrogate(s) {
                        vd.push(format!("usage {}: scope contains an unpaired surrogate", idx));
                        None
                    } else {
                        Some(str_from_u16(s))
                    }
                }
                _ => {
                    vd.push(format!("usage {}: scope must be a non-empty string", idx));
                    None
                }
            };

            let u_seq = match int_field(uo, "seq") {
                Ok(s) => {
                    if s != idx as i64 {
                        vd.push(format!(
                            "usage {}: seq mismatch: got {}, expected {} (deleted or reordered row)",
                            idx, s, idx
                        ));
                    }
                    Some(s)
                }
                Err(e) => {
                    vd.push(format!("usage {}: {}", idx, e));
                    None
                }
            };

            match get_str(uo, "prev_hash") {
                Some(ph) if is_hex64(&ph) => {
                    if ph != usage_prev_hash {
                        vd.push(format!("usage {}: prev_hash mismatch (broken usage chain)", idx));
                    }
                }
                _ => vd.push(format!("usage {}: prev_hash must be a 64-char hex digest", idx)),
            }

            for req_str in ["principal_id", "root_token_id", "action", "tx_id"] {
                if get_str(uo, req_str).is_none() {
                    vd.push(format!("usage {}: {} must be a string", idx, req_str));
                }
            }

            match get(uo, "ts") {
                Some(JsonValue::Int(_)) => {}
                Some(JsonValue::Float(f)) if f.is_finite() => {}
                _ => vd.push(format!("usage {}: ts must be a finite number", idx)),
            }

            match get(uo, "calls") {
                Some(JsonValue::Int(n)) => match n.parse::<i64>() {
                    Ok(c) if c >= 0 => match consumed_calls.checked_add(c) {
                        Some(s) => consumed_calls = s,
                        None => vd.push("consumed calls overflow"),
                    },
                    _ => vd.push(format!("usage {}: calls must be a non-negative integer", idx)),
                },
                _ => vd.push(format!("usage {}: calls must be a non-negative integer", idx)),
            }

            match get(uo, "amount") {
                None | Some(JsonValue::Null) => vd.push(format!("usage {}: amount is required", idx)),
                Some(av) => match parse_nonneg_decimal_val(av, &format!("usage {} amount", idx)) {
                    Ok(ad) => match consumed_amount.checked_add_nonneg(&ad) {
                        Some(s) => consumed_amount = s,
                        None => vd.push("consumed amount arithmetic overflow"),
                    },
                    Err(e) => vd.push(e),
                },
            }

            let u_hash = match get_str(uo, "record_hash") {
                Some(h) if is_hex64(&h) => {
                    let exp_h = usage_record_hash(uo);
                    if !mac_eq(&h.to_ascii_lowercase(), &exp_h) {
                        vd.push(format!("usage {}: record_hash mismatch (tampered usage row)", idx));
                    }
                    usage_prev_hash = h.clone();
                    Some(h)
                }
                _ => {
                    vd.push(format!("usage {}: record_hash must be a 64-char hex digest", idx));
                    usage_prev_hash = String::new();
                    None
                }
            };

            match get_str(uo, "seal_mac") {
                Some(m) if is_hex64(&m) => {
                    if let (Some(sk), Some(sc), Some(sq), Some(rh)) =
                        (&seal_key, &u_scope, u_seq, &u_hash)
                    {
                        let exp_m = usage_row_seal(sk, sc, sq, rh);
                        if !mac_eq(&m.to_ascii_lowercase(), &exp_m) {
                            vd.push(format!(
                                "usage {}: seal_mac mismatch (forged usage row or wrong seal key)",
                                idx
                            ));
                        }
                    }
                }
                _ => vd.push(format!("usage {}: seal_mac must be a 64-char hex digest", idx)),
            }
        } else {
            if let Some(us) = get_u16(uo, "scope") {
                if !scope_u16.is_empty() && us != scope_u16.as_slice() {
                    continue;
                }
            }
            match get(uo, "calls") {
                None | Some(JsonValue::Null) => match consumed_calls.checked_add(1) {
                    Some(s) => consumed_calls = s,
                    None => vd.push("consumed calls overflow"),
                },
                Some(JsonValue::Int(n)) => match n.parse::<i64>() {
                    Ok(c) if c >= 0 => match consumed_calls.checked_add(c) {
                        Some(s) => consumed_calls = s,
                        None => vd.push("consumed calls overflow"),
                    },
                    _ => vd.push(format!("usage {}: calls must be a non-negative integer", idx)),
                },
                Some(_) => vd.push(format!("usage {}: calls must be a non-negative integer", idx)),
            }
            if let Some(av) = get(uo, "amount") {
                match parse_nonneg_decimal_val(av, &format!("usage {} amount", idx)) {
                    Ok(ad) => match consumed_amount.checked_add_nonneg(&ad) {
                        Some(s) => consumed_amount = s,
                        None => vd.push("consumed amount arithmetic overflow"),
                    },
                    Err(e) => vd.push(e),
                }
            }
        }
    }

    if verify_chain {
        if let (Some(hc), Some(hh)) = (head_count, &head_hash) {
            if chained_count != hc {
                vd.push(format!(
                    "usage_head count mismatch: ledger has {} rows, sealed head expects {} (deleted or truncated usage rows)",
                    chained_count, hc
                ));
            }
            if !mac_eq(&usage_prev_hash.to_ascii_lowercase(), &hh.to_ascii_lowercase()) {
                vd.push("usage_head head_hash mismatch: tail usage record does not match sealed head (deleted, truncated, or replaced usage rows)");
            }
        }
    }

    if let Some(init_c) = initial_max_calls {
        match init_c.checked_add(total_repl_calls) {
            None => vd.push("effective stock calls overflow"),
            Some(eff_c) => {
                if consumed_calls > eff_c {
                    vd.push(format!(
                        "irreversible stock calls already exceeded: consumed {} > effective cap {}",
                        consumed_calls, eff_c
                    ));
                } else {
                    match consumed_calls.checked_add(proposed_calls) {
                        None => vd.push("proposed calls overflow"),
                        Some(proj) if proj > eff_c => vd.push(format!(
                            "irreversible stock calls exhausted: {} + {} > effective cap {}",
                            consumed_calls, proposed_calls, eff_c
                        )),
                        _ => {}
                    }
                }
            }
        }
    }

    if let Some(init_a) = initial_max_amount {
        match init_a.checked_add_nonneg(&total_repl_amount) {
            None => vd.push("effective stock amount overflow"),
            Some(eff_a) => {
                if consumed_amount.cmp_value(&eff_a) == std::cmp::Ordering::Greater {
                    vd.push("irreversible stock amount already exceeded");
                } else {
                    match consumed_amount.checked_add_nonneg(&proposed_amount) {
                        None => vd.push("proposed amount overflow"),
                        Some(proj) if proj.cmp_value(&eff_a) == std::cmp::Ordering::Greater => {
                            vd.push("irreversible stock amount exhausted");
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    vd
}
