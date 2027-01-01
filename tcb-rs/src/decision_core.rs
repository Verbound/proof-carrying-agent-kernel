//! Verbound v0.15.0 — Verus-checked Rust decision core.
//!
//! This module is called by `verifier.rs` inside `verbound-tcb` for:
//! 1. `decide_capability_chain`
//! 2. `decide_action_proof`
//! 3. `decide_policy_refinement`
//! 4. `decide_policy_lineage`
//! 5. `decide_ledger_chain`
//! 6. `prepare_ledger_flags`
//! 7. Ledger field extraction, assembly, and object key ordering (v0.12.0 + v0.13.0):
//!    `JsonKey` (`PartialEq`, `Eq`, `PartialOrd`, `Ord`), `utf16_lossy_bytes`, `lookup_ascii`,
//!    `present_ascii`, `lossy_str_ascii`, `u16_str_ascii`, `extract_ledger_entry`,
//!    `extract_ledger_entries`, and `assemble_ledger_raw` (with `JsonKey` and `JsonValue`
//!    defined in this file and re-exported by `json.rs`).
//!
//! For the four Layer 1 procedures above, this module is the sole Layer 1
//! acceptance path while `verifier.rs` still performs fail-closed rejections on
//! malformed inputs, missing fields, and parse errors. For ledger chains,
//! `decide_ledger_chain` remains the sole ledger acceptance path (reached via
//! separate calls from `verify_ledger_chain`); the ledger adapter in `verifier.rs` performs no
//! independent fail-closed rejections — it formats and returns the reasons from
//! `decide_ledger_chain` (and computes `ledger_entry_hash` and
//! `ledger_signature`), while `main.rs` (`handle`, `arr`, `key_from`) and
//! `json.rs` (`parse`) reject non-UTF-8 stdin, invalid JSON, non-object
//! requests, missing/unknown `op`, missing/non-array `entries`, and malformed
//! `signing_key_hex`/`signing_key_utf8`.
//!
//! Scope, assumptions, and residual trusted base:
//! * Verus checks this Rust source file (`tcb-rs/src/decision_core.rs`):
//!   zero `admit`, `assume`, `external_body`, or `assume_specification` in `decision_core.rs`,
//!   and no `vstd` changes. The check relies on `vstd`'s specifications for `BTreeMap`
//!   (including `btree_map_get_ensures` and `btree_map_inv`), `Vec`, `String`
//!   (`as_str`/`as_bytes`/`encode_utf8`), integer operations, and `vstd`'s ordering-spec traits
//!   and laws (`PartialEqSpec`, `PartialOrdSpec`, `OrdSpec`, `PartialEqSpecImpl`,
//!   `PartialOrdSpecImpl`, `OrdSpecImpl`, `obeys_cmp`, `obeys_cmp_deep_eq`, `obeys_eq`,
//!   `obeys_cmp_ord`, `obeys_cmp_partial_ord`, `obeys_partial_cmp_spec_properties`, and
//!   `lemma_ref_obeys_cmp_spec`), all of which remain trusted. The ordering laws
//!   (`obeys_cmp::<JsonKey>()` and `obeys_cmp_deep_eq::<JsonKey>()`) are proved for `JsonKey`
//!   inside `verus!` via proved project lemmas (`lemma_seq_u16_cmp_eq`,
//!   `lemma_seq_u16_cmp_antisym`, `lemma_seq_u16_cmp_trans`, `lemma_json_key_obeys_cmp`, plus
//!   lexicographic characterization `lemma_seq_u16_cmp_lex_from` and
//!   `lemma_seq_u16_cmp_lexicographic`).
//! * For the five decision functions and `prepare_ledger_flags`, Verus checks
//!   panic-freedom, termination, and one-directional acceptance soundness
//!   (empty reasons or `None` implies the specification holds; completeness,
//!   functional correctness, and rejection-reason correspondence are not
//!   proved).
//! * Verus checks the Rust source of `tcb-rs/src/decision_core.rs`, including `JsonKey`
//!   (`PartialEq`, `Eq`, `PartialOrd`, `Ord`), `utf16_lossy_bytes`, `lookup_ascii`,
//!   `present_ascii`, `lossy_str_ascii`, `u16_str_ascii`, `extract_ledger_entry`,
//!   `extract_ledger_entries`, and `assemble_ledger_raw`, for panic-freedom, termination, and
//!   view-level correspondence postconditions (`extracted_entry_matches` and
//!   `assembled_entry_matches`) relating each extracted ledger field to the `JsonValue` map view
//!   (or its defined missing/wrong-type/non-object default) and each assembled `LedgerRawEntry`
//!   field to its inputs, relative to the shared `JsonValue` model and `vstd` specifications;
//!   `json.rs` is not proved to implement that model. For stored `entry_hash` and `signature`,
//!   correspondence is to `utf16_lossy_spec` of the map values, not a lossless read; lossy
//!   conversion can map different inputs to the same bytes. Whole-file Verus run:
//!   140 verified, 0 errors.
//! * These postconditions are conditional. They hold only if every ledger entry's top-level
//!   `JsonValue::Object` map produced by the unchecked parser satisfies `vstd`'s `BTreeMap`
//!   well-formedness invariant (`btree_map_inv`). The assembly postcondition also requires
//!   equal-length extracted and crypto inputs; `verify_ledger_chain` builds one crypto input
//!   per entry, which is not checked (pre-existing, not new in v0.13). No checked code
//!   establishes these conditions: the only caller, `verify_ledger_chain` in unchecked
//!   `verifier.rs`, does not prove them, so they are trusted assumptions.
//! * If a request object repeats a key, the unchecked parser keeps the last value. The
//!   postconditions describe that collapsed map, not the request text, and say nothing about
//!   which duplicate a request carried.
//! * Correspondence is to the `JsonValue` map view, not to the JSON request text, and is not
//!   functional correctness. One-directional acceptance soundness does NOT apply to the
//!   extraction and assembly functions. Equivalence of `utf16_lossy_bytes` to
//!   `String::from_utf16_lossy` is tested (270,273,857 cases, 0 mismatches), not proved.
//! * `JsonKey::cmp` is proved inside `verus!` to equal the lexicographic specification
//!   `seq_u16_lex_lt` over `Seq<u16>` (first differing unit decides; shorter prefix sorts first).
//!   Agreement with `std`'s `Vec<u16>::cmp` is not proved inside Verus (`vstd` has no
//!   `OrdSpecImpl` for `Vec<u16>`); it is tested on 1,672,400 code-unit sequence pairs (exhaustive length 0–3 over nine boundary
//!   code units, plus 1,000,000 randomized; 0 mismatches), and on 100 ordering-targeted
//!   JSON objects compared against v0.12.0 across nine categories (0 diffs): empty key (10), prefix keys (12), keys differing only in the last code unit (12), code units `>0x7F` and `>0x7FF` (12), lone and paired surrogates as `\uD800`-style escapes (14), keys whose UTF-8 byte order differs from UTF-16 order such as `U+FF61` vs a surrogate pair (12), duplicate keys (12), nested objects (10), and 35-key permutations (6).
//! * `verify_ledger_chain` makes separate calls, in order: `extract_ledger_entries` (once) → crypto
//!   inputs (`ledger_entry_hash`, `ledger_signature`) → `assemble_ledger_raw` →
//!   `prepare_ledger_flags` → `decide_ledger_chain`. `ledger_entry_hash` still reads the eleven
//!   body fields itself, separately from the checked extraction; the checked extraction does not
//!   cover what is hashed.
//! * `JsonKey` and `JsonValue` are defined in this checked file, but the parser and canonical
//!   serializer in `json.rs` remain unchecked; checking `decision_core.rs` does not mean
//!   `json.rs` is checked. Manually written `Clone` and `Debug` for `JsonKey`, and `Clone`,
//!   `Debug`, and `PartialEq` for `JsonValue`, outside `verus!`, remain unchecked trusted glue.
//! * Cryptographic validity (MACs, SHA-256 digests, HMAC signatures, Ed25519) and
//!   adapter-computed inputs are passed in by `verifier.rs`. Checking `decision_core.rs` is not
//!   a proof of `verify_ledger_chain` in `verifier.rs`, ledger hashing, canonical JSON, SHA-256,
//!   HMAC, `json.rs`, `crypto.rs`, `main.rs`, `lib.rs`, or the compiled binary.
//! * JSON/decimal parsing (`json.rs`), the `verifier.rs` adapter (including the remaining ledger
//!   adapter) and remaining operations (`verify_ed25519_certificate`,
//!   `verify_stock_replenishment`, `verify_stock_ledger`), `crypto.rs`, `ed25519-dalek`,
//!   `main.rs`, `lib.rs`, the hand-written `JsonKey` (`Clone`, `Debug`) and `JsonValue`
//!   (`Clone`, `Debug`, `PartialEq`) impls outside `verus!`, the `json.rs` re-exports, Python
//!   kernel and `cryptography`, `rustc`/LLVM/linker, Verus/Z3/`vstd`, key storage, SQLite, and
//!   the host OS remain in the trusted base.
//! * No timing claim is made for the extraction, assembly, or comparison functions; a length
//!   mismatch in `bytes_eq_no_early_exit` returns early.

use vstd::prelude::*;

verus! {

use std::cmp::Ordering;
use std::collections::BTreeMap;

// `vstd::std_specs::btree` is only present when Verus runs (with `verus_keep_ghost`);
// standard `cargo build` compiles `decision_core.rs` against the runtime `vstd` crate
// where this ghost-spec module is not exported, so the import is gated accordingly.
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::*;
#[cfg(verus_keep_ghost)]
use vstd::laws_cmp::{obeys_cmp, obeys_cmp_deep_eq};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::{PartialEqSpec, PartialOrdSpec, OrdSpec};
#[cfg(verus_keep_ghost)]
use vstd::laws_eq::*;
#[cfg(verus_keep_ghost)]
use vstd::laws_cmp::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::encode_utf8;

/// Parsed JSON value shared with `json.rs` (which re-exports this type and keeps the
/// unchecked parser). `Clone`, `Debug`, and `PartialEq` are implemented by hand outside
/// `verus!` because Verus rejects `#[derive(Clone, Debug)]` on recursive enums inside
/// `verus!`.
/// Map key for `JsonValue::Object`. `PartialEq`, `Eq`, `PartialOrd`, and `Ord` are
/// implemented and proved inside `verus!`. `Clone` and `Debug` are implemented by hand
/// outside `verus!` (unchecked trusted glue).
pub struct JsonKey(pub Vec<u16>);

impl View for JsonKey {
    type V = Seq<u16>;
    open spec fn view(&self) -> Seq<u16> { self.0@ }
}

impl DeepView for JsonKey {
    type V = Seq<u16>;
    open spec fn deep_view(&self) -> Seq<u16> { self.0@ }
}

pub open spec fn seq_u16_cmp(a: Seq<u16>, b: Seq<u16>, i: int) -> Ordering
    decreases a.len() - i,
{
    if i < 0 { Ordering::Equal }
    else if i >= a.len() && i >= b.len() { Ordering::Equal }
    else if i >= a.len() { Ordering::Less }
    else if i >= b.len() { Ordering::Greater }
    else if a[i] < b[i] { Ordering::Less }
    else if a[i] > b[i] { Ordering::Greater }
    else { seq_u16_cmp(a, b, i + 1) }
}

impl PartialEq for JsonKey {
    fn eq(&self, other: &Self) -> (res: bool)
        ensures res <==> (self@ == other@),
    {
        if self.0.len() != other.0.len() { return false; }
        let mut i: usize = 0;
        while i < self.0.len()
            invariant
                i <= self.0.len(),
                self.0.len() == other.0.len(),
                forall|j: int| 0 <= j < i ==> self.0@[j] == other.0@[j],
            decreases self.0.len() - i,
        {
            if self.0[i] != other.0[i] { return false; }
            i = i + 1;
        }
        assert(self@ =~= other@);
        true
    }
}

impl Eq for JsonKey {}

#[cfg(verus_keep_ghost)]
impl vstd::std_specs::cmp::PartialEqSpecImpl for JsonKey {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool { self@ == other@ }
}

impl PartialOrd for JsonKey {
    fn partial_cmp(&self, other: &Self) -> (res: Option<Ordering>)
        ensures res == Some(seq_u16_cmp(self@, other@, 0)),
    {
        Some(self.cmp(other))
    }
}

#[cfg(verus_keep_ghost)]
impl vstd::std_specs::cmp::PartialOrdSpecImpl for JsonKey {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    open spec fn partial_cmp_spec(&self, other: &Self) -> Option<Ordering> {
        Some(seq_u16_cmp(self@, other@, 0))
    }
}

impl Ord for JsonKey {
    fn cmp(&self, other: &Self) -> (res: Ordering)
        ensures res == seq_u16_cmp(self@, other@, 0),
    {
        let mut i: usize = 0;
        while i < self.0.len() && i < other.0.len()
            invariant
                i <= self.0.len(),
                i <= other.0.len(),
                seq_u16_cmp(self@, other@, i as int) == seq_u16_cmp(self@, other@, 0),
            decreases self.0.len() - i,
        {
            if self.0[i] < other.0[i] { return Ordering::Less; }
            if self.0[i] > other.0[i] { return Ordering::Greater; }
            i = i + 1;
        }
        if self.0.len() < other.0.len() { Ordering::Less }
        else if self.0.len() > other.0.len() { Ordering::Greater }
        else { Ordering::Equal }
    }
}

#[cfg(verus_keep_ghost)]
impl vstd::std_specs::cmp::OrdSpecImpl for JsonKey {
    open spec fn obeys_cmp_spec() -> bool { true }
    open spec fn cmp_spec(&self, other: &Self) -> Ordering {
        seq_u16_cmp(self@, other@, 0)
    }
}

proof fn lemma_seq_u16_cmp_eq(a: Seq<u16>, b: Seq<u16>, i: int)
    requires 0 <= i <= a.len() && 0 <= i <= b.len(),
    ensures (seq_u16_cmp(a, b, i) is Equal) <==> (a.len() == b.len() && forall|j: int| i <= j < a.len() ==> a[j] == b[j]),
    decreases (if i <= a.len() { a.len() - i } else { 0 }),
{
    if i >= a.len() && i >= b.len() {}
    else if i >= a.len() || i >= b.len() {}
    else if a[i] < b[i] || a[i] > b[i] {}
    else { lemma_seq_u16_cmp_eq(a, b, i + 1); }
}

proof fn lemma_seq_u16_cmp_antisym(a: Seq<u16>, b: Seq<u16>, i: int)
    requires 0 <= i,
    ensures
        seq_u16_cmp(a, b, i) is Less <==> seq_u16_cmp(b, a, i) is Greater,
        seq_u16_cmp(a, b, i) is Equal <==> seq_u16_cmp(b, a, i) is Equal,
    decreases (if i <= a.len() { a.len() - i } else { 0 }),
{
    if i >= a.len() && i >= b.len() {}
    else if i >= a.len() || i >= b.len() {}
    else if a[i] < b[i] || a[i] > b[i] {}
    else { lemma_seq_u16_cmp_antisym(a, b, i + 1); }
}

proof fn lemma_seq_u16_cmp_trans(a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, i: int)
    requires
        0 <= i,
        seq_u16_cmp(a, b, i) is Less || seq_u16_cmp(a, b, i) is Equal,
        seq_u16_cmp(b, c, i) is Less || seq_u16_cmp(b, c, i) is Equal,
    ensures
        seq_u16_cmp(a, c, i) is Less || seq_u16_cmp(a, c, i) is Equal,
        (seq_u16_cmp(a, b, i) is Less || seq_u16_cmp(b, c, i) is Less) ==> seq_u16_cmp(a, c, i) is Less,
    decreases (if i <= a.len() { a.len() - i } else { 0 }),
{
    if i >= a.len() {}
    else if i >= b.len() {}
    else if i >= c.len() {}
    else if a[i] < b[i] {}
    else if b[i] < c[i] {}
    else { lemma_seq_u16_cmp_trans(a, b, c, i + 1); }
}

proof fn lemma_json_key_obeys_cmp()
    ensures
        obeys_cmp::<JsonKey>(),
        obeys_cmp_deep_eq::<JsonKey>(),
{
    reveal(obeys_eq_spec_properties);
    reveal(obeys_partial_cmp_spec_properties);
    reveal(obeys_cmp_partial_ord);
    reveal(obeys_cmp_ord);
    assert(obeys_eq::<JsonKey>());
    assert(obeys_cmp_ord::<JsonKey>());
    assert forall|x: JsonKey, y: JsonKey|
        x.cmp_spec(&y) is Equal <==> x.deep_view() == y.deep_view()
    by {
        lemma_seq_u16_cmp_eq(x@, y@, 0);
        if x@ =~= y@ {}
    };
    assert forall|x: JsonKey, y: JsonKey|
        x.partial_cmp_spec(&y) == Some(Ordering::Less) <==> y.partial_cmp_spec(&x) == Some(Ordering::Greater)
    by { lemma_seq_u16_cmp_antisym(x@, y@, 0); };
    assert forall|x: JsonKey, y: JsonKey, z: JsonKey|
        (x.partial_cmp_spec(&y) == Some(Ordering::Less) && y.partial_cmp_spec(&z) == Some(Ordering::Less))
        implies x.partial_cmp_spec(&z) == Some(Ordering::Less)
    by { lemma_seq_u16_cmp_trans(x@, y@, z@, 0); };
    assert forall|x: JsonKey, y: JsonKey, z: JsonKey|
        (x.partial_cmp_spec(&y) == Some(Ordering::Greater) && y.partial_cmp_spec(&z) == Some(Ordering::Greater))
        implies x.partial_cmp_spec(&z) == Some(Ordering::Greater)
    by {
        lemma_seq_u16_cmp_antisym(x@, y@, 0);
        lemma_seq_u16_cmp_antisym(y@, z@, 0);
        lemma_seq_u16_cmp_trans(z@, y@, x@, 0);
        lemma_seq_u16_cmp_antisym(z@, x@, 0);
    };
    assert forall|x: JsonKey, y: JsonKey, z: JsonKey|
        (x.partial_cmp_spec(&y) == Some(Ordering::Less) && y.partial_cmp_spec(&z) == Some(Ordering::Equal))
        implies x.partial_cmp_spec(&z) == Some(Ordering::Less)
    by { lemma_seq_u16_cmp_trans(x@, y@, z@, 0); };
    assert forall|x: JsonKey, y: JsonKey, z: JsonKey|
        (x.partial_cmp_spec(&y) == Some(Ordering::Equal) && y.partial_cmp_spec(&z) == Some(Ordering::Less))
        implies x.partial_cmp_spec(&z) == Some(Ordering::Less)
    by { lemma_seq_u16_cmp_trans(x@, y@, z@, 0); };
    assert forall|x: JsonKey, y: JsonKey, z: JsonKey|
        (x.partial_cmp_spec(&y) == Some(Ordering::Equal) && y.partial_cmp_spec(&z) == Some(Ordering::Equal))
        implies x.partial_cmp_spec(&z) == Some(Ordering::Equal)
    by {
        lemma_seq_u16_cmp_eq(x@, y@, 0);
        lemma_seq_u16_cmp_eq(y@, z@, 0);
        lemma_seq_u16_cmp_eq(x@, z@, 0);
        assert(x@ =~= z@);
    };
    assert(obeys_cmp_partial_ord::<JsonKey>());
    assert(obeys_partial_cmp_spec_properties::<JsonKey>());
}

pub open spec fn seq_u16_lex_lt(a: Seq<u16>, b: Seq<u16>) -> bool {
    (exists|k: int|
        0 <= k < a.len() && k < b.len()
        && (forall|j: int| 0 <= j < k ==> a[j] == b[j])
        && a[k] < b[k]
    )
    || (a.len() < b.len() && forall|j: int| 0 <= j < a.len() ==> a[j] == b[j])
}

proof fn lemma_seq_u16_cmp_lex_from(a: Seq<u16>, b: Seq<u16>, i: int)
    requires
        0 <= i <= a.len(),
        0 <= i <= b.len(),
        forall|j: int| 0 <= j < i ==> a[j] == b[j],
    ensures
        seq_u16_cmp(a, b, i) is Less <==> seq_u16_lex_lt(a, b),
        seq_u16_cmp(a, b, i) is Greater <==> seq_u16_lex_lt(b, a),
        seq_u16_cmp(a, b, i) is Equal <==> a =~= b,
    decreases a.len() - i,
{
    if i >= a.len() && i >= b.len() {
        assert(a =~= b);
        if seq_u16_lex_lt(a, b) {
            assert(false);
        }
        if seq_u16_lex_lt(b, a) {
            assert(false);
        }
    } else if i >= a.len() {
        assert(a.len() < b.len());
        assert(forall|j: int| 0 <= j < a.len() ==> a[j] == b[j]);
        assert(seq_u16_lex_lt(a, b));
        if seq_u16_lex_lt(b, a) {
            assert(false);
        }
    } else if i >= b.len() {
        assert(b.len() < a.len());
        assert(forall|j: int| 0 <= j < b.len() ==> b[j] == a[j]);
        assert(seq_u16_lex_lt(b, a));
        if seq_u16_lex_lt(a, b) {
            assert(false);
        }
    } else if a[i] < b[i] {
        assert(0 <= i < a.len() && i < b.len() && (forall|j: int| 0 <= j < i ==> a[j] == b[j]) && a[i] < b[i]);
        assert(seq_u16_lex_lt(a, b));
        if seq_u16_lex_lt(b, a) {
            let k = choose|k: int|
                0 <= k < b.len() && k < a.len()
                && (forall|j: int| 0 <= j < k ==> b[j] == a[j])
                && b[k] < a[k];
            if k < i {
                assert(b[k] == a[k]);
            } else if k == i {
                assert(false);
            } else {
                assert(b[i] == a[i]);
            }
        }
    } else if a[i] > b[i] {
        assert(0 <= i < b.len() && i < a.len() && (forall|j: int| 0 <= j < i ==> b[j] == a[j]) && b[i] < a[i]);
        assert(seq_u16_lex_lt(b, a));
        if seq_u16_lex_lt(a, b) {
            let k = choose|k: int|
                0 <= k < a.len() && k < b.len()
                && (forall|j: int| 0 <= j < k ==> a[j] == b[j])
                && a[k] < b[k];
            if k < i {
                assert(a[k] == b[k]);
            } else if k == i {
                assert(false);
            } else {
                assert(a[i] == b[i]);
            }
        }
    } else {
        lemma_seq_u16_cmp_lex_from(a, b, i + 1);
    }
}

pub proof fn lemma_seq_u16_cmp_lexicographic(a: Seq<u16>, b: Seq<u16>)
    ensures
        seq_u16_cmp(a, b, 0) is Less <==> seq_u16_lex_lt(a, b),
        seq_u16_cmp(a, b, 0) is Greater <==> seq_u16_lex_lt(b, a),
        seq_u16_cmp(a, b, 0) is Equal <==> a =~= b,
{
    lemma_seq_u16_cmp_lex_from(a, b, 0);
}

pub enum JsonValue {
    Null,
    Bool(bool),
    /// Integer literal, normalized (no leading zeros, `-0` -> `0`). Arbitrary precision.
    Int(String),
    /// Non-integer number literal (contained `.` or exponent), evaluated as IEEE-754 double
    /// exactly as Python's `json.loads` does.
    Float(f64),
    Str(Vec<u16>),
    Array(Vec<JsonValue>),
    Object(BTreeMap<JsonKey, JsonValue>),
}

// ===========================================================================
// 1. Byte-slice equality and set membership (no string interner needed)
// ===========================================================================

pub open spec fn seq_contains_bytes(list: Seq<Vec<u8>>, target: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < list.len() && (#[trigger] list[i])@ == target
}

pub open spec fn seq_subset_bytes(sub: Seq<Vec<u8>>, sup: Seq<Vec<u8>>) -> bool {
    forall|i: int| 0 <= i < sub.len() ==> seq_contains_bytes(sup, (#[trigger] sub[i])@)
}

pub fn bytes_eq(a: &Vec<u8>, b: &Vec<u8>) -> (res: bool)
    ensures
        res <==> (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            0 <= i <= a.len(),
            a.len() == b.len(),
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases a.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    assert(a@ =~= b@);
    true
}

// In source, returns early only when the lengths differ. For equal lengths the
// loop visits every index and does not branch on byte contents. This source-level
// property is not checked by Verus, and Verus does not check binary timing.
pub fn bytes_eq_no_early_exit(a: &Vec<u8>, b: &Vec<u8>) -> (res: bool)
    ensures
        res <==> (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut acc: u8 = 0;
    let mut i: usize = 0;
    while i < a.len()
        invariant
            0 <= i <= a.len(),
            a.len() == b.len(),
            (acc == 0) <==> (forall|k: int| 0 <= k < i ==> a@[k] == b@[k]),
        decreases a.len() - i,
    {
        let x = a[i];
        let y = b[i];
        let d = x ^ y;
        let next = acc | d;
        assert((x ^ y) == 0u8 <==> x == y) by (bit_vector);
        assert((acc | d) == 0u8 <==> (acc == 0u8 && d == 0u8)) by (bit_vector);
        assert((next == 0) <==> (forall|k: int| 0 <= k < i + 1 ==> a@[k] == b@[k]));
        acc = next;
        i = i + 1;
    }
    assert((acc == 0) <==> (a@ =~= b@));
    acc == 0
}

pub fn bytes_in_list(target: &Vec<u8>, list: &Vec<Vec<u8>>) -> (res: bool)
    ensures
        res <==> seq_contains_bytes(list@, target@),
{
    let mut i: usize = 0;
    while i < list.len()
        invariant
            0 <= i <= list.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] list@[k])@ != target@,
        decreases list.len() - i,
    {
        if bytes_eq(&list[i], target) {
            assert(list@[i as int]@ == target@);
            return true;
        }
        i = i + 1;
    }
    false
}

pub fn bytes_subset(sub: &Vec<Vec<u8>>, sup: &Vec<Vec<u8>>) -> (res: Option<usize>)
    ensures
        res.is_none() <==> seq_subset_bytes(sub@, sup@),
        match res {
            Some(idx) => (idx as int) < sub@.len() && !seq_contains_bytes(sup@, sub@[idx as int]@),
            None => true,
        },
{
    let mut i: usize = 0;
    while i < sub.len()
        invariant
            0 <= i <= sub.len(),
            forall|k: int| 0 <= k < i ==> seq_contains_bytes(sup@, (#[trigger] sub@[k])@),
        decreases sub.len() - i,
    {
        if !bytes_in_list(&sub[i], sup) {
            return Some(i);
        }
        i = i + 1;
    }
    None
}

proof fn lemma_seq_subset_refl(xs: Seq<Vec<u8>>)
    ensures
        seq_subset_bytes(xs, xs),
{
    assert forall|i: int| 0 <= i < xs.len() implies seq_contains_bytes(xs, (#[trigger] xs[i])@) by {
        assert(xs[i]@ == xs[i]@);
    }
}

proof fn lemma_seq_subset_trans(xs: Seq<Vec<u8>>, ys: Seq<Vec<u8>>, zs: Seq<Vec<u8>>)
    requires
        seq_subset_bytes(xs, ys),
        seq_subset_bytes(ys, zs),
    ensures
        seq_subset_bytes(xs, zs),
{
    assert forall|i: int| 0 <= i < xs.len() implies seq_contains_bytes(zs, (#[trigger] xs[i])@) by {
        assert(seq_contains_bytes(ys, xs[i]@));
        let j = choose|j: int| 0 <= j < ys.len() && (#[trigger] ys[j])@ == xs[i]@;
        assert(seq_contains_bytes(zs, ys[j]@));
    }
}

proof fn lemma_contains_subset(xs: Seq<Vec<u8>>, ys: Seq<Vec<u8>>, x: Seq<u8>)
    requires
        seq_contains_bytes(xs, x),
        seq_subset_bytes(xs, ys),
    ensures
        seq_contains_bytes(ys, x),
{
    let i = choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i])@ == x;
    assert(seq_contains_bytes(ys, xs[i]@));
}

// ===========================================================================
// 2. Extended arbitrary-precision decimals (ExtDec) and exact ordering
// ===========================================================================

#[derive(Clone, Debug)]
pub struct FiniteDec {
    pub neg: bool,
    /// Normalized significant ASCII digits ('0'..='9'), empty iff zero.
    pub digits: Vec<u8>,
    pub exp: i64,
}

#[derive(Clone, Debug)]
pub enum ExtDec {
    NegInf,
    Finite(FiniteDec),
    PosInf,
}

pub open spec fn dec_is_zero(d: FiniteDec) -> bool {
    d.digits@.len() == 0
}

pub open spec fn dec_mag(d: FiniteDec) -> int {
    d.digits@.len() as int + d.exp as int
}

pub open spec fn dec_digit_at(d: FiniteDec, i: int) -> u8 {
    if 0 <= i < d.digits@.len() { d.digits@[i] } else { 48u8 }
}

pub open spec fn abs_eq_spec(a: FiniteDec, b: FiniteDec) -> bool {
    if dec_is_zero(a) && dec_is_zero(b) {
        true
    } else if dec_is_zero(a) || dec_is_zero(b) {
        false
    } else {
        dec_mag(a) == dec_mag(b)
            && forall|i: int| 0 <= i ==> dec_digit_at(a, i) == dec_digit_at(b, i)
    }
}

pub open spec fn abs_lt_spec(a: FiniteDec, b: FiniteDec) -> bool {
    if dec_is_zero(a) {
        !dec_is_zero(b)
    } else if dec_is_zero(b) {
        false
    } else if dec_mag(a) != dec_mag(b) {
        dec_mag(a) < dec_mag(b)
    } else {
        exists|i: int|
            0 <= i
                && (forall|j: int| 0 <= j < i ==> dec_digit_at(a, j) == dec_digit_at(b, j))
                && dec_digit_at(a, i) < dec_digit_at(b, i)
    }
}

pub open spec fn finite_le_spec(a: FiniteDec, b: FiniteDec) -> bool {
    if dec_is_zero(a) && dec_is_zero(b) {
        true
    } else if dec_is_zero(a) {
        !b.neg
    } else if dec_is_zero(b) {
        a.neg
    } else if a.neg && !b.neg {
        true
    } else if !a.neg && b.neg {
        false
    } else if !a.neg && !b.neg {
        abs_lt_spec(a, b) || abs_eq_spec(a, b)
    } else {
        abs_lt_spec(b, a) || abs_eq_spec(a, b)
    }
}

pub open spec fn ext_dec_le_spec(a: ExtDec, b: ExtDec) -> bool {
    match (a, b) {
        (ExtDec::NegInf, _) => true,
        (_, ExtDec::PosInf) => true,
        (ExtDec::PosInf, _) => false,
        (_, ExtDec::NegInf) => false,
        (ExtDec::Finite(fa), ExtDec::Finite(fb)) => finite_le_spec(fa, fb),
    }
}

pub open spec fn ext_dec_is_neg_spec(a: ExtDec) -> bool {
    match a {
        ExtDec::NegInf => true,
        ExtDec::PosInf => false,
        ExtDec::Finite(fa) => fa.neg && !dec_is_zero(fa),
    }
}

proof fn lemma_abs_eq_refl(a: FiniteDec)
    ensures
        abs_eq_spec(a, a),
{
}

proof fn lemma_abs_eq_sym(a: FiniteDec, b: FiniteDec)
    requires
        abs_eq_spec(a, b),
    ensures
        abs_eq_spec(b, a),
{
}

proof fn lemma_abs_eq_trans(a: FiniteDec, b: FiniteDec, c: FiniteDec)
    requires
        abs_eq_spec(a, b),
        abs_eq_spec(b, c),
    ensures
        abs_eq_spec(a, c),
{
}

proof fn lemma_abs_lt_trans(a: FiniteDec, b: FiniteDec, c: FiniteDec)
    requires
        abs_lt_spec(a, b),
        abs_lt_spec(b, c),
    ensures
        abs_lt_spec(a, c),
{
    if dec_is_zero(a) {
    } else if dec_mag(a) == dec_mag(b) && dec_mag(b) == dec_mag(c) {
        let i1 = choose|i: int|
            0 <= i
                && (forall|j: int| 0 <= j < i ==> dec_digit_at(a, j) == dec_digit_at(b, j))
                && dec_digit_at(a, i) < dec_digit_at(b, i);
        let i2 = choose|i: int|
            0 <= i
                && (forall|j: int| 0 <= j < i ==> dec_digit_at(b, j) == dec_digit_at(c, j))
                && dec_digit_at(b, i) < dec_digit_at(c, i);
        if i1 <= i2 {
            assert(forall|j: int| 0 <= j < i1 ==> dec_digit_at(a, j) == dec_digit_at(c, j));
            assert(dec_digit_at(a, i1) < dec_digit_at(c, i1));
        } else {
            assert(forall|j: int| 0 <= j < i2 ==> dec_digit_at(a, j) == dec_digit_at(c, j));
            assert(dec_digit_at(a, i2) < dec_digit_at(c, i2));
        }
    }
}

proof fn lemma_abs_lt_eq_trans(a: FiniteDec, b: FiniteDec, c: FiniteDec)
    requires
        abs_lt_spec(a, b),
        abs_eq_spec(b, c),
    ensures
        abs_lt_spec(a, c),
{
    if !dec_is_zero(a) && dec_mag(a) == dec_mag(b) {
        let i1 = choose|i: int|
            0 <= i
                && (forall|j: int| 0 <= j < i ==> dec_digit_at(a, j) == dec_digit_at(b, j))
                && dec_digit_at(a, i) < dec_digit_at(b, i);
        assert(forall|j: int| 0 <= j < i1 ==> dec_digit_at(a, j) == dec_digit_at(c, j));
        assert(dec_digit_at(a, i1) < dec_digit_at(c, i1));
    }
}

proof fn lemma_abs_eq_lt_trans(a: FiniteDec, b: FiniteDec, c: FiniteDec)
    requires
        abs_eq_spec(a, b),
        abs_lt_spec(b, c),
    ensures
        abs_lt_spec(a, c),
{
    if !dec_is_zero(a) && dec_mag(b) == dec_mag(c) {
        let i2 = choose|i: int|
            0 <= i
                && (forall|j: int| 0 <= j < i ==> dec_digit_at(b, j) == dec_digit_at(c, j))
                && dec_digit_at(b, i) < dec_digit_at(c, i);
        assert(forall|j: int| 0 <= j < i2 ==> dec_digit_at(a, j) == dec_digit_at(c, j));
        assert(dec_digit_at(a, i2) < dec_digit_at(c, i2));
    }
}

pub proof fn lemma_ext_dec_le_refl(x: ExtDec)
    ensures
        ext_dec_le_spec(x, x),
{
    match x {
        ExtDec::Finite(f) => lemma_abs_eq_refl(f),
        _ => {}
    }
}

pub proof fn lemma_ext_dec_le_trans(a: ExtDec, b: ExtDec, c: ExtDec)
    requires
        ext_dec_le_spec(a, b),
        ext_dec_le_spec(b, c),
    ensures
        ext_dec_le_spec(a, c),
{
    match (a, b, c) {
        (ExtDec::Finite(fa), ExtDec::Finite(fb), ExtDec::Finite(fc)) => {
            if !dec_is_zero(fa) && !dec_is_zero(fb) && !dec_is_zero(fc) {
                if !fa.neg && !fb.neg && !fc.neg {
                    if abs_lt_spec(fa, fb) && abs_lt_spec(fb, fc) {
                        lemma_abs_lt_trans(fa, fb, fc);
                    } else if abs_lt_spec(fa, fb) && abs_eq_spec(fb, fc) {
                        lemma_abs_lt_eq_trans(fa, fb, fc);
                    } else if abs_eq_spec(fa, fb) && abs_lt_spec(fb, fc) {
                        lemma_abs_eq_lt_trans(fa, fb, fc);
                    } else {
                        lemma_abs_eq_trans(fa, fb, fc);
                    }
                } else if fa.neg && fb.neg && fc.neg {
                    if abs_lt_spec(fc, fb) && abs_lt_spec(fb, fa) {
                        lemma_abs_lt_trans(fc, fb, fa);
                    } else if abs_lt_spec(fc, fb) && abs_eq_spec(fb, fa) {
                        lemma_abs_eq_sym(fa, fb);
                        lemma_abs_lt_eq_trans(fc, fb, fa);
                    } else if abs_eq_spec(fc, fb) && abs_lt_spec(fb, fa) {
                        lemma_abs_eq_sym(fb, fc);
                        lemma_abs_eq_lt_trans(fc, fb, fa);
                    } else {
                        lemma_abs_eq_trans(fa, fb, fc);
                    }
                }
            }
        }
        _ => {}
    }
}

fn abs_le_exec(a: &FiniteDec, b: &FiniteDec) -> (res: bool)
    ensures
        res <==> (abs_lt_spec(*a, *b) || abs_eq_spec(*a, *b)),
{
    if a.digits.len() == 0 {
        return true;
    }
    if b.digits.len() == 0 {
        return false;
    }
    // Use i128 for magnitude so (digits.len() as i128) + (exp as i128) cannot overflow.
    let mag_a: i128 = (a.digits.len() as i128) + (a.exp as i128);
    let mag_b: i128 = (b.digits.len() as i128) + (b.exp as i128);
    if mag_a < mag_b {
        return true;
    }
    if mag_a > mag_b {
        return false;
    }
    let n: usize = if a.digits.len() >= b.digits.len() { a.digits.len() } else { b.digits.len() };
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n >= a.digits@.len(),
            n >= b.digits@.len(),
            a.digits@.len() > 0,
            b.digits@.len() > 0,
            dec_mag(*a) == dec_mag(*b),
            forall|j: int| 0 <= j < i ==> dec_digit_at(*a, j) == dec_digit_at(*b, j),
        decreases n - i,
    {
        let da: u8 = if i < a.digits.len() { a.digits[i] } else { 48u8 };
        let db: u8 = if i < b.digits.len() { b.digits[i] } else { 48u8 };
        if da < db {
            assert(dec_digit_at(*a, i as int) < dec_digit_at(*b, i as int));
            return true;
        }
        if da > db {
            assert(!abs_eq_spec(*a, *b)) by {
                assert(dec_digit_at(*a, i as int) != dec_digit_at(*b, i as int));
            }
            assert(!abs_lt_spec(*a, *b)) by {
                if abs_lt_spec(*a, *b) {
                    let k = choose|k: int|
                        0 <= k
                            && (forall|j: int| 0 <= j < k ==> dec_digit_at(*a, j) == dec_digit_at(*b, j))
                            && dec_digit_at(*a, k) < dec_digit_at(*b, k);
                    if k < i as int {
                        assert(dec_digit_at(*a, k) == dec_digit_at(*b, k));
                    } else if k == i as int {
                        assert(dec_digit_at(*a, k) > dec_digit_at(*b, k));
                    } else {
                        assert(dec_digit_at(*a, i as int) == dec_digit_at(*b, i as int));
                    }
                }
            }
            return false;
        }
        i = i + 1;
    }
    assert(forall|j: int| 0 <= j ==> dec_digit_at(*a, j) == dec_digit_at(*b, j)) by {
        assert forall|j: int| 0 <= j implies dec_digit_at(*a, j) == dec_digit_at(*b, j) by {
            if j < n as int {
            } else {
                assert(dec_digit_at(*a, j) == 48u8);
                assert(dec_digit_at(*b, j) == 48u8);
            }
        }
    }
    true
}

pub fn ext_dec_le(a: &ExtDec, b: &ExtDec) -> (res: bool)
    ensures
        res <==> ext_dec_le_spec(*a, *b),
{
    match (a, b) {
        (ExtDec::NegInf, _) => true,
        (_, ExtDec::PosInf) => true,
        (ExtDec::PosInf, _) => false,
        (_, ExtDec::NegInf) => false,
        (ExtDec::Finite(fa), ExtDec::Finite(fb)) => {
            let az = fa.digits.len() == 0;
            let bz = fb.digits.len() == 0;
            if az && bz {
                true
            } else if az {
                !fb.neg
            } else if bz {
                fa.neg
            } else if fa.neg && !fb.neg {
                true
            } else if !fa.neg && fb.neg {
                false
            } else if !fa.neg && !fb.neg {
                abs_le_exec(fa, fb)
            } else {
                let r = abs_le_exec(fb, fa);
                proof {
                    if abs_eq_spec(*fb, *fa) {
                        lemma_abs_eq_sym(*fb, *fa);
                    }
                    if abs_eq_spec(*fa, *fb) {
                        lemma_abs_eq_sym(*fa, *fb);
                    }
                }
                r
            }
        }
    }
}

pub fn ext_dec_is_negative(a: &ExtDec) -> (res: bool)
    ensures
        res <==> ext_dec_is_neg_spec(*a),
{
    match a {
        ExtDec::NegInf => true,
        ExtDec::PosInf => false,
        ExtDec::Finite(fa) => fa.neg && fa.digits.len() > 0,
    }
}

// ===========================================================================
// 3. Optional bounds and capability attenuation
// ===========================================================================

pub open spec fn opt_dec_le_spec(child: Option<ExtDec>, parent: Option<ExtDec>) -> bool {
    match parent {
        None => true,
        Some(pm) => match child {
            None => false,
            Some(cm) => ext_dec_le_spec(cm, pm),
        },
    }
}

pub open spec fn opt_i64_le_spec(child: Option<i64>, parent: Option<i64>) -> bool {
    match parent {
        None => true,
        Some(pe) => match child {
            None => false,
            Some(ce) => ce <= pe,
        },
    }
}

proof fn lemma_opt_dec_le_refl(x: Option<ExtDec>)
    ensures
        opt_dec_le_spec(x, x),
{
    match x {
        Some(v) => lemma_ext_dec_le_refl(v),
        None => {}
    }
}

proof fn lemma_opt_dec_le_trans(a: Option<ExtDec>, b: Option<ExtDec>, c: Option<ExtDec>)
    requires
        opt_dec_le_spec(a, b),
        opt_dec_le_spec(b, c),
    ensures
        opt_dec_le_spec(a, c),
{
    match (a, b, c) {
        (Some(va), Some(vb), Some(vc)) => lemma_ext_dec_le_trans(va, vb, vc),
        _ => {}
    }
}

proof fn lemma_opt_i64_le_refl(x: Option<i64>)
    ensures
        opt_i64_le_spec(x, x),
{
}

proof fn lemma_opt_i64_le_trans(a: Option<i64>, b: Option<i64>, c: Option<i64>)
    requires
        opt_i64_le_spec(a, b),
        opt_i64_le_spec(b, c),
    ensures
        opt_i64_le_spec(a, c),
{
}

#[derive(Clone, Debug)]
pub struct CapTokenInput {
    pub token_id: Vec<u8>,
    pub parent_token_id: Option<Vec<u8>>,
    pub holder: Vec<u8>,
    pub actions: Vec<Vec<u8>>,
    pub resources: Vec<Vec<u8>>,
    pub recipients: Vec<Vec<u8>>,
    pub max_amount: Option<ExtDec>,
    pub expires_at: Option<i64>,
    pub single_use: bool,
    /// Precomputed SHA-256 digest bytes (hex UTF-8) from verifier.rs.
    pub cap_digest: Vec<u8>,
    /// Precomputed MAC validity flag from verifier.rs (true if secret=None or MAC matches).
    pub mac_valid: bool,
    /// True if token carried a mac field (or secret=None); used for error formatting.
    pub has_mac: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CapReason {
    DuplicateTokenId { idx: usize },
    UnknownLeaf,
    InvalidMac { idx: usize, is_leaf: bool, has_mac: bool },
    Consumed,
    Cycle,
    Revoked { idx: usize, is_leaf: bool },
    Expired { idx: usize, expires_at: i64 },
    MissingParent { child_idx: usize },
    ActionsExceedParent { child_idx: usize, parent_idx: usize },
    ResourcesExceedParent { child_idx: usize, parent_idx: usize },
    RecipientsExceedParent { child_idx: usize, parent_idx: usize },
    MaxAmountExceedsParent { child_idx: usize, parent_idx: usize },
    NegativeMaxAmount { idx: usize },
    ExpiresExceedsParent { child_idx: usize, parent_idx: usize },
    WidensSingleUse { child_idx: usize, parent_idx: usize },
}

pub open spec fn not_expired_spec(now: i64, c: CapTokenInput) -> bool {
    match c.expires_at {
        None => true,
        Some(e) => now <= e,
    }
}

pub open spec fn cap_attenuated_by_spec(child: CapTokenInput, parent: CapTokenInput) -> bool {
    seq_subset_bytes(child.actions@, parent.actions@)
        && seq_subset_bytes(child.resources@, parent.resources@)
        && seq_subset_bytes(child.recipients@, parent.recipients@)
        && opt_dec_le_spec(child.max_amount, parent.max_amount)
        && opt_i64_le_spec(child.expires_at, parent.expires_at)
        && (parent.single_use ==> child.single_use)
}

proof fn lemma_cap_attenuated_refl(c: CapTokenInput)
    ensures
        cap_attenuated_by_spec(c, c),
{
    lemma_seq_subset_refl(c.actions@);
    lemma_seq_subset_refl(c.resources@);
    lemma_seq_subset_refl(c.recipients@);
    lemma_opt_dec_le_refl(c.max_amount);
    lemma_opt_i64_le_refl(c.expires_at);
}

proof fn lemma_cap_attenuated_trans(a: CapTokenInput, b: CapTokenInput, c: CapTokenInput)
    requires
        cap_attenuated_by_spec(a, b),
        cap_attenuated_by_spec(b, c),
    ensures
        cap_attenuated_by_spec(a, c),
{
    lemma_seq_subset_trans(a.actions@, b.actions@, c.actions@);
    lemma_seq_subset_trans(a.resources@, b.resources@, c.resources@);
    lemma_seq_subset_trans(a.recipients@, b.recipients@, c.recipients@);
    lemma_opt_dec_le_trans(a.max_amount, b.max_amount, c.max_amount);
    lemma_opt_i64_le_trans(a.expires_at, b.expires_at, c.expires_at);
}

pub open spec fn no_duplicate_cap_ids_spec(caps: Seq<CapTokenInput>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < caps.len() ==> (#[trigger] caps[i]).token_id@ != (#[trigger] caps[j]).token_id@
}

pub open spec fn valid_chain_for_id_spec(
    caps: Seq<CapTokenInput>,
    target_id: Seq<u8>,
    now: i64,
    revoked: Seq<Vec<u8>>,
    consumed: Seq<Vec<u8>>,
) -> bool {
    exists|leaf_idx: int, root_idx: int|
        0 <= leaf_idx < caps.len()
            && 0 <= root_idx < caps.len()
            && caps[leaf_idx].token_id@ == target_id
            && !seq_contains_bytes(consumed, target_id)
            && !seq_contains_bytes(revoked, caps[leaf_idx].token_id@)
            && not_expired_spec(now, caps[leaf_idx])
            && caps[leaf_idx].mac_valid
            && caps[root_idx].parent_token_id.is_none()
            && !seq_contains_bytes(revoked, caps[root_idx].token_id@)
            && not_expired_spec(now, caps[root_idx])
            && caps[root_idx].mac_valid
            && cap_attenuated_by_spec(caps[leaf_idx], caps[root_idx])
}

spec fn count_false(v: Seq<bool>) -> nat
    decreases v.len(),
{
    if v.len() == 0 {
        0nat
    } else {
        (if !v.last() { 1nat } else { 0nat }) + count_false(v.drop_last())
    }
}

proof fn lemma_count_false_all_false(v: Seq<bool>)
    requires
        forall|i: int| 0 <= i < v.len() ==> !v[i],
    ensures
        count_false(v) == v.len(),
    decreases v.len(),
{
    if v.len() > 0 {
        lemma_count_false_all_false(v.drop_last());
    }
}

proof fn lemma_count_false_update_true(v: Seq<bool>, idx: int)
    requires
        0 <= idx < v.len(),
        !v[idx],
    ensures
        count_false(v) >= 1,
        count_false(v.update(idx, true)) == count_false(v) - 1,
    decreases v.len(),
{
    let n = v.len();
    let v2 = v.update(idx, true);
    if idx == n - 1 {
        assert(v2.drop_last() =~= v.drop_last());
    } else {
        assert(v2.drop_last() =~= v.drop_last().update(idx, true));
        assert(v2.last() == v.last());
        lemma_count_false_update_true(v.drop_last(), idx);
    }
}

fn find_cap_idx(caps: &Vec<CapTokenInput>, id: &Vec<u8>) -> (res: Option<usize>)
    ensures
        match res {
            Some(idx) => (idx as int) < caps@.len() && caps@[idx as int].token_id@ == id@,
            None => forall|k: int| 0 <= k < caps@.len() ==> (#[trigger] caps@[k]).token_id@ != id@,
        },
{
    let mut i: usize = 0;
    while i < caps.len()
        invariant
            0 <= i <= caps.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] caps@[k]).token_id@ != id@,
        decreases caps.len() - i,
    {
        if bytes_eq(&caps[i].token_id, id) {
            return Some(i);
        }
        i = i + 1;
    }
    None
}

fn decide_chain_from_idx(
    caps: &Vec<CapTokenInput>,
    leaf_idx: usize,
    now: i64,
    revoked: &Vec<Vec<u8>>,
    consumed: &Vec<Vec<u8>>,
    reasons: &mut Vec<CapReason>,
)
    requires
        (leaf_idx as int) < caps@.len(),
    ensures
        final(reasons)@.len() >= old(reasons)@.len(),
        final(reasons)@.len() == 0 ==> valid_chain_for_id_spec(
            caps@,
            caps@[leaf_idx as int].token_id@,
            now,
            revoked@,
            consumed@,
        ),
{
    let leaf = &caps[leaf_idx];
    if !leaf.mac_valid {
        reasons.push(CapReason::InvalidMac { idx: leaf_idx, is_leaf: true, has_mac: leaf.has_mac });
    }
    if bytes_in_list(&leaf.token_id, consumed) {
        reasons.push(CapReason::Consumed);
    }

    let n = caps.len();
    let mut visited: Vec<bool> = Vec::new();
    let mut vi: usize = 0;
    while vi < n
        invariant
            0 <= vi <= n,
            n == caps@.len(),
            visited@.len() == vi,
            forall|k: int| 0 <= k < vi ==> !visited@[k],
        decreases n - vi,
    {
        visited.push(false);
        vi = vi + 1;
    }
    proof {
        lemma_count_false_all_false(visited@);
    }

    let mut cur_idx: usize = leaf_idx;
    let mut remaining: usize = n;
    let ghost mut reached_root: bool = false;
    let ghost mut root_idx: usize = leaf_idx;

    proof {
        lemma_cap_attenuated_refl(caps@[leaf_idx as int]);
    }

    loop
        invariant
            (leaf_idx as int) < caps@.len(),
            (cur_idx as int) < caps@.len(),
            (root_idx as int) < caps@.len(),
            visited@.len() == caps@.len(),
            remaining as nat == count_false(visited@),
            reasons@.len() >= old(reasons)@.len(),
            reasons@.len() == 0 ==> !seq_contains_bytes(consumed@, caps@[leaf_idx as int].token_id@),
            reasons@.len() == 0 ==> caps@[leaf_idx as int].mac_valid,
            reasons@.len() == 0 ==> cap_attenuated_by_spec(caps@[leaf_idx as int], caps@[cur_idx as int]),
            (reasons@.len() == 0 && cur_idx != leaf_idx) ==> (
                !seq_contains_bytes(revoked@, caps@[leaf_idx as int].token_id@)
                    && not_expired_spec(now, caps@[leaf_idx as int])
            ),
            (reasons@.len() == 0 && reached_root) ==> (
                caps@[root_idx as int].parent_token_id.is_none()
                    && !seq_contains_bytes(revoked@, caps@[leaf_idx as int].token_id@)
                    && not_expired_spec(now, caps@[leaf_idx as int])
                    && !seq_contains_bytes(revoked@, caps@[root_idx as int].token_id@)
                    && not_expired_spec(now, caps@[root_idx as int])
                    && caps@[root_idx as int].mac_valid
                    && cap_attenuated_by_spec(caps@[leaf_idx as int], caps@[root_idx as int])
            ),
        ensures
            reasons@.len() >= old(reasons)@.len(),
            reasons@.len() == 0 ==> reached_root,
            (reasons@.len() == 0 && reached_root) ==> (
                caps@[root_idx as int].parent_token_id.is_none()
                    && !seq_contains_bytes(consumed@, caps@[leaf_idx as int].token_id@)
                    && !seq_contains_bytes(revoked@, caps@[leaf_idx as int].token_id@)
                    && not_expired_spec(now, caps@[leaf_idx as int])
                    && caps@[leaf_idx as int].mac_valid
                    && !seq_contains_bytes(revoked@, caps@[root_idx as int].token_id@)
                    && not_expired_spec(now, caps@[root_idx as int])
                    && caps@[root_idx as int].mac_valid
                    && cap_attenuated_by_spec(caps@[leaf_idx as int], caps@[root_idx as int])
            ),
        decreases remaining,
    {
        if visited[cur_idx] {
            reasons.push(CapReason::Cycle);
            break;
        }
        proof {
            lemma_count_false_update_true(visited@, cur_idx as int);
        }
        visited.set(cur_idx, true);
        remaining = remaining - 1;

        let cur = &caps[cur_idx];
        if bytes_in_list(&cur.token_id, revoked) {
            reasons.push(CapReason::Revoked { idx: cur_idx, is_leaf: cur_idx == leaf_idx });
        }
        match cur.expires_at {
            Some(e) => {
                if now > e {
                    reasons.push(CapReason::Expired { idx: cur_idx, expires_at: e });
                }
            }
            None => {}
        }
        if cur_idx != leaf_idx && !cur.mac_valid {
            reasons.push(CapReason::InvalidMac { idx: cur_idx, is_leaf: false, has_mac: cur.has_mac });
        }

        match &cur.parent_token_id {
            None => {
                proof {
                    reached_root = true;
                    root_idx = cur_idx;
                }
                break;
            }
            Some(pid) => {
                match find_cap_idx(caps, pid) {
                    None => {
                        reasons.push(CapReason::MissingParent { child_idx: cur_idx });
                        break;
                    }
                    Some(parent_idx) => {
                        if !visited[parent_idx] {
                            let parent = &caps[parent_idx];
                            if bytes_subset(&cur.actions, &parent.actions).is_some() {
                                reasons.push(CapReason::ActionsExceedParent { child_idx: cur_idx, parent_idx });
                            }
                            if bytes_subset(&cur.resources, &parent.resources).is_some() {
                                reasons.push(CapReason::ResourcesExceedParent { child_idx: cur_idx, parent_idx });
                            }
                            if bytes_subset(&cur.recipients, &parent.recipients).is_some() {
                                reasons.push(CapReason::RecipientsExceedParent { child_idx: cur_idx, parent_idx });
                            }
                            match (&parent.max_amount, &cur.max_amount) {
                                (Some(pmax), Some(cmax)) => {
                                    if !ext_dec_le(cmax, pmax) {
                                        reasons.push(CapReason::MaxAmountExceedsParent { child_idx: cur_idx, parent_idx });
                                    }
                                }
                                (Some(_), None) => {
                                    reasons.push(CapReason::MaxAmountExceedsParent { child_idx: cur_idx, parent_idx });
                                }
                                _ => {}
                            }
                            match &cur.max_amount {
                                Some(cmax) => {
                                    if ext_dec_is_negative(cmax) {
                                        reasons.push(CapReason::NegativeMaxAmount { idx: cur_idx });
                                    }
                                }
                                None => {}
                            }
                            match (parent.expires_at, cur.expires_at) {
                                (Some(pe), Some(ce)) => {
                                    if ce > pe {
                                        reasons.push(CapReason::ExpiresExceedsParent { child_idx: cur_idx, parent_idx });
                                    }
                                }
                                (Some(_), None) => {
                                    reasons.push(CapReason::ExpiresExceedsParent { child_idx: cur_idx, parent_idx });
                                }
                                _ => {}
                            }
                            if parent.single_use && !cur.single_use {
                                reasons.push(CapReason::WidensSingleUse { child_idx: cur_idx, parent_idx });
                            }
                            proof {
                                if reasons@.len() == 0 {
                                    assert(cap_attenuated_by_spec(caps@[cur_idx as int], caps@[parent_idx as int]));
                                    lemma_cap_attenuated_trans(
                                        caps@[leaf_idx as int],
                                        caps@[cur_idx as int],
                                        caps@[parent_idx as int],
                                    );
                                }
                            }
                        } else {
                            // Next iteration will hit visited[parent_idx] == true and push Cycle.
                            reasons.push(CapReason::Cycle);
                            break;
                        }
                        cur_idx = parent_idx;
                    }
                }
            }
        }
    }

    proof {
        if reasons@.len() == 0 {
            assert(reached_root);
            assert(valid_chain_for_id_spec(
                caps@,
                caps@[leaf_idx as int].token_id@,
                now,
                revoked@,
                consumed@,
            ));
        }
    }
}

/// Decision Function 1: Verify capability chains, duplicate-ID rejection,
/// cycle rejection, revocation, consumption, expiry, attenuation, and MAC flags.
pub fn decide_capability_chain(
    caps: &Vec<CapTokenInput>,
    leaf_id: Option<&Vec<u8>>,
    now: i64,
    revoked: &Vec<Vec<u8>>,
    consumed: &Vec<Vec<u8>>,
) -> (reasons: Vec<CapReason>)
    ensures
        reasons@.len() == 0 ==> no_duplicate_cap_ids_spec(caps@),
        reasons@.len() == 0 ==> match leaf_id {
            Some(lid) => valid_chain_for_id_spec(caps@, lid@, now, revoked@, consumed@),
            None => forall|k: int|
                0 <= k < caps@.len() ==> valid_chain_for_id_spec(
                    caps@,
                    (#[trigger] caps@[k]).token_id@,
                    now,
                    revoked@,
                    consumed@,
                ),
        },
{
    let mut reasons: Vec<CapReason> = Vec::new();

    // Check duplicate token_ids.
    let mut j: usize = 0;
    while j < caps.len()
        invariant
            0 <= j <= caps.len(),
            reasons@.len() == 0 ==> forall|a: int, b: int|
                0 <= a < b < j ==> (#[trigger] caps@[a]).token_id@ != (#[trigger] caps@[b]).token_id@,
        decreases caps.len() - j,
    {
        let mut i: usize = 0;
        let mut dup = false;
        while i < j && !dup
            invariant
                0 <= i <= j < caps.len(),
                !dup ==> forall|a: int| 0 <= a < i ==> (#[trigger] caps@[a]).token_id@ != caps@[j as int].token_id@,
            decreases j - i,
        {
            if bytes_eq(&caps[i].token_id, &caps[j].token_id) {
                dup = true;
            }
            i = i + 1;
        }
        if dup {
            reasons.push(CapReason::DuplicateTokenId { idx: j });
        }
        proof {
            if reasons@.len() == 0 {
                assert(!dup);
                assert forall|a: int, b: int| 0 <= a < b < (j as int) + 1
                    implies (#[trigger] caps@[a]).token_id@ != (#[trigger] caps@[b]).token_id@ by {
                    if b < j as int {
                    } else {
                        assert(b == j as int);
                        assert(0 <= a < j as int);
                    }
                }
            }
        }
        j = j + 1;
    }

    match leaf_id {
        Some(lid) => {
            match find_cap_idx(caps, lid) {
                None => {
                    reasons.push(CapReason::UnknownLeaf);
                }
                Some(idx) => {
                    decide_chain_from_idx(caps, idx, now, revoked, consumed, &mut reasons);
                }
            }
        }
        None => {
            let ghost no_dups = no_duplicate_cap_ids_spec(caps@);
            let mut k: usize = 0;
            while k < caps.len()
                invariant
                    0 <= k <= caps.len(),
                    reasons@.len() == 0 ==> no_dups,
                    reasons@.len() == 0 ==> forall|m: int|
                        0 <= m < k ==> valid_chain_for_id_spec(
                            caps@,
                            (#[trigger] caps@[m]).token_id@,
                            now,
                            revoked@,
                            consumed@,
                        ),
                decreases caps.len() - k,
            {
                let ghost prev_ok = reasons@.len() == 0;
                decide_chain_from_idx(caps, k, now, revoked, consumed, &mut reasons);
                proof {
                    if reasons@.len() == 0 {
                        assert(prev_ok);
                        assert(valid_chain_for_id_spec(caps@, caps@[k as int].token_id@, now, revoked@, consumed@));
                    }
                }
                k = k + 1;
            }
        }
    }

    reasons
}

// ===========================================================================
// 4. Decision Function 2: Action Proof
// ===========================================================================

#[derive(Clone, Debug)]
pub struct ActionProofInput {
    pub has_action: bool,
    pub action: Vec<u8>,
    pub agent_id: Vec<u8>,
    pub capability_id: Vec<u8>,
    pub capability_digest: Vec<u8>,
    pub secret_provided: bool,
    pub proof_has_mac: bool,
    pub proof_mac_valid: bool,
    pub policy_digest_match: bool,
    pub state_root_match: bool,
    pub history_hash_match: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofReason {
    SecretNotProvided,
    MissingMac,
    InvalidMac,
    PolicyDigestMismatch,
    StateRootMismatch,
    HistoryHashMismatch,
    UnknownCapability,
    Cap(CapReason),
    HolderMismatch { cap_idx: usize },
    ActionNotGranted,
    CapabilityDigestMismatch,
}

/// Decision Function 2: Verify an ActionProof's bindings and its capability chain.
pub fn decide_action_proof(
    proof: &ActionProofInput,
    caps: &Vec<CapTokenInput>,
    now: i64,
    revoked: &Vec<Vec<u8>>,
    consumed: &Vec<Vec<u8>>,
) -> (reasons: Vec<ProofReason>)
    ensures
        reasons@.len() == 0 ==> (
            proof.secret_provided
                && proof.proof_has_mac
                && proof.proof_mac_valid
                && proof.policy_digest_match
                && proof.state_root_match
                && proof.history_hash_match
                && no_duplicate_cap_ids_spec(caps@)
                && exists|leaf_idx: int, root_idx: int|
                    0 <= leaf_idx < caps@.len()
                        && 0 <= root_idx < caps@.len()
                        && caps@[leaf_idx].token_id@ == proof.capability_id@
                        && caps@[leaf_idx].holder@ == proof.agent_id@
                        && (proof.has_action ==> seq_contains_bytes(caps@[leaf_idx].actions@, proof.action@))
                        && (proof.has_action ==> seq_contains_bytes(caps@[root_idx].actions@, proof.action@))
                        && caps@[leaf_idx].cap_digest@ == proof.capability_digest@
                        && !seq_contains_bytes(consumed@, proof.capability_id@)
                        && !seq_contains_bytes(revoked@, caps@[leaf_idx].token_id@)
                        && not_expired_spec(now, caps@[leaf_idx])
                        && caps@[leaf_idx].mac_valid
                        && caps@[root_idx].parent_token_id.is_none()
                        && !seq_contains_bytes(revoked@, caps@[root_idx].token_id@)
                        && not_expired_spec(now, caps@[root_idx])
                        && caps@[root_idx].mac_valid
                        && cap_attenuated_by_spec(caps@[leaf_idx], caps@[root_idx])
        ),
{
    let mut reasons: Vec<ProofReason> = Vec::new();

    if !proof.secret_provided {
        reasons.push(ProofReason::SecretNotProvided);
    } else if !proof.proof_has_mac {
        reasons.push(ProofReason::MissingMac);
    } else if !proof.proof_mac_valid {
        reasons.push(ProofReason::InvalidMac);
    }

    if !proof.policy_digest_match {
        reasons.push(ProofReason::PolicyDigestMismatch);
    }
    if !proof.state_root_match {
        reasons.push(ProofReason::StateRootMismatch);
    }
    if !proof.history_hash_match {
        reasons.push(ProofReason::HistoryHashMismatch);
    }

    match find_cap_idx(caps, &proof.capability_id) {
        None => {
            reasons.push(ProofReason::UnknownCapability);
        }
        Some(cap_idx) => {
            let cap_reasons = decide_capability_chain(
                caps,
                Some(&proof.capability_id),
                now,
                revoked,
                consumed,
            );
            let mut i: usize = 0;
            while i < cap_reasons.len()
                invariant
                    0 <= i <= cap_reasons@.len(),
                    reasons@.len() == 0 ==> i == 0,
                    i > 0 ==> reasons@.len() > 0,
                    reasons@.len() == 0 ==> (
                        proof.secret_provided
                            && proof.proof_has_mac
                            && proof.proof_mac_valid
                            && proof.policy_digest_match
                            && proof.state_root_match
                            && proof.history_hash_match
                    ),
                decreases cap_reasons@.len() - i,
            {
                reasons.push(ProofReason::Cap(cap_reasons[i].clone()));
                i = i + 1;
            }

            let co = &caps[cap_idx];
            if !bytes_eq(&co.holder, &proof.agent_id) {
                reasons.push(ProofReason::HolderMismatch { cap_idx });
            }
            if proof.has_action && !bytes_in_list(&proof.action, &co.actions) {
                reasons.push(ProofReason::ActionNotGranted);
            }
            if !bytes_eq(&co.cap_digest, &proof.capability_digest) {
                reasons.push(ProofReason::CapabilityDigestMismatch);
            }

            proof {
                if reasons@.len() == 0 {
                    assert(cap_reasons@.len() == 0);
                    assert(no_duplicate_cap_ids_spec(caps@));
                    assert(valid_chain_for_id_spec(caps@, proof.capability_id@, now, revoked@, consumed@));
                    let (li, ri) = choose|li: int, ri: int|
                        0 <= li < caps@.len()
                            && 0 <= ri < caps@.len()
                            && caps@[li].token_id@ == proof.capability_id@
                            && !seq_contains_bytes(consumed@, proof.capability_id@)
                            && !seq_contains_bytes(revoked@, caps@[li].token_id@)
                            && not_expired_spec(now, caps@[li])
                            && caps@[li].mac_valid
                            && caps@[ri].parent_token_id.is_none()
                            && !seq_contains_bytes(revoked@, caps@[ri].token_id@)
                            && not_expired_spec(now, caps@[ri])
                            && caps@[ri].mac_valid
                            && cap_attenuated_by_spec(caps@[li], caps@[ri]);
                    // By no_duplicate_cap_ids_spec, li must equal cap_idx!
                    assert(li == cap_idx as int) by {
                        if li < cap_idx as int {
                            assert(caps@[li].token_id@ != caps@[cap_idx as int].token_id@);
                        } else if li > cap_idx as int {
                            assert(caps@[cap_idx as int].token_id@ != caps@[li].token_id@);
                        }
                    }
                    if proof.has_action {
                        lemma_contains_subset(caps@[li].actions@, caps@[ri].actions@, proof.action@);
                    }
                    assert(
                        0 <= li < caps@.len()
                            && 0 <= ri < caps@.len()
                            && caps@[li].token_id@ == proof.capability_id@
                            && caps@[li].holder@ == proof.agent_id@
                            && (proof.has_action ==> seq_contains_bytes(caps@[li].actions@, proof.action@))
                            && (proof.has_action ==> seq_contains_bytes(caps@[ri].actions@, proof.action@))
                            && caps@[li].cap_digest@ == proof.capability_digest@
                            && !seq_contains_bytes(consumed@, proof.capability_id@)
                            && !seq_contains_bytes(revoked@, caps@[li].token_id@)
                            && not_expired_spec(now, caps@[li])
                            && caps@[li].mac_valid
                            && caps@[ri].parent_token_id.is_none()
                            && !seq_contains_bytes(revoked@, caps@[ri].token_id@)
                            && not_expired_spec(now, caps@[ri])
                            && caps@[ri].mac_valid
                            && cap_attenuated_by_spec(caps@[li], caps@[ri])
                    );
                }
            }
        }
    }

    reasons
}

// ===========================================================================
// 5. Decision Function 3: Policy Refinement
// ===========================================================================

#[derive(Clone, Debug)]
pub struct ActionPrivEntry {
    pub action: Vec<u8>,
    pub args: Vec<Vec<u8>>,
}

#[derive(Clone, Debug)]
pub struct PolicyViewInput {
    pub allowed_actions: Vec<Vec<u8>>,
    pub resource_allowlist: Vec<Vec<u8>>,
    pub recipient_allowlist: Vec<Vec<u8>>,
    pub amount_min: ExtDec,
    pub amount_max: ExtDec,
    pub amount_actions: Vec<Vec<u8>>,
    pub privileged_args: Vec<Vec<u8>>,
    pub action_privileged_args: Vec<ActionPrivEntry>,
    pub require_trusted_provenance: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RefinementError {
    ExtraAction { refined_action_idx: usize },
    WidensResource { refined_resource_idx: usize },
    WidensRecipient { refined_recipient_idx: usize },
    DropsAmountRequirement { refined_action_idx: usize },
    BaseAdmitsNoAmount { refined_action_idx: usize },
    LowersAmountMin { refined_action_idx: usize },
    RaisesAmountMax { refined_action_idx: usize },
    DisablesTrustedProvenance,
    DropsGlobalProvenanceArg { refined_action_idx: usize, base_arg_idx: usize },
    DropsActionProvenanceArg { refined_action_idx: usize, base_entry_idx: usize, base_arg_idx: usize },
}

pub open spec fn policy_lo_spec(p: PolicyViewInput, action: Seq<u8>) -> ExtDec {
    if seq_contains_bytes(p.amount_actions@, action) {
        p.amount_min
    } else {
        ExtDec::NegInf
    }
}

pub open spec fn policy_hi_spec(p: PolicyViewInput, action: Seq<u8>) -> ExtDec {
    if seq_contains_bytes(p.amount_actions@, action) {
        p.amount_max
    } else {
        ExtDec::PosInf
    }
}

pub open spec fn is_privileged_for_spec(p: PolicyViewInput, action: Seq<u8>, arg: Seq<u8>) -> bool {
    seq_contains_bytes(p.privileged_args@, arg)
        || exists|i: int|
            0 <= i < p.action_privileged_args@.len()
                && (#[trigger] p.action_privileged_args@[i]).action@ == action
                && seq_contains_bytes(p.action_privileged_args@[i].args@, arg)
}

pub open spec fn policy_admits_spec(
    p: PolicyViewInput,
    action: Seq<u8>,
    resource: Seq<u8>,
    recipient: Seq<u8>,
    amt: ExtDec,
    trusted_args: Seq<Vec<u8>>,
) -> bool {
    seq_contains_bytes(p.allowed_actions@, action)
        && seq_contains_bytes(p.resource_allowlist@, resource)
        && seq_contains_bytes(p.recipient_allowlist@, recipient)
        && ext_dec_le_spec(policy_lo_spec(p, action), amt)
        && ext_dec_le_spec(amt, policy_hi_spec(p, action))
        && (p.require_trusted_provenance ==> forall|arg: Seq<u8>|
            is_privileged_for_spec(p, action, arg) ==> seq_contains_bytes(trusted_args, arg))
}

pub open spec fn policy_refines_spec(base: PolicyViewInput, refined: PolicyViewInput) -> bool {
    forall|a: Seq<u8>, r: Seq<u8>, rec: Seq<u8>, amt: ExtDec, t: Seq<Vec<u8>>|
        policy_admits_spec(refined, a, r, rec, amt, t)
            ==> policy_admits_spec(base, a, r, rec, amt, t)
}

fn is_privileged_for_exec(p: &PolicyViewInput, action: &Vec<u8>, arg: &Vec<u8>) -> (res: bool)
    ensures
        res <==> is_privileged_for_spec(*p, action@, arg@),
{
    if bytes_in_list(arg, &p.privileged_args) {
        return true;
    }
    let mut i: usize = 0;
    while i < p.action_privileged_args.len()
        invariant
            0 <= i <= p.action_privileged_args@.len(),
            !seq_contains_bytes(p.privileged_args@, arg@),
            forall|k: int|
                0 <= k < i ==> !(
                    (#[trigger] p.action_privileged_args@[k]).action@ == action@
                        && seq_contains_bytes(p.action_privileged_args@[k].args@, arg@)
                ),
        decreases p.action_privileged_args@.len() - i,
    {
        if bytes_eq(&p.action_privileged_args[i].action, action)
            && bytes_in_list(arg, &p.action_privileged_args[i].args)
        {
            return true;
        }
        i = i + 1;
    }
    false
}

fn clone_bytes(v: &Vec<u8>) -> (res: Vec<u8>)
    ensures
        res@ == v@,
{
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0 <= i <= v@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> out@[k] == v@[k],
        decreases v@.len() - i,
    {
        out.push(v[i]);
        i = i + 1;
    }
    assert(out@ =~= v@);
    out
}

fn clone_ext_dec(d: &ExtDec) -> (res: ExtDec)
    ensures
        ext_dec_le_spec(res, *d) && ext_dec_le_spec(*d, res),
        forall|x: ExtDec| ext_dec_le_spec(res, x) <==> ext_dec_le_spec(*d, x),
        forall|x: ExtDec| ext_dec_le_spec(x, res) <==> ext_dec_le_spec(x, *d),
{
    match d {
        ExtDec::NegInf => ExtDec::NegInf,
        ExtDec::PosInf => ExtDec::PosInf,
        ExtDec::Finite(f) => {
            let out = ExtDec::Finite(FiniteDec {
                neg: f.neg,
                digits: clone_bytes(&f.digits),
                exp: f.exp,
            });
            proof {
                lemma_ext_dec_le_refl(*d);
                assert forall|x: ExtDec| ext_dec_le_spec(out, x) <==> ext_dec_le_spec(*d, x) by {
                    if ext_dec_le_spec(out, x) {
                        lemma_ext_dec_le_trans(*d, out, x);
                    }
                    if ext_dec_le_spec(*d, x) {
                        lemma_ext_dec_le_trans(out, *d, x);
                    }
                }
                assert forall|x: ExtDec| ext_dec_le_spec(x, out) <==> ext_dec_le_spec(x, *d) by {
                    if ext_dec_le_spec(x, out) {
                        lemma_ext_dec_le_trans(x, out, *d);
                    }
                    if ext_dec_le_spec(x, *d) {
                        lemma_ext_dec_le_trans(x, *d, out);
                    }
                }
            }
            out
        }
    }
}

fn policy_interval_exec(p: &PolicyViewInput, action: &Vec<u8>) -> (res: (ExtDec, ExtDec))
    ensures
        forall|x: ExtDec| ext_dec_le_spec(res.0, x) <==> ext_dec_le_spec(policy_lo_spec(*p, action@), x),
        forall|x: ExtDec| ext_dec_le_spec(x, res.0) <==> ext_dec_le_spec(x, policy_lo_spec(*p, action@)),
        forall|x: ExtDec| ext_dec_le_spec(res.1, x) <==> ext_dec_le_spec(policy_hi_spec(*p, action@), x),
        forall|x: ExtDec| ext_dec_le_spec(x, res.1) <==> ext_dec_le_spec(x, policy_hi_spec(*p, action@)),
{
    if bytes_in_list(action, &p.amount_actions) {
        (clone_ext_dec(&p.amount_min), clone_ext_dec(&p.amount_max))
    } else {
        (ExtDec::NegInf, ExtDec::PosInf)
    }
}

/// Decision Function 3: Verify monotonic non-relaxation of `refined` with respect to `base`.
/// Soundness postcondition: returning `None` implies `policy_refines_spec(*base, *refined)` (one-directional; completeness and error-reason correspondence are not proved).
pub fn decide_policy_refinement(
    base: &PolicyViewInput,
    refined: &PolicyViewInput,
) -> (res: Option<RefinementError>)
    ensures
        res.is_none() ==> policy_refines_spec(*base, *refined),
{
    // Collect indices of live actions in `refined`.
    let mut live_indices: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < refined.allowed_actions.len()
        invariant
            0 <= i <= refined.allowed_actions@.len(),
            forall|m: int| 0 <= m < live_indices@.len() ==> (live_indices@[m] as int) < i,
            forall|k: int|
                0 <= k < i && ext_dec_le_spec(
                    policy_lo_spec(*refined, (#[trigger] refined.allowed_actions@[k])@),
                    policy_hi_spec(*refined, refined.allowed_actions@[k]@),
                ) ==> exists|m: int| 0 <= m < live_indices@.len() && live_indices@[m] == k,
            forall|m: int|
                0 <= m < live_indices@.len() ==> ext_dec_le_spec(
                    policy_lo_spec(*refined, refined.allowed_actions@[live_indices@[m] as int]@),
                    policy_hi_spec(*refined, refined.allowed_actions@[live_indices@[m] as int]@),
                ),
        decreases refined.allowed_actions@.len() - i,
    {
        let (r_lo, r_hi) = policy_interval_exec(refined, &refined.allowed_actions[i]);
        let is_live = ext_dec_le(&r_lo, &r_hi);
        let ghost old_live = live_indices@;
        if is_live {
            live_indices.push(i);
        }
        proof {
            assert forall|k: int|
                0 <= k < (i as int) + 1 && ext_dec_le_spec(
                    policy_lo_spec(*refined, (#[trigger] refined.allowed_actions@[k])@),
                    policy_hi_spec(*refined, refined.allowed_actions@[k]@),
                ) implies exists|m: int| 0 <= m < live_indices@.len() && live_indices@[m] == k by {
                if k < i as int {
                    let m = choose|m: int| 0 <= m < old_live.len() && old_live[m] == k;
                    assert(live_indices@[m] == k);
                } else {
                    assert(k == i as int);
                    assert(is_live);
                    let m = live_indices@.len() - 1;
                    assert(live_indices@[m] == i);
                }
            }
        }
        i = i + 1;
    }

    if live_indices.len() == 0 {
        // Vacuously refines base: refined admits no action because every allowed action has lo > hi.
        proof {
            assert forall|a: Seq<u8>, r: Seq<u8>, rec: Seq<u8>, amt: ExtDec, t: Seq<Vec<u8>>|
                policy_admits_spec(*refined, a, r, rec, amt, t)
                implies policy_admits_spec(*base, a, r, rec, amt, t) by {
                let k = choose|k: int| 0 <= k < refined.allowed_actions@.len() && (#[trigger] refined.allowed_actions@[k])@ == a;
                lemma_ext_dec_le_trans(policy_lo_spec(*refined, a), amt, policy_hi_spec(*refined, a));
                assert(ext_dec_le_spec(
                    policy_lo_spec(*refined, refined.allowed_actions@[k]@),
                    policy_hi_spec(*refined, refined.allowed_actions@[k]@),
                ));
            }
        }
        return None;
    }

    // Check every live action is allowed by base.
    let mut li: usize = 0;
    while li < live_indices.len()
        invariant
            0 <= li <= live_indices@.len(),
            forall|m: int| 0 <= m < live_indices@.len() ==> (live_indices@[m] as int) < refined.allowed_actions@.len(),
            forall|m: int|
                0 <= m < li ==> seq_contains_bytes(
                    base.allowed_actions@,
                    refined.allowed_actions@[live_indices@[m] as int]@,
                ),
        decreases live_indices@.len() - li,
    {
        let idx = live_indices[li];
        if !bytes_in_list(&refined.allowed_actions[idx], &base.allowed_actions) {
            return Some(RefinementError::ExtraAction { refined_action_idx: idx });
        }
        li = li + 1;
    }

    // Check resource & recipient allowlists.
    if let Some(ridx) = bytes_subset(&refined.resource_allowlist, &base.resource_allowlist) {
        return Some(RefinementError::WidensResource { refined_resource_idx: ridx });
    }
    if let Some(ridx) = bytes_subset(&refined.recipient_allowlist, &base.recipient_allowlist) {
        return Some(RefinementError::WidensRecipient { refined_recipient_idx: ridx });
    }

    // Per-live-action amount interval & provenance checks.
    let mut li2: usize = 0;
    while li2 < live_indices.len()
        invariant
            0 <= li2 <= live_indices@.len(),
            forall|m: int| 0 <= m < live_indices@.len() ==> (live_indices@[m] as int) < refined.allowed_actions@.len(),
            forall|m: int|
                0 <= m < live_indices@.len() ==> seq_contains_bytes(
                    base.allowed_actions@,
                    refined.allowed_actions@[live_indices@[m] as int]@,
                ),
            seq_subset_bytes(refined.resource_allowlist@, base.resource_allowlist@),
            seq_subset_bytes(refined.recipient_allowlist@, base.recipient_allowlist@),
            forall|m: int| 0 <= m < li2 ==> {
                let a = refined.allowed_actions@[(#[trigger] live_indices@[m]) as int]@;
                ext_dec_le_spec(policy_lo_spec(*base, a), policy_lo_spec(*refined, a))
                    && ext_dec_le_spec(policy_hi_spec(*refined, a), policy_hi_spec(*base, a))
                    && (base.require_trusted_provenance ==> (
                        refined.require_trusted_provenance
                            && forall|arg: Seq<u8>|
                                is_privileged_for_spec(*base, a, arg) ==> is_privileged_for_spec(*refined, a, arg)
                    ))
            },
        decreases live_indices@.len() - li2,
    {
        let idx = live_indices[li2];
        let act = &refined.allowed_actions[idx];
        let (r_lo, r_hi) = policy_interval_exec(refined, act);
        let (b_lo, b_hi) = policy_interval_exec(base, act);

        if bytes_in_list(act, &base.amount_actions) && !bytes_in_list(act, &refined.amount_actions) {
            return Some(RefinementError::DropsAmountRequirement { refined_action_idx: idx });
        }
        if !ext_dec_le(&b_lo, &b_hi) {
            return Some(RefinementError::BaseAdmitsNoAmount { refined_action_idx: idx });
        }
        if !ext_dec_le(&b_lo, &r_lo) {
            return Some(RefinementError::LowersAmountMin { refined_action_idx: idx });
        }
        if !ext_dec_le(&r_hi, &b_hi) {
            return Some(RefinementError::RaisesAmountMax { refined_action_idx: idx });
        }
        if base.require_trusted_provenance {
            if !refined.require_trusted_provenance {
                return Some(RefinementError::DisablesTrustedProvenance);
            }
            // Check base.privileged_args are privileged in refined for `act`.
            let mut gi: usize = 0;
            while gi < base.privileged_args.len()
                invariant
                    0 <= gi <= base.privileged_args@.len(),
                    forall|k: int|
                        0 <= k < gi ==> is_privileged_for_spec(*refined, act@, (#[trigger] base.privileged_args@[k])@),
                decreases base.privileged_args@.len() - gi,
            {
                if !is_privileged_for_exec(refined, act, &base.privileged_args[gi]) {
                    return Some(RefinementError::DropsGlobalProvenanceArg {
                        refined_action_idx: idx,
                        base_arg_idx: gi,
                    });
                }
                gi = gi + 1;
            }
            // Check base.action_privileged_args entries for `act` are privileged in refined for `act`.
            let mut ei: usize = 0;
            while ei < base.action_privileged_args.len()
                invariant
                    0 <= ei <= base.action_privileged_args@.len(),
                    forall|k: int|
                        0 <= k < base.privileged_args@.len() ==> is_privileged_for_spec(*refined, act@, (#[trigger] base.privileged_args@[k])@),
                    forall|e: int|
                        0 <= e < ei && (#[trigger] base.action_privileged_args@[e]).action@ == act@ ==>
                            forall|k: int|
                                0 <= k < base.action_privileged_args@[e].args@.len() ==>
                                    is_privileged_for_spec(*refined, act@, (#[trigger] base.action_privileged_args@[e].args@[k])@),
                decreases base.action_privileged_args@.len() - ei,
            {
                if bytes_eq(&base.action_privileged_args[ei].action, act) {
                    let mut ai: usize = 0;
                    while ai < base.action_privileged_args[ei].args.len()
                        invariant
                            0 <= ei < base.action_privileged_args@.len(),
                            0 <= ai <= base.action_privileged_args@[ei as int].args@.len(),
                            base.action_privileged_args@[ei as int].action@ == act@,
                            forall|k: int|
                                0 <= k < ai ==> is_privileged_for_spec(
                                    *refined,
                                    act@,
                                    (#[trigger] base.action_privileged_args@[ei as int].args@[k])@,
                                ),
                        decreases base.action_privileged_args@[ei as int].args@.len() - ai,
                    {
                        if !is_privileged_for_exec(refined, act, &base.action_privileged_args[ei].args[ai]) {
                            return Some(RefinementError::DropsActionProvenanceArg {
                                refined_action_idx: idx,
                                base_entry_idx: ei,
                                base_arg_idx: ai,
                            });
                        }
                        ai = ai + 1;
                    }
                }
                ei = ei + 1;
            }
            proof {
                assert forall|arg: Seq<u8>| is_privileged_for_spec(*base, act@, arg)
                    implies is_privileged_for_spec(*refined, act@, arg) by {
                    if seq_contains_bytes(base.privileged_args@, arg) {
                        let k = choose|k: int| 0 <= k < base.privileged_args@.len() && (#[trigger] base.privileged_args@[k])@ == arg;
                        assert(is_privileged_for_spec(*refined, act@, base.privileged_args@[k]@));
                    } else {
                        let e = choose|e: int|
                            0 <= e < base.action_privileged_args@.len()
                                && (#[trigger] base.action_privileged_args@[e]).action@ == act@
                                && seq_contains_bytes(base.action_privileged_args@[e].args@, arg);
                        let k = choose|k: int|
                            0 <= k < base.action_privileged_args@[e].args@.len()
                                && (#[trigger] base.action_privileged_args@[e].args@[k])@ == arg;
                        assert(is_privileged_for_spec(*refined, act@, base.action_privileged_args@[e].args@[k]@));
                    }
                }
            }
        }
        li2 = li2 + 1;
    }

    proof {
        assert forall|a: Seq<u8>, r: Seq<u8>, rec: Seq<u8>, amt: ExtDec, t: Seq<Vec<u8>>|
            policy_admits_spec(*refined, a, r, rec, amt, t)
            implies policy_admits_spec(*base, a, r, rec, amt, t) by {
            let k = choose|k: int| 0 <= k < refined.allowed_actions@.len() && (#[trigger] refined.allowed_actions@[k])@ == a;
            lemma_ext_dec_le_trans(policy_lo_spec(*refined, a), amt, policy_hi_spec(*refined, a));
            let m = choose|m: int| 0 <= m < live_indices@.len() && live_indices@[m] == k;
            assert(refined.allowed_actions@[live_indices@[m] as int]@ == a);
            lemma_contains_subset(refined.resource_allowlist@, base.resource_allowlist@, r);
            lemma_contains_subset(refined.recipient_allowlist@, base.recipient_allowlist@, rec);
            lemma_ext_dec_le_trans(policy_lo_spec(*base, a), policy_lo_spec(*refined, a), amt);
            lemma_ext_dec_le_trans(amt, policy_hi_spec(*refined, a), policy_hi_spec(*base, a));
        }
    }

    None
}

// ===========================================================================
// 6. Decision Function 4: Policy Lineage
// ===========================================================================

#[derive(Clone, Debug)]
pub struct PolicyAnchorInput {
    pub seq_valid: bool,
    pub prev_hash_valid: bool,
    pub policy_digest_valid: bool,
    pub anchor_hash_valid: bool,
    pub signature_valid: bool,
    pub policy: Option<PolicyViewInput>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LineageReason {
    EmptyChain,
    MissingAuthorityKey,
    SeqInvalid { idx: usize },
    PrevHashInvalid { idx: usize },
    MissingPolicy { idx: usize },
    PolicyDigestInvalid { idx: usize },
    AnchorHashInvalid { idx: usize },
    SignatureInvalid { idx: usize },
    RelaxesRoot { idx: usize, err: RefinementError },
    RelaxesPrev { idx: usize, err: RefinementError },
}

/// Decision Function 4: Verify a policy anchor lineage chain's integrity flags
/// and monotonic non-relaxation relative to both the root and previous anchor.
pub fn decide_policy_lineage(
    anchors: &Vec<PolicyAnchorInput>,
    require_hmac: bool,
    authority_key_provided: bool,
) -> (reasons: Vec<LineageReason>)
    ensures
        reasons@.len() == 0 ==> (
            anchors@.len() > 0
                && (require_hmac ==> authority_key_provided)
                && forall|i: int| 0 <= i < anchors@.len() ==> (
                    (#[trigger] anchors@[i]).seq_valid
                        && anchors@[i].prev_hash_valid
                        && anchors@[i].policy_digest_valid
                        && anchors@[i].anchor_hash_valid
                        && (authority_key_provided ==> anchors@[i].signature_valid)
                        && anchors@[i].policy.is_some()
                )
                && forall|i: int| 0 <= i < anchors@.len() ==> policy_refines_spec(
                    anchors@[0].policy.unwrap(),
                    (#[trigger] anchors@[i]).policy.unwrap(),
                )
                && forall|i: int| 1 <= i < anchors@.len() ==> policy_refines_spec(
                    anchors@[i - 1].policy.unwrap(),
                    (#[trigger] anchors@[i]).policy.unwrap(),
                )
        ),
{
    let mut reasons: Vec<LineageReason> = Vec::new();
    if anchors.len() == 0 {
        reasons.push(LineageReason::EmptyChain);
        return reasons;
    }
    if require_hmac && !authority_key_provided {
        reasons.push(LineageReason::MissingAuthorityKey);
    }

    let mut root_idx: Option<usize> = None;
    let mut prev_idx: Option<usize> = None;

    let mut i: usize = 0;
    while i < anchors.len()
        invariant
            0 <= i <= anchors@.len(),
            anchors@.len() > 0,
            reasons@.len() == 0 ==> (require_hmac ==> authority_key_provided),
            match root_idx {
                None => reasons@.len() == 0 ==> i == 0,
                Some(ri) => (ri as int) < i && anchors@[ri as int].policy.is_some() && (reasons@.len() == 0 ==> ri == 0),
            },
            match prev_idx {
                None => reasons@.len() == 0 ==> i == 0,
                Some(pi) => (pi as int) < i && anchors@[pi as int].policy.is_some() && (reasons@.len() == 0 ==> pi as int == i - 1),
            },
            reasons@.len() == 0 ==> forall|k: int| 0 <= k < i ==> (
                (#[trigger] anchors@[k]).seq_valid
                    && anchors@[k].prev_hash_valid
                    && anchors@[k].policy_digest_valid
                    && anchors@[k].anchor_hash_valid
                    && (authority_key_provided ==> anchors@[k].signature_valid)
                    && anchors@[k].policy.is_some()
            ),
            reasons@.len() == 0 ==> forall|k: int| 0 <= k < i ==> policy_refines_spec(
                anchors@[0].policy.unwrap(),
                (#[trigger] anchors@[k]).policy.unwrap(),
            ),
            reasons@.len() == 0 ==> forall|k: int| 1 <= k < i ==> policy_refines_spec(
                anchors@[k - 1].policy.unwrap(),
                (#[trigger] anchors@[k]).policy.unwrap(),
            ),
        decreases anchors@.len() - i,
    {
        let anc = &anchors[i];
        if !anc.seq_valid {
            reasons.push(LineageReason::SeqInvalid { idx: i });
        }
        if !anc.prev_hash_valid {
            reasons.push(LineageReason::PrevHashInvalid { idx: i });
        }
        match &anc.policy {
            None => {
                reasons.push(LineageReason::MissingPolicy { idx: i });
            }
            Some(_) => {
                if !anc.policy_digest_valid {
                    reasons.push(LineageReason::PolicyDigestInvalid { idx: i });
                }
            }
        }
        if !anc.anchor_hash_valid {
            reasons.push(LineageReason::AnchorHashInvalid { idx: i });
        }
        if authority_key_provided && !anc.signature_valid {
            reasons.push(LineageReason::SignatureInvalid { idx: i });
        }
        if let Some(p) = &anc.policy {
            match root_idx {
                None => {
                    root_idx = Some(i);
                }
                Some(ri) => {
                    if let Some(rp) = &anchors[ri].policy {
                        if let Some(err) = decide_policy_refinement(rp, p) {
                            reasons.push(LineageReason::RelaxesRoot { idx: i, err });
                        }
                    }
                    if let Some(pi) = prev_idx {
                        if let Some(pp) = &anchors[pi].policy {
                            if let Some(err) = decide_policy_refinement(pp, p) {
                                reasons.push(LineageReason::RelaxesPrev { idx: i, err });
                            }
                        }
                    }
                }
            }
            prev_idx = Some(i);
        }
        i = i + 1;
    }

    reasons
}


// ===========================================================================
// 6. Causal ledger chain decision
// ===========================================================================

#[derive(Clone, Copy, Debug)]
pub struct LedgerEntryInput {
    pub is_object: bool,
    pub seq_is_integer: bool,
    pub seq_matches_index: bool,
    pub parent_hash_valid: bool,
    pub missing_seq: bool,
    pub missing_tx_id: bool,
    pub missing_kind: bool,
    pub missing_agent_id: bool,
    pub missing_action: bool,
    pub missing_proof_digest: bool,
    pub missing_state_before: bool,
    pub missing_state_after: bool,
    pub missing_counterfactual: bool,
    pub missing_detail: bool,
    pub missing_parent_hash: bool,
    pub content_hash_valid: bool,
    pub signature_valid: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LedgerReason {
    MissingSigningKey,
    NotObject { idx: usize },
    SeqOutOfOrder { idx: usize },
    SeqMissingOrNonInteger { idx: usize },
    ParentHashMismatch { idx: usize },
    MissingBodyField { idx: usize, field: usize },
    ContentHashMismatch { idx: usize },
    SignatureInvalid { idx: usize },
    SignatureMissingSeq { idx: usize },
}

pub open spec fn ledger_fields_present_spec(e: LedgerEntryInput) -> bool {
    !e.missing_seq
        && !e.missing_tx_id
        && !e.missing_kind
        && !e.missing_agent_id
        && !e.missing_action
        && !e.missing_proof_digest
        && !e.missing_state_before
        && !e.missing_state_after
        && !e.missing_counterfactual
        && !e.missing_detail
        && !e.missing_parent_hash
}

pub open spec fn ledger_entry_ok_spec(e: LedgerEntryInput) -> bool {
    e.is_object
        && e.seq_is_integer
        && e.seq_matches_index
        && e.parent_hash_valid
        && ledger_fields_present_spec(e)
        && e.content_hash_valid
        && e.signature_valid
}

#[verifier::opaque]
pub open spec fn spec_opt_push(
    s: Seq<LedgerReason>,
    cond: bool,
    r: LedgerReason,
) -> Seq<LedgerReason> {
    if cond { s.push(r) } else { s }
}

pub open spec fn spec_decide_ledger_entry_onto(
    base: Seq<LedgerReason>,
    e: LedgerEntryInput,
    i: usize,
    signing_key_provided: bool,
) -> Seq<LedgerReason> {
    if !e.is_object {
        base.push(LedgerReason::NotObject { idx: i })
    } else {
        let s0 = if !e.seq_is_integer {
            base.push(LedgerReason::SeqMissingOrNonInteger { idx: i })
        } else if !e.seq_matches_index {
            base.push(LedgerReason::SeqOutOfOrder { idx: i })
        } else {
            base
        };
        let s1 = spec_opt_push(s0, !e.parent_hash_valid, LedgerReason::ParentHashMismatch { idx: i });
        let s2 = spec_opt_push(s1, e.missing_seq, LedgerReason::MissingBodyField { idx: i, field: 0 });
        let s3 = spec_opt_push(s2, e.missing_tx_id, LedgerReason::MissingBodyField { idx: i, field: 1 });
        let s4 = spec_opt_push(s3, e.missing_kind, LedgerReason::MissingBodyField { idx: i, field: 2 });
        let s5 = spec_opt_push(s4, e.missing_agent_id, LedgerReason::MissingBodyField { idx: i, field: 3 });
        let s6 = spec_opt_push(s5, e.missing_action, LedgerReason::MissingBodyField { idx: i, field: 4 });
        let s7 = spec_opt_push(s6, e.missing_proof_digest, LedgerReason::MissingBodyField { idx: i, field: 5 });
        let s8 = spec_opt_push(s7, e.missing_state_before, LedgerReason::MissingBodyField { idx: i, field: 6 });
        let s9 = spec_opt_push(s8, e.missing_state_after, LedgerReason::MissingBodyField { idx: i, field: 7 });
        let s10 = spec_opt_push(s9, e.missing_counterfactual, LedgerReason::MissingBodyField { idx: i, field: 8 });
        let s11 = spec_opt_push(s10, e.missing_detail, LedgerReason::MissingBodyField { idx: i, field: 9 });
        let s12 = spec_opt_push(s11, e.missing_parent_hash, LedgerReason::MissingBodyField { idx: i, field: 10 });
        let s13 = spec_opt_push(s12, !e.content_hash_valid, LedgerReason::ContentHashMismatch { idx: i });
        let s14 = spec_opt_push(s13, signing_key_provided && e.seq_is_integer && !e.signature_valid, LedgerReason::SignatureInvalid { idx: i });
        spec_opt_push(s14, signing_key_provided && !e.seq_is_integer, LedgerReason::SignatureMissingSeq { idx: i })
    }
}

pub open spec fn spec_decide_ledger_entries_prefix(
    base: Seq<LedgerReason>,
    entries: Seq<LedgerEntryInput>,
    n: int,
    signing_key_provided: bool,
) -> Seq<LedgerReason>
    decreases n,
{
    if n <= 0 {
        base
    } else {
        spec_decide_ledger_entry_onto(
            spec_decide_ledger_entries_prefix(base, entries, n - 1, signing_key_provided),
            entries[n - 1],
            (n - 1) as usize,
            signing_key_provided,
        )
    }
}

pub open spec fn spec_decide_ledger_chain(
    entries: Seq<LedgerEntryInput>,
    signing_key_provided: bool,
) -> Seq<LedgerReason> {
    let prefix: Seq<LedgerReason> = if !signing_key_provided {
        seq![LedgerReason::MissingSigningKey]
    } else {
        Seq::empty()
    };
    spec_decide_ledger_entries_prefix(prefix, entries, entries.len() as int, signing_key_provided)
}

fn push_if(
    reasons: &mut Vec<LedgerReason>,
    cond: bool,
    r: LedgerReason,
)
    ensures
        final(reasons)@ == spec_opt_push(old(reasons)@, cond, r),
        cond ==> final(reasons)@.len() > 0,
        final(reasons)@.len() == 0 ==> old(reasons)@.len() == 0,
{
    proof { reveal(spec_opt_push); }
    if cond {
        reasons.push(r);
    }
}

fn decide_ledger_entry(
    e: LedgerEntryInput,
    i: usize,
    signing_key_provided: bool,
    reasons: &mut Vec<LedgerReason>,
)
    requires
        old(reasons)@.len() == 0 ==> signing_key_provided,
    ensures
        final(reasons)@ == spec_decide_ledger_entry_onto(old(reasons)@, e, i, signing_key_provided),
        final(reasons)@.len() == 0 ==> (old(reasons)@.len() == 0 && ledger_entry_ok_spec(e)),
{
    if !e.is_object {
        reasons.push(LedgerReason::NotObject { idx: i });
    } else {
        if !e.seq_is_integer {
            reasons.push(LedgerReason::SeqMissingOrNonInteger { idx: i });
        } else if !e.seq_matches_index {
            reasons.push(LedgerReason::SeqOutOfOrder { idx: i });
        }
        push_if(reasons, !e.parent_hash_valid, LedgerReason::ParentHashMismatch { idx: i });
        push_if(reasons, e.missing_seq, LedgerReason::MissingBodyField { idx: i, field: 0 });
        push_if(reasons, e.missing_tx_id, LedgerReason::MissingBodyField { idx: i, field: 1 });
        push_if(reasons, e.missing_kind, LedgerReason::MissingBodyField { idx: i, field: 2 });
        push_if(reasons, e.missing_agent_id, LedgerReason::MissingBodyField { idx: i, field: 3 });
        push_if(reasons, e.missing_action, LedgerReason::MissingBodyField { idx: i, field: 4 });
        push_if(reasons, e.missing_proof_digest, LedgerReason::MissingBodyField { idx: i, field: 5 });
        push_if(reasons, e.missing_state_before, LedgerReason::MissingBodyField { idx: i, field: 6 });
        push_if(reasons, e.missing_state_after, LedgerReason::MissingBodyField { idx: i, field: 7 });
        push_if(reasons, e.missing_counterfactual, LedgerReason::MissingBodyField { idx: i, field: 8 });
        push_if(reasons, e.missing_detail, LedgerReason::MissingBodyField { idx: i, field: 9 });
        push_if(reasons, e.missing_parent_hash, LedgerReason::MissingBodyField { idx: i, field: 10 });
        push_if(reasons, !e.content_hash_valid, LedgerReason::ContentHashMismatch { idx: i });
        push_if(reasons, signing_key_provided && e.seq_is_integer && !e.signature_valid, LedgerReason::SignatureInvalid { idx: i });
        push_if(reasons, signing_key_provided && !e.seq_is_integer, LedgerReason::SignatureMissingSeq { idx: i });
    }
}

pub fn decide_ledger_chain(
    entries: &Vec<LedgerEntryInput>,
    signing_key_provided: bool,
) -> (reasons: Vec<LedgerReason>)
    ensures
        reasons@ == spec_decide_ledger_chain(entries@, signing_key_provided),
        reasons@.len() == 0 ==> (
            signing_key_provided
                && forall|i: int| 0 <= i < entries@.len() ==> ledger_entry_ok_spec((#[trigger] entries@[i]))
        ),
{
    let mut reasons: Vec<LedgerReason> = Vec::new();
    let ghost prefix: Seq<LedgerReason> = if !signing_key_provided {
        seq![LedgerReason::MissingSigningKey]
    } else {
        Seq::empty()
    };
    if !signing_key_provided {
        reasons.push(LedgerReason::MissingSigningKey);
    }
    assert(reasons@ =~= prefix);
    let mut i: usize = 0;
    while i < entries.len()
        invariant
            0 <= i <= entries@.len(),
            prefix == (if !signing_key_provided { seq![LedgerReason::MissingSigningKey] } else { Seq::<LedgerReason>::empty() }),
            reasons@ == spec_decide_ledger_entries_prefix(prefix, entries@, i as int, signing_key_provided),
            reasons@.len() == 0 ==> signing_key_provided,
            reasons@.len() == 0 ==> forall|k: int| 0 <= k < i ==> ledger_entry_ok_spec((#[trigger] entries@[k])),
        decreases entries@.len() - i,
    {
        let e = entries[i];
        decide_ledger_entry(e, i, signing_key_provided, &mut reasons);
        i = i + 1;
    }
    reasons
}

// ===========================================================================
// 7. Ledger-chain flag preparation (v0.11.0)
// ===========================================================================

pub struct LedgerRawEntry {
    pub is_object: bool,
    pub seq_digits: Option<Vec<u8>>,
    pub parent_hash: Option<Vec<u16>>,
    pub entry_hash_units: Option<Vec<u16>>,
    pub stored_entry_hash_lossy: Vec<u8>,
    pub stored_signature_lossy: Vec<u8>,
    pub recomputed_hash: Vec<u8>,
    pub expected_signature: Option<Vec<u8>>,
    pub present: [bool; 11],
}

pub open spec fn parent_before(raw: Seq<LedgerRawEntry>, i: int, genesis: Seq<u16>) -> Seq<u16>
    decreases i,
{
    if i <= 0 {
        genesis
    } else if !raw[i - 1].is_object {
        parent_before(raw, i - 1, genesis)
    } else {
        match raw[i - 1].entry_hash_units {
            Some(h) => h@,
            None => Seq::<u16>::empty(),
        }
    }
}

pub fn u16_eq(a: &Vec<u16>, b: &Vec<u16>) -> (res: bool)
    ensures
        res <==> (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            0 <= i <= a.len(),
            a.len() == b.len(),
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases a.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    assert(a@ =~= b@);
    true
}

pub open spec fn digit_byte(d: int) -> u8 {
    (0x30 + d) as u8
}

pub open spec fn decimal_spec(n: nat) -> Seq<u8>
    decreases n,
{
    if n < 10 {
        seq![digit_byte(n as int)]
    } else {
        decimal_spec((n / 10) as nat) + seq![digit_byte((n % 10) as int)]
    }
}

pub fn decimal_of_index(i: usize) -> (res: Vec<u8>)
    ensures
        res@ == decimal_spec(i as nat),
    decreases i,
{
    if i < 10 {
        let mut out: Vec<u8> = Vec::new();
        out.push(b'0' + (i as u8));
        assert(out@ == seq![digit_byte(i as int)]);
        out
    } else {
        let mut out = decimal_of_index(i / 10);
        out.push(b'0' + ((i % 10) as u8));
        assert(out@ == decimal_spec((i / 10) as nat) + seq![digit_byte((i % 10) as int)]);
        out
    }
}

pub open spec fn spec_prepare_ledger_flag(
    raw: Seq<LedgerRawEntry>,
    i: int,
    genesis: Seq<u16>,
    signing_key_provided: bool,
) -> LedgerEntryInput {
    let e = raw[i];
    if !e.is_object {
        LedgerEntryInput {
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
        }
    } else {
        LedgerEntryInput {
            is_object: true,
            seq_is_integer: e.seq_digits.is_some(),
            seq_matches_index: match e.seq_digits {
                Some(s) => s@ == decimal_spec(i as nat),
                None => false,
            },
            parent_hash_valid: match e.parent_hash {
                Some(p) => p@ == parent_before(raw, i, genesis),
                None => false,
            },
            missing_seq: !e.present[0],
            missing_tx_id: !e.present[1],
            missing_kind: !e.present[2],
            missing_agent_id: !e.present[3],
            missing_action: !e.present[4],
            missing_proof_digest: !e.present[5],
            missing_state_before: !e.present[6],
            missing_state_after: !e.present[7],
            missing_counterfactual: !e.present[8],
            missing_detail: !e.present[9],
            missing_parent_hash: !e.present[10],
            content_hash_valid: e.stored_entry_hash_lossy@ == e.recomputed_hash@,
            signature_valid: if signing_key_provided && e.seq_digits.is_some() {
                match e.expected_signature {
                    Some(exp) => e.stored_signature_lossy@ == exp@,
                    None => false,
                }
            } else {
                false
            },
        }
    }
}

pub open spec fn spec_prepare_ledger_flags(
    raw: Seq<LedgerRawEntry>,
    genesis: Seq<u16>,
    signing_key_provided: bool,
) -> Seq<LedgerEntryInput> {
    Seq::new(raw.len(), |i: int| spec_prepare_ledger_flag(raw, i, genesis, signing_key_provided))
}

pub fn prepare_ledger_flags(
    raw: &Vec<LedgerRawEntry>,
    genesis: &Vec<u16>,
    signing_key_provided: bool,
) -> (inputs: Vec<LedgerEntryInput>)
    ensures
        inputs@ == spec_prepare_ledger_flags(raw@, genesis@, signing_key_provided),
        inputs@.len() == raw@.len(),
        forall|i: int| 0 <= i < raw@.len() ==> {
            let e = #[trigger] raw@[i];
            let f = inputs@[i];
            &&& f.is_object == e.is_object
            &&& (!e.is_object ==> (!f.seq_is_integer && !f.seq_matches_index && !f.parent_hash_valid && !f.content_hash_valid && !f.signature_valid))
            &&& (e.is_object ==> f.seq_is_integer == e.seq_digits.is_some())
            &&& (e.is_object && f.seq_matches_index ==> e.seq_digits.is_some() && e.seq_digits.unwrap()@ == decimal_spec(i as nat))
            &&& (e.is_object && f.parent_hash_valid ==> e.parent_hash.is_some() && e.parent_hash.unwrap()@ == parent_before(raw@, i, genesis@))
            &&& (e.is_object ==> (
                f.missing_seq == !e.present[0]
                && f.missing_tx_id == !e.present[1]
                && f.missing_kind == !e.present[2]
                && f.missing_agent_id == !e.present[3]
                && f.missing_action == !e.present[4]
                && f.missing_proof_digest == !e.present[5]
                && f.missing_state_before == !e.present[6]
                && f.missing_state_after == !e.present[7]
                && f.missing_counterfactual == !e.present[8]
                && f.missing_detail == !e.present[9]
                && f.missing_parent_hash == !e.present[10]
            ))
            &&& (e.is_object && f.content_hash_valid ==> e.stored_entry_hash_lossy@ == e.recomputed_hash@)
            &&& (e.is_object && f.signature_valid ==> signing_key_provided && e.seq_digits.is_some() && e.expected_signature.is_some() && e.stored_signature_lossy@ == e.expected_signature.unwrap()@)
        },
{
    let mut inputs: Vec<LedgerEntryInput> = Vec::new();
    let mut parent: Vec<u16> = genesis.clone();
    let mut i: usize = 0;
    while i < raw.len()
        invariant
            0 <= i <= raw@.len(),
            inputs@.len() == i,
            forall|k: int| 0 <= k < i ==> inputs@[k] == spec_prepare_ledger_flag(raw@, k, genesis@, signing_key_provided),
            parent@ == parent_before(raw@, i as int, genesis@),
            forall|k: int| 0 <= k < i ==> {
                let e = #[trigger] raw@[k];
                let f = inputs@[k];
                &&& f.is_object == e.is_object
                &&& (!e.is_object ==> (!f.seq_is_integer && !f.seq_matches_index && !f.parent_hash_valid && !f.content_hash_valid && !f.signature_valid))
                &&& (e.is_object ==> f.seq_is_integer == e.seq_digits.is_some())
                &&& (e.is_object && f.seq_matches_index ==> e.seq_digits.is_some() && e.seq_digits.unwrap()@ == decimal_spec(k as nat))
                &&& (e.is_object && f.parent_hash_valid ==> e.parent_hash.is_some() && e.parent_hash.unwrap()@ == parent_before(raw@, k, genesis@))
                &&& (e.is_object ==> (
                    f.missing_seq == !e.present[0]
                    && f.missing_tx_id == !e.present[1]
                    && f.missing_kind == !e.present[2]
                    && f.missing_agent_id == !e.present[3]
                    && f.missing_action == !e.present[4]
                    && f.missing_proof_digest == !e.present[5]
                    && f.missing_state_before == !e.present[6]
                    && f.missing_state_after == !e.present[7]
                    && f.missing_counterfactual == !e.present[8]
                    && f.missing_detail == !e.present[9]
                    && f.missing_parent_hash == !e.present[10]
                ))
                &&& (e.is_object && f.content_hash_valid ==> e.stored_entry_hash_lossy@ == e.recomputed_hash@)
                &&& (e.is_object && f.signature_valid ==> signing_key_provided && e.seq_digits.is_some() && e.expected_signature.is_some() && e.stored_signature_lossy@ == e.expected_signature.unwrap()@)
            },
        decreases raw@.len() - i,
    {
        let e = &raw[i];
        if !e.is_object {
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
            assert(!raw@[i as int].is_object);
            i = i + 1;
            assert(parent@ == parent_before(raw@, i as int, genesis@));
            continue;
        }
        let seq_is_integer = e.seq_digits.is_some();
        let idx_digits = decimal_of_index(i);
        let seq_matches_index = match &e.seq_digits {
            Some(s) => bytes_eq(s, &idx_digits),
            None => false,
        };
        assert(!seq_matches_index || (e.seq_digits.is_some() && e.seq_digits.unwrap()@ == decimal_spec(i as nat)));
        let parent_hash_valid = match &e.parent_hash {
            Some(p) => u16_eq(p, &parent),
            None => false,
        };
        let content_hash_valid = bytes_eq_no_early_exit(&e.stored_entry_hash_lossy, &e.recomputed_hash);
        let signature_valid = if signing_key_provided && seq_is_integer {
            match &e.expected_signature {
                Some(exp) => bytes_eq_no_early_exit(&e.stored_signature_lossy, exp),
                None => false,
            }
        } else {
            false
        };
        parent = match &e.entry_hash_units {
            Some(h) => h.clone(),
            None => Vec::new(),
        };
        inputs.push(LedgerEntryInput {
            is_object: true,
            seq_is_integer,
            seq_matches_index,
            parent_hash_valid,
            missing_seq: !e.present[0],
            missing_tx_id: !e.present[1],
            missing_kind: !e.present[2],
            missing_agent_id: !e.present[3],
            missing_action: !e.present[4],
            missing_proof_digest: !e.present[5],
            missing_state_before: !e.present[6],
            missing_state_after: !e.present[7],
            missing_counterfactual: !e.present[8],
            missing_detail: !e.present[9],
            missing_parent_hash: !e.present[10],
            content_hash_valid,
            signature_valid,
        });
        i = i + 1;
    }
    assert(inputs@ =~= spec_prepare_ledger_flags(raw@, genesis@, signing_key_provided));
    inputs
}

// ===========================================================================
// 7. Ledger field extraction and assembly (v0.12.0)
//    Verus checks these functions for panic-freedom and termination only
//    (and `utf16_lossy_bytes` against its own `utf16_lossy_spec`).
//    Correspondence of `BTreeMap` lookup and extraction to map contents and to
//    the JSON request is NOT proved.
// ===========================================================================

pub open spec fn is_high_surrogate(u: u16) -> bool {
    0xD800 <= u && u <= 0xDBFF
}

pub open spec fn is_low_surrogate(u: u16) -> bool {
    0xDC00 <= u && u <= 0xDFFF
}

pub open spec fn utf8_replacement() -> Seq<u8> {
    seq![0xEFu8, 0xBFu8, 0xBDu8]
}

pub open spec fn utf8_of_scalar(c: int) -> Seq<u8> {
    if c < 0x80 {
        seq![c as u8]
    } else if c < 0x800 {
        seq![(0xC0 + c / 0x40) as u8, (0x80 + c % 0x40) as u8]
    } else if c < 0x10000 {
        seq![
            (0xE0 + c / 0x1000) as u8,
            (0x80 + (c / 0x40) % 0x40) as u8,
            (0x80 + c % 0x40) as u8,
        ]
    } else {
        seq![
            (0xF0 + c / 0x40000) as u8,
            (0x80 + (c / 0x1000) % 0x40) as u8,
            (0x80 + (c / 0x40) % 0x40) as u8,
            (0x80 + c % 0x40) as u8,
        ]
    }
}

pub open spec fn surrogate_pair_scalar(h: u16, l: u16) -> int {
    0x10000 + ((h as int) - 0xD800) * 0x400 + ((l as int) - 0xDC00)
}

pub open spec fn utf16_lossy_spec(s: Seq<u16>, i: int) -> Seq<u8>
    decreases s.len() - i,
{
    if i >= s.len() {
        Seq::empty()
    } else if is_high_surrogate(s[i]) {
        if i + 1 < s.len() && is_low_surrogate(s[i + 1]) {
            utf8_of_scalar(surrogate_pair_scalar(s[i], s[i + 1])) + utf16_lossy_spec(s, i + 2)
        } else {
            utf8_replacement() + utf16_lossy_spec(s, i + 1)
        }
    } else if is_low_surrogate(s[i]) {
        utf8_replacement() + utf16_lossy_spec(s, i + 1)
    } else {
        utf8_of_scalar(s[i] as int) + utf16_lossy_spec(s, i + 1)
    }
}

fn push_utf8_scalar(out: &mut Vec<u8>, c: u32)
    requires
        c < 0x110000,
        !(0xD800 <= c && c <= 0xDFFF),
    ensures
        final(out)@ == old(out)@ + utf8_of_scalar(c as int),
{
    if c < 0x80 {
        out.push(c as u8);
    } else if c < 0x800 {
        out.push((0xC0 + c / 0x40) as u8);
        out.push((0x80 + c % 0x40) as u8);
    } else if c < 0x10000 {
        out.push((0xE0 + c / 0x1000) as u8);
        out.push((0x80 + (c / 0x40) % 0x40) as u8);
        out.push((0x80 + c % 0x40) as u8);
    } else {
        out.push((0xF0 + c / 0x40000) as u8);
        out.push((0x80 + (c / 0x1000) % 0x40) as u8);
        out.push((0x80 + (c / 0x40) % 0x40) as u8);
        out.push((0x80 + c % 0x40) as u8);
    }
}

/// Lossy UTF-16 code-unit to UTF-8 byte conversion (replaces unpaired surrogates
/// with U+FFFD = 0xEF 0xBF 0xBD). Checked by Verus for panic-freedom, termination,
/// and equality to `utf16_lossy_spec`; equivalence to `String::from_utf16_lossy`
/// is tested, not proved.
pub fn utf16_lossy_bytes(s: &Vec<u16>) -> (res: Vec<u8>)
    ensures
        res@ == utf16_lossy_spec(s@, 0),
{
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            out@ + utf16_lossy_spec(s@, i as int) == utf16_lossy_spec(s@, 0),
        decreases s.len() - i,
    {
        let u = s[i];
        if 0xD800 <= u && u <= 0xDBFF {
            if i + 1 < s.len() && 0xDC00 <= s[i + 1] && s[i + 1] <= 0xDFFF {
                let l = s[i + 1];
                let c: u32 = 0x10000 + (((u as u32) - 0xD800) * 0x400) + ((l as u32) - 0xDC00);
                assert(c as int == surrogate_pair_scalar(u, l)) by (bit_vector)
                    requires
                        0xD800 <= u && u <= 0xDBFF,
                        0xDC00 <= l && l <= 0xDFFF,
                        c == 0x10000 + (((u as u32) - 0xD800) * 0x400) + ((l as u32) - 0xDC00),
                ;
                push_utf8_scalar(&mut out, c);
                i = i + 2;
            } else {
                out.push(0xEF);
                out.push(0xBF);
                out.push(0xBD);
                i = i + 1;
            }
        } else if 0xDC00 <= u && u <= 0xDFFF {
            out.push(0xEF);
            out.push(0xBF);
            out.push(0xBD);
            i = i + 1;
        } else {
            push_utf8_scalar(&mut out, u as u32);
            i = i + 1;
        }
    }
    out
}

fn clone_u8_vec(s: &Vec<u8>) -> (res: Vec<u8>)
    ensures
        res@ == s@,
{
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            out@ == s@.subrange(0, i as int),
        decreases s.len() - i,
    {
        out.push(s[i]);
        i = i + 1;
    }
    assert(out@ =~= s@);
    out
}

fn clone_u16_vec(s: &Vec<u16>) -> (res: Vec<u16>)
    ensures
        res@ == s@,
{
    let mut out: Vec<u16> = Vec::new();
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            out@ == s@.subrange(0, i as int),
        decreases s.len() - i,
    {
        out.push(s[i]);
        i = i + 1;
    }
    assert(out@ =~= s@);
    out
}

fn string_bytes(s: &String) -> (res: Vec<u8>)
    ensures
        res@ == encode_utf8(s@),
{
    let b = s.as_str().as_bytes();
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < b.len()
        invariant
            i <= b.len(),
            out@ == b@.subrange(0, i as int),
        decreases b.len() - i,
    {
        out.push(b[i]);
        i = i + 1;
    }
    assert(out@ =~= b@);
    out
}

pub open spec fn ascii_key_u16_spec(k: Seq<u8>) -> Seq<u16> {
    Seq::new(k.len(), |i: int| k[i] as u16)
}

fn ascii_key_u16(k: &Vec<u8>) -> (res: Vec<u16>)
    ensures
        res@ == ascii_key_u16_spec(k@),
{
    let mut out: Vec<u16> = Vec::new();
    let mut i: usize = 0;
    while i < k.len()
        invariant
            i <= k.len(),
            out@.len() == i as int,
            forall|j: int| 0 <= j < i ==> out@[j] == k@[j] as u16,
        decreases k.len() - i,
    {
        out.push(k[i] as u16);
        i = i + 1;
    }
    assert(out@ =~= ascii_key_u16_spec(k@));
    out
}

pub open spec fn ledger_field_key_spec(n: u8) -> Seq<u8> {
    if n == 0 {
        seq![b's', b'e', b'q']
    } else if n == 1 {
        seq![b't', b'x', b'_', b'i', b'd']
    } else if n == 2 {
        seq![b'k', b'i', b'n', b'd']
    } else if n == 3 {
        seq![b'a', b'g', b'e', b'n', b't', b'_', b'i', b'd']
    } else if n == 4 {
        seq![b'a', b'c', b't', b'i', b'o', b'n']
    } else if n == 5 {
        seq![b'p', b'r', b'o', b'o', b'f', b'_', b'd', b'i', b'g', b'e', b's', b't']
    } else if n == 6 {
        seq![b's', b't', b'a', b't', b'e', b'_', b'b', b'e', b'f', b'o', b'r', b'e']
    } else if n == 7 {
        seq![b's', b't', b'a', b't', b'e', b'_', b'a', b'f', b't', b'e', b'r']
    } else if n == 8 {
        seq![b'c', b'o', b'u', b'n', b't', b'e', b'r', b'f', b'a', b'c', b't', b'u', b'a', b'l']
    } else if n == 9 {
        seq![b'd', b'e', b't', b'a', b'i', b'l']
    } else if n == 10 {
        seq![b'p', b'a', b'r', b'e', b'n', b't', b'_', b'h', b'a', b's', b'h']
    } else if n == 11 {
        seq![b'e', b'n', b't', b'r', b'y', b'_', b'h', b'a', b's', b'h']
    } else if n == 12 {
        seq![b's', b'i', b'g', b'n', b'a', b't', b'u', b'r', b'e']
    } else {
        Seq::empty()
    }
}

fn ledger_field_key(n: u8) -> (res: Vec<u8>)
    ensures
        res@ == ledger_field_key_spec(n),
{
    let mut v: Vec<u8> = Vec::new();
    if n == 0 {
        v.push(b's'); v.push(b'e'); v.push(b'q');
    } else if n == 1 {
        v.push(b't'); v.push(b'x'); v.push(b'_'); v.push(b'i'); v.push(b'd');
    } else if n == 2 {
        v.push(b'k'); v.push(b'i'); v.push(b'n'); v.push(b'd');
    } else if n == 3 {
        v.push(b'a'); v.push(b'g'); v.push(b'e'); v.push(b'n'); v.push(b't');
        v.push(b'_'); v.push(b'i'); v.push(b'd');
    } else if n == 4 {
        v.push(b'a'); v.push(b'c'); v.push(b't'); v.push(b'i'); v.push(b'o'); v.push(b'n');
    } else if n == 5 {
        v.push(b'p'); v.push(b'r'); v.push(b'o'); v.push(b'o'); v.push(b'f');
        v.push(b'_'); v.push(b'd'); v.push(b'i'); v.push(b'g'); v.push(b'e');
        v.push(b's'); v.push(b't');
    } else if n == 6 {
        v.push(b's'); v.push(b't'); v.push(b'a'); v.push(b't'); v.push(b'e');
        v.push(b'_'); v.push(b'b'); v.push(b'e'); v.push(b'f'); v.push(b'o');
        v.push(b'r'); v.push(b'e');
    } else if n == 7 {
        v.push(b's'); v.push(b't'); v.push(b'a'); v.push(b't'); v.push(b'e');
        v.push(b'_'); v.push(b'a'); v.push(b'f'); v.push(b't'); v.push(b'e');
        v.push(b'r');
    } else if n == 8 {
        v.push(b'c'); v.push(b'o'); v.push(b'u'); v.push(b'n'); v.push(b't');
        v.push(b'e'); v.push(b'r'); v.push(b'f'); v.push(b'a'); v.push(b'c');
        v.push(b't'); v.push(b'u'); v.push(b'a'); v.push(b'l');
    } else if n == 9 {
        v.push(b'd'); v.push(b'e'); v.push(b't'); v.push(b'a'); v.push(b'i'); v.push(b'l');
    } else if n == 10 {
        v.push(b'p'); v.push(b'a'); v.push(b'r'); v.push(b'e'); v.push(b'n');
        v.push(b't'); v.push(b'_'); v.push(b'h'); v.push(b'a'); v.push(b's');
        v.push(b'h');
    } else if n == 11 {
        v.push(b'e'); v.push(b'n'); v.push(b't'); v.push(b'r'); v.push(b'y');
        v.push(b'_'); v.push(b'h'); v.push(b'a'); v.push(b's'); v.push(b'h');
    } else if n == 12 {
        v.push(b's'); v.push(b'i'); v.push(b'g'); v.push(b'n'); v.push(b'a');
        v.push(b't'); v.push(b'u'); v.push(b'r'); v.push(b'e');
    }
    assert(v@ =~= ledger_field_key_spec(n));
    v
}

pub open spec fn map_lookup_u16(m: Map<JsonKey, JsonValue>, k: Seq<u16>) -> Option<JsonValue> {
    if exists|mk: JsonKey| #[trigger] m.contains_key(mk) && mk@ == k {
        let mk = choose|mk: JsonKey| #[trigger] m.contains_key(mk) && mk@ == k;
        Some(m[mk])
    } else {
        None
    }
}

pub open spec fn present_ascii_spec(m: Map<JsonKey, JsonValue>, k_bytes: Seq<u8>) -> bool {
    map_lookup_u16(m, ascii_key_u16_spec(k_bytes)) is Some
}

pub open spec fn seq_digits_spec(m: Map<JsonKey, JsonValue>) -> Option<Seq<u8>> {
    match map_lookup_u16(m, ascii_key_u16_spec(ledger_field_key_spec(0))) {
        Some(JsonValue::Int(s)) => Some(encode_utf8(s@)),
        _ => None,
    }
}

pub open spec fn u16_str_ascii_spec(m: Map<JsonKey, JsonValue>, k_bytes: Seq<u8>) -> Option<Seq<u16>> {
    match map_lookup_u16(m, ascii_key_u16_spec(k_bytes)) {
        Some(JsonValue::Str(s)) => Some(s@),
        _ => None,
    }
}

pub open spec fn lossy_str_ascii_spec(m: Map<JsonKey, JsonValue>, k_bytes: Seq<u8>) -> Seq<u8> {
    match map_lookup_u16(m, ascii_key_u16_spec(k_bytes)) {
        Some(JsonValue::Str(s)) => utf16_lossy_spec(s@, 0),
        _ => Seq::empty(),
    }
}

pub open spec fn opt_vec_u8_view(o: Option<Vec<u8>>) -> Option<Seq<u8>> {
    match o {
        Some(v) => Some(v@),
        None => None,
    }
}

pub open spec fn opt_vec_u16_view(o: Option<Vec<u16>>) -> Option<Seq<u16>> {
    match o {
        Some(v) => Some(v@),
        None => None,
    }
}

pub open spec fn json_value_btree_inv(e: &JsonValue) -> bool {
    match e {
        JsonValue::Object(o) => btree_map_inv(o),
        _ => true,
    }
}

fn lookup_ascii<'a>(o: &'a BTreeMap<JsonKey, JsonValue>, k: &Vec<u8>) -> (res: Option<&'a JsonValue>)
    requires
        btree_map_inv(o),
    ensures
        match res {
            Some(v) => map_lookup_u16(o@, ascii_key_u16_spec(k@)) == Some(*v),
            None => map_lookup_u16(o@, ascii_key_u16_spec(k@)) is None,
        },
{
    let ku = JsonKey(ascii_key_u16(k));
    proof { lemma_json_key_obeys_cmp(); }
    let r = o.get(&ku);
    proof {
        broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        match r {
            Some(v) => {
                let mk = choose|key: JsonKey|
                    #[trigger] o@.contains_key(key)
                    && ku.cmp_spec(&key) is Equal
                    && o@[key] == *v;
                assert(mk.deep_view() =~= mk@);
                assert(ku.deep_view() =~= ku@);
                assert(mk@ == ku@);
                let chosen = choose|key: JsonKey| #[trigger] o@.contains_key(key) && key@ == ku@;
                assert(chosen.deep_view() =~= chosen@);
                assert(chosen.cmp_spec(&mk) is Equal);
                assert(chosen == mk);
            }
            None => {
                assert forall|key: JsonKey| #[trigger] o@.contains_key(key) implies key@ != ku@ by {
                    if key@ == ku@ {
                        assert(key.deep_view() =~= key@);
                        assert(ku.deep_view() =~= ku@);
                        assert(ku.cmp_spec(&key) is Equal);
                    }
                };
            }
        }
    }
    r
}

fn present_ascii(o: &BTreeMap<JsonKey, JsonValue>, k: &Vec<u8>) -> (res: bool)
    requires
        btree_map_inv(o),
    ensures
        res == present_ascii_spec(o@, k@),
{
    lookup_ascii(o, k).is_some()
}

fn lossy_str_ascii(o: &BTreeMap<JsonKey, JsonValue>, k: &Vec<u8>) -> (res: Vec<u8>)
    requires
        btree_map_inv(o),
    ensures
        res@ == lossy_str_ascii_spec(o@, k@),
{
    match lookup_ascii(o, k) {
        Some(JsonValue::Str(s)) => utf16_lossy_bytes(s),
        _ => Vec::new(),
    }
}

fn u16_str_ascii(o: &BTreeMap<JsonKey, JsonValue>, k: &Vec<u8>) -> (res: Option<Vec<u16>>)
    requires
        btree_map_inv(o),
    ensures
        opt_vec_u16_view(res) == u16_str_ascii_spec(o@, k@),
{
    match lookup_ascii(o, k) {
        Some(JsonValue::Str(s)) => Some(clone_u16_vec(s)),
        _ => None,
    }
}

pub struct LedgerExtracted {
    pub is_object: bool,
    pub seq_digits: Option<Vec<u8>>,
    pub parent_hash: Option<Vec<u16>>,
    pub entry_hash_units: Option<Vec<u16>>,
    pub stored_entry_hash_lossy: Vec<u8>,
    pub stored_signature_lossy: Vec<u8>,
    pub present: [bool; 11],
}

pub struct LedgerCryptoInputs {
    pub recomputed_hash: Vec<u8>,
    pub expected_signature: Option<Vec<u8>>,
}

pub open spec fn extracted_entry_matches(e: &JsonValue, res: &LedgerExtracted) -> bool {
    match e {
        JsonValue::Object(o) => {
            &&& res.is_object == true
            &&& opt_vec_u8_view(res.seq_digits) == seq_digits_spec(o@)
            &&& opt_vec_u16_view(res.parent_hash) == u16_str_ascii_spec(o@, ledger_field_key_spec(10))
            &&& opt_vec_u16_view(res.entry_hash_units) == u16_str_ascii_spec(o@, ledger_field_key_spec(11))
            &&& res.stored_entry_hash_lossy@ == lossy_str_ascii_spec(o@, ledger_field_key_spec(11))
            &&& res.stored_signature_lossy@ == lossy_str_ascii_spec(o@, ledger_field_key_spec(12))
            &&& forall|j: int| 0 <= j < 11 ==>
                res.present[j] == present_ascii_spec(o@, ledger_field_key_spec(j as u8))
        }
        _ => {
            &&& res.is_object == false
            &&& res.seq_digits is None
            &&& res.parent_hash is None
            &&& res.entry_hash_units is None
            &&& res.stored_entry_hash_lossy@ == Seq::empty()
            &&& res.stored_signature_lossy@ == Seq::empty()
            &&& forall|j: int| 0 <= j < 11 ==> !res.present[j]
        }
    }
}

pub open spec fn assembled_entry_matches(
    e: &LedgerExtracted,
    c: &LedgerCryptoInputs,
    r: &LedgerRawEntry,
) -> bool {
    &&& r.is_object == e.is_object
    &&& opt_vec_u8_view(r.seq_digits) == opt_vec_u8_view(e.seq_digits)
    &&& opt_vec_u16_view(r.parent_hash) == opt_vec_u16_view(e.parent_hash)
    &&& opt_vec_u16_view(r.entry_hash_units) == opt_vec_u16_view(e.entry_hash_units)
    &&& r.stored_entry_hash_lossy@ == e.stored_entry_hash_lossy@
    &&& r.stored_signature_lossy@ == e.stored_signature_lossy@
    &&& r.recomputed_hash@ == c.recomputed_hash@
    &&& opt_vec_u8_view(r.expected_signature) == opt_vec_u8_view(c.expected_signature)
    &&& r.present == e.present
}

/// Extract typed ledger fields from a parsed `JsonValue`.
pub fn extract_ledger_entry(e: &JsonValue) -> (res: LedgerExtracted)
    requires
        json_value_btree_inv(e),
    ensures
        extracted_entry_matches(e, &res),
{
    match e {
        JsonValue::Object(o) => {
            let seq_key = ledger_field_key(0);
            let seq_digits = match lookup_ascii(o, &seq_key) {
                Some(JsonValue::Int(s)) => Some(string_bytes(s)),
                _ => None,
            };
            let present = [
                present_ascii(o, &seq_key),
                present_ascii(o, &ledger_field_key(1)),
                present_ascii(o, &ledger_field_key(2)),
                present_ascii(o, &ledger_field_key(3)),
                present_ascii(o, &ledger_field_key(4)),
                present_ascii(o, &ledger_field_key(5)),
                present_ascii(o, &ledger_field_key(6)),
                present_ascii(o, &ledger_field_key(7)),
                present_ascii(o, &ledger_field_key(8)),
                present_ascii(o, &ledger_field_key(9)),
                present_ascii(o, &ledger_field_key(10)),
            ];
            LedgerExtracted {
                is_object: true,
                seq_digits,
                parent_hash: u16_str_ascii(o, &ledger_field_key(10)),
                entry_hash_units: u16_str_ascii(o, &ledger_field_key(11)),
                stored_entry_hash_lossy: lossy_str_ascii(o, &ledger_field_key(11)),
                stored_signature_lossy: lossy_str_ascii(o, &ledger_field_key(12)),
                present,
            }
        }
        _ => LedgerExtracted {
            is_object: false,
            seq_digits: None,
            parent_hash: None,
            entry_hash_units: None,
            stored_entry_hash_lossy: Vec::new(),
            stored_signature_lossy: Vec::new(),
            present: [false; 11],
        },
    }
}

/// Extract typed ledger fields for every entry in `entries`.
pub fn extract_ledger_entries(entries: &Vec<JsonValue>) -> (res: Vec<LedgerExtracted>)
    requires
        forall|i: int| 0 <= i < entries@.len() ==> json_value_btree_inv(&entries@[i]),
    ensures
        res@.len() == entries@.len(),
        forall|i: int| 0 <= i < res@.len() ==> extracted_entry_matches(&entries@[i], &res@[i]),
{
    let mut out: Vec<LedgerExtracted> = Vec::new();
    let mut i: usize = 0;
    while i < entries.len()
        invariant
            i <= entries.len(),
            out@.len() == i as int,
            forall|k: int| 0 <= k < entries@.len() ==> json_value_btree_inv(&entries@[k]),
            forall|k: int| 0 <= k < i ==> extracted_entry_matches(&entries@[k], &out@[k]),
        decreases entries.len() - i,
    {
        out.push(extract_ledger_entry(&entries[i]));
        i = i + 1;
    }
    out
}

/// Combine extracted ledger fields with adapter-computed crypto inputs into
/// `LedgerRawEntry` values for `prepare_ledger_flags`.
pub fn assemble_ledger_raw(
    ex: &Vec<LedgerExtracted>,
    crypto: &Vec<LedgerCryptoInputs>,
) -> (res: Vec<LedgerRawEntry>)
    requires
        ex@.len() == crypto@.len(),
    ensures
        res@.len() == ex@.len(),
        forall|i: int| 0 <= i < res@.len() ==> assembled_entry_matches(&ex@[i], &crypto@[i], &res@[i]),
{
    let mut out: Vec<LedgerRawEntry> = Vec::new();
    let mut i: usize = 0;
    while i < ex.len()
        invariant
            i <= ex.len(),
            out@.len() == i as int,
            ex@.len() == crypto@.len(),
            forall|k: int| 0 <= k < i ==> assembled_entry_matches(&ex@[k], &crypto@[k], &out@[k]),
        decreases ex.len() - i,
    {
        let e = &ex[i];
        let c = &crypto[i];
        out.push(LedgerRawEntry {
            is_object: e.is_object,
            seq_digits: match &e.seq_digits {
                Some(s) => Some(clone_u8_vec(s)),
                None => None,
            },
            parent_hash: match &e.parent_hash {
                Some(s) => Some(clone_u16_vec(s)),
                None => None,
            },
            entry_hash_units: match &e.entry_hash_units {
                Some(s) => Some(clone_u16_vec(s)),
                None => None,
            },
            stored_entry_hash_lossy: clone_u8_vec(&e.stored_entry_hash_lossy),
            stored_signature_lossy: clone_u8_vec(&e.stored_signature_lossy),
            recomputed_hash: clone_u8_vec(&c.recomputed_hash),
            expected_signature: match &c.expected_signature {
                Some(s) => Some(clone_u8_vec(s)),
                None => None,
            },
            present: e.present,
        });
        i = i + 1;
    }
    out
}

// ===========================================================================
// v0.15.0: Checked JSON parser (against trusted spec_parse_json),
// checked ledger request extraction, and checked ledger chain orchestration.
// ===========================================================================

/// Maximum container nesting depth for JSON arrays and objects.
/// Matches the v0.14.0 `json.rs` parser (`MAX_DEPTH = 256`).
/// Because `parse_json_checked` and `spec_parse_json` share this constant,
/// the numeric value `256` is pinned by differential testing against v0.14.0
/// (testing, not proof), not by the Verus specification.
pub const MAX_JSON_DEPTH: usize = 256;

/// Recursive BTreeMap well-formedness invariant on a `JsonValue` tree.
pub open spec fn json_value_btree_inv_deep(v: JsonValue) -> bool
    decreases v,
{
    match v {
        JsonValue::Object(o) =>
            btree_map_inv(&o)
            && forall|k: JsonKey| #[trigger] o@.contains_key(k) ==> json_value_btree_inv_deep(o@[k]),
        JsonValue::Array(a) =>
            forall|i: int| 0 <= i < a@.len() ==> json_value_btree_inv_deep(a@[i]),
        _ => true,
    }
}

/// Pure mathematical view of a `JsonValue` for the trusted grammar specification
/// `spec_parse_json`.
pub enum SpecJsonValue {
    Null,
    Bool(bool),
    Int(Seq<char>),
    Float(f64),
    Str(Seq<u16>),
    Array(Seq<SpecJsonValue>),
    Object(Map<Seq<u16>, SpecJsonValue>),
}

/// Map a runtime `JsonValue` to its `SpecJsonValue` view.
pub open spec fn json_value_view(v: JsonValue) -> SpecJsonValue
    decreases v,
{
    match v {
        JsonValue::Null => SpecJsonValue::Null,
        JsonValue::Bool(b) => SpecJsonValue::Bool(b),
        JsonValue::Int(s) => SpecJsonValue::Int(s@),
        JsonValue::Float(f) => SpecJsonValue::Float(f),
        JsonValue::Str(s) => SpecJsonValue::Str(s@),
        JsonValue::Array(a) => SpecJsonValue::Array(
            Seq::new(a@.len(), |i: int|
                if 0 <= i < a@.len() { json_value_view(a@[i]) } else { SpecJsonValue::Null }
            )
        ),
        JsonValue::Object(o) => SpecJsonValue::Object(
            Map::new(
                o@.dom().map(|k: JsonKey| k@),
                |s: Seq<u16>| {
                    if exists|k: JsonKey| #[trigger] o@.contains_key(k) && k@ == s {
                        let k = choose|k: JsonKey| #[trigger] o@.contains_key(k) && k@ == s;
                        json_value_view(o@[k])
                    } else {
                        SpecJsonValue::Null
                    }
                },
            )
        ),
    }
}

/// Helper: view of a `Seq<JsonValue>` as `Seq<SpecJsonValue>`.
pub open spec fn seq_json_view(s: Seq<JsonValue>) -> Seq<SpecJsonValue> {
    Seq::new(s.len(), |i: int| json_value_view(s[i]))
}

/// Helper: view of a `Map<JsonKey, JsonValue>` as `Map<JsonKey, SpecJsonValue>`.
pub open spec fn map_json_view(m: Map<JsonKey, JsonValue>) -> Map<Seq<u16>, SpecJsonValue> {
    Map::new(
        m.dom().map(|k: JsonKey| k@),
        |s: Seq<u16>| {
            if exists|k: JsonKey| #[trigger] m.contains_key(k) && k@ == s {
                let k = choose|k: JsonKey| #[trigger] m.contains_key(k) && k@ == s;
                json_value_view(m[k])
            } else {
                SpecJsonValue::Null
            }
        },
    )
}

/// Trusted oracle boundary for IEEE-754 float parsing and non-standard Python
/// float literals (`NaN`, `Infinity`, `-Infinity`, `-NaN`).
///
/// Trust trade-off (explicitly approved for v0.15.0): Verus's `vstd` does not
/// provide specifications for `f64::NAN`, `f64::INFINITY`, or `str::parse::<f64>()`.
/// Implementations live outside `verus!` (in `json.rs`) and are trusted.
pub trait FloatParseOracle {
    spec fn spec_nan(&self) -> f64;
    spec fn spec_infinity(&self) -> f64;
    spec fn spec_neg_infinity(&self) -> f64;
    spec fn spec_parse_float(&self, bytes: Seq<u8>) -> Option<f64>;

    fn nan(&self) -> (r: f64)
        ensures r == self.spec_nan();

    fn infinity(&self) -> (r: f64)
        ensures r == self.spec_infinity();

    fn neg_infinity(&self) -> (r: f64)
        ensures r == self.spec_neg_infinity();

    fn parse_float(&self, bytes: &[u8]) -> (r: Option<f64>)
        ensures r == self.spec_parse_float(bytes@);
}

/// Structured error categories matching v0.14.0 `json.rs` error messages.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ParseErrorKind {
    TrailingCharacters,
    UnexpectedEof,
    InvalidLiteral,
    UnexpectedCharacter,
    MaxDepthExceeded,
    ExpectedCommaOrBracket,
    ExpectedObjectKey,
    ExpectedColon,
    ExpectedCommaOrBrace,
    TruncatedUnicodeEscape,
    InvalidUnicodeEscape,
    UnterminatedString,
    UnterminatedEscape,
    InvalidEscape,
    ControlCharInString,
    InvalidUtf8,
    TruncatedUtf8,
    InvalidNumber,
    ExpectedDigitAfterDecimal,
    ExpectedDigitInExponent,
    InvalidFloat,
}

/// Parse error carrying exact byte offset and error kind.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ParseError {
    pub kind: ParseErrorKind,
    pub offset: usize,
}

// ---------------------------------------------------------------------------
// Trusted in-repo grammar specification: `spec_parse_json`
//
// Deliberately non-RFC-8259 to mirror v0.14.0 `json.rs` acceptance exactly:
// - Accepts Python non-standard float tokens: `NaN`, `-NaN`, `Infinity`, `-Infinity`
//   (via `FloatParseOracle`).
// - Duplicate object keys: accepted, last duplicate key wins (left-to-right `Map::insert`).
// - Strings: decoded to UTF-16 code units (`Seq<u16>`); lone surrogates via `\uXXXX`
//   are accepted as individual `u16` code units; raw UTF-8 bytes reject overlong
//   encodings, truncated sequences, >U+10FFFF, and UTF-8-encoded surrogates (U+D800..U+DFFF);
//   unescaped control bytes `0x00..=0x1f` are rejected.
// - Numbers: arbitrary-precision integers (no `.`, `e`, `E`) normalized to canonical
//   decimal digits (`-0` -> `"0"`, leading zeros rejected); numbers with `.` or `e`/`E`
//   delegated to `FloatParseOracle::spec_parse_float`.
// - Nesting depth: `MAX_JSON_DEPTH = 256` for arrays and objects.
// - Round-trip note: v0.15.0 proves parsing relative to `spec_parse_json` only;
//   serializer round-trip (`parse(serialize(v)) == v` over `JsonValue`) is not proved here.
// ---------------------------------------------------------------------------

pub open spec fn spec_is_ws(c: u8) -> bool {
    c == b' ' || c == b'\t' || c == b'\n' || c == b'\r'
}

pub open spec fn spec_is_digit(c: u8) -> bool {
    b'0' <= c && c <= b'9'
}

pub open spec fn spec_skip_ws(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if 0 <= i < b.len() && spec_is_ws(b[i]) {
        spec_skip_ws(b, i + 1)
    } else {
        i
    }
}

pub open spec fn spec_starts_with(b: Seq<u8>, i: int, pat: Seq<u8>) -> bool {
    0 <= i && i + pat.len() <= b.len()
        && forall|k: int| 0 <= k < pat.len() ==> b[i + k] == pat[k]
}

pub open spec fn spec_hex_digit(c: u8) -> Option<u16> {
    if b'0' <= c && c <= b'9' { Some((c - b'0') as u16) }
    else if b'a' <= c && c <= b'f' { Some((c - b'a' + 10) as u16) }
    else if b'A' <= c && c <= b'F' { Some((c - b'A' + 10) as u16) }
    else { None }
}

pub open spec fn spec_hex4(b: Seq<u8>, i: int) -> Option<u16> {
    if 0 <= i && i + 4 <= b.len() {
        match (
            spec_hex_digit(b[i]),
            spec_hex_digit(b[i + 1]),
            spec_hex_digit(b[i + 2]),
            spec_hex_digit(b[i + 3]),
        ) {
            (Some(d0), Some(d1), Some(d2), Some(d3)) =>
                Some(((d0 * 4096) + (d1 * 256) + (d2 * 16) + d3) as u16),
            _ => None,
        }
    } else {
        None
    }
}

pub open spec fn spec_decode_utf8_to_u16(b: Seq<u8>, i: int) -> Option<(Seq<u16>, int)> {
    if !(0 <= i < b.len()) {
        None
    } else {
        let c0 = b[i];
        if c0 <= 0x7f {
            Some((seq![c0 as u16], i + 1))
        } else if 0xc2 <= c0 && c0 <= 0xdf {
            if i + 2 <= b.len() && (b[i + 1] & 0xc0) == 0x80 {
                let cp: u32 = (((c0 & 0x1f) as u32) << 6) | ((b[i + 1] & 0x3f) as u32);
                Some((seq![cp as u16], i + 2))
            } else {
                None
            }
        } else if 0xe0 <= c0 && c0 <= 0xef {
            if i + 3 <= b.len() && (b[i + 1] & 0xc0) == 0x80 && (b[i + 2] & 0xc0) == 0x80 {
                let c1 = b[i + 1];
                let c2 = b[i + 2];
                if !(c0 == 0xe0 && c1 < 0xa0) && !(c0 == 0xed && c1 >= 0xa0) {
                    let cp: u32 = (((c0 & 0x0f) as u32) << 12)
                        | (((c1 & 0x3f) as u32) << 6)
                        | ((c2 & 0x3f) as u32);
                    Some((seq![cp as u16], i + 3))
                } else {
                    None
                }
            } else {
                None
            }
        } else if 0xf0 <= c0 && c0 <= 0xf4 {
            if i + 4 <= b.len()
                && (b[i + 1] & 0xc0) == 0x80
                && (b[i + 2] & 0xc0) == 0x80
                && (b[i + 3] & 0xc0) == 0x80
            {
                let c1 = b[i + 1];
                let c2 = b[i + 2];
                let c3 = b[i + 3];
                if !(c0 == 0xf0 && c1 < 0x90) && !(c0 == 0xf4 && c1 >= 0x90) {
                    let cp: u32 = (((c0 & 0x07) as u32) << 18)
                        | (((c1 & 0x3f) as u32) << 12)
                        | (((c2 & 0x3f) as u32) << 6)
                        | ((c3 & 0x3f) as u32);
                    let u: u32 = (cp - 0x10000) as u32;
                    let hi: u16 = (0xd800u32 + (u >> 10)) as u16;
                    let lo: u16 = (0xdc00u32 + (u & 0x3ff)) as u16;
                    Some((seq![hi, lo], i + 4))
                } else {
                    None
                }
            } else {
                None
            }
        } else {
            None
        }
    }
}

pub open spec fn spec_parse_string_body(b: Seq<u8>, i: int) -> Option<(Seq<u16>, int)>
    decreases b.len() - i,
{
    if !(0 <= i < b.len()) {
        None
    } else {
        let c = b[i];
        if c == b'"' {
            Some((Seq::empty(), i + 1))
        } else if c == b'\\' {
            if i + 1 >= b.len() {
                None
            } else {
                let e = b[i + 1];
                if e == b'"' || e == b'\\' || e == b'/' || e == b'b' || e == b'f' || e == b'n' || e == b'r' || e == b't' {
                    let u: u16 = if e == b'"' { 0x22 }
                        else if e == b'\\' { 0x5c }
                        else if e == b'/' { 0x2f }
                        else if e == b'b' { 0x08 }
                        else if e == b'f' { 0x0c }
                        else if e == b'n' { 0x0a }
                        else if e == b'r' { 0x0d }
                        else { 0x09 };
                    match spec_parse_string_body(b, i + 2) {
                        Some((rest, end)) => Some((seq![u] + rest, end)),
                        None => None,
                    }
                } else if e == b'u' {
                    match spec_hex4(b, i + 2) {
                        Some(u) => match spec_parse_string_body(b, i + 6) {
                            Some((rest, end)) => Some((seq![u] + rest, end)),
                            None => None,
                        },
                        None => None,
                    }
                } else {
                    None
                }
            }
        } else if c <= 0x1f {
            None
        } else {
            match spec_decode_utf8_to_u16(b, i) {
                Some((units, next_i)) =>
                    if next_i > i && next_i <= b.len() {
                        match spec_parse_string_body(b, next_i) {
                            Some((rest, end)) => Some((units + rest, end)),
                            None => None,
                        }
                    } else {
                        None
                    },
                None => None,
            }
        }
    }
}

pub open spec fn spec_scan_digits(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if 0 <= i < b.len() && spec_is_digit(b[i]) {
        spec_scan_digits(b, i + 1)
    } else {
        i
    }
}

pub open spec fn spec_skip_zeros(b: Seq<u8>, i: int, end: int) -> int
    decreases end - i,
{
    if 0 <= i < end && end <= b.len() && b[i] == b'0' {
        spec_skip_zeros(b, i + 1, end)
    } else {
        i
    }
}

pub open spec fn spec_ascii_chars(b: Seq<u8>, start: int, end: int) -> Seq<char> {
    if 0 <= start <= end <= b.len() {
        Seq::new((end - start) as nat, |k: int| b[start + k] as char)
    } else {
        Seq::empty()
    }
}

pub open spec fn spec_normalize_int(b: Seq<u8>, start: int, end: int) -> Seq<char> {
    if !(0 <= start < end && end <= b.len()) {
        seq!['0']
    } else {
        let neg = b[start] == b'-';
        let d_start = if neg { start + 1 } else { start };
        let nz = spec_skip_zeros(b, d_start, end);
        if nz >= end {
            seq!['0']
        } else if neg {
            seq!['-'] + spec_ascii_chars(b, nz, end)
        } else {
            spec_ascii_chars(b, nz, end)
        }
    }
}

pub open spec fn spec_parse_number<F: FloatParseOracle>(
    oracle: &F,
    b: Seq<u8>,
    start: int,
) -> Option<(SpecJsonValue, int)> {
    if !(0 <= start < b.len()) {
        None
    } else {
        let i1 = if b[start] == b'-' { start + 1 } else { start };
        if spec_starts_with(b, i1, seq![b'I', b'n', b'f', b'i', b'n', b'i', b't', b'y']) {
            Some((SpecJsonValue::Float(oracle.spec_neg_infinity()), i1 + 8))
        } else if spec_starts_with(b, i1, seq![b'N', b'a', b'N']) {
            Some((SpecJsonValue::Float(oracle.spec_nan()), i1 + 3))
        } else if !(i1 < b.len()) {
            None
        } else {
            let c = b[i1];
            let opt_i2: Option<int> = if c == b'0' {
                Some(i1 + 1)
            } else if b'1' <= c && c <= b'9' {
                Some(spec_scan_digits(b, i1))
            } else {
                None
            };
            match opt_i2 {
                None => None,
                Some(i2) => {
                    let has_frac = i2 < b.len() && b[i2] == b'.';
                    let opt_i3: Option<int> = if has_frac {
                        if i2 + 1 < b.len() && spec_is_digit(b[i2 + 1]) {
                            Some(spec_scan_digits(b, i2 + 1))
                        } else {
                            None
                        }
                    } else {
                        Some(i2)
                    };
                    match opt_i3 {
                        None => None,
                        Some(i3) => {
                            let has_exp = i3 < b.len() && (b[i3] == b'e' || b[i3] == b'E');
                            let opt_i4: Option<int> = if has_exp {
                                let e1 = if i3 + 1 < b.len() && (b[i3 + 1] == b'+' || b[i3 + 1] == b'-') {
                                    i3 + 2
                                } else {
                                    i3 + 1
                                };
                                if e1 < b.len() && spec_is_digit(b[e1]) {
                                    Some(spec_scan_digits(b, e1))
                                } else {
                                    None
                                }
                            } else {
                                Some(i3)
                            };
                            match opt_i4 {
                                None => None,
                                Some(i4) => {
                                    if has_frac || has_exp {
                                        match oracle.spec_parse_float(b.subrange(start, i4)) {
                                            Some(f) => Some((SpecJsonValue::Float(f), i4)),
                                            None => None,
                                        }
                                    } else {
                                        Some((SpecJsonValue::Int(spec_normalize_int(b, start, i4)), i4))
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

pub open spec fn spec_parse_value<F: FloatParseOracle>(
    oracle: &F,
    b: Seq<u8>,
    i: int,
    depth: nat,
) -> Option<(SpecJsonValue, int)>
    decreases (MAX_JSON_DEPTH as nat - depth) as int, 0nat, b.len() - i,
{
    if !(0 <= i < b.len()) || depth > MAX_JSON_DEPTH as nat {
        None
    } else {
        let c = b[i];
        if c == b'n' {
            if spec_starts_with(b, i, seq![b'n', b'u', b'l', b'l']) {
                Some((SpecJsonValue::Null, i + 4))
            } else {
                None
            }
        } else if c == b't' {
            if spec_starts_with(b, i, seq![b't', b'r', b'u', b'e']) {
                Some((SpecJsonValue::Bool(true), i + 4))
            } else {
                None
            }
        } else if c == b'f' {
            if spec_starts_with(b, i, seq![b'f', b'a', b'l', b's', b'e']) {
                Some((SpecJsonValue::Bool(false), i + 5))
            } else {
                None
            }
        } else if c == b'N' {
            if spec_starts_with(b, i, seq![b'N', b'a', b'N']) {
                Some((SpecJsonValue::Float(oracle.spec_nan()), i + 3))
            } else {
                None
            }
        } else if c == b'I' {
            if spec_starts_with(b, i, seq![b'I', b'n', b'f', b'i', b'n', b'i', b't', b'y']) {
                Some((SpecJsonValue::Float(oracle.spec_infinity()), i + 8))
            } else {
                None
            }
        } else if c == b'"' {
            match spec_parse_string_body(b, i + 1) {
                Some((s, end)) => Some((SpecJsonValue::Str(s), end)),
                None => None,
            }
        } else if c == b'[' {
            if depth >= MAX_JSON_DEPTH as nat {
                None
            } else {
                let i1 = spec_skip_ws(b, i + 1);
                if i1 < b.len() && b[i1] == b']' {
                    Some((SpecJsonValue::Array(Seq::empty()), i1 + 1))
                } else {
                    match spec_parse_array_elems(oracle, b, i1, depth + 1, Seq::empty()) {
                        Some((elems, end)) => Some((SpecJsonValue::Array(elems), end)),
                        None => None,
                    }
                }
            }
        } else if c == b'{' {
            if depth >= MAX_JSON_DEPTH as nat {
                None
            } else {
                let i1 = spec_skip_ws(b, i + 1);
                if i1 < b.len() && b[i1] == b'}' {
                    Some((SpecJsonValue::Object(Map::empty()), i1 + 1))
                } else {
                    match spec_parse_object_fields(oracle, b, i1, depth + 1, Map::empty()) {
                        Some((fields, end)) => Some((SpecJsonValue::Object(fields), end)),
                        None => None,
                    }
                }
            }
        } else if c == b'-' || spec_is_digit(c) {
            spec_parse_number(oracle, b, i)
        } else {
            None
        }
    }
}

pub open spec fn spec_parse_array_elems<F: FloatParseOracle>(
    oracle: &F,
    b: Seq<u8>,
    i: int,
    depth: nat,
    acc: Seq<SpecJsonValue>,
) -> Option<(Seq<SpecJsonValue>, int)>
    decreases (MAX_JSON_DEPTH as nat - depth) as int, 1nat, b.len() - i,
{
    if !(0 <= i <= b.len()) || depth > MAX_JSON_DEPTH as nat {
        None
    } else {
        let i1 = spec_skip_ws(b, i);
        match spec_parse_value(oracle, b, i1, depth) {
            None => None,
            Some((v, i2)) => {
                if !(i1 < i2 && i2 <= b.len()) {
                    None
                } else {
                    let i3 = spec_skip_ws(b, i2);
                    let next_acc = acc.push(v);
                    if i3 < b.len() && b[i3] == b',' {
                        if i3 + 1 > i {
                            spec_parse_array_elems(oracle, b, i3 + 1, depth, next_acc)
                        } else {
                            None
                        }
                    } else if i3 < b.len() && b[i3] == b']' {
                        Some((next_acc, i3 + 1))
                    } else {
                        None
                    }
                }
            }
        }
    }
}

pub open spec fn spec_parse_object_fields<F: FloatParseOracle>(
    oracle: &F,
    b: Seq<u8>,
    i: int,
    depth: nat,
    acc: Map<Seq<u16>, SpecJsonValue>,
) -> Option<(Map<Seq<u16>, SpecJsonValue>, int)>
    decreases (MAX_JSON_DEPTH as nat - depth) as int, 1nat, b.len() - i,
{
    if !(0 <= i <= b.len()) || depth > MAX_JSON_DEPTH as nat {
        None
    } else {
        let i1 = spec_skip_ws(b, i);
        if !(i1 < b.len() && b[i1] == b'"') {
            None
        } else {
            match spec_parse_string_body(b, i1 + 1) {
                None => None,
                Some((k_units, i2)) => {
                    if !(i1 < i2 && i2 <= b.len()) {
                        None
                    } else {
                        let i3 = spec_skip_ws(b, i2);
                        if !(i3 < b.len() && b[i3] == b':') {
                            None
                        } else {
                            let i4 = spec_skip_ws(b, i3 + 1);
                            match spec_parse_value(oracle, b, i4, depth) {
                                None => None,
                                Some((v, i5)) => {
                                    if !(i4 < i5 && i5 <= b.len()) {
                                        None
                                    } else {
                                        let i6 = spec_skip_ws(b, i5);
                                        let next_acc = acc.insert(k_units, v);
                                        if i6 < b.len() && b[i6] == b',' {
                                            if i6 + 1 > i {
                                                spec_parse_object_fields(oracle, b, i6 + 1, depth, next_acc)
                                            } else {
                                                None
                                            }
                                        } else if i6 < b.len() && b[i6] == b'}' {
                                            Some((next_acc, i6 + 1))
                                        } else {
                                            None
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/// Top-level trusted grammar specification for `parse_json_checked`.
pub open spec fn spec_parse_json<F: FloatParseOracle>(
    oracle: &F,
    b: Seq<u8>,
) -> Option<SpecJsonValue> {
    let i0 = spec_skip_ws(b, 0);
    match spec_parse_value(oracle, b, i0, 0) {
        Some((v, i1)) => {
            if spec_skip_ws(b, i1) == b.len() {
                Some(v)
            } else {
                None
            }
        }
        None => None,
    }
}

// ---------------------------------------------------------------------------
// Checked parser exec implementation
// ---------------------------------------------------------------------------

proof fn lemma_skip_ws_bounds(b: Seq<u8>, i: int)
    requires 0 <= i <= b.len(),
    ensures i <= spec_skip_ws(b, i) <= b.len(),
    decreases b.len() - i,
{
    if i < b.len() && spec_is_ws(b[i]) {
        lemma_skip_ws_bounds(b, i + 1);
    }
}

proof fn lemma_scan_digits_bounds(b: Seq<u8>, i: int)
    requires 0 <= i <= b.len(),
    ensures i <= spec_scan_digits(b, i) <= b.len(),
    decreases b.len() - i,
{
    if i < b.len() && spec_is_digit(b[i]) {
        lemma_scan_digits_bounds(b, i + 1);
    }
}

fn skip_ws(b: &[u8], i0: usize) -> (res: usize)
    requires i0 <= b@.len(),
    ensures
        i0 <= res <= b@.len(),
        res as int == spec_skip_ws(b@, i0 as int),
{
    let mut i = i0;
    while i < b.len() && (b[i] == b' ' || b[i] == b'\t' || b[i] == b'\n' || b[i] == b'\r')
        invariant
            i0 <= i <= b@.len(),
            spec_skip_ws(b@, i0 as int) == spec_skip_ws(b@, i as int),
        decreases b@.len() - i,
    {
        i = i + 1;
    }
    i
}

fn starts_with_bytes(b: &[u8], i: usize, pat: &[u8]) -> (res: bool)
    requires i <= b@.len(),
    ensures res == spec_starts_with(b@, i as int, pat@),
{
    let n = b.len();
    if n - i < pat.len() {
        return false;
    }
    let mut k: usize = 0;
    while k < pat.len()
        invariant
            0 <= k <= pat@.len(),
            n == b@.len(),
            i <= n,
            i + pat@.len() <= n,
            forall|j: int| 0 <= j < k ==> b@[i as int + j] == pat@[j],
        decreases pat@.len() - k,
    {
        if b[i + k] != pat[k] {
            return false;
        }
        k = k + 1;
    }
    true
}

fn hex_digit(c: u8) -> (res: Option<u16>)
    ensures res == spec_hex_digit(c),
{
    if b'0' <= c && c <= b'9' { Some((c - b'0') as u16) }
    else if b'a' <= c && c <= b'f' { Some((c - b'a' + 10) as u16) }
    else if b'A' <= c && c <= b'F' { Some((c - b'A' + 10) as u16) }
    else { None }
}

fn parse_hex4(b: &[u8], i: usize) -> (res: Result<(u16, usize), ParseError>)
    requires i <= b@.len(),
    ensures
        match res {
            Ok((v, next_i)) =>
                spec_hex4(b@, i as int) == Some(v) && next_i == i + 4 && next_i <= b@.len(),
            Err(_) => spec_hex4(b@, i as int) is None,
        },
{
    if b.len() - i < 4 {
        return Err(ParseError { kind: ParseErrorKind::TruncatedUnicodeEscape, offset: i });
    }
    let d0 = match hex_digit(b[i]) {
        Some(d) => d,
        None => return Err(ParseError { kind: ParseErrorKind::InvalidUnicodeEscape, offset: i }),
    };
    let d1 = match hex_digit(b[i + 1]) {
        Some(d) => d,
        None => return Err(ParseError { kind: ParseErrorKind::InvalidUnicodeEscape, offset: i + 1 }),
    };
    let d2 = match hex_digit(b[i + 2]) {
        Some(d) => d,
        None => return Err(ParseError { kind: ParseErrorKind::InvalidUnicodeEscape, offset: i + 2 }),
    };
    let d3 = match hex_digit(b[i + 3]) {
        Some(d) => d,
        None => return Err(ParseError { kind: ParseErrorKind::InvalidUnicodeEscape, offset: i + 3 }),
    };
    Ok((d0 * 4096 + d1 * 256 + d2 * 16 + d3, i + 4))
}

fn decode_utf8_step(b: &[u8], i: usize) -> (res: Result<(u16, Option<u16>, usize), ParseError>)
    requires
        i < b@.len(),
    ensures
        match res {
            Ok((u0, None, next_i)) =>
                spec_decode_utf8_to_u16(b@, i as int) == Some((seq![u0], next_i as int))
                && i < next_i && next_i <= b@.len(),
            Ok((u0, Some(u1), next_i)) =>
                spec_decode_utf8_to_u16(b@, i as int) == Some((seq![u0, u1], next_i as int))
                && i < next_i && next_i <= b@.len(),
            Err(_) => spec_decode_utf8_to_u16(b@, i as int) is None,
        },
{
    let n = b.len();
    let c = b[i];
    if c <= 0x7f {
        Ok((c as u16, None, i + 1))
    } else if 0xc2 <= c && c <= 0xdf {
        if n - i < 2 {
            return Err(ParseError { kind: ParseErrorKind::TruncatedUtf8, offset: i });
        }
        let c1 = b[i + 1];
        if (c1 & 0xc0) != 0x80 {
            return Err(ParseError { kind: ParseErrorKind::InvalidUtf8, offset: i });
        }
        let cp: u32 = (((c & 0x1f) as u32) << 6) | ((c1 & 0x3f) as u32);
        Ok((cp as u16, None, i + 2))
    } else if 0xe0 <= c && c <= 0xef {
        if n - i < 3 {
            return Err(ParseError { kind: ParseErrorKind::TruncatedUtf8, offset: i });
        }
        let c1 = b[i + 1];
        let c2 = b[i + 2];
        if (c1 & 0xc0) != 0x80 || (c2 & 0xc0) != 0x80
            || (c == 0xe0 && c1 < 0xa0)
            || (c == 0xed && c1 >= 0xa0)
        {
            return Err(ParseError { kind: ParseErrorKind::InvalidUtf8, offset: i });
        }
        let cp: u32 = (((c & 0x0f) as u32) << 12)
            | (((c1 & 0x3f) as u32) << 6)
            | ((c2 & 0x3f) as u32);
        Ok((cp as u16, None, i + 3))
    } else if 0xf0 <= c && c <= 0xf4 {
        if n - i < 4 {
            return Err(ParseError { kind: ParseErrorKind::TruncatedUtf8, offset: i });
        }
        let c1 = b[i + 1];
        let c2 = b[i + 2];
        let c3 = b[i + 3];
        if (c1 & 0xc0) != 0x80 || (c2 & 0xc0) != 0x80 || (c3 & 0xc0) != 0x80
            || (c == 0xf0 && c1 < 0x90)
            || (c == 0xf4 && c1 >= 0x90)
        {
            return Err(ParseError { kind: ParseErrorKind::InvalidUtf8, offset: i });
        }
        let cp: u32 = (((c & 0x07) as u32) << 18)
            | (((c1 & 0x3f) as u32) << 12)
            | (((c2 & 0x3f) as u32) << 6)
            | ((c3 & 0x3f) as u32);
        assert(0x10000u32 <= cp && cp <= 0x10ffffu32) by (bit_vector)
            requires
                0xf0u8 <= c && c <= 0xf4u8,
                (c1 & 0xc0u8) == 0x80u8,
                (c2 & 0xc0u8) == 0x80u8,
                (c3 & 0xc0u8) == 0x80u8,
                !(c == 0xf0u8 && c1 < 0x90u8),
                !(c == 0xf4u8 && c1 >= 0x90u8),
                cp == ((((c & 0x07u8) as u32) << 18)
                    | (((c1 & 0x3fu8) as u32) << 12)
                    | (((c2 & 0x3fu8) as u32) << 6)
                    | ((c3 & 0x3fu8) as u32));
        let u: u32 = cp - 0x10000;
        assert((u >> 10) <= 0x3ff && (u & 0x3ff) <= 0x3ff) by (bit_vector)
            requires u <= 0xfffffu32;
        let hi: u16 = (0xd800u32 + (u >> 10)) as u16;
        let lo: u16 = (0xdc00u32 + (u & 0x3ff)) as u16;
        Ok((hi, Some(lo), i + 4))
    } else {
        Err(ParseError { kind: ParseErrorKind::InvalidUtf8, offset: i })
    }
}

pub open spec fn spec_parse_escape(b: Seq<u8>, i: int) -> Option<(u16, int)> {
    if !(0 <= i < b.len()) || b[i] != b'\\' || i + 1 >= b.len() {
        None
    } else {
        let e = b[i + 1];
        if e == b'"' || e == b'\\' || e == b'/' || e == b'b' || e == b'f' || e == b'n' || e == b'r' || e == b't' {
            let u: u16 = if e == b'"' { 0x22 }
                else if e == b'\\' { 0x5c }
                else if e == b'/' { 0x2f }
                else if e == b'b' { 0x08 }
                else if e == b'f' { 0x0c }
                else if e == b'n' { 0x0a }
                else if e == b'r' { 0x0d }
                else { 0x09 };
            Some((u, i + 2))
        } else if e == b'u' {
            match spec_hex4(b, i + 2) {
                Some(u) => Some((u, i + 6)),
                None => None,
            }
        } else {
            None
        }
    }
}

fn parse_escape_step(b: &[u8], i: usize) -> (res: Result<(u16, usize), ParseError>)
    requires
        i < b@.len(),
        b@[i as int] == b'\\',
    ensures
        match res {
            Ok((u, next_i)) =>
                spec_parse_escape(b@, i as int) == Some((u, next_i as int))
                && i < next_i && next_i <= b@.len(),
            Err(_) => spec_parse_escape(b@, i as int) is None,
        },
{
    let n = b.len();
    if i + 1 >= n {
        return Err(ParseError { kind: ParseErrorKind::UnterminatedEscape, offset: i + 1 });
    }
    let e = b[i + 1];
    if e == b'"' { Ok((0x22, i + 2)) }
    else if e == b'\\' { Ok((0x5c, i + 2)) }
    else if e == b'/' { Ok((0x2f, i + 2)) }
    else if e == b'b' { Ok((0x08, i + 2)) }
    else if e == b'f' { Ok((0x0c, i + 2)) }
    else if e == b'n' { Ok((0x0a, i + 2)) }
    else if e == b'r' { Ok((0x0d, i + 2)) }
    else if e == b't' { Ok((0x09, i + 2)) }
    else if e == b'u' { parse_hex4(b, i + 2) }
    else { Err(ParseError { kind: ParseErrorKind::InvalidEscape, offset: i + 2 }) }
}

proof fn lemma_string_body_escape(b: Seq<u8>, i: int)
    requires
        0 <= i < b.len(),
        b[i] == b'\\',
    ensures
        spec_parse_string_body(b, i) == match spec_parse_escape(b, i) {
            Some((u, next_i)) => match spec_parse_string_body(b, next_i) {
                Some((rest, end)) => Some((seq![u] + rest, end)),
                None => None,
            },
            None => None,
        },
{
}

fn parse_string(b: &[u8], i0: usize) -> (res: Result<(Vec<u16>, usize), ParseError>)
    requires
        i0 < b@.len(),
        b@[i0 as int] == b'"',
    ensures
        match res {
            Ok((v, end)) =>
                spec_parse_string_body(b@, i0 as int + 1) == Some((v@, end as int))
                && i0 < end && end <= b@.len(),
            Err(_) => spec_parse_string_body(b@, i0 as int + 1) is None,
        },
{
    let n = b.len();
    let start_body: usize = i0 + 1;
    let mut i: usize = start_body;
    let mut out: Vec<u16> = Vec::new();
    proof {
        if spec_parse_string_body(b@, start_body as int) is Some {
            let p = spec_parse_string_body(b@, start_body as int)->Some_0;
            assert(out@ + p.0 =~= p.0);
        }
    }
    loop
        invariant
            n == b@.len(),
            start_body == i0 + 1,
            start_body <= i <= n,
            spec_parse_string_body(b@, i as int) is None ==> spec_parse_string_body(b@, start_body as int) is None,
            spec_parse_string_body(b@, i as int) is Some ==>
                spec_parse_string_body(b@, start_body as int)
                    == Some((out@ + spec_parse_string_body(b@, i as int)->Some_0.0, spec_parse_string_body(b@, i as int)->Some_0.1)),
        decreases n - i,
    {
        if i >= n {
            assert(spec_parse_string_body(b@, i as int) is None);
            return Err(ParseError { kind: ParseErrorKind::UnterminatedString, offset: i });
        }
        let c = b[i];
        if c == b'"' {
            assert(spec_parse_string_body(b@, i as int) == Some((Seq::<u16>::empty(), i as int + 1)));
            assert(out@ + Seq::<u16>::empty() =~= out@);
            return Ok((out, i + 1));
        } else if c == b'\\' {
            proof { lemma_string_body_escape(b@, i as int); }
            match parse_escape_step(b, i) {
                Ok((u, next_i)) => {
                    let ghost prev_out = out@;
                    out.push(u);
                    proof {
                        assert(out@ =~= prev_out + seq![u]);
                        if spec_parse_string_body(b@, next_i as int) is Some {
                            let p = spec_parse_string_body(b@, next_i as int)->Some_0;
                            assert(prev_out + (seq![u] + p.0) =~= out@ + p.0);
                        }
                    }
                    i = next_i;
                }
                Err(err) => {
                    assert(spec_parse_string_body(b@, i as int) is None);
                    return Err(err);
                }
            }
        } else if c <= 0x1f {
            assert(spec_parse_string_body(b@, i as int) is None);
            return Err(ParseError { kind: ParseErrorKind::ControlCharInString, offset: i });
        } else {
            match decode_utf8_step(b, i) {
                Ok((u0, None, next_i)) => {
                    let ghost prev_out = out@;
                    out.push(u0);
                    proof {
                        assert(out@ =~= prev_out + seq![u0]);
                        if spec_parse_string_body(b@, next_i as int) is Some {
                            let p = spec_parse_string_body(b@, next_i as int)->Some_0;
                            assert(prev_out + (seq![u0] + p.0) =~= out@ + p.0);
                        }
                    }
                    i = next_i;
                }
                Ok((u0, Some(u1), next_i)) => {
                    let ghost prev_out = out@;
                    out.push(u0);
                    out.push(u1);
                    proof {
                        assert(out@ =~= prev_out + seq![u0, u1]);
                        if spec_parse_string_body(b@, next_i as int) is Some {
                            let p = spec_parse_string_body(b@, next_i as int)->Some_0;
                            assert(prev_out + (seq![u0, u1] + p.0) =~= out@ + p.0);
                        }
                    }
                    i = next_i;
                }
                Err(err) => {
                    assert(spec_parse_string_body(b@, i as int) is None);
                    return Err(err);
                }
            }
        }
    }
}

fn scan_digits(b: &[u8], i0: usize) -> (res: usize)
    requires i0 <= b@.len(),
    ensures
        i0 <= res <= b@.len(),
        res as int == spec_scan_digits(b@, i0 as int),
{
    let mut i = i0;
    while i < b.len() && b'0' <= b[i] && b[i] <= b'9'
        invariant
            i0 <= i <= b@.len(),
            spec_scan_digits(b@, i0 as int) == spec_scan_digits(b@, i as int),
        decreases b@.len() - i,
    {
        i = i + 1;
    }
    i
}

fn normalize_int_bytes(b: &[u8], start: usize, end: usize) -> (res: String)
    requires
        start < end,
        end <= b@.len(),
    ensures
        res@ =~= spec_normalize_int(b@, start as int, end as int),
{
    let neg = b[start] == b'-';
    let d_start = if neg { start + 1 } else { start };
    let mut nz = d_start;
    while nz < end && b[nz] == b'0'
        invariant
            d_start <= nz <= end <= b@.len(),
            spec_skip_zeros(b@, d_start as int, end as int) == spec_skip_zeros(b@, nz as int, end as int),
        decreases end - nz,
    {
        nz = nz + 1;
    }
    if nz >= end {
        let mut s = String::new();
        s.push('0');
        assert(s@ =~= seq!['0']);
        return s;
    }
    let mut s = String::new();
    if neg {
        s.push('-');
    }
    let mut k = nz;
    while k < end
        invariant
            nz <= k <= end <= b@.len(),
            neg ==> s@ =~= seq!['-'] + spec_ascii_chars(b@, nz as int, k as int),
            !neg ==> s@ =~= spec_ascii_chars(b@, nz as int, k as int),
        decreases end - k,
    {
        let ch: char = b[k] as char;
        let ghost prev = s@;
        s.push(ch);
        assert(spec_ascii_chars(b@, nz as int, k as int + 1) =~= spec_ascii_chars(b@, nz as int, k as int).push(ch));
        assert(s@ =~= prev.push(ch));
        if neg {
            assert(seq!['-'] + spec_ascii_chars(b@, nz as int, k as int + 1) =~= (seq!['-'] + spec_ascii_chars(b@, nz as int, k as int)).push(ch));
        }
        k = k + 1;
    }
    s
}

fn parse_number<F: FloatParseOracle>(
    b: &[u8],
    start: usize,
    oracle: &F,
) -> (res: Result<(JsonValue, usize), ParseError>)
    requires
        start < b@.len(),
        b@[start as int] == b'-' || spec_is_digit(b@[start as int]),
    ensures
        match res {
            Ok((v, end)) =>
                spec_parse_number(oracle, b@, start as int) == Some((json_value_view(v), end as int))
                && json_value_btree_inv_deep(v)
                && start < end && end <= b@.len(),
            Err(_) => spec_parse_number(oracle, b@, start as int) is None,
        },
{
    let _n = b.len();
    let mut i = start;
    if b[i] == b'-' {
        i = i + 1;
    }
    let inf_pat: [u8; 8] = [b'I', b'n', b'f', b'i', b'n', b'i', b't', b'y'];
    assert(inf_pat@ =~= seq![b'I', b'n', b'f', b'i', b'n', b'i', b't', b'y']);
    if starts_with_bytes(b, i, &inf_pat) {
        let f = oracle.neg_infinity();
        return Ok((JsonValue::Float(f), i + 8));
    }
    let nan_pat: [u8; 3] = [b'N', b'a', b'N'];
    assert(nan_pat@ =~= seq![b'N', b'a', b'N']);
    if starts_with_bytes(b, i, &nan_pat) {
        let f = oracle.nan();
        return Ok((JsonValue::Float(f), i + 3));
    }
    if i >= b.len() {
        return Err(ParseError { kind: ParseErrorKind::InvalidNumber, offset: i });
    }
    let c = b[i];
    if c == b'0' {
        i = i + 1;
    } else if b'1' <= c && c <= b'9' {
        i = scan_digits(b, i + 1);
    } else {
        return Err(ParseError { kind: ParseErrorKind::InvalidNumber, offset: i });
    }
    let mut is_float = false;
    if i < b.len() && b[i] == b'.' {
        is_float = true;
        i = i + 1;
        if !(i < b.len() && b'0' <= b[i] && b[i] <= b'9') {
            return Err(ParseError { kind: ParseErrorKind::ExpectedDigitAfterDecimal, offset: i });
        }
        i = scan_digits(b, i);
    }
    if i < b.len() && (b[i] == b'e' || b[i] == b'E') {
        is_float = true;
        i = i + 1;
        if i < b.len() && (b[i] == b'+' || b[i] == b'-') {
            i = i + 1;
        }
        if !(i < b.len() && b'0' <= b[i] && b[i] <= b'9') {
            return Err(ParseError { kind: ParseErrorKind::ExpectedDigitInExponent, offset: i });
        }
        i = scan_digits(b, i);
    }
    if is_float {
        let slice = vstd::slice::slice_subrange(b, start, i);
        assert(slice@ =~= b@.subrange(start as int, i as int));
        match oracle.parse_float(slice) {
            Some(f) => Ok((JsonValue::Float(f), i)),
            None => Err(ParseError { kind: ParseErrorKind::InvalidFloat, offset: i }),
        }
    } else {
        let s = normalize_int_bytes(b, start, i);
        Ok((JsonValue::Int(s), i))
    }
}

fn parse_value<F: FloatParseOracle>(
    b: &[u8],
    i: usize,
    depth: usize,
    oracle: &F,
) -> (res: Result<(JsonValue, usize), ParseError>)
    requires
        i <= b@.len(),
        depth <= MAX_JSON_DEPTH,
    ensures
        match res {
            Ok((v, end)) =>
                spec_parse_value(oracle, b@, i as int, depth as nat) == Some((json_value_view(v), end as int))
                && json_value_btree_inv_deep(v)
                && i < end && end <= b@.len(),
            Err(_) => spec_parse_value(oracle, b@, i as int, depth as nat) is None,
        },
    decreases (MAX_JSON_DEPTH - depth) as int, 1nat,
{
    let _n = b.len();
    if i >= _n {
        return Err(ParseError { kind: ParseErrorKind::UnexpectedEof, offset: i });
    }
    let c = b[i];
    if c == b'n' {
        let pat: [u8; 4] = [b'n', b'u', b'l', b'l'];
        assert(pat@ =~= seq![b'n', b'u', b'l', b'l']);
        if starts_with_bytes(b, i, &pat) {
            Ok((JsonValue::Null, i + 4))
        } else {
            Err(ParseError { kind: ParseErrorKind::InvalidLiteral, offset: i })
        }
    } else if c == b't' {
        let pat: [u8; 4] = [b't', b'r', b'u', b'e'];
        assert(pat@ =~= seq![b't', b'r', b'u', b'e']);
        if starts_with_bytes(b, i, &pat) {
            Ok((JsonValue::Bool(true), i + 4))
        } else {
            Err(ParseError { kind: ParseErrorKind::InvalidLiteral, offset: i })
        }
    } else if c == b'f' {
        let pat: [u8; 5] = [b'f', b'a', b'l', b's', b'e'];
        assert(pat@ =~= seq![b'f', b'a', b'l', b's', b'e']);
        if starts_with_bytes(b, i, &pat) {
            Ok((JsonValue::Bool(false), i + 5))
        } else {
            Err(ParseError { kind: ParseErrorKind::InvalidLiteral, offset: i })
        }
    } else if c == b'N' {
        let pat: [u8; 3] = [b'N', b'a', b'N'];
        assert(pat@ =~= seq![b'N', b'a', b'N']);
        if starts_with_bytes(b, i, &pat) {
            Ok((JsonValue::Float(oracle.nan()), i + 3))
        } else {
            Err(ParseError { kind: ParseErrorKind::InvalidLiteral, offset: i })
        }
    } else if c == b'I' {
        let pat: [u8; 8] = [b'I', b'n', b'f', b'i', b'n', b'i', b't', b'y'];
        assert(pat@ =~= seq![b'I', b'n', b'f', b'i', b'n', b'i', b't', b'y']);
        if starts_with_bytes(b, i, &pat) {
            Ok((JsonValue::Float(oracle.infinity()), i + 8))
        } else {
            Err(ParseError { kind: ParseErrorKind::InvalidLiteral, offset: i })
        }
    } else if c == b'"' {
        match parse_string(b, i) {
            Ok((s, end)) => Ok((JsonValue::Str(s), end)),
            Err(e) => Err(e),
        }
    } else if c == b'[' {
        parse_array(b, i, depth, oracle)
    } else if c == b'{' {
        parse_object(b, i, depth, oracle)
    } else if c == b'-' || (b'0' <= c && c <= b'9') {
        parse_number(b, i, oracle)
    } else {
        Err(ParseError { kind: ParseErrorKind::UnexpectedCharacter, offset: i })
    }
}

proof fn lemma_json_value_view_array(a: Vec<JsonValue>)
    ensures json_value_view(JsonValue::Array(a)) == SpecJsonValue::Array(seq_json_view(a@)),
{
    let s1 = match json_value_view(JsonValue::Array(a)) {
        SpecJsonValue::Array(s) => s,
        _ => Seq::empty(),
    };
    assert(s1 =~= seq_json_view(a@));
}

fn parse_array<F: FloatParseOracle>(
    b: &[u8],
    i0: usize,
    depth: usize,
    oracle: &F,
) -> (res: Result<(JsonValue, usize), ParseError>)
    requires
        i0 < b@.len(),
        b@[i0 as int] == b'[',
        depth <= MAX_JSON_DEPTH,
    ensures
        match res {
            Ok((v, end)) =>
                spec_parse_value(oracle, b@, i0 as int, depth as nat) == Some((json_value_view(v), end as int))
                && json_value_btree_inv_deep(v)
                && i0 < end && end <= b@.len(),
            Err(_) => spec_parse_value(oracle, b@, i0 as int, depth as nat) is None,
        },
    decreases (MAX_JSON_DEPTH - depth) as int, 0nat,
{
    let _n = b.len();
    if depth >= MAX_JSON_DEPTH {
        return Err(ParseError { kind: ParseErrorKind::MaxDepthExceeded, offset: i0 });
    }
    let next_depth = depth + 1;
    let i1 = skip_ws(b, i0 + 1);
    if i1 < b.len() && b[i1] == b']' {
        let out: Vec<JsonValue> = Vec::new();
        proof {
            lemma_json_value_view_array(out);
            assert(seq_json_view(out@) =~= Seq::<SpecJsonValue>::empty());
        }
        return Ok((JsonValue::Array(out), i1 + 1));
    }
    let mut out: Vec<JsonValue> = Vec::new();
    let mut i: usize = i1;
    assert(seq_json_view(out@) =~= Seq::<SpecJsonValue>::empty());
    loop
        invariant
            i0 < i <= b@.len(),
            next_depth == depth + 1,
            next_depth <= MAX_JSON_DEPTH,
            forall|k: int| 0 <= k < out@.len() ==> json_value_btree_inv_deep(out@[k]),
            spec_parse_value(oracle, b@, i0 as int, depth as nat) == match spec_parse_array_elems(oracle, b@, i as int, next_depth as nat, seq_json_view(out@)) {
                Some((elems, end)) => Some((SpecJsonValue::Array(elems), end)),
                None => None,
            },
        decreases b@.len() - i,
    {
        let j1 = skip_ws(b, i);
        let (v, j2) = match parse_value(b, j1, next_depth, oracle) {
            Ok(pair) => pair,
            Err(e) => {
                assert(spec_parse_array_elems(oracle, b@, i as int, next_depth as nat, seq_json_view(out@)) is None);
                return Err(e);
            }
        };
        let ghost prev_view = seq_json_view(out@);
        out.push(v);
        assert(seq_json_view(out@) =~= prev_view.push(json_value_view(v)));
        let j3 = skip_ws(b, j2);
        if j3 < b.len() && b[j3] == b',' {
            i = j3 + 1;
        } else if j3 < b.len() && b[j3] == b']' {
            proof { lemma_json_value_view_array(out); }
            return Ok((JsonValue::Array(out), j3 + 1));
        } else {
            assert(spec_parse_array_elems(oracle, b@, i as int, next_depth as nat, prev_view) is None);
            return Err(ParseError { kind: ParseErrorKind::ExpectedCommaOrBracket, offset: j3 });
        }
    }
}

proof fn lemma_json_value_view_object(o: BTreeMap<JsonKey, JsonValue>)
    ensures json_value_view(JsonValue::Object(o)) == SpecJsonValue::Object(map_json_view(o@)),
{
    let m1 = match json_value_view(JsonValue::Object(o)) {
        SpecJsonValue::Object(m) => m,
        _ => Map::empty(),
    };
    assert(m1 =~= map_json_view(o@));
}

proof fn lemma_map_json_view_insert(
    prev_map: Map<JsonKey, JsonValue>,
    new_map: Map<JsonKey, JsonValue>,
    k_seq: Seq<u16>,
    ins_key: JsonKey,
    v: JsonValue,
)
    requires
        ins_key@ == k_seq,
        new_map.contains_key(ins_key) && new_map[ins_key] == v,
        forall|k: JsonKey| #[trigger] prev_map.contains_key(k) && k@ != k_seq ==> new_map.contains_key(k) && new_map[k] == prev_map[k],
        forall|k: JsonKey| #[trigger] new_map.contains_key(k) && k@ != k_seq ==> prev_map.contains_key(k) && new_map[k] == prev_map[k],
        forall|k1: JsonKey, k2: JsonKey|
            #[trigger] prev_map.contains_key(k1) && #[trigger] prev_map.contains_key(k2) && k1@ == k2@ ==> k1 == k2,
        forall|k1: JsonKey, k2: JsonKey|
            #[trigger] new_map.contains_key(k1) && #[trigger] new_map.contains_key(k2) && k1@ == k2@ ==> k1 == k2,
    ensures
        map_json_view(new_map) =~= map_json_view(prev_map).insert(k_seq, json_value_view(v)),
{
    let new_view = map_json_view(new_map);
    let expected = map_json_view(prev_map).insert(k_seq, json_value_view(v));
    assert forall|s: Seq<u16>| new_view.dom().contains(s) <==> expected.dom().contains(s) by {
        if s == k_seq {
            assert(new_map.contains_key(ins_key) && ins_key@ == k_seq);
        } else {
            if new_view.dom().contains(s) {
                let k = choose|k: JsonKey| #[trigger] new_map.contains_key(k) && k@ == s;
                assert(k@ != k_seq);
                assert(prev_map.contains_key(k));
            }
            if expected.dom().contains(s) {
                let k = choose|k: JsonKey| #[trigger] prev_map.contains_key(k) && k@ == s;
                assert(k@ != k_seq);
                assert(new_map.contains_key(k));
            }
        }
    };
    assert forall|s: Seq<u16>| new_view.dom().contains(s) implies new_view[s] == expected[s] by {
        let k = choose|k: JsonKey| #[trigger] new_map.contains_key(k) && k@ == s;
        if s == k_seq {
            assert(k == ins_key);
            assert(new_map[k] == v);
        } else {
            let kp = choose|kp: JsonKey| #[trigger] prev_map.contains_key(kp) && kp@ == s;
            assert(k@ != k_seq);
            assert(prev_map.contains_key(k));
            assert(k == kp);
            assert(new_map[k] == prev_map[kp]);
        }
    };
    assert(new_view =~= expected);
}

proof fn lemma_btree_inv_keys_unique(o: &BTreeMap<JsonKey, JsonValue>)
    requires
        btree_map_inv(o),
        obeys_cmp::<JsonKey>(),
        obeys_cmp_deep_eq::<JsonKey>(),
    ensures
        forall|k1: JsonKey, k2: JsonKey|
            #[trigger] o@.contains_key(k1) && #[trigger] o@.contains_key(k2) && k1@ == k2@ ==> k1 == k2,
{
    broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
    reveal(vstd::laws_cmp::obeys_cmp_ord);
    assert forall|k1: JsonKey, k2: JsonKey|
        #[trigger] o@.contains_key(k1) && #[trigger] o@.contains_key(k2) && k1@ == k2@
    implies k1 == k2 by {
        assert(k1.deep_view() =~= k1@);
        assert(k2.deep_view() =~= k2@);
        assert(k1.cmp_spec(&k2) is Equal);
    };
}

fn insert_object_field(
    out: &mut BTreeMap<JsonKey, JsonValue>,
    k_units: Vec<u16>,
    v: JsonValue,
)
    requires
        btree_map_inv(old(out)),
        obeys_cmp::<JsonKey>(),
        obeys_cmp_deep_eq::<JsonKey>(),
        forall|k: JsonKey| #[trigger] old(out)@.contains_key(k) ==> json_value_btree_inv_deep(old(out)@[k]),
        json_value_btree_inv_deep(v),
    ensures
        btree_map_inv(final(out)),
        forall|k: JsonKey| #[trigger] final(out)@.contains_key(k) ==> json_value_btree_inv_deep(final(out)@[k]),
        map_json_view(final(out)@) =~= map_json_view(old(out)@).insert(k_units@, json_value_view(v)),
{
    let ghost prev_map = out@;
    let ghost k_seq = k_units@;
    proof { lemma_btree_inv_keys_unique(out); }
    let key = JsonKey(k_units);
    let _old_val = out.insert(key, v);
    proof {
        broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        lemma_btree_inv_keys_unique(out);
        let ins_key: JsonKey = match _old_val {
            Some(_) => {
                let sk = choose|stored_key: JsonKey|
                    #[trigger] prev_map.contains_key(stored_key)
                    && key.cmp_spec(&stored_key) is Equal
                    && out@ == prev_map.insert(stored_key, v);
                assert(sk.deep_view() =~= sk@);
                assert(key.deep_view() =~= key@);
                assert(sk@ == k_seq);
                sk
            }
            None => {
                assert(out@ == prev_map.insert(key, v));
                key
            }
        };
        assert(ins_key@ == k_seq);
        assert(out@ == prev_map.insert(ins_key, v));
        assert(out@.contains_key(ins_key) && out@[ins_key] == v);
        assert forall|k: JsonKey| #[trigger] prev_map.contains_key(k) && k@ != k_seq implies out@.contains_key(k) && out@[k] == prev_map[k] by {
            assert(k != ins_key);
        };
        assert forall|k: JsonKey| #[trigger] out@.contains_key(k) && k@ != k_seq implies prev_map.contains_key(k) && out@[k] == prev_map[k] by {
            assert(k != ins_key);
        };
        lemma_map_json_view_insert(prev_map, out@, k_seq, ins_key, v);
    }
}

fn parse_object<F: FloatParseOracle>(
    b: &[u8],
    i0: usize,
    depth: usize,
    oracle: &F,
) -> (res: Result<(JsonValue, usize), ParseError>)
    requires
        i0 < b@.len(),
        b@[i0 as int] == b'{',
        depth <= MAX_JSON_DEPTH,
    ensures
        match res {
            Ok((v, end)) =>
                spec_parse_value(oracle, b@, i0 as int, depth as nat) == Some((json_value_view(v), end as int))
                && json_value_btree_inv_deep(v)
                && i0 < end && end <= b@.len(),
            Err(_) => spec_parse_value(oracle, b@, i0 as int, depth as nat) is None,
        },
    decreases (MAX_JSON_DEPTH - depth) as int, 0nat,
{
    let _n = b.len();
    if depth >= MAX_JSON_DEPTH {
        return Err(ParseError { kind: ParseErrorKind::MaxDepthExceeded, offset: i0 });
    }
    proof { lemma_json_key_obeys_cmp(); }
    let next_depth = depth + 1;
    let i1 = skip_ws(b, i0 + 1);
    let mut out: BTreeMap<JsonKey, JsonValue> = BTreeMap::new();
    if i1 < b.len() && b[i1] == b'}' {
        proof {
            assert(map_json_view(out@) =~= Map::<Seq<u16>, SpecJsonValue>::empty());
            lemma_json_value_view_object(out);
        }
        return Ok((JsonValue::Object(out), i1 + 1));
    }
    let mut i: usize = i1;
    assert(map_json_view(out@) =~= Map::<Seq<u16>, SpecJsonValue>::empty());
    loop
        invariant
            i0 < i <= b@.len(),
            i1 as int == spec_skip_ws(b@, i0 as int + 1),
            !(i1 < b@.len() && b@[i1 as int] == b'}'),
            next_depth == depth + 1,
            next_depth <= MAX_JSON_DEPTH,
            btree_map_inv(&out),
            obeys_cmp::<JsonKey>(),
            obeys_cmp_deep_eq::<JsonKey>(),
            forall|k: JsonKey| #[trigger] out@.contains_key(k) ==> json_value_btree_inv_deep(out@[k]),
            spec_parse_value(oracle, b@, i0 as int, depth as nat) == match spec_parse_object_fields(oracle, b@, i as int, next_depth as nat, map_json_view(out@)) {
                Some((fields, end)) => Some((SpecJsonValue::Object(fields), end)),
                None => None,
            },
        decreases b@.len() - i,
    {
        let j1 = skip_ws(b, i);
        if !(j1 < b.len() && b[j1] == b'"') {
            assert(spec_parse_object_fields(oracle, b@, i as int, next_depth as nat, map_json_view(out@)) is None);
            return Err(ParseError { kind: ParseErrorKind::ExpectedObjectKey, offset: j1 });
        }
        let (k_units, j2) = match parse_string(b, j1) {
            Ok(pair) => pair,
            Err(e) => {
                assert(spec_parse_object_fields(oracle, b@, i as int, next_depth as nat, map_json_view(out@)) is None);
                return Err(e);
            }
        };
        let j3 = skip_ws(b, j2);
        if !(j3 < b.len() && b[j3] == b':') {
            assert(spec_parse_object_fields(oracle, b@, i as int, next_depth as nat, map_json_view(out@)) is None);
            return Err(ParseError { kind: ParseErrorKind::ExpectedColon, offset: j3 });
        }
        let j4 = skip_ws(b, j3 + 1);
        let (v, j5) = match parse_value(b, j4, next_depth, oracle) {
            Ok(pair) => pair,
            Err(e) => {
                assert(spec_parse_object_fields(oracle, b@, i as int, next_depth as nat, map_json_view(out@)) is None);
                return Err(e);
            }
        };
        let ghost prev_view = map_json_view(out@);
        insert_object_field(&mut out, k_units, v);
        let j6 = skip_ws(b, j5);
        if j6 < b.len() && b[j6] == b',' {
            i = j6 + 1;
        } else if j6 < b.len() && b[j6] == b'}' {
            proof { lemma_json_value_view_object(out); }
            return Ok((JsonValue::Object(out), j6 + 1));
        } else {
            assert(spec_parse_object_fields(oracle, b@, i as int, next_depth as nat, prev_view) is None);
            return Err(ParseError { kind: ParseErrorKind::ExpectedCommaOrBrace, offset: j6 });
        }
    }
}

/// Checked JSON parser verified against the trusted in-repo grammar specification
/// `spec_parse_json`. Establishes recursive `json_value_btree_inv_deep` on the
/// returned `JsonValue`.
pub fn parse_json_checked<F: FloatParseOracle>(
    b: &[u8],
    oracle: &F,
) -> (res: Result<JsonValue, ParseError>)
    ensures
        match res {
            Ok(v) =>
                spec_parse_json(oracle, b@) == Some(json_value_view(v))
                && json_value_btree_inv_deep(v),
            Err(_) => spec_parse_json(oracle, b@) is None,
        },
{
    let i0 = skip_ws(b, 0);
    let (v, i1) = match parse_value(b, i0, 0, oracle) {
        Ok(pair) => pair,
        Err(e) => return Err(e),
    };
    let i2 = skip_ws(b, i1);
    if i2 != b.len() {
        return Err(ParseError { kind: ParseErrorKind::TrailingCharacters, offset: i2 });
    }
    Ok(v)
}

// ---------------------------------------------------------------------------
// Checked ledger request extraction & checked ledger chain orchestration
// ---------------------------------------------------------------------------

/// Error returned by `extract_ledger_request_entries`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LedgerRequestError {
    RequestNotObject,
    MissingEntries,
    EntriesNotArray,
}

/// UTF-16 code units of the `"entries"` request key.
pub open spec fn entries_key_spec() -> Seq<u16> {
    seq![
        b'e' as u16,
        b'n' as u16,
        b't' as u16,
        b'r' as u16,
        b'i' as u16,
        b'e' as u16,
        b's' as u16,
    ]
}

/// Functional specification of `extract_ledger_request_entries`: ties the
/// result to the `"entries"` key of a JSON object request and determines
/// `Ok`/`Err` (including the exact error variant) by cause.
pub open spec fn spec_extract_ledger_request_entries(
    req: JsonValue,
) -> Result<Seq<JsonValue>, LedgerRequestError> {
    match req {
        JsonValue::Object(o) => match map_lookup_u16(o@, entries_key_spec()) {
            Some(JsonValue::Array(entries)) => Ok(entries@),
            Some(_) => Err(LedgerRequestError::EntriesNotArray),
            None => Err(LedgerRequestError::MissingEntries),
        },
        _ => Err(LedgerRequestError::RequestNotObject),
    }
}

/// Extract the `"entries"` array from a parsed `verify_ledger` request object
/// inside checked code, preserving `json_value_btree_inv_deep` on every entry.
pub fn extract_ledger_request_entries(
    req: &JsonValue,
) -> (res: Result<&Vec<JsonValue>, LedgerRequestError>)
    requires
        json_value_btree_inv_deep(*req),
    ensures
        match res {
            Ok(entries) =>
                spec_extract_ledger_request_entries(*req) == Ok(entries@)
                && forall|i: int| 0 <= i < entries@.len() ==> json_value_btree_inv_deep(entries@[i]),
            Err(e) =>
                spec_extract_ledger_request_entries(*req) == Err(e),
        },
{
    proof { lemma_json_key_obeys_cmp(); }
    match req {
        JsonValue::Object(o) => {
            let mut key_units: Vec<u16> = Vec::new();
            key_units.push(b'e' as u16);
            key_units.push(b'n' as u16);
            key_units.push(b't' as u16);
            key_units.push(b'r' as u16);
            key_units.push(b'i' as u16);
            key_units.push(b'e' as u16);
            key_units.push(b's' as u16);
            let key = JsonKey(key_units);
            assert(key@ =~= entries_key_spec());
            let r = o.get(&key);
            proof {
                broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
                reveal(vstd::laws_cmp::obeys_cmp_ord);
                match r {
                    Some(v) => {
                        let mk = choose|mk: JsonKey|
                            #[trigger] o@.contains_key(mk)
                            && key.cmp_spec(&mk) is Equal
                            && o@[mk] == *v;
                        assert(mk.deep_view() =~= mk@);
                        assert(key.deep_view() =~= key@);
                        assert(mk@ == entries_key_spec());
                        let chosen = choose|k: JsonKey| #[trigger] o@.contains_key(k) && k@ == entries_key_spec();
                        assert(chosen.deep_view() =~= chosen@);
                        assert(chosen.cmp_spec(&mk) is Equal);
                        assert(chosen == mk);
                        assert(map_lookup_u16(o@, entries_key_spec()) == Some(*v));
                        assert(json_value_btree_inv_deep(o@[mk]));
                    }
                    None => {
                        assert forall|k: JsonKey| #[trigger] o@.contains_key(k) implies k@ != entries_key_spec() by {
                            if k@ == entries_key_spec() {
                                assert(k.deep_view() =~= k@);
                                assert(key.deep_view() =~= key@);
                                assert(key.cmp_spec(&k) is Equal);
                            }
                        };
                        assert(map_lookup_u16(o@, entries_key_spec()) is None);
                    }
                }
            }
            match r {
                Some(JsonValue::Array(entries)) => Ok(entries),
                Some(_) => Err(LedgerRequestError::EntriesNotArray),
                None => Err(LedgerRequestError::MissingEntries),
            }
        }
        _ => Err(LedgerRequestError::RequestNotObject),
    }
}

/// Trusted oracle boundary for ledger entry SHA-256 hashing and HMAC-SHA256
/// signature computation.
///
/// Trust trade-off (explicitly approved for v0.15.0): canonical JSON
/// serialization, hashed-body projection, SHA-256, and HMAC-SHA256 remain
/// unchecked in `verifier.rs` / `crypto.rs` behind this trait boundary.
pub trait LedgerCryptoOracle {
    fn entry_hash(&self, obj: &BTreeMap<JsonKey, JsonValue>) -> Vec<u8>;
    fn entry_signature(&self, key: &[u8], seq_bytes: &[u8], stored_hash: &[u8]) -> Vec<u8>;
}

/// Checked orchestration of `verify_ledger_chain`: extracts ledger fields,
/// queries `LedgerCryptoOracle` once per entry, assembles raw entries, prepares
/// boolean flags, and invokes `decide_ledger_chain`.
///
/// Discharges both `json_value_btree_inv` (from `json_value_btree_inv_deep`) and
/// `extracted@.len() == crypto_inputs@.len()` inside Verus on this checked path.
/// Shape specification for per-entry crypto inputs collected in
/// `verify_ledger_chain_checked` (without adding trusted `ensures` to
/// `LedgerCryptoOracle`).
pub open spec fn crypto_inputs_shape_matches(
    extracted: Seq<LedgerExtracted>,
    crypto: Seq<LedgerCryptoInputs>,
    signing_key_provided: bool,
) -> bool {
    &&& crypto.len() == extracted.len()
    &&& forall|i: int| 0 <= i < extracted.len() ==> {
        if !extracted[i].is_object {
            crypto[i].recomputed_hash@.len() == 0 && crypto[i].expected_signature is None
        } else {
            crypto[i].expected_signature is Some <==> (signing_key_provided && extracted[i].seq_digits is Some)
        }
    }
}

/// Pure spec-level assembly of extracted fields and crypto inputs into
/// `LedgerRawEntry` records.
pub open spec fn spec_assemble_ledger_raw(
    ex: Seq<LedgerExtracted>,
    crypto: Seq<LedgerCryptoInputs>,
) -> Seq<LedgerRawEntry> {
    Seq::new(ex.len(), |i: int| LedgerRawEntry {
        is_object: ex[i].is_object,
        seq_digits: ex[i].seq_digits,
        parent_hash: ex[i].parent_hash,
        entry_hash_units: ex[i].entry_hash_units,
        stored_entry_hash_lossy: ex[i].stored_entry_hash_lossy,
        stored_signature_lossy: ex[i].stored_signature_lossy,
        recomputed_hash: crypto[i].recomputed_hash,
        expected_signature: crypto[i].expected_signature,
        present: ex[i].present,
    })
}

proof fn lemma_parent_before_depends_on_views(
    raw1: Seq<LedgerRawEntry>,
    raw2: Seq<LedgerRawEntry>,
    i: int,
    genesis: Seq<u16>,
)
    requires
        raw1.len() == raw2.len(),
        0 <= i <= raw1.len(),
        forall|k: int| 0 <= k < raw1.len() ==> (
            raw1[k].is_object == raw2[k].is_object
            && opt_vec_u16_view(raw1[k].entry_hash_units) == opt_vec_u16_view(raw2[k].entry_hash_units)
        ),
    ensures
        parent_before(raw1, i, genesis) == parent_before(raw2, i, genesis),
    decreases i,
{
    if i > 0 {
        if !raw1[i - 1].is_object {
            lemma_parent_before_depends_on_views(raw1, raw2, i - 1, genesis);
        }
    }
}

proof fn lemma_prepare_flags_depends_on_views(
    raw1: Seq<LedgerRawEntry>,
    raw2: Seq<LedgerRawEntry>,
    genesis: Seq<u16>,
    signing_key_provided: bool,
)
    requires
        raw1.len() == raw2.len(),
        forall|k: int| 0 <= k < raw1.len() ==> (
            raw1[k].is_object == raw2[k].is_object
            && opt_vec_u8_view(raw1[k].seq_digits) == opt_vec_u8_view(raw2[k].seq_digits)
            && opt_vec_u16_view(raw1[k].parent_hash) == opt_vec_u16_view(raw2[k].parent_hash)
            && opt_vec_u16_view(raw1[k].entry_hash_units) == opt_vec_u16_view(raw2[k].entry_hash_units)
            && raw1[k].stored_entry_hash_lossy@ == raw2[k].stored_entry_hash_lossy@
            && raw1[k].stored_signature_lossy@ == raw2[k].stored_signature_lossy@
            && raw1[k].recomputed_hash@ == raw2[k].recomputed_hash@
            && opt_vec_u8_view(raw1[k].expected_signature) == opt_vec_u8_view(raw2[k].expected_signature)
            && raw1[k].present == raw2[k].present
        ),
    ensures
        spec_prepare_ledger_flags(raw1, genesis, signing_key_provided)
            == spec_prepare_ledger_flags(raw2, genesis, signing_key_provided),
{
    let s1 = spec_prepare_ledger_flags(raw1, genesis, signing_key_provided);
    let s2 = spec_prepare_ledger_flags(raw2, genesis, signing_key_provided);
    assert forall|i: int| 0 <= i < raw1.len() implies s1[i] == s2[i] by {
        lemma_parent_before_depends_on_views(raw1, raw2, i, genesis);
        let e1 = raw1[i];
        let e2 = raw2[i];
        assert(opt_vec_u8_view(e1.seq_digits) == opt_vec_u8_view(e2.seq_digits));
        assert(opt_vec_u16_view(e1.parent_hash) == opt_vec_u16_view(e2.parent_hash));
        assert(opt_vec_u8_view(e1.expected_signature) == opt_vec_u8_view(e2.expected_signature));
    };
    assert(s1 =~= s2);
}

pub fn verify_ledger_chain_checked<O: LedgerCryptoOracle>(
    entries: &Vec<JsonValue>,
    signing_key: Option<&[u8]>,
    genesis: &Vec<u16>,
    oracle: &O,
) -> (res: (Vec<LedgerExtracted>, Vec<LedgerReason>, Ghost<Seq<LedgerCryptoInputs>>))
    requires
        forall|i: int| 0 <= i < entries@.len() ==> json_value_btree_inv_deep(entries@[i]),
    ensures
        res.0@.len() == entries@.len(),
        forall|i: int| 0 <= i < res.0@.len() ==> extracted_entry_matches(&entries@[i], &res.0@[i]),
        crypto_inputs_shape_matches(res.0@, res.2@, signing_key is Some),
        res.1@ == spec_decide_ledger_chain(
            spec_prepare_ledger_flags(
                spec_assemble_ledger_raw(res.0@, res.2@),
                genesis@,
                signing_key is Some,
            ),
            signing_key is Some,
        ),
        res.1@.len() == 0 ==> signing_key is Some,
{
    assert(forall|i: int| 0 <= i < entries@.len() ==> json_value_btree_inv(&entries@[i])) by {
        assert forall|i: int| 0 <= i < entries@.len() implies json_value_btree_inv(&entries@[i]) by {
            assert(json_value_btree_inv_deep(entries@[i]));
        }
    };
    let extracted = extract_ledger_entries(entries);
    let mut crypto_inputs: Vec<LedgerCryptoInputs> = Vec::new();
    let mut i: usize = 0;
    while i < entries.len()
        invariant
            i <= entries@.len(),
            extracted@.len() == entries@.len(),
            crypto_inputs@.len() == i,
            forall|k: int| 0 <= k < i ==> {
                if !extracted@[k].is_object {
                    crypto_inputs@[k].recomputed_hash@.len() == 0 && crypto_inputs@[k].expected_signature is None
                } else {
                    crypto_inputs@[k].expected_signature is Some <==> (signing_key is Some && extracted@[k].seq_digits is Some)
                }
            },
        decreases entries@.len() - i,
    {
        if !extracted[i].is_object {
            crypto_inputs.push(LedgerCryptoInputs {
                recomputed_hash: Vec::new(),
                expected_signature: None,
            });
        } else {
            let recomputed_hash = match &entries[i] {
                JsonValue::Object(o) => oracle.entry_hash(o),
                _ => Vec::new(),
            };
            let expected_signature = match (signing_key, &extracted[i].seq_digits) {
                (Some(key), Some(seq_bytes)) => {
                    Some(oracle.entry_signature(
                        key,
                        seq_bytes.as_slice(),
                        extracted[i].stored_entry_hash_lossy.as_slice(),
                    ))
                }
                _ => None,
            };
            crypto_inputs.push(LedgerCryptoInputs {
                recomputed_hash,
                expected_signature,
            });
        }
        i = i + 1;
    }
    let raw_entries = assemble_ledger_raw(&extracted, &crypto_inputs);
    let has_key = signing_key.is_some();
    let inputs = prepare_ledger_flags(&raw_entries, genesis, has_key);
    let reasons = decide_ledger_chain(&inputs, has_key);
    proof {
        let spec_raw = spec_assemble_ledger_raw(extracted@, crypto_inputs@);
        assert forall|k: int| 0 <= k < raw_entries@.len() implies (
            raw_entries@[k].is_object == spec_raw[k].is_object
            && opt_vec_u8_view(raw_entries@[k].seq_digits) == opt_vec_u8_view(spec_raw[k].seq_digits)
            && opt_vec_u16_view(raw_entries@[k].parent_hash) == opt_vec_u16_view(spec_raw[k].parent_hash)
            && opt_vec_u16_view(raw_entries@[k].entry_hash_units) == opt_vec_u16_view(spec_raw[k].entry_hash_units)
            && raw_entries@[k].stored_entry_hash_lossy@ == spec_raw[k].stored_entry_hash_lossy@
            && raw_entries@[k].stored_signature_lossy@ == spec_raw[k].stored_signature_lossy@
            && raw_entries@[k].recomputed_hash@ == spec_raw[k].recomputed_hash@
            && opt_vec_u8_view(raw_entries@[k].expected_signature) == opt_vec_u8_view(spec_raw[k].expected_signature)
            && raw_entries@[k].present == spec_raw[k].present
        ) by {
            assert(assembled_entry_matches(&extracted@[k], &crypto_inputs@[k], &raw_entries@[k]));
        };
        lemma_prepare_flags_depends_on_views(raw_entries@, spec_raw, genesis@, has_key);
    }
    (extracted, reasons, Ghost(crypto_inputs@))
}

} // verus!

impl Clone for JsonKey {
    fn clone(&self) -> JsonKey {
        JsonKey(self.0.clone())
    }
}

impl std::fmt::Debug for JsonKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("JsonKey").field(&self.0).finish()
    }
}

impl Clone for JsonValue {
    fn clone(&self) -> JsonValue {
        match self {
            JsonValue::Null => JsonValue::Null,
            JsonValue::Bool(b) => JsonValue::Bool(*b),
            JsonValue::Int(s) => JsonValue::Int(s.clone()),
            JsonValue::Float(f) => JsonValue::Float(*f),
            JsonValue::Str(s) => JsonValue::Str(s.clone()),
            JsonValue::Array(a) => JsonValue::Array(a.clone()),
            JsonValue::Object(o) => JsonValue::Object(o.clone()),
        }
    }
}

impl std::fmt::Debug for JsonValue {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            JsonValue::Null => f.write_str("Null"),
            JsonValue::Bool(b) => f.debug_tuple("Bool").field(b).finish(),
            JsonValue::Int(s) => f.debug_tuple("Int").field(s).finish(),
            JsonValue::Float(x) => f.debug_tuple("Float").field(x).finish(),
            JsonValue::Str(s) => f.debug_tuple("Str").field(s).finish(),
            JsonValue::Array(a) => f.debug_tuple("Array").field(a).finish(),
            JsonValue::Object(o) => f.debug_tuple("Object").field(o).finish(),
        }
    }
}

impl PartialEq for JsonValue {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (JsonValue::Null, JsonValue::Null) => true,
            (JsonValue::Bool(a), JsonValue::Bool(b)) => a == b,
            (JsonValue::Int(a), JsonValue::Int(b)) => a == b,
            (JsonValue::Float(a), JsonValue::Float(b)) => a.to_bits() == b.to_bits(),
            (JsonValue::Str(a), JsonValue::Str(b)) => a == b,
            (JsonValue::Array(a), JsonValue::Array(b)) => a == b,
            (JsonValue::Object(a), JsonValue::Object(b)) => a == b,
            _ => false,
        }
    }
}
