# Changelog

## [0.15.0] - Draft (Local Staging — Pending CLO Review)

### Checked Rust Source (`tcb-rs/src/decision_core.rs`)
- **Checked JSON parser slice:** Verus checks `parse_json_checked` against the in-repo spec `spec_parse_json`, which is trusted and deliberately not RFC 8259. Accepted-input decisions mirrored from v0.14.0 `json.rs`: Python `NaN`/`-NaN`/`Infinity`/`-Infinity`, last duplicate key wins, lone surrogates via `\uXXXX`, `MAX_DEPTH` 256, arbitrary-precision integer normalization (`-0` -> `"0"`, leading zeros rejected), and UTF-8 scalar decoding rejecting overlong encodings, truncated sequences, UTF-8-encoded surrogates (U+D800..U+DFFF), and unescaped control bytes `0x00..=0x1f`.
- **Checked ledger request extraction & orchestration:** Added `extract_ledger_request_entries` and `verify_ledger_chain_checked` inside `verus!`, wired from `json.rs`, `verifier.rs` (`verify_ledger_chain_vec`), and `main.rs` (`"verify_ledger"`).
- **Discharged preconditions (path-scoped):** `btree_map_inv` and the equal-length precondition (`extracted@.len() == crypto_inputs@.len()`) are discharged **only on the checked `verify_ledger_chain` path**. They remain preconditions on all unchecked paths: `verify_capability_chain`, `verify_action_proof`, `verify_policy_lineage`, `verify_ed25519_certificate`, `verify_stock_ledger`, and any direct caller of `extract_ledger_entries` or `assemble_ledger_raw` outside `parse_json_checked` / `verify_ledger_chain_checked`.
- **Round-trip scope:** v0.15.0 checks `parse_json_checked` relative to `spec_parse_json` only; neither `parse(serialize(v)) == v` over `JsonValue` nor `serialize(parse(s)) == s` for canonical strings is proved.
- **Verus result:** `195 verified, 0 errors` on `tcb-rs/src/decision_core.rs` (Verus `0.2026.12.20.7c69201`, zero `admit`/`assume`/`external_body`/`assume_specification`).
- **Differential & adversarial parity (testing, not proof):** 473/473 exact byte matches vs. a fresh v0.14.0 (`da34bc4`) build on the baseline differential suite, plus **0 accept/reject changes and 0 byte differences** across a 220-case malformed and adversarial JSON corpus (440 checks).

### Explicit Trust Trade-Offs (Approved for v0.15.0)
- Float parsing (`FloatParseOracle`) and cryptographic checks (`LedgerCryptoOracle`, covering canonical JSON serialization, hashed-body projection, SHA-256, and HMAC-SHA256) are unchecked, trusted components implemented outside `verus!`.
- `spec_parse_json` is a trusted, deliberately non-RFC-8259 in-repo grammar specification.

### Documentation Corrections
- Corrected README L266 (and L6, L13, L19, L211, L213, L244, L255, L268, L275, L283, L357), `docs/post-gateway-manifesto.md`, `docs/threat-model.md`, `spec-lean/VerboundSpec/Core.lean`, `verbound_kernel/benchmark.py`, `verbound_kernel/causal.py`, and `verbound_kernel/test_kernel.py` so the Python I-4 / Layer 3 policy-comparison procedure is labeled **CHECKED (Python decision procedure; not machine-checked)** instead of **PROVED** (marking the v0.14.0 label as corrected in v0.15.0).

### Correctness Fix (Python I-4 Solver)
- **Before (v0.14.0):** (i) Amount bounds near `±1E+30` raised `AssertionError` during counterexample witness construction due to 28-digit `Decimal` rounding collapse, and under `python -O` returned an invalid counterexample admitted by both policies; (ii) `NaN` amounts on amount-checked actions raised `decimal.InvalidOperation` in `Policy.admits_point`.
- **After (v0.15.0):** (i) Witness construction uses exact non-collapsing finite `Decimal` offsets and explicit `RuntimeError` witness checks active even under `python -O`; (ii) `Policy.admits_point` returns `False` cleanly on `NaN` amounts, and `Policy` / `Policy.from_dict` reject `NaN` bounds with `ValueError`.

### Product Addition (Not a Proof)
- Added fail-closed `--policy <path>` file loading to `verbound wrap` (`verbound_kernel/cli.py`, `mcp_proxy.py`), loading via `Policy.from_dict`, failing closed (exit code 2, no fallback to demo policy) on missing or malformed files, preventing policy replacement by the wrapped agent, and recording the policy digest as initial anchor 0 in `PolicyAnchorChain`.

### Deferred & Carry-Forward Limits
- Lossless UTF-16 reads for stored ledger `entry_hash` and `signature` (`b2`) remain deferred.
- All prior carry-forward limits remain in force: compiled binary, compiler, linker, OS, hardware, and timing are unchecked (no constant-time claim); canonical serializer, hashed-body projection, cryptography, Ed25519 certificates, stock verification, and Layer 1 adapters remain unchecked; Python kernel and its I-4 / Layer 3 decision procedure remain unchecked by Verus or Lean; local SQLite WAL and local HMAC keys remain without an external transparency log; Lean and Rust remain connected only by parity test vectors; completeness, rejection-reason correspondence, and whole-system functional correctness are not proved; this repository remains a research prototype, not production-ready.

### Version Alignment
- Bumped `tcb-rs/Cargo.toml`, `verbound_kernel/__init__.py` (stale `0.6.0` fixed), and `spec-lean/lakefile.toml` (stale `0.6.0` fixed) to `0.15.0`.
