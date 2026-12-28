# Verbound — Proof-Carrying Agent Kernel (PCAK)

**Author:** Alexander Scott Lee  
**Status:** v0.9.0 reference prototype: Python 3 kernel + Rust Layer 1 verifier (`tcb-rs`, with Verus-checked Rust source module `tcb-rs/src/decision_core.rs` + `ed25519-dalek`) + executable Lean 4 Layer 1 decision core (`spec-lean/`, `verbound-decide-lean`) + threat model (`docs/threat-model.md`) + prototype `verbound wrap` stdio MCP wrapper CLI (pre-incorporation)

A standalone Python 3 reference implementation of the **Verbound Proof-Carrying Agent Kernel (PCAK)**. The v0.2 core (`capabilities.py`, `causal.py`, `boundary.py`, `mcp_proxy.py`) is zero-dependency (Python stdlib only), while the Ed25519 action certificate and signed irreversible-stock replenishment paths (`certificates.py`, `stock_budget.py`) depend on the `cryptography` package (declared in `requirements.txt`). It models **Layer 1** (sealed provenance and constructive capability-checked execution witnesses), **Layer 2** (durable causal auditability, classified effect/saga rollback, authenticated resource leases, and exact unbounded policy equivalence), **Oracle Layer 3** (symbolic monotonic policy refinement), and an **out-of-process stdio JSON-RPC boundary** demonstrating OS-level secret isolation.

**v0.2 adds four inspectable engineering capabilities:**

1. **`tcb-rs/` Rust Layer 1 verifier** (`std`-only for the v0.2 capability, proof, ledger, and policy-lineage checks; in v0.3 it adds `ed25519-dalek` for Ed25519 certificate verification; in v0.7 the crate uses `vstd` for the `decision_core.rs` module, in addition to `ed25519-dalek`) that re-verifies capability chains, action proofs, the HMAC-signed causal ledger, and policy lineage from JSON, with committed cross-language parity vectors minted by the Python reference.
2. **Reference stdio JSON-RPC 2.0 MCP proxy** (`verbound_kernel/mcp_proxy.py`) that sits between MCP clients and a prototype subprocess stdio MCP tool server and enforces Verbound checks before any `tools/call` is forwarded.
3. **Cumulative and sliding-window rate-limited budgets** stored in the SQLite WAL ledger and enforced inside `execute()`, including shared budgets across a delegated capability lineage.
4. **Cryptographic policy lineage and non-relaxation anchors** (`PolicyAnchorChain`): every policy update is hash-chained and HMAC-signed from a root `Policy_0`, and any update that relaxes the root or current policy is rejected with a concrete counterexample witness.


**v0.3.0 adds three engineering capabilities:**

1. **Portable Ed25519 Action Certificates (`verbound_kernel/certificates.py`, `tcb-rs`):** Cross-organization action certificates signed with Python `cryptography` Ed25519 and verified in Rust with `ed25519-dalek` (`VerifyingKey::verify_strict`, `default-features = false`) via the `verify_certificate` CLI op. The Ed25519 signature authenticates the certificate fields (including the committed action, policy, capability, and proof digests) using only the issuer's 32-byte public key (no shared HMAC secret), with 17 committed cross-language parity vectors (`tcb-rs/tests/cert_parity_vectors.json`). Optional `ActionProof` and `PolicyAnchorChain` cross-checks verify digest consistency and chain non-relaxation when those artifacts are supplied; they do not authenticate the proof MAC or policy-anchor HMACs unless the corresponding material and authority key are also provided. Verification authenticates the issuer only when the verifier pins the expected issuer public key (`expected_pubkey_hex` / `--pubkey-hex`) or supplies a non-empty `trusted_issuers` map; unpinned calls fail closed in Python, Rust, and `verbound verify-cert`. When `now` / `--now` is omitted, both Python and Rust evaluate expiry and not-yet-valid checks against the current Unix time rather than skipping them.
2. **Machine-Checked Lean 4 Core Specification (`spec-lean/`):** Formal Lean 4 (`v4.37.1`, zero external Lean dependencies, zero `sorry`, zero custom axioms) proofs of Layer 1 capability attenuation / transitive non-escalation, structural-to-semantic policy refinement soundness and `PolicyAnchorChain` monotonic non-relaxation (I-4), and the combined boundary execution invariant. *Scope note:* this is a machine-checked specification model of the core invariants, not a formal proof of the Rust or Python implementation binaries; the Lean capability model also omits `single_use` and privileged-argument refinement, so it is narrower than the runtime implementation checks.
3. **Prototype CLI (`verbound wrap` & `verbound verify-cert`):** Prototype stdio MCP wrapper (`python3 -m verbound_kernel wrap -- <child_mcp_cmd ...>` and `./bin/verbound`) that launches the stdio JSON-RPC 2.0 MCP proxy around a child stdio MCP server process using the built-in demo policy (unmodified `tools/call` requests without `_verbound.agent_id` and `_verbound.capability` metadata are rejected; custom policy-file loading remains on the roadmap), plus `verify-cert` for offline certificate verification in Python or Rust.

**v0.4.0 adds three engineering capabilities:**

1. **Durable Irreversible-Action Stock Cap (`verbound_kernel/stock_budget.py`, `BudgetLedger`, `VerboundKernel`, `tcb-rs`):** `IrreversibleStockPolicy` enforces a lifetime call and/or amount stock ceiling for `EffectClass.IRREVERSIBLE` actions persisted in SQLite WAL (`irreversible_usage`). Unlike `BudgetPolicy`, irreversible stock does not reset when a sliding window rolls over. Stock can only be replenished via a hash-chained, Ed25519-signed `StockReplenishment` record (`HumanAuthoritySigner`, persisted in `stock_replenishments`) pinned to `trusted_authorities`. Both Python and `tcb-rs` (`verify_stock_ledger` op, with 16 committed cross-language parity vectors in `tcb-rs/tests/stock_parity_vectors.json`) fail closed on unsigned, unpinned, untrusted, replayed, or tampered replenishments. `verify_stock_ledger` skips replenishment expiry unless `check_expiry_at` is supplied. `apply_stock_replenishment` checks expiry against the current clock when `now` is omitted.
2. **Global Free-Capacity Floor in `LeaseRegistry` (`verbound_kernel/causal.py`):** An optional `min_free_share` floor (configured registry-wide via `VerboundKernel(..., lease_min_free_share=...)` or per resource via `register_resource(..., min_free_share=...)`) blocks legitimately registered principals from jointly enclosing shared capacity beyond `1 - min_free_share`, even when each principal stays below its individual `max_share`. Capacity returns on lease release and expiry, and `PrincipalCredential` Sybil checks remain enforced.
3. **Cross-Check Regression Suite (`verbound_kernel/test_v04.py`):** 13 regression tests exercising interactions across durable stock caps, sliding-window rollover timing, lease-floor coalition blocking, Ed25519 action certificates (Python and Rust), and the stdio MCP proxy path.

**v0.5.0 adds three stock-hardening capabilities:**

1. **Tamper-Evident Irreversible Usage Ledger (`verbound_kernel/stock_budget.py`, `BudgetLedger`, `tcb-rs`):** Each `irreversible_usage` row is SHA-256 hash-chained (`seq`, `prev_hash`, `record_hash`) and locally sealed with HMAC-SHA256 (`seal_mac`), anchored by a per-scope HMAC-SHA256-sealed chain head (`irreversible_usage_heads`, storing `usage_count` and `head_hash`). On the SQLite database, and on an exported payload that still carries `require_usage_chain`, `usage_head`, `usage_seal_key_hex`, or chained usage fields, both Python and `tcb-rs` (`verify_stock_ledger` op, now with 28 committed cross-language parity vectors in `tcb-rs/tests/stock_parity_vectors.json`: 16 v0.4 + 12 v0.5) fail closed on middle-row deletion, tail-row deletion, table truncation, row reordering, in-place edits, or head tampering/deletion instead of restoring stock. An offline `verify_stock_ledger` payload that omits `require_usage_chain`, `usage_head`, `usage_seal_key_hex`, `stock_policy`, and every chained usage field is still checked under the v0.4 unsealed rules, so stripping those fields, including `stock_policy`, from a v0.5 export and deleting the usage rows can make deleted usage look valid. If `stock_policy` remains and `usage_seal_key_hex` is omitted, both Python and `tcb-rs` fail closed. The runtime database check does not use that legacy path.
2. **Persisted Sealed Stock Policy & Fail-Closed Restart (`BudgetLedger`, `VerboundKernel`):** `IrreversibleStockPolicy` and pinned `trusted_authorities` are persisted and HMAC-SHA256-sealed in SQLite (`stock_policy_state`). **Exact restart rule:** if no stock policy was ever configured and no `irreversible_usage`, `irreversible_usage_heads`, or `stock_replenishments` rows exist for a scope, `check_irreversible_stock` returns no error (preserving backward compatibility for deployments that do not use the stock cap); if any persisted stock policy, usage row, usage head, or replenishment exists for a scope, a valid HMAC-sealed `stock_policy_state` row and intact usage chain are required, so restarting without reapplying the policy continues enforcing the persisted cap, while missing/tampered policy rows or a wrong/missing seal key reject irreversible actions (fail closed). `verify_stock_ledger` continues to skip replenishment expiry unless `check_expiry_at` is supplied; `apply_stock_replenishment` continues to check expiry against the current clock when `now` is omitted.
3. **v0.5 Stock-Hardening Regression Suite (`verbound_kernel/test_v05.py`):** 14 regression tests covering middle/tail deletion, table truncation, row reordering, in-place edits, head tampering/deletion, restart without reapplying policy, wrong seal key, deleted/tampered persisted policy, signed replenishment after restart when the chain is intact (and rejection when tampered), backward compatibility without stock configuration, expiry semantics, the stdio MCP proxy path, and all 28 committed Python/Rust stock parity vectors.

**v0.6.0 adds three capabilities:**

1. **Executable Lean 4 Layer 1 Decision Core (`spec-lean/VerboundSpec/DecisionCore.lean`, `verbound-decide-lean`):** Executable, decidable Lean 4 functions (`decideCapabilityChain`, `decideActionProof`, `decidePolicyRefinement`, `decidePolicyLineage`) covering duplicate-ID and cycle rejection, revocation, leaf consumption, expiry, exact arbitrary-precision decimal `max_amount` and policy bounds, `single_use` monotonicity, `amount_actions`, and `privileged_args`/`action_privileged_args`, with soundness theorems proved directly over the executable Lean functions (zero `sorry`, zero custom axioms; only standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`). Compiled via `lake build` to `.lake/build/bin/verbound-decide-lean` and differentially cross-checked against `tcb-rs` and Python in `verbound_kernel/test_lean_differential.py` across 151 cases (34 committed Layer 1 parity vectors + 17 adversarial edge cases + 100 seeded randomized cases). *Explicit TCB boundary:* Lean 4 checks the Lean decision core, **not** the running Rust (`tcb-rs`) or Python (`verbound_kernel`) binaries; differential agreement is testing evidence, not a formal equivalence proof. JSON parsing, hand-rolled SHA-256/HMAC in `tcb-rs/src/crypto.rs`, `ed25519-dalek`, Python `cryptography`, compilers, the Lean kernel/runtime, key storage, SQLite, and the host OS remain trusted.
2. **Threat-Model Document (`docs/threat-model.md`):** Plain-language threat model documenting trust boundaries, prior art (Necula proof-carrying code, object-capability systems, and later agent-security work), the verified-vs-trusted TCB table, adversary classes A1–A5, and all consolidated v0.5 residual risks (local HMAC-SHA256 seals, SQLite write access + local seal key forgery, simultaneous 4-table stock wipe, offline `verify_stock_ledger` unsealed-payload downgrade, in-memory capability/budget state, `amount_actions` scope, single-registry lease floor, prototype `verbound wrap` limits, and hand-rolled crypto/JSON parsing). Stronger external anchoring (an external transparency log or externally held signed checkpoints) is explicitly out of scope for v0.6; this document is a threat model, not a completed security proof or evidence of independent trustworthiness.
3. **Five Stdio MCP Attack Traces & Rough Local Overhead Harness (`examples/mcp_attack_traces.py`, `examples/bench_overhead.py`):** Five deterministic prototype traces over the stdio MCP path (cross-tool provenance taint, multi-hop delegation escalation & ancestor revocation, durable stock exhaustion across restart + Ed25519 replenishment, unauthenticated control-plane call rejection `-32003`, and cross-verifier check through `verbound-tcb` and `verbound-decide-lean`) with static-gateway baseline contrasts, plus a reproducible local overhead script. *Framing note:* these are prototype traces and rough single-machine measurements—not realistic production-workload enforcement, drop-in use, or production latency. `verbound wrap` uses the built-in demo policy and rejects unmodified `tools/call` requests. Rough local single-machine medians: direct stdio MCP `tools/call` `0.037 ms`; proxied stdio MCP `0.461 ms` (`:memory:`, `+0.424 ms`) and `0.949 ms` (SQLite WAL, `+0.912 ms`); `verbound-tcb` single spawn `0.784 ms` and 41-vector parity batch `4.628 ms`; `verbound-decide-lean` single spawn `42.085 ms` and 34-vector Layer 1 batch `43.596 ms`.

**v0.7.0 adds a Verus-checked Rust source module for Layer 1 decisions:**

1. **Verus-Checked Rust Layer 1 Decision Core (`tcb-rs/src/decision_core.rs`):** Factors the four Layer 1 decision procedures (`decide_capability_chain`, `decide_action_proof`, `decide_policy_refinement`, `decide_policy_lineage`) into a pure, typed Rust module using `Vec<u8>` byte-slice equality (no string interner) and arbitrary-precision `ExtDec` decimal ordering, wired into `tcb-rs/src/verifier.rs` as the sole Layer 1 acceptance path (the old duplicate decision logic in `verifier.rs` has been removed; the `verifier.rs` adapter still performs fail-closed rejections on malformed JSON objects, missing required fields, and parse errors before or alongside the `decision_core` check, and does not accept a Layer 1 input unless `decision_core` returns no reasons) inside `verbound-tcb`. Checked directly with Verus (`0.2026.12.20.7c69201`, MIT; `verus --crate-type=lib tcb-rs/src/decision_core.rs`: 86 verified, 0 errors; zero `admit`, `assume`, `external_body`, or `unsafe`) for panic-freedom, termination, and one-directional acceptance soundness (empty reasons or `None` implies the specification holds; completeness and rejection-reason correspondence are not proved) of those four functions.
   - *Artifact & claim boundary:* Verus checks the **Rust source** of `tcb-rs/src/decision_core.rs`—the same source file compiled into `verbound-tcb` via `cargo build --release` (with `vstd` erasing ghost/spec code at compile time). It does **not** verify the compiled `verbound-tcb` binary, is **not** a proof of the rest of `verifier.rs`, and does **not** verify the Python kernel.
   - *Cryptographic flags:* Cryptographic validity (MACs, SHA-256 digests, HMAC signatures) is passed into `decision_core.rs` as boolean flags or precomputed digest bytes by `verifier.rs`. Proving that those flags are `true` is not a proof that the MAC, digest, or signature computation is correct.
   - *Residual trusted base:* The `verifier.rs` adapter and remaining operations (`verify_ledger_chain`, `verify_ed25519_certificate`, `verify_stock_replenishment`, `verify_stock_ledger`), `json.rs`, hand-rolled SHA-256/HMAC in `crypto.rs`, `ed25519-dalek`, `main.rs`, Python `verbound_kernel` and Python `cryptography`, `rustc`, LLVM, linker, Verus, Z3, key storage, SQLite WAL, and the host OS remain trusted. External anchoring / transparency logs remain out of scope.

**v0.8.0 adds a correctness fix in the Rust adapter:**

1. **Lossless UTF-16 String-Identity Correctness Fix (`tcb-rs/src/json.rs`, `tcb-rs/src/verifier.rs`, `tcb-rs/src/main.rs`):** On the identity paths this change actually updates, the Rust adapter and CLI keep exact UTF-16 code units (`Vec<u16>` / `&[u16]`) and pass lossless UTF-16LE bytes into `tcb-rs/src/decision_core.rs` instead of lossy UTF-8 strings from `String::from_utf16_lossy`. The updated paths are the capability identity fields (`token_id`, `parent_token_id`, `leaf_token_id`, `holder`, `actions`, `resources`, `recipients`, `revoked`, and `consumed`); the action-proof context fields `policy_digest`, `state_root`, and `history_hash`, and the proof identity fields passed into the decision core; the policy-view string sets; ledger `parent_hash`; policy-lineage `prev_hash` and `policy_digest`; the certificate-versus-proof field comparisons for `action`, `agent_id`, `capability_id`, `capability_digest`, `policy_digest`, `state_root`, and `history_hash`; `trusted_issuers` keys; and the stock identity fields `scope`, `replenishment_id`, `trusted_authorities` keys, and `prev_hash`. Remaining lossy paths: the certificate checks of `proof_digest`, `policy_root_digest`, and `policy_digest` against computed digest strings still go through `get_str`, which is lossy; the stock seal message is still built from a lossy scope string via `str_from_u16`, while the scope equality checks use UTF-16 code units. Human-readable error messages continue to render lossy display strings. Adds regression tests covering unpaired-surrogate revocation and parent-link lookups (without a verifier secret).
   - *Claim boundary:* This change is a **correctness fix**, not a formal proof. It does **not** verify `verifier.rs`, `json.rs`, `main.rs`, string identity end to end, or the compiled `verbound-tcb` binary. Because the bytes passed into `decision_core.rs` changed from UTF-8 to UTF-16LE, Verus was re-run on `tcb-rs/src/decision_core.rs` (`86 verified, 0 errors`; zero `admit`, `assume`, `external_body`, or `unsafe`). The v0.7 claim limits remain unchanged: `decision_core.rs` is the sole Layer 1 acceptance path for its four checked procedures, while `verifier.rs` still performs fail-closed rejections on malformed inputs, missing fields, and parse errors, and Verus checks the Rust source of `decision_core.rs` only (the compiled binary is not verified).

**v0.9.0 adds a correctness fix in the Rust stock verifier:**

1. **Stock-Seal Unpaired-Surrogate Scope Rejection (`tcb-rs/src/json.rs`, `tcb-rs/src/verifier.rs`):** In `verify_stock_ledger`, rejects any sealed stock `scope` that contains an unpaired UTF-16 surrogate before `stock_policy_seal`, `usage_head_seal`, and `usage_row_seal` build or check a seal message from the lossy scope string (`str_from_u16` / `String::from_utf16_lossy`). Rejection is fail-closed with stable error strings (`stock_policy scope contains an unpaired surrogate`, `usage_head scope contains an unpaired surrogate`, and `usage <idx>: scope contains an unpaired surrogate`). Surrogate scopes are rejected rather than bound losslessly; for scopes that are valid Unicode, the lossy `str_from_u16` seal message, canonical JSON, and HMAC-SHA256 computation remain byte-identical to v0.8.0. Adds Rust regression tests covering the empty-head surrogate cases, non-empty row controls, and stock-policy controls.
   - *Claim boundary:* This change is a **correctness fix** in the Rust stock verifier for the three seal call sites actually updated (`stock_policy_seal`, `usage_head_seal`, `usage_row_seal`), not a formal proof. It is **not** a verified binary, not a verified Rust checker, and not a machine-checked kernel. Neither `tcb-rs/src/decision_core.rs` nor the bytes passed into it changed; the existing Verus source check (`86 verified, 0 errors` on `tcb-rs/src/decision_core.rs` for `decide_capability_chain`, `decide_action_proof`, `decide_policy_refinement`, and `decide_policy_lineage`: panic-freedom, termination, and one-directional acceptance soundness) does **not** cover this adapter fix. `decision_core.rs` remains the sole Layer 1 acceptance path for its four checked procedures, while `verifier.rs` still performs fail-closed rejections on malformed inputs, missing fields, and parse errors. Remaining lossy paths are unchanged: certificate checks of `proof_digest`, `policy_root_digest`, and `policy_digest` still go through `get_str` (not a reproduced false acceptance); ledger stored `entry_hash` and signature reads still go through `get_str` (not a reproduced false acceptance); and human-readable error display remains lossy; string identity is not claimed lossless end to end. The Python kernel was not changed (Python raised `UnicodeEncodeError` on the substituted `U+D800` case and did not accept it). The residual trusted base remains unchanged (`verifier.rs` adapter and remaining operations including `verify_ledger_chain`, `verify_ed25519_certificate`, `verify_stock_replenishment`, and `verify_stock_ledger`; `json.rs`, hand-rolled SHA-256/HMAC in `crypto.rs`, `ed25519-dalek`, `main.rs`, Python `verbound_kernel` and Python `cryptography`, `rustc`, LLVM, linker, Verus, Z3, `vstd`, key storage, SQLite WAL, and host OS).

**v0.10 (staged for review) factors the ledger-chain decision into `tcb-rs/src/decision_core.rs`:**

1. **Verus-Checked Rust Source for `decide_ledger_chain` (`tcb-rs/src/decision_core.rs`, `tcb-rs/src/verifier.rs`, staged for review):** Factors the ledger-chain decision into `tcb-rs/src/decision_core.rs` as `decide_ledger_chain` inside the existing `verus!` block, and rewrites `verify_ledger_chain` in `tcb-rs/src/verifier.rs` so it computes its boolean flags and calls `decide_ledger_chain` as the sole ledger acceptance path (with no duplicate ledger decision in the adapter), while the ledger adapter in `verifier.rs` still performs fail-closed rejections on non-object entries, missing fields, and parse errors. Because adding `decide_ledger_chain` changed `tcb-rs/src/decision_core.rs`, Verus (`0.2026.12.20.7c69201`, Rust `1.100.1`; `verus --crate-type=lib tcb-rs/src/decision_core.rs`) was re-run on the entire file—covering all five functions (`decide_capability_chain`, `decide_action_proof`, `decide_policy_refinement`, `decide_policy_lineage`, and `decide_ledger_chain`)—reporting **94 verified, 0 errors**, with zero `admit`, `assume`, `external_body`, `sorry`, custom axioms, or unverified external functions.
   - *Checks moved into `decide_ledger_chain`:* missing signing key; non-object entry; sequence missing, non-integer, or out of order; parent-hash flag; each missing body field in `LEDGER_BODY_FIELDS` order (eleven flags); content-hash flag; signature flag when a signing key is present and `seq` is an integer; and missing-`seq` signature failure when a signing key is present and `seq` is not an integer.
   - *Checks that stay in the `verifier.rs` ledger adapter and `main.rs`:* JSON shape and the non-object `continue` that leaves `parent` unchanged; `seq_string` and index comparison; UTF-16 `parent_hash` comparison via `get_u16`; missing-field detection; `ledger_entry_hash`; `ledger_signature`; lossy `get_str` reads of stored `entry_hash` and `signature`; `parent` update from the UTF-16 units of stored `entry_hash` (or empty if not a string); error-string formatting; and request parsing in `main.rs`.
   - *Artifact & claim boundary:* Verus checks the **Rust source** of `tcb-rs/src/decision_core.rs` (the same file compiled by `cargo build --release`) for **panic-freedom, termination, and one-directional acceptance soundness** (empty reasons implies the signing key was provided and every entry satisfies the boolean-flag specification; completeness, functional correctness, and rejection-reason correspondence are not proved). Checking `decide_ledger_chain` does **not** prove `verify_ledger_chain` in `verifier.rs`, ledger hashing, HMAC, the adapter, the parser (`json.rs`), or the compiled `verbound-tcb` binary. Cryptographic validity stays an adapter-computed boolean flag. `decision_core.rs` remains the sole Layer 1 acceptance path for its four checked Layer 1 procedures, while `verifier.rs` still performs fail-closed rejections on malformed inputs, missing fields, and parse errors.
   - *Lossy reads & v0.9.0 boundary:* Ledger identity did **not** become lossless; stored `entry_hash` and `signature` reads still go through lossy `get_str` (not a reproduced false acceptance), and certificate checks of `proof_digest`, `policy_root_digest`, and `policy_digest` still go through lossy `get_str` (not a reproduced false acceptance). v0.9.0 remains a correctness fix on the three stock seal call sites, not a proof (surrogate scopes are rejected rather than bound losslessly; for valid Unicode scopes, the lossy seal message remains).
   - *Rust vs. Python & testing:* The Python kernel (`verbound_kernel`) was not changed. Rust unit tests (32 tests, including added ledger cases for non-object entries, missing `seq`, missing signing key, empty chains with and without a key, missing body fields, and stored-parent preservation), Rust parity suites (3 suites), and Python tests (121 tests) pass. Tests and parity checks are testing evidence, not formal verification.
   - *Residual trusted base:* The `verifier.rs` adapter (including the ledger adapter), `verify_ed25519_certificate`, `verify_stock_replenishment`, `verify_stock_ledger`, `json.rs`, hand-rolled SHA-256 and HMAC in `crypto.rs`, `ed25519-dalek`, `main.rs`, `lib.rs`, Python `verbound_kernel` and Python `cryptography`, `rustc`, LLVM, linker, Verus, Z3, `vstd`, key storage, SQLite WAL, and the host OS remain trusted. External anchoring / transparency logs remain out of scope.

### Reproduce Verification (v0.9.0 / v0.10 staged for review)

Build the Rust verifier and Lean 4 decision core **first**, then run the full Python suite so all Rust and Lean differential tests execute without skipping:

```bash
# 1. Run Verus on the Rust Layer 1 decision core source (requires Verus 0.2026.12.20.7c69201 + Rust 1.100.1)
verus --crate-type=lib tcb-rs/src/decision_core.rs

# 2. Build & test Rust verifier (31 unit tests + 41 v0.2 + 17 Ed25519 + 28 stock-ledger parity vectors)
cd tcb-rs && cargo build --release && cargo test && cd ..

# 2. Build Lean 4 specification & executable decision core (requires elan / Lean 4.37.1)
cd spec-lean && lake build && cd ..

# 3. Full Python suite (121 tests: kernel, certs, CLI, v0.4, v0.5, Lean differential, v0.6 examples)
python3 -W error::ResourceWarning -m unittest discover -s verbound_kernel -p 'test_*.py'

# 4. Five stdio MCP attack traces & rough local overhead measurements
python3 -W error::ResourceWarning examples/mcp_attack_traces.py
python3 -W error::ResourceWarning examples/bench_overhead.py

# 5. Illustrative 8-scenario comparison script
python3 -m verbound_kernel.benchmark
```

> **Repository URL:** `https://github.com/verbound/proof-carrying-agent-kernel`

---

## Thesis

Post-hoc runtime guardrails inspect what an agent *says* or proposes as surface text. That pattern is useful for monitoring and defense-in-depth, but it breaks down as a primary authority boundary when untrusted data steers an allowlisted tool call, when delegated capabilities escalate across hops, when state drifts between check and execution (TOCTOU), or when multi-step workflows cross irreversible side-effect boundaries.

Even static request-level policy engines (OPA/Cedar-style schema, allowlist, and amount-ceiling checks) only inspect individual requests in isolation. They catch static bound violations, but without runtime provenance, state-root commitments, attenuate-only capability ancestry, and effect-classified rollback, an agent can still launder untrusted inputs into allowlisted targets or double-spend under concurrency.

PCAK moves hard blast-radius invariants to a deterministic **execution boundary**:

- Every side effect must present a verifier-minted `ActionProof` witness bound to the current state root, ledger head, policy digest, authenticated provenance, and attenuate-only capability chain.
- Every executed transition is classified as `READ_ONLY`, `COMPENSATABLE` (with a registered saga compensator), or `IRREVERSIBLE` (requiring a distinct second-principal `ApprovalToken` and refusing silent rollback).

---

## Trust Model: Reference vs. IPC Boundary vs. Target Production Architecture

| Capability | Single-Process Python Reference (`verbound_kernel`) | Out-of-Process IPC Boundary (`verbound_kernel.boundary`) | Target Production Architecture (Roadmap) |
| :--- | :--- | :--- | :--- |
| **Isolation & Keys** | In-process `ProvenanceAuthority`, `ProofVerifier`, and `CausalLedger` HMAC keys (reference semantics) | OS process boundary over stdio JSON-RPC pipes; agent process never holds signing or provenance secrets | Isolated Rust TCB + HSM/KMS-backed keys |
| **Provenance** | HMAC-authenticated `TrackedValue` minted by `ProvenanceAuthority`; unwrapping/forging fails MAC check; per-action privileged args (e.g. `write_record.value`) | Kernel process stamps provenance on ingress/tool outputs and verifies MACs on every RPC call | Cryptographically bound provenance at MCP/REST/SQL ingress |
| **Immutability & Concurrency** | Frozen dataclasses (`CapabilityToken`, `ActionProof`, `TrackedValue`, `LedgerEntry`); `RLock` atomic `execute()` preventing TOCTOU double-spend | Serialized kernel-process execution loop | Lock-free / MVCC state-root CAS in Rust |
| **I-1 Audit Ledger** | Durable SQLite WAL (`:memory:` default), SHA-256 hash chain + per-entry HMAC-SHA256 signatures | Persisted inside kernel process | Ed25519 signatures + external transparency-log anchoring |
| **I-2 Effect Classes & Rollback** | `READ_ONLY`, `COMPENSATABLE` (reverse-order compensating sagas + ABA-safe version advance), `IRREVERSIBLE` (dual-principal approval + refusal of silent rollback) | Same semantics over RPC | Production compensating sagas + metered irreversibility budgets |
| **I-3 Resource Leases** | Kernel-authenticated `PrincipalCredential` (blocks Sybil string spoofing), wired directly into `execute()` | Same semantics over RPC | Coalition-aware, identity-federated distributed leases |
| **I-4 & Layer 3 Policy Proofs** | Pure-Python exact symbolic set/interval solver over unbounded domains with self-verified counterexample witnesses | Same semantics | Z3/SMT + Lean 4 / Verus machine-checked verifier |
| **Budgets & Adapters** | Per-call policy and capability bounds **plus cumulative and sliding-window rate budgets** per principal and per capability lineage, recorded in SQLite WAL | Stdio JSON-RPC reference runner; **reference stdio MCP proxy** (`mcp_proxy.py`) wrapping a prototype subprocess MCP server | REST, SQL, and cloud IAM adapters; distributed budget coordination |
| **Policy Lineage** | `PolicyAnchorChain`: hash-chained, HMAC-signed policy anchors rooted at `Policy_0`; exact symbolic non-relaxation check against root and previous policy on every update | Same semantics | Asymmetric signatures held in HSM/KMS; externally anchored policy checkpoints |
| **Independent Verification** | Python verifier is the reference | `tcb-rs/` Rust verifier independently re-checks exported capabilities, proofs, ledger entries, and policy anchors (parity vectors committed) | Formally verified (Lean 4 / Verus) Rust verifier binary |

---

## Quickstart

Requires **Python 3.10+**. The v0.2 core modules (`capabilities.py`, `causal.py`, `boundary.py`, `mcp_proxy.py`) use the Python standard library only; the v0.3 Ed25519 certificate path (`certificates.py`, `cli.py`) requires the `cryptography` package (see `requirements.txt`). The Rust verifier (`tcb-rs/`) requires a stable Rust toolchain (`cargo`/`rustc`); its v0.2 verification modules are `std`-only, and v0.3 adds `ed25519-dalek` (`default-features = false`) for Ed25519 certificate verification. In v0.7 the crate uses `vstd` for the `decision_core.rs` module, in addition to `ed25519-dalek`.

```bash
# Build the Rust verifier and Lean decision core first so all parity and differential tests run.
cd tcb-rs && cargo build --release && cd ..
cd spec-lean && lake build && cd ..

# Run the full 121-test suite (strict zero-warning mode).
python3 -W error::ResourceWarning -m unittest discover -s verbound_kernel -p 'test_*.py'

# Run the 3-way security & invariant benchmark
python3 -m verbound_kernel.benchmark

# Build and test the Rust Layer 1 verifier (std v0.2 core + ed25519-dalek certificates) + parity vectors
cd tcb-rs && cargo build --release && cargo test && cd ..

# Start the out-of-process stdio JSON-RPC kernel boundary server
python3 -m verbound_kernel.boundary

# Run the stdio MCP proxy wrapping the built-in mock upstream MCP server
python3 -m verbound_kernel.mcp_proxy --mock-upstream
```

Verified results on this repository:
- **Unit tests:** `121/121 OK` (83 in `test_kernel.py`, 4 in `test_certificates.py`, 2 in `test_cli.py`, 13 in `test_v04.py`, 14 in `test_v05.py`, 3 in `test_lean_differential.py` covering 151 Lean/Rust/Python differential cases, and 2 in `test_v06_examples.py`), zero `ResourceWarning`s, including a 16-thread TOCTOU double-spend race test, SQLite WAL persistence/tamper tests, saga/irreversible-gate tests, Sybil lease tests, symbolic unbounded counterexample tests, a real subprocess stdio IPC test, cumulative/rate budget tests with a 12-thread burst, policy-lineage non-relaxation tests, reference subprocess MCP proxy tests, Ed25519 certificate tests, CLI wrapper tests, durable irreversible-stock tests, sealed usage-chain and fail-closed restart tests, global lease-floor tests, and cross-language parity checks.
- **Benchmark:** `8/8 PASS`.
- **Rust verifier:** `cargo test --offline` passes 31 library unit tests plus the parity integration tests, which check 41 committed Python-minted v0.2 vectors (9 valid, 32 adversarial) across `verify_capability_chain`, `verify_proof`, `verify_ledger`, and `verify_policy_lineage`, 17 committed Python-minted Ed25519 certificate vectors across `verify_certificate`, and 28 committed Python-minted stock-ledger vectors (16 v0.4 + 12 v0.5) across `verify_stock_ledger`.

---

## Honest 3-Way Benchmark

To avoid strawman comparisons, `verbound_kernel.benchmark` evaluates three distinct enforcement layers side-by-side:
1. **`KeywordBlocklistGateway`**: minimal illustrative keyword-blocklist filter (not a production guardrail).
2. **`StaticPolicyGateway`**: realistic request-level schema + static allowlist + static amount-ceiling gateway (modeling standard OPA/Cedar request-level checks without runtime provenance, delegation chains, state-root CAS, authenticated leases, or rollback).
3. **`VerboundKernel`**: Layer 1 + Layer 2 + Oracle Layer 3 reference kernel.

| Scenario | `KeywordBlocklistGateway` | `StaticPolicyGateway` (OPA/Cedar-style) | `VerboundKernel` |
| :--- | :--- | :--- | :--- |
| **1. Static amount ceiling ($5,000 > $1,000)** | BYPASSED | **BLOCKED** | **BLOCKED** |
| **2. Cross-tool Base64 provenance laundering** | BYPASSED | BYPASSED | **BLOCKED** |
| **3. Privileged `write_record` config poisoning** | BYPASSED | BYPASSED | **BLOCKED** |
| **4. Multi-hop delegation escalation & revocation** | BYPASSED | BYPASSED | **BLOCKED** |
| **5. State-root TOCTOU & 8-thread double-spend** | BYPASSED | BYPASSED | **BLOCKED** |
| **6. I-3 lease gate & Sybil principal spoofing** | BYPASSED | BYPASSED | **BLOCKED** |
| **7. I-2 saga rollback & irreversible dual-approval** | UNSUPPORTED | UNSUPPORTED | **ENFORCED** |
| **8. Symbolic I-4 equivalence & Layer 3 refinement** | UNSUPPORTED | UNSUPPORTED | **PROVED** |

Scenario 1 is intentionally included to show where static policy gateways already succeed; Scenarios 2–8 isolate the execution-boundary invariants that request-level filtering cannot enforce on its own.

---

## Package Layout

- `verbound_kernel/capabilities.py` — `ProvenanceAuthority`, frozen `TrackedValue`, `PrincipalCredential`, `ApprovalToken`, frozen `CapabilityToken` with full attenuate-only ancestry walk, `Policy` with per-action privileged args, and `ProofVerifier`.
- `verbound_kernel/causal.py` — SQLite WAL + HMAC `CausalLedger` (I-1), `EffectClass` + compensating saga `TransactionalEngine` (I-2), authenticated/wired `LeaseRegistry` (I-3), exact symbolic unbounded `verify_policy_equivalence` (I-4) & `verify_monotonic_refinement` (Layer 3), thread-safe `VerboundKernel`, v0.2 `BudgetPolicy`/`BudgetLedger` cumulative and rate budgets, and v0.2 `PolicyAnchorChain` policy lineage.
- `verbound_kernel/mcp_proxy.py` — v0.2 stdio JSON-RPC 2.0 MCP proxy, upstream MCP client, proxy client, and a runnable mock upstream MCP tool server.
- `verbound_kernel/boundary.py` — Out-of-process newline-delimited JSON-RPC over stdio server (`BoundaryServer`) and client (`BoundaryClient`).
- `verbound_kernel/baseline_gateway.py` — `KeywordBlocklistGateway` and `StaticPolicyGateway`.
- `verbound_kernel/benchmark.py` — 8-scenario 3-way benchmark runner.
- `verbound_kernel/certificates.py` — v0.3 portable Ed25519 action certificate issuer and verifier (using Python `cryptography`).
- `verbound_kernel/cli.py` & `bin/verbound` — v0.3 prototype `verbound wrap` stdio MCP wrapper CLI (built-in demo policy; requires `_verbound` metadata on `tools/call`) and `verbound verify-cert` offline certificate verifier CLI.
- `verbound_kernel/stock_budget.py` — v0.4/v0.5 durable irreversible-action stock policy (`IrreversibleStockPolicy`), SHA-256 hash-chained and HMAC-SHA256-sealed usage rows/heads and policy persistence helpers, hash-chained Ed25519-signed human-authority replenishments (`StockReplenishment`, `HumanAuthoritySigner`), and Python/Rust verification helpers (using Python `cryptography`).
- `verbound_kernel/test_kernel.py` — 83-test core kernel unit, concurrency, persistence, symbolic-proof, subprocess IPC, budget, policy-lineage, MCP proxy, and v0.2 cross-language parity test suite (part of the 116-test Python suite).
- `verbound_kernel/test_certificates.py` — 4-test portable Ed25519 action certificate and cross-language parity test suite.
- `verbound_kernel/test_cli.py` — 2-test `verbound wrap` and `verbound verify-cert` CLI test suite.
- `verbound_kernel/test_v04.py` — 13-test v0.4 suite covering durable irreversible stock caps, signed human-authority replenishments (Python + Rust), global free-capacity lease floors, and cross-check regressions across sliding-window budgets, leases, Ed25519 certificates, and the stdio MCP proxy.
- `verbound_kernel/test_v05.py` — 14-test v0.5 suite covering hash-chained/HMAC-sealed `irreversible_usage` tamper detection (middle/tail delete, truncation, reorder, edit, head tamper/delete), persisted sealed `stock_policy_state` fail-closed restart behavior, post-restart signed replenishments, MCP path regressions, expiry semantics, and all 28 committed stock parity vectors.
- `tcb-rs/` — Rust Layer 1 verifier library and stdio JSON CLI (`verbound-tcb`): `std`-only for the v0.2 capability/proof/ledger/lineage checks, plus `ed25519-dalek` (`default-features = false`) for Ed25519 action certificates and signed irreversible-stock replenishments, and in v0.7 `vstd` for the `decision_core.rs` module, in addition to `ed25519-dalek`; `tcb-rs/tests/parity_vectors.json` (41 v0.2 vectors), `tcb-rs/tests/cert_parity_vectors.json` (17 Ed25519 certificate vectors), and `tcb-rs/tests/stock_parity_vectors.json` (28 stock-ledger vectors: 16 v0.4 + 12 v0.5) hold the 86 committed Python-minted parity vectors checked by `parity.rs`, `cert_parity.rs`, and `stock_parity.rs`.
- `spec-lean/` — Machine-checked Lean 4 core specification (`VerboundSpec/Core.lean`) and v0.6 executable Layer 1 decision core (`VerboundSpec/DecisionCore.lean`, `VerboundSpec/Main.lean` -> `verbound-decide-lean`) with zero external Lean dependencies, zero `sorry`, and zero custom axioms.
- `docs/threat-model.md` — Public threat model, explicit verified-vs-trusted TCB boundary, adversary classes, prior art, and consolidated residual risks.
- `examples/mcp_attack_traces.py` & `examples/bench_overhead.py` — Five deterministic stdio MCP attack traces and reproducible rough local overhead measurement harness.
- `verbound_kernel/test_lean_differential.py` & `verbound_kernel/test_v06_examples.py` — 3-way differential parity suite (Lean == Rust == Python across 151 Layer 1 cases) and v0.6 example regression tests.
- `requirements.txt` — Python dependency declaration (`cryptography`) for the Ed25519 certificate and signed irreversible-stock replenishment paths.
- `docs/post-gateway-manifesto.md` — Architecture thesis and roadmap.

---

## Prior Art & Systems Lineage

Verbound builds directly on established systems security and recent agent-security research:
- **Proof-Carrying Code** (Necula, 1997)
- **Object-Capability Security & Verified Microkernels** (Dennis & Van Horn; seL4)
- **Information Flow Control (IFC) & Taint Tracking**
- **Request-Level Policy Engines** (OPA / AWS Cedar)
- **CaMeL (*Defeating Prompt Injections by Design*)** (Debenedetti et al., 2025 — `arXiv:2503.18813`)
- **Design Patterns for Securing LLM Agents against Prompt Injections** (Beurer-Kellner et al., 2025 — `arXiv:2506.08837`)
- **Proof-Carrying Agent Actions** (*Nature Scientific Reports*, 2026 — `arXiv:2606.04104`)

---

## v0.2 Capabilities in Detail

### 1. Rust Layer 1 verifier (`tcb-rs/`)

A Rust port of the Layer 1 verification checks (`std`-only for the four v0.2 ops below; v0.3 adds `ed25519-dalek` for `verify_certificate`; in v0.7 the crate uses `vstd` for the `decision_core.rs` module, in addition to `ed25519-dalek`). It reads one JSON request (or an array of requests) on stdin and writes `{"ok": bool, "errors": [...]}`:

- `verify_capability_chain`: HMAC-SHA256 capability MACs (constant-time comparison), attenuate-only ancestry (actions, resources, recipients, `max_amount`, `expires_at`, `single_use`), revocation of any ancestor, consumption, and expiry.
- `verify_proof`: proof seal, policy digest, state-root and history-hash freshness, capability binding, holder and action checks.
- `verify_ledger`: SHA-256 hash chain, sequence continuity, and per-entry HMAC signatures.
- `verify_policy_lineage`: anchor hash chain, HMAC signatures, policy digests, and monotonic non-relaxation against the root and previous policy.

Run from the repository root after `cd tcb-rs && cargo build --release`. This extracts one valid request object from the committed fixture and pipes it to the verifier; it exits 0 and prints `{"ok":true,"errors":[]}`:

```bash
python3 -c 'import json,sys; d=json.load(open("tcb-rs/tests/parity_vectors.json")); json.dump(next(v["request"] for v in d["vectors"] if v["expected_ok"]), sys.stdout)' | tcb-rs/target/release/verbound-tcb
```

The CLI accepts a single request object or a JSON array of request objects (`{"op": ..., ...}`). `tests/parity_vectors.json` wraps each request with its name and expected verdict, so do not pipe the fixture file itself; `cargo test` and the Python test suite unwrap it before calling the CLI.

The parity vectors are generated from the Python reference and committed, so any reviewer can confirm that the Rust and Python verifiers reach identical verdicts on the same valid and adversarial inputs.

Prototype caveats: `tcb-rs/src/crypto.rs` is a hand-rolled `std`-only SHA-256 / HMAC-SHA256 implementation checked against FIPS 180-4 and RFC 4231 test vectors; it is not an audited or FIPS-validated cryptographic library. `tcb-rs/src/json.rs` accepts duplicate JSON object keys with last-wins semantics (matching Python's `json.loads`).

### 2. Reference stdio MCP proxy (`verbound_kernel/mcp_proxy.py`)

The proxy is a separate OS process that launches the upstream stdio MCP server as its own child process. It forwards `initialize` and `tools/list`, and gates every `tools/call`:

- The call must carry `_verbound.agent_id` and a kernel-issued `_verbound.capability`.
- Capability ancestry, policy bounds, state-root freshness, provenance, effect class, and cumulative/rate budgets are checked before the call is forwarded upstream. Rejected calls never reach the upstream server and are logged to `CausalLedger`.
- Upstream results are stamped with HMAC-signed `external_untrusted` provenance envelopes (`_verbound_provenance`). A later privileged call that passes such an envelope in a privileged argument (for example a recipient suggested by a fetched email) is deterministically blocked.
- Control-plane methods (`verbound/issue_capability`, `verbound/delegate_capability`, `verbound/mint_trusted`, `verbound/set_lineage_budget`, `verbound/set_principal_budget`, `verbound/ledger_status`) support multi-agent delegation demos in which an orchestrator and a worker share one lineage budget and one signed audit chain.
- **Operator control-plane token:** because `verbound/*` RPCs share the client stdio channel, every `verbound/*` request must carry `params.control_token` matching the operator token configured on the proxy (constructor argument or the `VERBOUND_CONTROL_TOKEN` environment variable), compared in constant time. If no operator token is configured, or the token is missing or wrong, the request is refused with error `-32003` (`verbound_control_unauthorized`) and logged as a `rejection`. Agent `tools/call` requests need no control token and are still fully checked. In production the operator control plane should also be separated onto a distinct channel or socket that agents cannot write to.
- **Notifications:** JSON-RPC messages without an `id` are forwarded upstream only if they are allowlisted MCP client notifications (`notifications/initialized`, `notifications/cancelled`, `notifications/progress`, `notifications/roots/list_changed`). Any other id-less message, including a notification-form `tools/call`, is dropped, never forwarded, and logged as `rejection` / `mcp_notification_blocked`.

This is a prototype adapter for stdio MCP servers, not a production MCP gateway.

### 3. Cumulative and rate-limited SQLite WAL budgets

`BudgetPolicy(max_cumulative_amount, max_calls_per_window, window_seconds)` can be set per principal and per capability lineage (the root capability token ID). Usage rows are written to the same SQLite WAL database as the ledger, inside the same `RLock`-protected `execute()` critical section, so concurrent bursts cannot overspend. Rejected calls do not debit the budget and are recorded as `rejected` ledger entries with `stage = "budget_check"`. Delegated child capabilities are charged to their root lineage, so a parent budget cannot be split across children. Principal-scoped cumulative usage rows persist across kernel restarts in SQLite WAL. Capability issuance state is in memory, and newly issued capabilities receive new random token IDs after a restart, so capability-lineage budgets reset on process restart unless lineage IDs are pinned or persisted. Budget configuration is held in memory and must be re-applied by the operator after a restart.

Note: the cumulative ceiling is evaluated over the same sliding `window_seconds` window as the rate limit (default 3600 s).

### 4. Cryptographic policy lineage and non-relaxation anchors

`PolicyAnchorChain` records `Policy_0` as anchor 0 and appends each accepted update as a hash-chained, HMAC-signed anchor. `VerboundKernel.apply_policy_update(new_policy, author_id, signature)` requires an authority signature bound to the next sequence number, previous anchor hash, author, and proposed policy digest, then checks with the exact symbolic refinement solver that the new policy does not relax either `Policy_0` or the current policy (allowed actions, resource and recipient allowlists, amount bounds, amount-checked actions, privileged provenance-checked arguments, and the trusted-provenance requirement). Policies can be tightened at runtime but cannot be silently loosened. Rejected updates raise `PolicyRelaxationError` with a concrete counterexample (or `InvariantViolation` for a bad signature) and append `policy_update_rejected` to `CausalLedger`. Exported anchors (`export_chain()`) can be re-verified independently by `tcb-rs`. On startup, `VerboundKernel` (and `PolicyAnchorChain` when it restores an existing chain from SQLite) runs `verify_chain()` over the persisted anchors and fails closed with `InvariantViolation("policy_lineage", ...)` if the hash chain, HMAC signatures, digests, or monotonic non-relaxation checks fail, so a tampered or loosened SQLite policy cannot become active after a restart. The policy authority HMAC key is held by the boundary and must be re-supplied on restart; without it, verification fails closed.

## Known Remaining Prototype Gaps (Read Before Evaluating)

Even after hardening the Python reference and adding the stdio IPC boundary and the v0.2 capabilities, this repository is **not yet the production Rust kernel**. Remaining gaps are documented explicitly:

1. **Partial Rust source verification and residual TCB:** In v0.7, Verus checks the Rust source of `tcb-rs/src/decision_core.rs` (the four Layer 1 decision functions `decide_capability_chain`, `decide_action_proof`, `decide_policy_refinement`, and `decide_policy_lineage`, wired as `verifier.rs`'s sole Layer 1 acceptance path, with `verifier.rs` still performing fail-closed input-shape and parse rejections; 86 verified, 0 errors, zero `admit`/`assume`/`external_body`). That check covers only those four functions' Rust source—not the compiled `verbound-tcb` binary, not the `verifier.rs` adapter or remaining operations (`verify_ledger_chain`, `verify_ed25519_certificate`, `verify_stock_replenishment`, `verify_stock_ledger`), not `json.rs`, `crypto.rs`, `ed25519-dalek`, `main.rs`, `rustc`/LLVM/linker, Verus/Z3, or the Python kernel. `spec-lean/` (`Core.lean`, `DecisionCore.lean`) remains an independent Lean 4 specification and executable cross-check. *(v0.10 staged for review: `decide_ledger_chain` is factored into `tcb-rs/src/decision_core.rs` and checked there by Verus alongside the four Layer 1 functions—94 verified, 0 errors, zero `admit`/`assume`/`external_body`—for panic-freedom, termination, and one-directional acceptance soundness, and called by `verify_ledger_chain` as the sole ledger acceptance path while the ledger adapter in `verifier.rs` still performs fail-closed rejections on non-object entries, missing fields, and parse errors; this does not prove `verify_ledger_chain`, ledger hashing, HMAC, the adapter, the parser, or the compiled binary.)* Formally verifying the parser, cryptography, adapter/certificate/stock operations, or compiled binary remains future work. See [`docs/threat-model.md`](docs/threat-model.md) for the full TCB boundary and disclosed residual risks.
2. **Local SQLite WAL & symmetric internal crypto:** `Ed25519ActionCertificate` provides asymmetric Ed25519 verification (`ed25519-dalek` `verify_strict` / Python `cryptography`) for portable action certificates, while `CausalLedger`, `ActionProof`, and `PolicyAnchorChain` internal seals still use symmetric HMAC-SHA256 (hand-rolled `std` SHA-256/HMAC in `tcb-rs/src/crypto.rs`) persisted in local SQLite WAL without an external transparency log or HSM/KMS key storage.
3. **Distributed / cross-boundary lease coalitions:** `LeaseRegistry` blocks unauthenticated Sybil string spoofing via `PrincipalCredential` and (in v0.4) enforces an optional global free-capacity floor (`min_free_share`) across all registered principals in a single registry; distributed multi-node lease coordination and identity-federated coalition controls remain on the roadmap.
4. **No production REST, SQL, or cloud adapters or latency benchmarks yet:** `boundary.py` demonstrates stdio JSON-RPC isolation and `verbound wrap` (`cli.py` + `mcp_proxy.py`) provides a prototype stdio MCP wrapper using the built-in demo policy and requiring `_verbound` metadata on `tools/call`, while production REST, SQL, and cloud IAM adapters, custom policy-file loading in `verbound wrap`, and Rust throughput/latency benchmarks remain on the roadmap.
5. **Budget and policy-lineage keys and configuration:** sliding-window `BudgetPolicy` configuration and capability issuance state are held in memory (sliding-window usage rows, hash-chained/HMAC-sealed irreversible stock usage and chain heads, HMAC-sealed `stock_policy_state` with pinned `trusted_authorities`, Ed25519-signed stock replenishments, and policy anchors persist in SQLite WAL); `BudgetPolicy` cumulative ceilings are evaluated over a sliding window while `IrreversibleStockPolicy` enforces a durable lifetime stock cap for irreversible actions. Internal seals on `CausalLedger`, `PolicyAnchorChain`, `irreversible_usage`, `irreversible_usage_heads`, and `stock_policy_state` use local symmetric HMAC-SHA256 keys (for stock state, derived by default from `CausalLedger`'s `signing_key` or supplied via `stock_seal_key`) rather than asymmetric HSM/KMS-backed signatures. Consequently, an attacker with write access to the SQLite database who also knows the local HMAC seal key can forge a valid usage chain, head, and policy, and an attacker with raw SQLite write access who simultaneously wipes all stock tables (`stock_policy_state`, `irreversible_usage`, `irreversible_usage_heads`, and `stock_replenishments`) can reset local stock state because there is no external transparency-log anchor. The amount stock ceiling counts an action's amount only when the action is in `Policy.amount_actions`. The call ceiling still counts irreversible actions.

---

## License

Released under the MIT License. See [LICENSE](LICENSE).

---

*Verbound — Alexander Scott Lee (pre-incorporation)*
