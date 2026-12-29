# Verbound Threat Model & Trusted Computing Base (ledger comparison change staged for review; version label pending)

**Status:** Threat-model document for the Verbound reference prototype (ledger comparison change staged for review; version label pending; public version v0.11.0).  
This document defines the prototype's trust boundaries, adversary classes, explicit trusted computing base (TCB), and disclosed residual risks. It is a **threat-model document**, not a completed end-to-end security proof, and it is **not** evidence that the prototype is independently trustworthy.

---

## 1. Prior Art & Design Lineage

Verbound builds on established systems-security work rather than claiming a new foundational primitive:

- **Proof-Carrying Code:** George Necula's proof-carrying code (1997), where a small verifier checks an explicit proof object at the execution boundary instead of trusting the producer.
- **Object-Capability Systems:** Dennis & Van Horn (1966), Hardy's *Confused Deputy* (1985), and Mark Miller's *Robust Composition* (2006), where authority is unforgeable, transferable only by attenuation, and checked at use rather than inferred from ambient identity.
- **Agent & Tool-Boundary Security:** Later agent-security work on prompt-injection containment, data-provenance tracking across tool calls, and Model Context Protocol (MCP) tool gateways.

Verbound combines these ideas into a reference prototype for capability-checked, provenance-sealed tool execution with durable local resource caps.

---

## 2. Architecture & Trust Boundaries

```
+-----------------------+       stdio JSON-RPC 2.0        +-----------------------------+
| Untrusted Agent / LLM | ------------------------------> | Verbound MCP Proxy / Kernel |
| (prompt-injected,     |   tools/call + _verbound meta   | - Provenance sealing        |
|  multi-hop worker)    | <------------------------------ | - Capability & proof check  |
+-----------------------+                                 | - Policy lineage & stock    |
                                                          +--------------+--------------+
                                                                         |
                                                +------------------------+------------------------+
                                                |                                                 |
                                                v                                                 v
                                  +---------------------------+                     +---------------------------+
                                  | Upstream MCP Tool Server  |                     | Local SQLite WAL + Keys   |
                                  | (receives only verified   |                     | - Causal ledger (HMAC)    |
                                  |  calls; stripped meta)    |                     | - Stock tables (HMAC)     |
                                  +---------------------------+                     +---------------------------+

Offline / Cross-Check Artifacts:
- tcb-rs (Rust verifier CLI: verbound-tcb) — checks JSON artifacts, HMAC/SHA-256, Ed25519 certs, stock ledgers.
- spec-lean (Compiled Lean 4 decision core: verbound-decide-lean) — checks Layer 1 decision logic given
  boolean cryptographic flags from the trusted crypto boundary.
```

---

## 3. Explicit Trusted Computing Base (TCB)

The table below separates what Verus and Lean 4 machine-check from what remains trusted in v0.7.

| Component | Machine-Checked? | Scope & Assumptions |
|---|---|---|
| `tcb-rs/src/decision_core.rs` (Rust source) | **Yes — Rust source** (Verus `0.2026.12.20.7c69201`, v0.7–v0.9: 86 verified, 0 errors; v0.10.0: 94 verified, 0 errors; v0.11.0: 101 verified, 0 errors; ledger comparison change, staged for review; version label pending: 105 verified, 0 errors; 0 `admit`/`assume`/`external_body`) | Rust source of `decide_capability_chain`, `decide_action_proof`, `decide_policy_refinement`, `decide_policy_lineage`, *(v0.10.0)* `decide_ledger_chain`, and *(v0.11.0)* `prepare_ledger_flags` (with helpers `u16_eq` and `decimal_of_index`; `decide_ledger_from_raw` not added) for panic-freedom, termination, and one-directional acceptance soundness (completeness, functional correctness, and rejection-reason correspondence are not proved). Compiled into `verbound-tcb` and called by `verifier.rs` as its sole Layer 1 acceptance path (for the four Layer 1 procedures, while `verifier.rs` still performs fail-closed rejections on malformed inputs, missing fields, and parse errors) and for ledger chains via `prepare_ledger_flags` followed by `decide_ledger_chain` as the sole ledger acceptance path (while the ledger adapter in `verifier.rs` still performs fail-closed rejections on non-object entries, missing fields, and parse errors). Assumes adapter field extraction is faithful, recomputed hash bytes are the SHA-256 ledger hash, expected signature bytes are the HMAC ledger signature, and lossy `get_str` conversion is whatever that conversion produces. Does **not** verify `verify_ledger_chain`, ledger hashing, HMAC, remaining adapter extraction, the parser, or the compiled binary. |
| `spec-lean/VerboundSpec/DecisionCore.lean` | **Yes — Lean 4** (Lean 4.37.1, 0 `sorry`, 0 custom axioms) | Independent executable Lean functions `decideCapabilityChain`, `decideActionProof`, `decidePolicyRefinement`, and `decidePolicyLineage`, plus soundness theorems directly over those Lean functions. |
| `spec-lean/VerboundSpec/Core.lean` | **Yes** (Lean 4.37.1, 0 `sorry`, 0 custom axioms) | Abstract specification model of capability attenuation and policy non-relaxation (v0.3). |
| `spec-lean/VerboundSpec/Main.lean` & `Lean.Data.Json` | **No (Trusted)** | JSON parsing, decimal string parsing, and stdin/stdout serialization for `verbound-decide-lean`. |
| `tcb-rs` remainder & compiled `verbound-tcb` binary | **No (Trusted)** | The `verifier.rs` adapter (including the remaining ledger adapter in `verify_ledger_chain`: `as_object` test, `seq_string` digit extraction, `get_u16` extraction of `parent_hash` and stored `entry_hash`, lossy `get_str` reads and byte conversion of stored `entry_hash` and `signature`, presence detection for the eleven `LEDGER_BODY_FIELDS`, `ledger_entry_hash`, `ledger_signature`, and error-string formatting from `LedgerReason`) and remaining operations (`verify_ed25519_certificate`, `verify_stock_replenishment`, `verify_stock_ledger`), `json.rs`, `crypto.rs`, `lib.rs`, `main.rs`, and the compiled `verbound-tcb` binary itself. |
| `verbound_kernel` (Python reference kernel & MCP proxy) | **No (Trusted)** | Reference runtime, MCP stdio proxy, provenance authority, and SQLite persistence. Differentially tested on Layer 1 decisions, not formally verified. |
| Cryptographic primitives | **No (Trusted)** | Hand-rolled SHA-256 and HMAC-SHA256 in `tcb-rs/src/crypto.rs`, `ed25519-dalek` (Rust), and Python `hashlib`/`hmac`/`cryptography`. Neither `ed25519-dalek` nor Python `cryptography` is formally verified here. |
| Compilers, linker, runtimes & proof checkers | **No (Trusted)** | `rustc`, LLVM, linker, Verus, Z3, Lean 4 kernel/compiler/runtime, CPython interpreter. |
| Storage, key management & host OS | **No (Trusted)** | Local SQLite WAL files, in-process/host key storage, OS process isolation, filesystem, and clock. |

**Key boundary statement:** Verus checks the **Rust source** of `tcb-rs/src/decision_core.rs` for the four Layer 1 decision functions named above, *(v0.10.0)* `decide_ledger_chain`, and *(v0.11.0)* `prepare_ledger_flags` (with cryptographic validity and adapter-extracted inputs passed in by `verifier.rs`), **not** `verify_ledger_chain` in `verifier.rs`, not ledger hashing or HMAC, not remaining adapter extraction, not the compiled `verbound-tcb` binary, not the rest of `verifier.rs`, not `json.rs` or `crypto.rs`, and not the Python `verbound_kernel`. Source and binary are distinct claims. Lean 4 independently checks `VerboundSpec.DecisionCore` as Lean.

---

## 4. Adversary Model

| Class | Capabilities | What v0.7 Prototype Enforces | Boundary / Limitation |
|---|---|---|---|
| **A1 — Prompt-injected agent** | Controls untrusted tool outputs and subsequent `tools/call` arguments over stdio. | Untrusted tool outputs are sealed with `UNTRUSTED` provenance; privileged arguments derived from tainted outputs are rejected before reaching upstream tools. | Requires trusted values to be minted by the control plane; `verbound wrap` uses the built-in demo policy and rejects unmodified `tools/call` requests. |
| **A2 — Delegated sub-agent** | Holds an attenuated child capability; attempts to widen actions, resources, recipients, `max_amount`, `expires_at`, or `single_use`, or continue after ancestor revocation. | Capability-chain verification checks MACs, ancestry, attenuation, revocation, expiry, and leaf consumption at proof construction and execution. | Issued/revoked/consumed capability state is currently in-memory in `ProofVerifier`, not persisted across restarts. |
| **A3 — Shared-stdio control-plane attacker** | Sends `verbound/*` control-plane JSON-RPC methods over the agent's stdio channel without the out-of-band `control_token`. | `MCPProxyServer` rejects unauthenticated `verbound/*` requests (`-32003`) and records the rejection in `CausalLedger`. | Assumes `control_token` is kept confidential from the untrusted agent. |
| **A4 — Offline SQLite tamperer (no seal key)** | Modifies, deletes, reorders, or truncates rows in the local SQLite database without possessing the local HMAC seal key. | Detects row modification, mid-chain deletion, reordering, and tail truncation against the sealed head and policy state; fails closed on restart or offline check when `stock_policy` is present and seal key is missing or wrong. | Cannot detect a simultaneous wipe of all four stock tables; cannot prevent offline downgrade if the verifier payload omits both chain fields and `stock_policy` (see Section 5). |
| **A5 — Compromised host / root with seal key** | Has SQLite write access **and** knows the local HMAC-SHA256 seal key. | **Out of scope for v0.7.** | Can forge a valid usage chain, head, and stock policy locally. Detecting A5 requires external anchoring outside the host's unilateral control. External anchoring is omitted from v0.7. |

---

## 5. Disclosed Residual Risks & Known Limits

All residual risks disclosed in v0.5/v0.6 remain active in v0.7 and are consolidated here (a Verus check of `decision_core.rs` does not supply independent trustworthiness, a transparency log, or realistic enforcement):

1. **Local HMAC-SHA256 seals, no external transparency log:** Ledger and stock-policy seals use symmetric local HMAC-SHA256, not asymmetric signatures anchored to an external append-only log. There is no external transparency log and no externally held signed checkpoint in v0.7.
2. **SQLite write access + local seal key enables full local forgery:** An attacker with SQLite write access who knows the local HMAC seal key can forge a consistent `irreversible_usage` chain, `irreversible_usage_heads` head, and `stock_policy_state` policy.
3. **Simultaneous four-table wipe resets local stock state:** Wiping `stock_policy_state`, `irreversible_usage`, `irreversible_usage_heads`, and `stock_replenishments` together resets local stock state without tripping single-table tamper checks.
4. **Offline `verify_stock_ledger` unsealed-payload downgrade:** An offline `verify_stock_ledger` payload that omits both the chain fields and `stock_policy` is still checked under the older unsealed rules for backward compatibility. By contrast, leaving `stock_policy` present while omitting the seal key fails closed.
5. **Residual implementation & binary gap:** While Verus checks the Rust source of `tcb-rs/src/decision_core.rs` (four Layer 1 decision functions, `decide_ledger_chain` in v0.10.0, and `prepare_ledger_flags` in v0.11.0), the `verifier.rs` adapter (including the remaining ledger adapter in `verify_ledger_chain`), remaining `verifier.rs` operations (`verify_ed25519_certificate`, `verify_stock_replenishment`, `verify_stock_ledger`), `json.rs`, `crypto.rs`, `ed25519-dalek`, `main.rs`, `lib.rs`, the compiled `verbound-tcb` binary (`rustc`/LLVM/linker), Verus/Z3/`vstd`, and Python `verbound_kernel` and Python `cryptography` remain outside the proof. Cryptographic validity and typed JSON field extraction are supplied to `decision_core.rs` by `verifier.rs`, so checking `prepare_ledger_flags` and the decision functions does not prove `verify_ledger_chain`, faithful JSON extraction, ledger hashing, HMAC, MAC, SHA-256, or Ed25519 computations, and does not make the lossy `get_str` reads of stored `entry_hash` or `signature` lossless. *(Comparison timing, v0.11.0 and the ledger comparison change (staged for review; version label pending): In v0.11.0, the stored `entry_hash` and HMAC signature comparisons in `prepare_ledger_flags` used `bytes_eq`, which returns on the first differing byte. In v0.10.0, those comparisons used `verifier.rs` `mac_eq`, which calls `crypto::ct_eq` and does not return early on equal-length slices. The ledger comparison change (staged for review; version label pending) restores a source comparison with no early return on equal-length slices for those two ledger comparisons. In source, the stored `entry_hash` and HMAC signature comparisons in `prepare_ledger_flags` no longer return early on equal-length slices, as v0.10.0's `ct_eq` also did not return early on equal-length slices. Acceptance outputs, error strings, and error order are a separate question from timing. The absence of a data-dependent early return is a source-level property visible in the code, not a Verus-proved property. This is not a proof of constant-time behavior: rustc/LLVM may still introduce data-dependent timing, and the timing of the compiled binary is not checked. A length mismatch still returns early (as `ct_eq` always did), and that early return is observable; the length of a stored value is set by whoever wrote the entry. The comparison still runs on bytes the adapter obtained through the lossy `get_str` conversion. Adapter paths for missing, non-string, or non-object fields and lossy `get_str` reads may differ in timing (not measured) and remain outside the Verus check. In the ledger comparison change (staged for review; version label pending), Verus checks the new helper `bytes_eq_no_early_exit` for panic-freedom, termination, and that it returns true exactly when the bytes are equal, plus the existing properties of `decision_core.rs` (105 verified, 0 errors). This is a comparison change, not a security or vulnerability fix, not a proof of `verify_ledger_chain`, ledger hashing, HMAC, the parser, the adapter, or the binary. The stored reads remain lossy `get_str` reads (not a reproduced false acceptance). The compiled verbound-tcb is not a verified binary. The Python kernel was not changed. Tests and differential agreement are testing, not formal verification. The `verifier.rs` adapter (including the remaining ledger adapter), `verify_ed25519_certificate`, `verify_stock_replenishment`, `verify_stock_ledger`, `json.rs`, hand-rolled SHA-256 and HMAC in `crypto.rs`, `ed25519-dalek`, `main.rs`, `lib.rs`, Python `verbound_kernel` and Python `cryptography`, `rustc`, LLVM, linker, Verus, Z3, `vstd`, key storage, SQLite WAL, and the host OS remain trusted.)*
6. **In-memory capability and sliding-window budget state:** While irreversible stock caps and the causal ledger persist in SQLite WAL, `ProofVerifier`'s issued/revoked/consumed capability maps and sliding-window budget counters remain in memory.
7. **`amount_actions` scope:** Policy amount intervals (`[amount_min, amount_max]`) apply only to actions listed in `amount_actions`; actions outside `amount_actions` have unbounded intervals `(-∞, +∞)`.
8. **Single-registry lease floor:** The lease free-capacity floor is enforced within a single local registry/SQLite database and does not coordinate across distributed hosts.
9. **Prototype `verbound wrap` limits:** `verbound wrap` uses the built-in demo policy and rejects unmodified `tools/call` requests that lack `_verbound` metadata. It is a reference prototype wrapper, not drop-in enforcement for arbitrary unmodified MCP clients.
10. **Hand-rolled crypto and custom JSON parser in `tcb-rs`:** `tcb-rs/src/crypto.rs` implements SHA-256 and HMAC-SHA256 in-tree without formal verification, and `tcb-rs/src/json.rs` is a custom parser whose edge cases (such as duplicate-key JSON objects) are outside the Lean and Verus proofs. *(v0.8: on the identity paths this change updates, the Rust adapter keeps exact UTF-16 code units and passes UTF-16LE identity bytes into `decision_core.rs` as a correctness fix. The certificate checks of `proof_digest`, `policy_root_digest`, and `policy_digest` still go through lossy `get_str`, and the stock seal message is still built from a lossy scope string, while the scope equality checks use UTF-16 code units; this is not formal verification of `json.rs`, `verifier.rs`, `main.rs`, string identity, or the compiled binary.)* *(v0.9: as a correctness fix in the Rust stock verifier—not a proof—`verify_stock_ledger` now rejects any sealed stock `scope` containing an unpaired UTF-16 surrogate before `stock_policy_seal`, `usage_head_seal`, and `usage_row_seal` use the lossy `str_from_u16` scope string. Surrogate scopes are rejected rather than bound losslessly; for valid Unicode scopes, the `str_from_u16` seal message, canonical JSON, and HMAC computation remain unchanged. The certificate checks of `proof_digest`, `policy_root_digest`, and `policy_digest` still go through lossy `get_str` and are not a reproduced false acceptance. Ledger stored `entry_hash` and signature reads still go through `get_str` and were not a reproduced false acceptance. `decision_core.rs` and the bytes passed into it did not change; the existing Verus source check does not cover this adapter fix. The Python kernel was not changed.)*

---

## 6. Explicitly Out of Scope for v0.7

- **External cryptographic anchoring / transparency log:** External append-only logs or signed checkpoints held outside the host's unilateral control (with inclusion and consistency verification) are **out of scope for v0.7**. Neither this threat-model document, the Verus check of `tcb-rs/src/decision_core.rs`, nor the Lean 4 decision core supplies a transparency log or detects host tampering by an attacker who holds the local seal key. Third-party independent trustworthiness without trusting the host, the SQLite file, or a local HMAC secret is not claimed for v0.7.
- **End-to-end verification of `verbound-tcb` or the compiled binary:** Proving `json.rs`, `crypto.rs`, `ed25519-dalek`, the `verifier.rs` adapter and ledger/certificate/stock operations, the compiled binary (`rustc`/LLVM/linker), or the Python kernel remains out of scope for v0.7.
