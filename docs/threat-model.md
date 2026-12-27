# Verbound Threat Model & Trusted Computing Base (v0.6)

**Status:** Threat-model document for the Verbound reference prototype (v0.6).  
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

The table below separates what Lean 4 machine-checks from what remains trusted in v0.6.

| Component | Machine-Checked in Lean 4? | Scope & Assumptions |
|---|---|---|
| `spec-lean/VerboundSpec/DecisionCore.lean` | **Yes** (Lean 4.37.1, 0 `sorry`, 0 custom axioms) | Executable Lean functions `decideCapabilityChain`, `decideActionProof`, `decidePolicyRefinement`, and `decidePolicyLineage`, plus soundness theorems directly over those functions. |
| `spec-lean/VerboundSpec/Core.lean` | **Yes** (Lean 4.37.1, 0 `sorry`, 0 custom axioms) | Abstract specification model of capability attenuation and policy non-relaxation (v0.3). |
| `spec-lean/VerboundSpec/Main.lean` & `Lean.Data.Json` | **No (Trusted)** | JSON parsing, decimal string parsing, and stdin/stdout serialization for `verbound-decide-lean`. |
| `tcb-rs` (`verbound-tcb` Rust binary) | **No (Trusted)** | Running Rust verifier (`verifier.rs`, `json.rs`, `crypto.rs`, `lib.rs`, `main.rs`). Differentially tested against `verbound-decide-lean` on committed Layer 1 parity vectors, adversarial cases, and randomized inputs; testing is evidence, not a formal proof of equivalence. |
| `verbound_kernel` (Python reference kernel & MCP proxy) | **No (Trusted)** | Reference runtime, MCP stdio proxy, provenance authority, and SQLite persistence. Differentially tested on Layer 1 decisions, not formally verified. |
| Cryptographic primitives | **No (Trusted)** | Hand-rolled SHA-256 and HMAC-SHA256 in `tcb-rs/src/crypto.rs`, `ed25519-dalek` (Rust), and Python `hashlib`/`hmac`/`cryptography`. Neither `ed25519-dalek` nor Python `cryptography` is formally verified here. |
| Compilers, runtimes & proof checker | **No (Trusted)** | Lean 4 kernel/compiler/runtime, `rustc`, CPython interpreter. |
| Storage, key management & host OS | **No (Trusted)** | Local SQLite WAL files, in-process/host key storage, OS process isolation, filesystem, and clock. |

**Key boundary statement:** Lean 4 checks the executable Lean decision core (`VerboundSpec.DecisionCore`), **not** the running Rust (`tcb-rs`) or Python (`verbound_kernel`) code.

---

## 4. Adversary Model

| Class | Capabilities | What v0.6 Prototype Enforces | Boundary / Limitation |
|---|---|---|---|
| **A1 — Prompt-injected agent** | Controls untrusted tool outputs and subsequent `tools/call` arguments over stdio. | Untrusted tool outputs are sealed with `UNTRUSTED` provenance; privileged arguments derived from tainted outputs are rejected before reaching upstream tools. | Requires trusted values to be minted by the control plane; `verbound wrap` uses the built-in demo policy and rejects unmodified `tools/call` requests. |
| **A2 — Delegated sub-agent** | Holds an attenuated child capability; attempts to widen actions, resources, recipients, `max_amount`, `expires_at`, or `single_use`, or continue after ancestor revocation. | Capability-chain verification checks MACs, ancestry, attenuation, revocation, expiry, and leaf consumption at proof construction and execution. | Issued/revoked/consumed capability state is currently in-memory in `ProofVerifier`, not persisted across restarts. |
| **A3 — Shared-stdio control-plane attacker** | Sends `verbound/*` control-plane JSON-RPC methods over the agent's stdio channel without the out-of-band `control_token`. | `MCPProxyServer` rejects unauthenticated `verbound/*` requests (`-32003`) and records the rejection in `CausalLedger`. | Assumes `control_token` is kept confidential from the untrusted agent. |
| **A4 — Offline SQLite tamperer (no seal key)** | Modifies, deletes, reorders, or truncates rows in the local SQLite database without possessing the local HMAC seal key. | Detects row modification, mid-chain deletion, reordering, and tail truncation against the sealed head and policy state; fails closed on restart or offline check when `stock_policy` is present and seal key is missing or wrong. | Cannot detect a simultaneous wipe of all four stock tables; cannot prevent offline downgrade if the verifier payload omits both chain fields and `stock_policy` (see Section 5). |
| **A5 — Compromised host / root with seal key** | Has SQLite write access **and** knows the local HMAC-SHA256 seal key. | **Out of scope for v0.6.** | Can forge a valid usage chain, head, and stock policy locally. Detecting A5 requires external anchoring outside the host's unilateral control. External anchoring is omitted from v0.6. |

---

## 5. Disclosed Residual Risks & Known Limits

All residual risks disclosed in v0.5 remain active in v0.6 and are consolidated here:

1. **Local HMAC-SHA256 seals, no external transparency log:** Ledger and stock-policy seals use symmetric local HMAC-SHA256, not asymmetric signatures anchored to an external append-only log. There is no external transparency log and no externally held signed checkpoint in v0.6.
2. **SQLite write access + local seal key enables full local forgery:** An attacker with SQLite write access who knows the local HMAC seal key can forge a consistent `irreversible_usage` chain, `irreversible_usage_heads` head, and `stock_policy_state` policy.
3. **Simultaneous four-table wipe resets local stock state:** Wiping `stock_policy_state`, `irreversible_usage`, `irreversible_usage_heads`, and `stock_replenishments` together resets local stock state without tripping single-table tamper checks.
4. **Offline `verify_stock_ledger` unsealed-payload downgrade:** An offline `verify_stock_ledger` payload that omits both the chain fields and `stock_policy` is still checked under the older unsealed rules for backward compatibility. By contrast, leaving `stock_policy` present while omitting the seal key fails closed.
5. **Lean-versus-implementation gap:** `VerboundSpec/DecisionCore.lean` is machine-checked as Lean 4 code and compiled to `verbound-decide-lean`. Correspondence between Lean and the running Rust (`tcb-rs`) or Python (`verbound_kernel`) code is checked by differential testing, not by a formal proof.
6. **In-memory capability and sliding-window budget state:** While irreversible stock caps and the causal ledger persist in SQLite WAL, `ProofVerifier`'s issued/revoked/consumed capability maps and sliding-window budget counters remain in memory.
7. **`amount_actions` scope:** Policy amount intervals (`[amount_min, amount_max]`) apply only to actions listed in `amount_actions`; actions outside `amount_actions` have unbounded intervals `(-∞, +∞)`.
8. **Single-registry lease floor:** The lease free-capacity floor is enforced within a single local registry/SQLite database and does not coordinate across distributed hosts.
9. **Prototype `verbound wrap` limits:** `verbound wrap` uses the built-in demo policy and rejects unmodified `tools/call` requests that lack `_verbound` metadata. It is a reference prototype wrapper, not drop-in enforcement for arbitrary unmodified MCP clients.
10. **Hand-rolled crypto and custom JSON parser in `tcb-rs`:** `tcb-rs/src/crypto.rs` implements SHA-256 and HMAC-SHA256 in-tree without formal verification, and `tcb-rs/src/json.rs` is a custom parser whose edge cases (such as duplicate-key JSON objects) are outside the Lean proofs.

---

## 6. Explicitly Out of Scope for v0.6

- **External cryptographic anchoring / transparency log:** External append-only logs or signed checkpoints held outside the host's unilateral control (with inclusion and consistency verification) are **out of scope for v0.6**. Neither this threat-model document nor the Lean 4 decision core supplies a transparency log or detects host tampering by an attacker who holds the local seal key. Third-party independent trustworthiness without trusting the host, the SQLite file, or a local HMAC secret is not claimed for v0.6.
- **Formal verification of the running Rust verifier (`tcb-rs`):** Proving the Rust source or binary directly (for example via Verus or Aeneas) is possible later work.
