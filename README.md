# Verbound — Proof-Carrying Agent Kernel (PCAK)

**Author:** Alexander Scott Lee  
**Status:** Hardened Python reference prototype (pre-incorporation, zero external dependencies)

A standalone, zero-dependency Python 3 reference implementation of the **Verbound Proof-Carrying Agent Kernel (PCAK)**. It models **Layer 1** (sealed provenance and constructive capability-checked execution witnesses), **Layer 2** (durable causal auditability, classified effect/saga rollback, authenticated resource leases, and exact unbounded policy equivalence), **Oracle Layer 3** (symbolic monotonic policy refinement), and an **out-of-process stdio JSON-RPC boundary** demonstrating OS-level secret isolation.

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
| **Budgets & Adapters** | Per-call policy and capability bounds; no external protocol adapters yet | Stdio JSON-RPC reference runner | Cumulative/rate-limited budgets; MCP, REST, SQL, and cloud adapters |

---

## Quickstart

Requires **Python 3.10+** with **zero external dependencies** (standard library only).

```bash
# Run the full 65-test suite (strict zero-warning mode)
python3 -W error::ResourceWarning -m unittest

# Run the 3-way security & invariant benchmark
python3 -m verbound_kernel.benchmark

# Start the out-of-process stdio JSON-RPC kernel boundary server
python3 -m verbound_kernel.boundary
```

Verified results on this repository:
- **Unit tests:** `65/65 OK` in ~`0.11s` (zero `ResourceWarning`s), including a 16-thread TOCTOU double-spend race test, SQLite WAL persistence/tamper tests, saga/irreversible-gate tests, Sybil lease tests, symbolic unbounded counterexample tests, and a real subprocess stdio IPC test.
- **Benchmark:** `8/8 PASS` in ~`10 ms`.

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
- `verbound_kernel/causal.py` — SQLite WAL + HMAC `CausalLedger` (I-1), `EffectClass` + compensating saga `TransactionalEngine` (I-2), authenticated/wired `LeaseRegistry` (I-3), exact symbolic unbounded `verify_policy_equivalence` (I-4) & `verify_monotonic_refinement` (Layer 3), and thread-safe `VerboundKernel`.
- `verbound_kernel/boundary.py` — Out-of-process newline-delimited JSON-RPC over stdio server (`BoundaryServer`) and client (`BoundaryClient`).
- `verbound_kernel/baseline_gateway.py` — `KeywordBlocklistGateway` and `StaticPolicyGateway`.
- `verbound_kernel/benchmark.py` — 8-scenario 3-way benchmark runner.
- `verbound_kernel/test_kernel.py` — 65-test unit, concurrency, persistence, symbolic-proof, and subprocess IPC test suite.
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

## Known Remaining Prototype Gaps (Read Before Evaluating)

Even after hardening the Python reference and adding the stdio IPC boundary, this repository is **not yet the production Rust kernel**. Remaining gaps are documented explicitly:

1. **Not a machine-checked formal verifier:** `ActionProof` is a deterministic runtime policy witness, and the symbolic I-4 / Layer 3 solver covers Verbound's typed policy algebra, not a Lean 4 / Verus proof of the verifier binary itself.
2. **Per-call limits only (split-call bypass):** `amount_max` is enforced per call, not as a cumulative or rate-limited sliding-window budget across multiple calls.
3. **Local SQLite WAL without external anchoring:** `CausalLedger` signs every row with HMAC-SHA256 and persists via SQLite WAL, but does not yet anchor checkpoints to an external transparency log or HSM-backed Ed25519 root.
4. **Coalition collusion on I-3:** `LeaseRegistry` blocks unauthenticated Sybil string spoofing via `PrincipalCredential`, but two legitimately registered principals coordinating out-of-band can still jointly hold capacity up to the sum of their individual shares.
5. **No production protocol adapters or microsecond latency benchmarks yet:** `boundary.py` demonstrates stdio JSON-RPC isolation, but production MCP, REST, SQL, and cloud IAM adapters and Rust throughput/latency benchmarks are on the roadmap.

---

## License

Released under the MIT License. See [LICENSE](LICENSE).

---

*Verbound — Alexander Scott Lee (pre-incorporation)*
