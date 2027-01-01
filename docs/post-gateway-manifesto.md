# Beyond Runtime AI Guardrails: Why Agent Governance Moves to the Execution Boundary

**By Alexander Scott Lee**  
**Verbound (pre-incorporation)**  
*December 2026*

---

Most enterprise agent deployments today rely on a familiar security pattern: wrap a tool-calling model in an external proxy, inspect its inputs and outputs with regex rules or an LLM judge, block suspicious calls, and ship to production.

That pattern is useful as defense-in-depth, and it will remain part of monitoring and content filtering. As the *primary* authority boundary for autonomous agents touching money, production infrastructure, IAM, or regulated data, however, post-hoc runtime filtering has structural limits that worsen as models gain autonomy and workflows grow longer.

Systems security encountered an analogous inflection point decades ago. We did not eliminate memory-safety failures solely by placing regex firewalls in front of `strcpy`; we moved core invariants into type systems, compilers, memory-safe runtimes, and capability-based kernels.

Agent governance faces the same architectural shift: moving hard safety invariants from probabilistic text inspection outside the runtime to deterministic **proof-carrying execution checks** at the execution boundary.

---

## I. Structural Limits of Post-Hoc Wrappers and Request-Level Gateways

External runtime guardrails—and even stateless request-level policy gateways—face five well-documented engineering failure modes when used as the sole enforcement layer for autonomous agents:

### 1. In-Band Control and Data
A large language model has no hardware-enforced separation between instructions and untrusted data. System prompts, user requests, retrieved documents, tool outputs, and database rows share the same token context. Prompt injection is therefore a structural property of in-band natural-language parsing, not a one-off bug. Placing a second neural network in front of the first to classify attacks adds a useful heuristic signal, but it remains probabilistic against adaptive inputs.

### 2. Compounding Failure Over Long Trajectories
Production agents rarely execute a single isolated tool call; they run multi-step trajectories across codebases, cloud APIs, and internal records. Under a simple illustrative independent-failure model, even a guardrail with 99.9% per-step reliability yields:

$$0.999^{1000} \approx 36.8\%$$

chance of an error-free 1,000-step run. Real-world failures are correlated rather than strictly independent, which often makes adversarial trajectories even harder to bound with per-step classifiers alone.

### 3. Provenance Laundering Past Static Allowlists
Even a strong static policy gateway (OPA or Cedar checking schemas, allowlists, and numeric ceilings) inspects only the surface values of a single request. If an untrusted email or web page steers an agent to transfer funds to an *allowlisted* escrow account—or overwrites a privileged `config` record with an untrusted string after a Base64 roundtrip—every static schema and allowlist check passes. Without cryptographic data provenance carried across tool boundaries, the gateway cannot distinguish principal intent from injected data.

### 4. TOCTOU State Drift, Concurrency, and Ambient Authority
When a gateway inspects a proposed call before execution, the underlying world state can change between inspection and commit (time-of-check to time-of-use), or concurrent workers can race to double-spend a single authorization. Worse, agents frequently hold broad, ambient OAuth or IAM credentials—creating classic confused-deputy exposure whenever untrusted data steers an authorized tool call.

### 5. Unclassified Side Effects and Silent Irreversibility
Request-level gateways treat a read, a reversible ledger entry, and an irreversible external wire transfer as the same boolean admit/deny decision. When step 4 of a 5-step workflow fails, operators have no deterministic compensating saga—and no hard gate distinguishing reversible mutations from irreversible external commitments.

**The engineering conclusion:** Content filters and static request gateways remain valuable defense-in-depth, but hard blast-radius invariants—provenance, state-root freshness, multi-hop capability attenuation, concurrency safety, and side-effect reversibility—belong at a deterministic execution boundary.

---

## II. Prior Art & Systems Lineage

Verbound does not claim to invent proof-carrying execution or capability security from scratch. Verbound's architecture builds directly on established systems security and recent agent-security research:

- **Proof-Carrying Code (PCC)** (Necula, 1997): untrusted producers generate candidate actions alongside compact, machine-checkable witnesses verified by a small trusted computing base (TCB).
- **Object-Capability (ocap) Security & Verified Microkernels** (Dennis & Van Horn; seL4): replacing ambient credentials with scoped, unforgeable, attenuate-only capabilities.
- **Information Flow Control (IFC) & Static Policy Engines** (OPA, AWS Cedar): separating data-flow taint tracking from declarative policy evaluation.
- **CaMeL (*Defeating Prompt Injections by Design*)** (Debenedetti et al., Google DeepMind / ETH Zurich, 2025 — [arXiv:2503.18813](https://arxiv.org/abs/2503.18813)): separating control and data flows with explicit provenance and capability enforcement for LLM agents.
- **Design Patterns for Securing LLM Agents against Prompt Injections** (Beurer-Kellner et al., 2025 — [arXiv:2506.08837](https://arxiv.org/abs/2506.08837)): cataloguing structural patterns that constrain agent capabilities by construction.
- Zexun Wang, "Proof-Carrying Agent Actions: Model-Agnostic Runtime Governance for Heterogeneous Agent Systems", arXiv:2606.04104 (2026) — https://arxiv.org/abs/2606.04104: runtime-neutral governance centered on portable action certificates across heterogeneous agent runtimes.
- Kadyrbek, N. & Mansurova, M., "Proof carrying agent actions enable verifiable licensing of language model tool use", Scientific Reports (2026), doi:10.1038/s41598-026-74900-x — https://doi.org/10.1038/s41598-026-74900-x: planner-independent checking of typed Action Certificates bound to tool invocations before execution.
- Previous single citation (corrected in v0.14.0): **Proof-Carrying Agent Actions** (*Nature Scientific Reports*, 2026 — [arXiv:2606.04104](https://arxiv.org/abs/2606.04104)): applying proof-carrying verification directly at the agent action boundary. It conflated these two works into a single entry.

Verbound's goal is to synthesize this lineage into an open-source reference-prototype execution kernel (corrected in v0.14.0 from "production-grade"; this repository is a research prototype, not ready for operational deployment) that pairs **single-agent capability and provenance checks (Layer 1)** with **multi-agent causal accountability, effect-classified rollback, and Python-based policy comparison (Layer 3 refinement)**.

---

## III. Layer 1: Proof-Carrying Agency

Layer 1 reframes an executable agent action from a raw JSON tool call to a **witnessed transition**. Conceptually:

$$a : \Sigma(s : S).\,\Pi(h : \text{Hist}(s)).\,\{ b : \text{Act}(s, h) \mid \Phi(s, h, b) \}$$

In concrete systems terms:

- $s : S$ is a committed snapshot (state root or version) of the relevant world state.
- $h : \text{Hist}(s)$ is the provenance-tracked execution history leading to $s$.
- $b : \text{Act}(s, h)$ is a proposed concrete side effect (database write, transfer, deployment, IAM mutation).
- $\Phi(s, h, b)$ is the deterministic policy predicate defining admissible transitions.
- An executable action is a pair $(b, \pi)$, where $\pi$ is a machine-checkable witness showing $\Phi(s, h, b)$ holds for state $s$ and history $h$.

### Core Engineering Properties

1. **The LLM as an Untrusted Planner, Not an Authority.**  
   Design goal at the checked boundary: the model proposes plans and candidate actions without holding boundary credentials (the threat model does not establish that arbitrary models hold no credentials outside the wrapper).
2. **A Small, Isolated Verification Kernel (TCB).**  
   A deterministic verifier (modeled in Python with an out-of-process stdio JSON-RPC boundary, alongside a Rust Layer 1 verifier whose `decision_core.rs` source is partially checked by Verus; HSM-backed keys remain planned) evaluates witnesses before any actuator fires—no LLM judge in the critical path.
3. **Scoped, Immutable, Single-Use Capabilities.**  
   Through the reference kernel boundary, actuators receive immutable capabilities (which may be single-use or multi-use when issued with `single_use=False`) scoped to actions, resources, recipients, and amount bounds, with attenuate-only delegation checked across the ancestor chain; actions outside the wrapper are not covered.
4. **Atomic State-Bound Execution Against TOCTOU.**  
   Witnesses commit to state root $s$ and ledger head $h$. For executions routed through the single-process reference kernel, verification, execution, state-version advancement, and single-use consumption execute under the kernel lock so stale proofs and concurrent in-process double-spend races fail closed (no claim is made for distributed execution).
5. **Cryptographically Authenticated Data Provenance.**  
   Ingress boundaries mint HMAC-authenticated provenance tags distinguishing principal-authorized inputs from untrusted external data. Unwrapping and re-wrapping a value without the boundary's secret fails verification. Policies enforce trusted provenance per action (including privileged write payloads such as `write_record.value`).
6. **Cumulative & Rate-Bounded Budgets.**  
   Policies extend per-call bounds with sliding-window cumulative and rate-limited budgets, recorded in the SQLite WAL ledger in the v0.2 prototype, so split-call sequences routed through the kernel are metered against spend or call caps (subject to the disclosed local-SQLite and restart-persistence boundaries). Distributed budget coordination remains on the production roadmap.

---

## IV. Layer 2: Multi-Agent Causal Conservation Laws

Single-agent enforcement is necessary, not sufficient. When enterprises deploy hundreds or thousands of autonomous agents across shared databases, financial workflows, and operational channels, locally compliant actions can compose into fleet-level failures: runaway feedback loops, resource monopolization, irreversible side effects, and loss of causal attribution.

Layer 2 defines four fleet-level invariants enforced at the kernel boundary:

### I-1: Counterfactual Auditability
Every transition committed through the reference kernel records structured causal lineage—proof digest, parent hash, before/after state roots, and counterfactual diff—in durable, hash-chained, HMAC-signed storage (SQLite WAL in the Python reference; externally anchored Ed25519 transparency logs in the Rust production target).

### I-2: Reversible Boundary Permeability
Every registered tool handler declares an explicit `EffectClass`:
- **`READ_ONLY`**: no mutation, no rollback required.
- **`COMPENSATABLE`**: must register a deterministic compensating saga handler; rollback executes compensations in reverse order, advances the state version to prevent ABA root reuse, and logs every compensation step.
- **`IRREVERSIBLE`**: requires a distinct second-principal `ApprovalToken` bound to the exact `(action, args_digest, state_root)`, and explicitly refuses silent rollback once committed.

### I-3: Non-Monopolizable Option-Space
Shared-resource leases are finite, capacity-bounded, and bound to kernel-authenticated `PrincipalCredential`s (preventing unauthenticated Sybil string spoofing for kernel-mediated identifiers), wired directly into `execute()` so mutations mediated by the reference kernel require an active lease. (Multi-principal coalition collusion remains an explicit roadmap item.)

### I-4: Compression Invariance & Layer 3 Monotonic Refinement
When Agent A summarizes or delegates a policy to Agent B, lossy compression can silently widen bounds or strip provenance checks. Rather than relying on finite-list sampling, Verbound's reference kernel includes a pure-Python decision procedure, not machine-checked, that compares the abstract points admitted by two policies under `Policy.admits_point`. It reports equivalence (I-4) by checking inclusion in both directions, and reports refinement (Layer 3) by checking one direction. When it reports that inclusion fails, it returns a counterexample point, which it rechecks. Previously described as proving exact equivalence and refinement (corrected in v0.15.0).

---

## V. Long-Horizon Research Context (Layers 3–6)

Layers 1 and 2 are scoped as standalone execution-boundary mechanisms in this research prototype, independent of the longer-term theoretical program below.

Separately, Layers 1 and 2 are informed by a longer-term theoretical research program (**Oracle Governance Theory**, Layers 3–6) exploring what breaks if autonomous systems scale beyond fixed software substrates:

- **Layer 3 (Substrate-Level Constraint Surfaces):** ensuring delegated or refined constraint surfaces remain monotonically non-widening (theory; the reference kernel only compares abstract `Policy.admits_point` sets with a Python decision procedure that is not machine-checked).
- **Layer 4 (Reflexive Authorship):** preventing subtle preference capture where compliant systems narrow human decision freedom.
- **Layer 5 (Inter-Kernel Interoperability):** formal coordination across heterogeneous governance kernels without unilateral takeover.
- **Layer 6 (Conservation of Distinction):** avoiding degenerate "vacuous safety" where constraints are satisfied only by freezing useful action.

We keep this long-horizon theory explicitly separated from Verbound's commercial engineering roadmap so enterprise evaluations stay grounded strictly in verifiable software.

---

## VI. What Exists Today vs. What Verbound Is Building Next

Ideas without runnable code are easy to dismiss, and prototypes misrepresented as production systems deserve to be dismissed. Here is the exact line between what is live in the repository today and what Verbound is building next:

### Live Today: Hardened Python Reference Prototype + Out-of-Process IPC Boundary + v0.2–v0.15.0 Capabilities (corrected in v0.15.0)
The open-source repository (`proof-carrying-agent-kernel`, with Python 3 stdlib-only v0.2 core modules, a Rust Layer 1 verifier that is `std`-only for v0.2 checks and adds `ed25519-dalek` for Ed25519 certificates and signed stock replenishments, and in v0.7 uses `vstd` for the `decision_core.rs` module, in addition to `ed25519-dalek`, alongside Python `cryptography`, 128 passing Python unit tests (corrected in v0.15.0) with zero warnings, 41 Rust library unit tests (corrected in v0.15.0) + 86 cross-language parity vectors, a machine-checked Lean 4 core specification, and 8/8 3-way benchmark scenarios) implements:
- Boundary-owned `ProvenanceAuthority` with HMAC-authenticated frozen `TrackedValue`s (rejecting unwrapped/forged provenance) and per-action privileged-argument checks (`write_record.value`);
- Immutable `CapabilityToken`s and `ActionProof`s with full attenuate-only ancestry walks (including `max_amount` and expiry) and `RLock`-atomic execution preventing concurrent TOCTOU double-spend;
- Durable SQLite WAL + SHA-256 + HMAC-SHA256 `CausalLedger` (I-1) with tamper, deletion, and key-mismatch detection;
- Explicit `EffectClass` (`READ_ONLY`, `COMPENSATABLE` saga rollback, `IRREVERSIBLE` dual-principal approval gate + refusal of silent rollback) (I-2);
- Authenticated `PrincipalCredential`-bound `LeaseRegistry` wired into `execute()` (I-3);
- Pure-Python decision procedure for I-4 equivalence and Layer 3 refinement of abstract `Policy.admits_point` sets, with counterexample witnesses; not machine-checked (corrected in v0.15.0);
- An out-of-process stdio JSON-RPC boundary (`verbound_kernel.boundary`) demonstrating real OS process isolation;
- An honest 3-way benchmark comparing `KeywordBlocklistGateway`, `StaticPolicyGateway` (OPA/Cedar-style), and `VerboundKernel`;
- v0.2: cumulative and sliding-window rate-limited budgets per principal and per capability lineage, recorded in SQLite WAL and enforced inside `execute()`;
- v0.2: cryptographic policy lineage (`PolicyAnchorChain`), with hash-chained, HMAC-signed policy anchors rooted at `Policy_0`, Python decision-procedure non-relaxation checks (not machine-checked), and fail-closed verification of the persisted lineage on restart;
- v0.2: a reference stdio JSON-RPC 2.0 MCP proxy (`verbound_kernel/mcp_proxy.py`) wrapping a prototype subprocess MCP server, with operator control-token gating of `verbound/*` control-plane RPCs;
- v0.2: a `std`-only Rust Layer 1 verifier core (`tcb-rs/`) cross-checked against the Python reference through 41 committed parity vectors;
- v0.3: portable Ed25519 action certificates (`verbound_kernel/certificates.py` using `cryptography`, verified in `tcb-rs` using `ed25519-dalek`, with 17 committed parity vectors), a machine-checked Lean 4 specification of Layer 1 capability attenuation and I-4 policy-lineage non-relaxation (`spec-lean/`, omitting `single_use` and privileged-argument refinement; the Lean model does not check the Python solver), and a prototype `verbound wrap` / `verbound verify-cert` CLI (`verbound_kernel/cli.py`, using the built-in demo policy and requiring `_verbound` metadata);
- v0.4: a durable lifetime stock cap for `EffectClass.IRREVERSIBLE` actions (`verbound_kernel/stock_budget.py`, persisted in SQLite WAL, immune to sliding-window rollover, replenished only via hash-chained Ed25519-signed human-authority records verified in both Python and `tcb-rs` with 16 committed parity vectors), an optional global free-capacity floor (`min_free_share`) in `LeaseRegistry` blocking joint capacity enclosure across registered principals, and a 13-test cross-check regression suite (`verbound_kernel/test_v04.py`).
- v0.5: a tamper-evident irreversible usage ledger (SHA-256 hash-chained and locally HMAC-SHA256-sealed `irreversible_usage` rows anchored by a sealed per-scope `irreversible_usage_heads` count/head record, verified in both Python and `tcb-rs` across 28 committed stock parity vectors; an offline `verify_stock_ledger` payload that omits the chain flag, sealed head, seal key, `stock_policy`, and chained usage fields is still checked under the v0.4 unsealed rules; if `stock_policy` remains and the seal key is omitted, verification fails closed), persisted HMAC-sealed `stock_policy_state` and pinned `trusted_authorities` with fail-closed restart enforcement when any stock state exists, and a 14-test regression suite (`verbound_kernel/test_v05.py`, bringing the Python suite to 116 tests and Rust library tests to 27).
- v0.6: an executable Lean 4 Layer 1 decision core (`spec-lean/VerboundSpec/DecisionCore.lean`, compiled to `verbound-decide-lean`) with soundness theorems about the executable Lean functions (zero `sorry`, zero custom axioms). Lean 4 checks the Lean decision core, not the running Rust (`tcb-rs`) or Python (`verbound_kernel`) code. Differential agreement with Rust and Python across 151 Layer 1 cases is testing, not a formal equivalence proof. A threat-model document (`docs/threat-model.md`) records trust boundaries, adversary classes, and residual v0.5 risks; it is a threat model, not a completed security proof or evidence of independent trustworthiness. Five stdio MCP attack traces (`examples/mcp_attack_traces.py`) and rough local overhead measurements (`examples/bench_overhead.py`) are prototype traces and measurements, not realistic enforcement, drop-in use, or a production boundary. These additions bring the Python suite to 121 tests.
- v0.7: a Verus-checked Rust source module `tcb-rs/src/decision_core.rs` with the four Layer 1 decision functions `decide_capability_chain`, `decide_action_proof`, `decide_policy_refinement`, and `decide_policy_lineage`, checked with Verus `0.2026.12.20.7c69201` (86 verified, 0 errors) for panic-freedom, termination, and one-directional acceptance soundness (empty reasons or `None` implies the specification holds; completeness and rejection-reason correspondence are not proved). `decision_core.rs` is called by `verifier.rs` as its sole Layer 1 acceptance path; the `verifier.rs` adapter still performs fail-closed rejections on malformed inputs, missing fields, and parse errors. Verus checks that Rust source only, not the compiled `verbound-tcb` binary, not cryptographic computation, and not the Python kernel.
- v0.8: a correctness fix in the Rust adapter, not a proof. On the identity paths this change updates, the Rust adapter keeps exact UTF-16 code units and passes UTF-16LE identity bytes into `decision_core.rs` instead of lossy UTF-8 from `String::from_utf16_lossy`. The certificate checks of `proof_digest`, `policy_root_digest`, and `policy_digest` still go through lossy `get_str`. The stock seal message is still built from a lossy scope string, while the scope equality checks use UTF-16 code units. Human-readable error messages continue to render lossy display strings. Because the bytes passed into `decision_core.rs` changed from UTF-8 to UTF-16LE, Verus was re-run on `tcb-rs/src/decision_core.rs` (86 verified, 0 errors); that re-run is a source check of `decision_core.rs` only, and does not verify the adapter, the parser, string identity, or the compiled `verbound-tcb` binary. The Python kernel was not changed.
- v0.9: a correctness fix in the Rust stock verifier, not a proof. In `verify_stock_ledger`, a sealed stock `scope` that contains an unpaired UTF-16 surrogate is rejected before `stock_policy_seal`, `usage_head_seal`, and `usage_row_seal` use the lossy `str_from_u16` scope string. Surrogate scopes are rejected rather than bound losslessly. For scopes that are valid Unicode, the lossy `str_from_u16` seal message, canonical JSON, and HMAC computation remain unchanged. The certificate checks of `proof_digest`, `policy_root_digest`, and `policy_digest` still go through lossy `get_str`, and those comparisons were not a reproduced false acceptance. Ledger stored `entry_hash` and signature reads still go through `get_str`, and those reads were not a reproduced false acceptance. Human-readable error messages continue to render lossy display strings. `decision_core.rs` and the bytes passed into it did not change; the existing Verus source check does not cover this adapter fix. The Python kernel was not changed.
- v0.10: factors the ledger-chain decision into `tcb-rs/src/decision_core.rs` as `decide_ledger_chain`, and Verus checks that Rust source together with the four Layer 1 decision functions (94 verified, 0 errors) for panic-freedom, termination, and one-directional acceptance soundness. `verify_ledger_chain` computes adapter flags and calls `decide_ledger_chain`. `decide_ledger_chain` is the sole ledger acceptance path, while the ledger adapter in `verifier.rs` still performs fail-closed rejections on non-object entries, missing fields, and parse errors. *(Corrected in v0.12.0: the ledger adapter in `verifier.rs` performed no independent ledger rejections; non-object and missing-field rejections were emitted by `decide_ledger_chain`, while `main.rs` (`handle`, `arr`, `key_from`) and `json.rs` (`parse`) rejected request-level and parse errors.)* This is Verus-checked Rust source only. It does not prove `verify_ledger_chain` in `verifier.rs`, ledger hashing, HMAC, the adapter, the parser, or the compiled `verbound-tcb` binary. Ledger stored `entry_hash` and signature reads still go through lossy `get_str`, and those reads were not a reproduced false acceptance. The Python kernel was not changed.
- v0.11: adds `prepare_ledger_flags` to `tcb-rs/src/decision_core.rs`, and Verus checks that Rust source together with the five decision functions (101 verified, 0 errors) for panic-freedom, termination, and one-directional acceptance soundness. `verify_ledger_chain` extracts typed fields from already-parsed JSON, calls `prepare_ledger_flags`, and then calls `decide_ledger_chain`. The `as_object` test, JSON parsing, typed field extraction, ledger hashing, and HMAC computation stay in the `verifier.rs` ledger adapter. This is Verus-checked Rust source only. It does not prove `verify_ledger_chain` in `verifier.rs`, ledger hashing, HMAC, the parser, remaining adapter extraction, or the compiled `verbound-tcb` binary. The stored `entry_hash` and HMAC signature comparisons now use `bytes_eq`, which returns on the first differing byte, so those equal-length ledger comparisons are not constant-time. The Python kernel was not changed.
- v0.11.1: adds `bytes_eq_no_early_exit` to `tcb-rs/src/decision_core.rs` and uses it only for the stored `entry_hash` and HMAC signature comparisons in `prepare_ledger_flags`, which in v0.11.0 used `bytes_eq` and returned on the first differing byte. In source, those two comparisons no longer return early on equal-length inputs, and the loop does not branch on byte contents; these are source-level observations, not Verus results. Verus checks the Rust source of `decision_core.rs` (105 verified, 0 errors), including that the new helper returns true exactly when the bytes are equal, panic-freedom, and termination. This is not a proof of constant-time behavior and says nothing about the timing of the compiled `verbound-tcb` binary. A length mismatch still returns early. Only the signature comparison is against a key-derived value. This is a comparison change, not a security or vulnerability fix. The Python kernel was not changed.
- v0.12.0: moves `JsonValue` into `tcb-rs/src/decision_core.rs` (`json.rs` re-exports it; the parser in `json.rs` remains unchecked) and moves ledger field extraction and assembly into Verus-checked source through the new checked functions `utf16_lossy_bytes`, `extract_ledger_entry`, `extract_ledger_entries`, and `assemble_ledger_raw`, for panic-freedom and termination only (128 verified, 0 errors; zero `admit`, `assume`, or `external_body` in `decision_core.rs`; the check relies on `vstd`'s specifications (including `BTreeMap`, `Vec`, and integer operations), which remain trusted). One-directional acceptance soundness remains scoped to the five decision functions and `prepare_ledger_flags`; correspondence of lookup and extraction to map contents and to the JSON request is not proved. `decide_ledger_chain` remains the sole ledger acceptance path (reached through separate calls from `verify_ledger_chain`: `extract_ledger_entries` (once) → crypto inputs (`ledger_entry_hash`, `ledger_signature`) → `assemble_ledger_raw` → `prepare_ledger_flags` → `decide_ledger_chain`); the ledger adapter in `verifier.rs` performs no independent fail-closed rejections — it formats and returns the reasons from `decide_ledger_chain` (and computes `ledger_entry_hash` and `ledger_signature`), while `main.rs` (`handle`, `arr`, `key_from`) and `json.rs` (`parse`) reject non-UTF-8 stdin, invalid JSON, non-object requests, missing/unknown `op`, missing/non-array `entries`, and malformed signing-key fields. Equivalence of `utf16_lossy_bytes` to `String::from_utf16_lossy` is tested (270,273,857 cases, 0 mismatches), not proved; stored reads remain lossy (not a reproduced false acceptance). This does not prove `verify_ledger_chain`, `json.rs`, `main.rs`, ledger hashing, canonical JSON, SHA-256, HMAC, `crypto.rs`, the adapter remainder, or the compiled `verbound-tcb` binary. Completeness, functional correctness, and rejection-reason correspondence are not proved. Verus checks the Rust source of `tcb-rs/src/decision_core.rs`, including `utf16_lossy_bytes`, `extract_ledger_entry`, `extract_ledger_entries`, and `assemble_ledger_raw`, for panic-freedom and termination only, relative to the shared `JsonValue` model and `vstd` `BTreeMap` specifications; `json.rs` is not proved to implement that model. In addition, `utf16_lossy_bytes` returns bytes equal to `utf16_lossy_spec(s@, 0)`, relative to that specification (it has no preconditions). `ledger_entry_hash` still reads the eleven body fields itself, separately from the checked extraction; the checked extraction does not cover what is hashed. The residual trusted base also includes the hand-written `Clone`, `Debug`, and `PartialEq` implementations for `JsonValue` (in `decision_core.rs`, outside `verus!`) and the `json.rs` re-export of `JsonValue`. The `usize::MAX / 4` length guard from the earlier unwired spike was removed: `utf16_lossy_bytes` and `lossy_str_ascii` have no such input-length guard, and it was not moved into a `requires` clause. Method: removal without a replacement `requires`, relying on `vstd`'s `Vec::push` specification, which carries no length-bound precondition. This does not prove that inputs longer than `usize::MAX / 4` are unreachable, and it does not prove anything about allocation failure or memory limits. The spike returned empty bytes above that length; v0.11.1 had no such guard, and neither does v0.12.0. No timing claim is made for moved extraction; the v0.11.1 comparison-timing limits remain: the ledger comparisons are not proved constant-time, and a length mismatch returns early. The Python kernel was not changed.
- v0.13.0: adds `JsonKey(pub Vec<u16>)` inside `verus!` with ordering laws (`obeys_cmp`, `obeys_cmp_deep_eq`) and lexicographic spec (`seq_u16_lex_lt`) proved inside `verus!`, keys `JsonValue::Object` by `JsonKey`, and adds view-level correspondence postconditions (conditional on `btree_map_inv`; see below) (`extracted_entry_matches`, `assembled_entry_matches`) on ledger extraction and assembly relative to the `JsonValue` map view (140 verified, 0 errors; zero `admit`, `assume`, `external_body`, or `assume_specification`; no `vstd` changes; relies on `vstd` `BTreeMap`/`Vec`/`String`/integer/ordering-spec specs plus proved project `seq_u16_cmp` lemmas). For stored `entry_hash` and `signature`, correspondence is to `utf16_lossy_spec` of the map values; lossy conversion can map different inputs to the same bytes. These postconditions are conditional. They hold only if every ledger entry's top-level `JsonValue::Object` map produced by the unchecked parser satisfies `vstd`'s `BTreeMap` well-formedness invariant (`btree_map_inv`). The assembly postcondition also requires equal-length extracted and crypto inputs; `verify_ledger_chain` builds one crypto input per entry, which is not checked (pre-existing, not new in v0.13). No checked code establishes these conditions: the only caller, `verify_ledger_chain` in unchecked `verifier.rs`, does not prove them, so they are trusted assumptions. If a request object repeats a key, the unchecked parser keeps the last value. The postconditions describe that collapsed map, not the request text, and say nothing about which duplicate a request carried. Agreement of `JsonKey::cmp` with `std` `Vec<u16>::cmp` is not proved; it is tested on 1,672,400 code-unit sequence pairs (exhaustive length 0–3 over nine boundary code units, plus 1,000,000 randomized; 0 mismatches), and on 100 ordering-targeted objects compared against v0.12.0 across nine categories (0 diffs): empty key (10), prefix keys (12), keys differing only in the last code unit (12), code units `>0x7F` and `>0x7FF` (12), lone and paired surrogates as `\uD800`-style escapes (14), keys whose UTF-8 byte order differs from UTF-16 order such as `U+FF61` vs a surrogate pair (12), duplicate keys (12), nested objects (10), and 35-key permutations (6); hand-written `Clone` and `Debug` for `JsonKey` outside `verus!` are trusted glue; completeness, functional correctness, rejection-reason correspondence, `json.rs`, `verify_ledger_chain`, `ledger_entry_hash`, crypto, the adapter remainder, and the compiled binary remain unproved.

**Known remaining prototype gaps (documented in the README):** As of v0.15.0 (corrected in v0.15.0), Verus checks the Rust source of `tcb-rs/src/decision_core.rs` (four Layer 1 decision functions, plus `decide_ledger_chain` and `prepare_ledger_flags`, in v0.12.0 the ledger extraction/assembly functions for panic-freedom and termination only, and in v0.13.0 `JsonKey` ordering laws and view-level extraction/assembly correspondence postconditions conditional on `btree_map_inv`; in v0.15.0 `parse_json_checked`, checked against the trusted in-repo `spec_parse_json`, which is deliberately not RFC 8259, plus `extract_ledger_request_entries` and `verify_ledger_chain_checked`) rather than the full `verbound-tcb` binary, cryptography, the public `verify_ledger_chain` adapter in `verifier.rs`, stock checks, or the Python kernel. Floating-point parsing (`FloatParseOracle`), ledger cryptography (`LedgerCryptoOracle`), and the canonical serializer in `json.rs` remain trusted and unchecked by Verus; unchecked dispatch code in `json.rs`, `main.rs`, and `verifier.rs` carries the parsed value between the checked functions. `btree_map_inv` and the equal-length preconditions are discharged only on the `verify_ledger` path and remain preconditions on the other paths. Neither serializer direction is proved (neither `parse(serialize(v)) == v` over `JsonValue` nor `serialize(parse(s)) == s` for canonical strings); stored ledger `entry_hash` and `signature` reads remain lossy. The compiled binary, compiler, linker, OS, hardware, and timing remain unchecked; the Python runtime kernel, including its I-4 / Layer 3 policy-comparison procedure, remains unchecked by Verus or Lean; and Lean 4 and Rust remain connected only by parity test vectors. Other remaining gaps: local SQLite WAL without external transparency-log anchoring, single-registry lease floor without distributed multi-node coalition coordination, in-memory sliding-window `BudgetPolicy` configuration and capability issuance state (principal-scoped usage rows, sealed irreversible stock usage/heads, sealed `stock_policy_state` with pinned `trusted_authorities`, and Ed25519-signed stock replenishments persist across restarts, while capability-lineage budgets reset on restart unless lineage IDs are pinned or persisted); usage-chain, head, and policy seals use a local symmetric HMAC-SHA256 key rather than an HSM/KMS-backed asymmetric signature (an attacker with SQLite write access who knows the local HMAC key can forge a chain, and an attacker who simultaneously wipes all stock tables can reset local stock state without an external transparency log); the amount stock ceiling counts an action's amount only when the action is in `Policy.amount_actions`, while the call ceiling still counts irreversible actions, and no production REST/SQL/cloud adapters or Rust latency benchmarks yet. The SQLite WAL cumulative/rate budgets and the reference stdio MCP proxy are implemented in the prototype; production REST, SQL, and cloud adapters and Rust latency benchmarks remain on the roadmap.

### Long-term target architecture (research direction; not built)

These are research aims, not commitments or timelines; nothing here is built or claimed.

The production build targets an isolated **Rust + formal/SMT (Z3 / Lean 4 / Verus) verification kernel** with HSM-backed keys, distributed cumulative/rate budgets, externally anchored audit logs, coalition-aware leases, benchmarked microsecond-class latency (aim), and deployment adapters (aim) for MCP, REST, SQL, and cloud APIs.

---

## VII. Call to Builders, Researchers, and Design Partners

I am building Verbound in the open and looking for three groups right now:

1. **Founding Formal-Methods & Systems Engineers:** If you build in Rust, Lean 4, Verus, Coq, Z3, capability kernels, or verified runtimes and want to own the production kernel architecture from line one, let's talk.
2. **Security & Exploit Researchers:** Clone the prototype, read the threat model and disclosed residual risks in [`docs/threat-model.md`](threat-model.md), and push on the capability, provenance, IPC boundary, and causal-invariant model. Concrete counterexamples directly shape future versions.
3. **Enterprise CISOs & Heads of AI:** If your team is evaluating how to safely govern high-stakes agent workflows (treasury, infrastructure, IAM, or regulated pipelines), I am convening a small group of founding design partners for collaborative threat-modeling and architecture sessions to shape the first production adapters.

---

**Alexander Scott Lee**  
Verbound (pre-incorporation)
