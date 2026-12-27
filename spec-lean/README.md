# Verbound Lean 4 Layer 1 Specification & Executable Decision Core (`spec-lean/`)

This directory contains two Lean 4 modules with zero external Lean dependencies (no Mathlib), zero `sorry`, and zero custom axioms:

1. `VerboundSpec/Core.lean` (v0.3 specification model): abstract propositional invariants for capability attenuation and policy-lineage non-relaxation.
2. `VerboundSpec/DecisionCore.lean` (v0.6 executable decision core): executable, decidable Layer 1 decision procedures compiled to the native binary `verbound-decide-lean`, with machine-checked soundness theorems proved directly over the executable Lean functions:
   - `decideCapabilityChain` (`decideChainFrom_rejects_cycle`, `decideCapabilityChain_no_duplicates`, `decideChainFrom_sound`) — covers capability lookup, duplicate-ID rejection, cycle rejection, revocation, leaf consumption, expiry at `now`, exact arbitrary-precision decimal `max_amount` attenuation (`DecNum`), `single_use` monotonicity, and cryptographic MAC flags supplied from outside the proof.
   - `decideActionProof` (`decideActionProof_sound`) — covers holder binding, action membership, cryptographic MAC/digest/state-root/history-hash flags supplied from outside the proof, and transitive capability-chain soundness.
   - `decidePolicyRefinement` and `decidePolicyLineage` (`decidePolicyRefinement_sound`, `decidePolicyLineage_sound`) — covers allowlist narrowing, `amount_actions` preservation, exact decimal interval tightening (`ExtDec`), `require_trusted_provenance`, `privileged_args`, and `action_privileged_args`.
3. `VerboundSpec/Main.lean`: thin JSON stdin/stdout CLI wrapper compiling to `.lake/build/bin/verbound-decide-lean`.

## Reproduce

```bash
cd spec-lean
lake build
```

Verify axioms on the executable decision core:

```bash
lake env lean --stdin <<'EOF'
import VerboundSpec.DecisionCore
open VerboundSpec.DecisionCore
#print axioms decideChainFrom_rejects_cycle
#print axioms decideCapabilityChain_no_duplicates
#print axioms decideChainFrom_sound
#print axioms decideActionProof_sound
#print axioms decidePolicyRefinement_sound
#print axioms decidePolicyLineage_sound
EOF
```

Every theorem above depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Explicit Trusted Computing Base (TCB) & Scope Boundary

Lean 4 machine-checks the **Lean 4 functions in `VerboundSpec/DecisionCore.lean`**. It does **not** prove the Rust verifier binary (`tcb-rs`) or the Python reference kernel (`verbound_kernel`) that execute in the prototype.

The following components remain outside the Lean proofs (trusted):
- JSON parsing and serialization (`Lean.Data.Json`, `tcb-rs/src/json.rs`, Python `json`) and decimal string parsing
- Cryptographic primitives: hand-rolled SHA-256 and HMAC-SHA256 in `tcb-rs/src/crypto.rs`, `ed25519-dalek`, and Python `hashlib`/`hmac`/`cryptography`
- Compilers and runtimes: the Lean 4 kernel, compiler, and runtime; `rustc`; CPython
- Key storage, SQLite persistence, and the host operating system

Differential tests in `verbound_kernel/test_lean_differential.py` compare `verbound-decide-lean`, `tcb-rs`, and Python across committed Layer 1 parity vectors, adversarial edge cases, and seeded randomized cases. Differential agreement is testing evidence, not a formal proof of equivalence between Lean and Rust/Python.
