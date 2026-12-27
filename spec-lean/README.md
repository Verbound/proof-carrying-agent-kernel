# Verbound Lean 4 Core Specification (`spec-lean/`)

Machine-checked Lean 4 specification of the Verbound Proof-Carrying Agent Kernel (PCAK) core invariants:

- **Layer 1 Capability Attenuation & Transitive Non-Escalation** (`valid_chain_non_escalation`, `escalation_amount_impossible`, `escalation_action_impossible`, `authorized_by_leaf_implies_root`)
- **I-4 Policy Lineage Monotonic Non-Relaxation** (`structural_refinement_sound`, `anchor_chain_never_relaxes_root`, `counterexample_blocks_refinement`)
- **Combined Boundary Execution Invariant** (`boundary_execution_invariant`)

## Reproduce

```bash
cd spec-lean
lake build
```

Zero external Lean dependencies (no Mathlib required), zero `sorry`, and zero custom axioms.

## Honest Scope Boundary

This is a **machine-checked specification model** of the core capability and policy-lineage invariants. It is **not** a formal proof of the Rust (`tcb-rs`) or Python (`verbound_kernel`) implementation binaries themselves; formally verifying the Rust verifier implementation (e.g. via Verus or Aeneas) remains future work. In addition, the Lean capability model omits `single_use` consumption semantics and privileged-argument refinement, so it is narrower than the runtime implementation checks.
