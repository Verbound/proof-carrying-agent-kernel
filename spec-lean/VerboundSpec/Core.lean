/-!
# Verbound Core Invariants — Machine-Checked Lean 4 Specification (v0.3.0)

This module formalizes and machine-checks two core invariants of the Verbound
Proof-Carrying Agent Kernel (PCAK) with zero `sorry` and zero custom axioms:

1. **Layer 1 Capability Attenuation & Transitive Non-Escalation:**
   Every valid delegation chain of arbitrary length from a root capability `r`
   to a leaf capability `leaf` attenuates `r`. No sequence of delegations can
   widen allowed actions, resources, recipients, amount ceiling, or expiry.
2. **Policy Lineage Monotonic Non-Relaxation (I-4 / PolicyAnchorChain):**
   Every valid policy anchor chain starting from `Policy_0` refines `Policy_0`.
   Any structural policy update that narrows allowlists, tightens amount bounds,
   and preserves `requireTrustedProvenance` is semantically sound (never admits
   an action that `Policy_0` denied), and any counterexample witness blocks refinement.

**Scope boundary:** This is a machine-checked specification model of the core
invariants. It is **not** a formal proof of the Rust (`tcb-rs`) or Python
(`verbound_kernel`) implementation binaries themselves. The Lean capability model
also omits `single_use` and privileged-argument refinement, so it is narrower
than the runtime implementation checks.
-/

namespace VerboundSpec

/-- Concrete action request evaluated at the execution boundary. -/
structure ActionReq where
  action : String
  resource : String
  recipient : String
  amount : Nat
  timestamp : Nat
  trustedProvenance : Bool
  deriving DecidableEq, Repr

/-- List-based subset relation (no Mathlib dependency). -/
def Subset (xs ys : List String) : Prop :=
  ∀ x, x ∈ xs → x ∈ ys

theorem subset_refl (xs : List String) : Subset xs xs := by
  intro x hx
  exact hx

theorem subset_trans {xs ys zs : List String}
    (h1 : Subset xs ys) (h2 : Subset ys zs) : Subset xs zs := by
  intro x hx
  exact h2 x (h1 x hx)

-- ===========================================================================
-- 1. Layer 1 Capability Attenuation & Transitive Non-Escalation
-- ===========================================================================

structure Capability where
  actions : List String
  resources : List String
  recipients : List String
  maxAmount : Nat
  expiresAt : Nat
  deriving DecidableEq, Repr

/-- `child` attenuates `parent` if every authority bound is non-widening. -/
structure Attenuates (child parent : Capability) : Prop where
  actions_sub : Subset child.actions parent.actions
  resources_sub : Subset child.resources parent.resources
  recipients_sub : Subset child.recipients parent.recipients
  amount_le : child.maxAmount ≤ parent.maxAmount
  expires_le : child.expiresAt ≤ parent.expiresAt

theorem attenuates_refl (c : Capability) : Attenuates c c :=
  { actions_sub := subset_refl c.actions
    resources_sub := subset_refl c.resources
    recipients_sub := subset_refl c.recipients
    amount_le := Nat.le_refl c.maxAmount
    expires_le := Nat.le_refl c.expiresAt }

theorem attenuates_trans {a b c : Capability}
    (hab : Attenuates a b) (hbc : Attenuates b c) : Attenuates a c :=
  { actions_sub := subset_trans hab.actions_sub hbc.actions_sub
    resources_sub := subset_trans hab.resources_sub hbc.resources_sub
    recipients_sub := subset_trans hab.recipients_sub hbc.recipients_sub
    amount_le := Nat.le_trans hab.amount_le hbc.amount_le
    expires_le := Nat.le_trans hab.expires_le hbc.expires_le }

/-- Inductive valid delegation chain from `root` to `leaf`. -/
inductive ValidCapChain : Capability → Capability → Prop where
  | root (r : Capability) : ValidCapChain r r
  | step {r mid child : Capability}
      (hchain : ValidCapChain r mid)
      (hatt : Attenuates child mid) :
      ValidCapChain r child

/-- Main Theorem (Layer 1 Capability Attenuation): Any valid delegation chain of arbitrary length
    from `r` to `leaf` satisfies `Attenuates leaf r`. -/
theorem valid_chain_non_escalation {r leaf : Capability}
    (h : ValidCapChain r leaf) : Attenuates leaf r := by
  induction h with
  | root => exact attenuates_refl r
  | step _ hatt ih => exact attenuates_trans hatt ih

/-- Corollary: A leaf capability with a higher amount ceiling than root
    can never belong to a valid delegation chain from root. -/
theorem escalation_amount_impossible {r leaf : Capability}
    (hgt : leaf.maxAmount > r.maxAmount) : ¬ ValidCapChain r leaf := by
  intro hchain
  have hatt := valid_chain_non_escalation hchain
  exact Nat.not_le_of_gt hgt hatt.amount_le

/-- Corollary: A leaf capability containing an action absent from root
    can never belong to a valid delegation chain from root. -/
theorem escalation_action_impossible {r leaf : Capability} {a : String}
    (hin : a ∈ leaf.actions) (hnot : a ∉ r.actions) : ¬ ValidCapChain r leaf := by
  intro hchain
  have hatt := valid_chain_non_escalation hchain
  exact hnot (hatt.actions_sub a hin)

/-- Whether a capability authorizes a concrete action request. -/
def Capability.authorizes (c : Capability) (req : ActionReq) : Prop :=
  req.action ∈ c.actions ∧
  req.resource ∈ c.resources ∧
  req.recipient ∈ c.recipients ∧
  req.amount ≤ c.maxAmount ∧
  req.timestamp ≤ c.expiresAt

/-- Corollary: Any request authorized by a delegated leaf is authorized by root. -/
theorem authorized_by_leaf_implies_root {r leaf : Capability} {req : ActionReq}
    (hchain : ValidCapChain r leaf) (hauth : leaf.authorizes req) :
    r.authorizes req := by
  have hatt := valid_chain_non_escalation hchain
  rcases hauth with ⟨ha, hres, hrec, hamt, hts⟩
  exact ⟨hatt.actions_sub _ ha,
         hatt.resources_sub _ hres,
         hatt.recipients_sub _ hrec,
         Nat.le_trans hamt hatt.amount_le,
         Nat.le_trans hts hatt.expires_le⟩

-- ===========================================================================
-- 2. Policy Lineage Monotonic Non-Relaxation (I-4 / PolicyAnchorChain)
-- ===========================================================================

structure Policy where
  allowedActions : List String
  allowedResources : List String
  allowedRecipients : List String
  amountMin : Nat
  amountMax : Nat
  requireTrustedProvenance : Bool
  deriving DecidableEq, Repr

/-- Decidable semantic permission check for a typed Verbound policy. -/
def Policy.permits (p : Policy) (req : ActionReq) : Bool :=
  (req.action ∈ p.allowedActions) &&
  (req.resource ∈ p.allowedResources) &&
  (req.recipient ∈ p.allowedRecipients) &&
  decide (p.amountMin ≤ req.amount) &&
  decide (req.amount ≤ p.amountMax) &&
  (!p.requireTrustedProvenance || req.trustedProvenance)

/-- Semantic policy refinement: `refined` never permits any request that `base` denies. -/
def Refines (refined base : Policy) : Prop :=
  ∀ req, refined.permits req = true → base.permits req = true

theorem refines_refl (p : Policy) : Refines p p := by
  intro req h
  exact h

theorem refines_trans {p2 p1 p0 : Policy}
    (h21 : Refines p2 p1) (h10 : Refines p1 p0) : Refines p2 p0 := by
  intro req h
  exact h10 req (h21 req h)

/-- Structural algebraic refinement conditions mirroring `refinement_check` in `tcb-rs`. -/
structure StructuralRefines (refined base : Policy) : Prop where
  actions_sub : Subset refined.allowedActions base.allowedActions
  resources_sub : Subset refined.allowedResources base.allowedResources
  recipients_sub : Subset refined.allowedRecipients base.allowedRecipients
  min_ge : base.amountMin ≤ refined.amountMin
  max_le : refined.amountMax ≤ base.amountMax
  prov_preserved : base.requireTrustedProvenance = true → refined.requireTrustedProvenance = true

/-- Main Theorem (Structural-to-Semantic Soundness):
    In this Lean model, `StructuralRefines` implies semantic `Refines` (this theorem applies to the Lean model and does not check the Python solver). -/
theorem structural_refinement_sound {refined base : Policy}
    (hs : StructuralRefines refined base) : Refines refined base := by
  intro req hperm
  unfold Policy.permits at hperm ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
             decide_eq_true_eq] at hperm ⊢
  rcases hperm with ⟨⟨⟨⟨⟨ha, hres⟩, hrec⟩, hmin⟩, hmax⟩, hprov⟩
  refine ⟨⟨⟨⟨⟨hs.actions_sub _ ha, hs.resources_sub _ hres⟩,
            hs.recipients_sub _ hrec⟩,
            Nat.le_trans hs.min_ge hmin⟩,
            Nat.le_trans hmax hs.max_le⟩, ?_⟩
  cases hb : base.requireTrustedProvenance
  · left; rfl
  · right
    have hr := hs.prov_preserved hb
    cases hprov with
    | inl hfalse =>
      rw [hr] at hfalse
      contradiction
    | inr htrue => exact htrue

/-- Inductive valid `PolicyAnchorChain` from root `Policy_0` to current head policy. -/
inductive ValidAnchorChain : Policy → Policy → Prop where
  | genesis (p0 : Policy) : ValidAnchorChain p0 p0
  | update {p0 cur next : Policy}
      (hchain : ValidAnchorChain p0 cur)
      (href : Refines next cur) :
      ValidAnchorChain p0 next

/-- Main Theorem (I-4): No sequence of valid policy anchor updates can ever
    relax `Policy_0`. -/
theorem anchor_chain_never_relaxes_root {p0 head : Policy}
    (h : ValidAnchorChain p0 head) : Refines head p0 := by
  induction h with
  | genesis => exact refines_refl p0
  | update _ href ih => exact refines_trans href ih

/-- Corollary: Any concrete counterexample witness blocks policy refinement. -/
theorem counterexample_blocks_refinement {next base : Policy}
    (hw : ∃ req, next.permits req = true ∧ base.permits req = false) :
    ¬ Refines next base := by
  intro href
  rcases hw with ⟨req, hnext, hbase⟩
  have htrue := href req hnext
  rw [hbase] at htrue
  contradiction

-- ===========================================================================
-- 3. Combined Boundary Execution Invariant
-- ===========================================================================

/-- If a request passes a delegated leaf capability in a valid chain from `rootCap`
    and passes a head policy in a valid anchor chain from `p0`, then it is both
    authorized by `rootCap` and permitted by `p0`, and preserves trusted provenance
    whenever `p0` requires it. -/
theorem boundary_execution_invariant
    {rootCap leafCap : Capability}
    {p0 headPol : Policy}
    {req : ActionReq}
    (hcap : ValidCapChain rootCap leafCap)
    (hpol : ValidAnchorChain p0 headPol)
    (hauth : leafCap.authorizes req)
    (hperm : headPol.permits req = true) :
    rootCap.authorizes req ∧
    p0.permits req = true ∧
    (p0.requireTrustedProvenance = true → req.trustedProvenance = true) := by
  have hrootAuth := authorized_by_leaf_implies_root hcap hauth
  have hp0Perm := anchor_chain_never_relaxes_root hpol req hperm
  refine ⟨hrootAuth, hp0Perm, ?_⟩
  intro hreqProv
  unfold Policy.permits at hp0Perm
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
             decide_eq_true_eq] at hp0Perm
  rcases hp0Perm with ⟨_, hprov⟩
  cases hprov with
  | inl hfalse =>
    rw [hreqProv] at hfalse
    contradiction
  | inr htrue => exact htrue

end VerboundSpec
