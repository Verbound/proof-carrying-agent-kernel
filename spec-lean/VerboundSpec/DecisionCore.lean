/-!
# Verbound v0.6 — Executable Layer 1 Decision Core (Lean 4)

This module defines **executable, decidable** Layer 1 decision procedures in Lean 4
with machine-checked soundness theorems proved directly over the executable functions:

1. `decideCapabilityChain`: capability-chain resolution, duplicate-ID rejection,
   cycle rejection, revocation, leaf consumption, expiry, exact decimal `max_amount`
   attenuation, `single_use` monotonicity, and trusted-boundary MAC flags.
2. `decideActionProof`: action-proof binding checks (holder, action, capability/policy
   digests, state root, history hash, proof MAC flag) composed with `decideCapabilityChain`.
3. `decidePolicyRefinement` & `decidePolicyLineage`: structural policy non-relaxation
   checks mirroring `tcb-rs` `refinement_check`, including `amount_actions`,
   exact decimal bounds, `require_trusted_provenance`, `privileged_args`, and
   `action_privileged_args`.

## Explicit Trusted Computing Base (TCB) Boundary

This module machine-checks the **Lean 4 decision functions** in this file.
It is **not** a formal proof of the Rust (`tcb-rs`) or Python (`verbound_kernel`)
binaries that execute in production prototypes. Outside this proof remain:
- JSON parsing and serialization (`Lean.Data.Json`, `tcb-rs/src/json.rs`, Python `json`)
- Cryptographic primitives (hand-rolled SHA-256/HMAC in `tcb-rs/src/crypto.rs`,
  `ed25519-dalek`, Python `hashlib`/`hmac`/`cryptography`)
- Compilers and runtimes (Lean 4 kernel/compiler/runtime, `rustc`, CPython)
- Key storage, SQLite storage, and the host OS.

Differential tests compare `verbound-decide-lean`, `tcb-rs`, and Python on committed
parity vectors and adversarial cases. Agreement on tests is evidence, not a formal proof
of equivalence between Lean and Rust/Python.
-/

namespace VerboundSpec.DecisionCore

/-! ## Exact Decimal Numbers -/

/-- Exact arbitrary-precision decimal number representing `coeff * 10^(-scale)`. -/
structure DecNum where
  coeff : Int
  scale : Nat
  deriving DecidableEq, Repr

/-- Exact decimal comparison: `a ≤ b` iff `a.coeff * 10^b.scale ≤ b.coeff * 10^a.scale`. -/
def decLe (a b : DecNum) : Bool :=
  decide (a.coeff * ((10 : Int) ^ b.scale) ≤ b.coeff * ((10 : Int) ^ a.scale))

def decNonNeg (a : DecNum) : Bool :=
  decide (0 ≤ a.coeff)

private theorem ten_pow_pos (n : Nat) : (0 : Int) < (10 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ]
    omega

theorem decLe_refl (a : DecNum) : decLe a a = true := by
  unfold decLe
  simp

theorem decLe_trans {a b c : DecNum}
    (hab : decLe a b = true) (hbc : decLe b c = true) : decLe a c = true := by
  unfold decLe at hab hbc ⊢
  simp only [decide_eq_true_eq] at hab hbc ⊢
  have pa : (0 : Int) < (10 : Int) ^ a.scale := ten_pow_pos a.scale
  have pb : (0 : Int) < (10 : Int) ^ b.scale := ten_pow_pos b.scale
  have pc : (0 : Int) < (10 : Int) ^ c.scale := ten_pow_pos c.scale
  have h1 : a.coeff * (10 : Int) ^ b.scale * (10 : Int) ^ c.scale ≤
            b.coeff * (10 : Int) ^ a.scale * (10 : Int) ^ c.scale :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt pc)
  have h2 : b.coeff * (10 : Int) ^ c.scale * (10 : Int) ^ a.scale ≤
            c.coeff * (10 : Int) ^ b.scale * (10 : Int) ^ a.scale :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt pa)
  have heq1 : b.coeff * (10 : Int) ^ a.scale * (10 : Int) ^ c.scale =
              b.coeff * (10 : Int) ^ c.scale * (10 : Int) ^ a.scale := by
    rw [Int.mul_assoc, Int.mul_comm ((10 : Int) ^ a.scale) ((10 : Int) ^ c.scale), ← Int.mul_assoc]
  have h3 : a.coeff * (10 : Int) ^ b.scale * (10 : Int) ^ c.scale ≤
            c.coeff * (10 : Int) ^ b.scale * (10 : Int) ^ a.scale :=
    Int.le_trans h1 (heq1 ▸ h2)
  have heqL : a.coeff * (10 : Int) ^ b.scale * (10 : Int) ^ c.scale =
              (a.coeff * (10 : Int) ^ c.scale) * (10 : Int) ^ b.scale := by
    rw [Int.mul_assoc, Int.mul_comm ((10 : Int) ^ b.scale) ((10 : Int) ^ c.scale), ← Int.mul_assoc]
  have heqR : c.coeff * (10 : Int) ^ b.scale * (10 : Int) ^ a.scale =
              (c.coeff * (10 : Int) ^ a.scale) * (10 : Int) ^ b.scale := by
    rw [Int.mul_assoc, Int.mul_comm ((10 : Int) ^ b.scale) ((10 : Int) ^ a.scale), ← Int.mul_assoc]
  rw [heqL, heqR] at h3
  exact Int.le_of_mul_le_mul_right h3 pb

/-- Extended decimal supporting unbounded intervals `(-∞, +∞)` for non-amount actions. -/
inductive ExtDec where
  | negInf
  | finite (d : DecNum)
  | posInf
  deriving DecidableEq, Repr

def extDecLe : ExtDec → ExtDec → Bool
  | .negInf, _ => true
  | _, .posInf => true
  | .finite a, .finite b => decLe a b
  | _, _ => false

theorem extDecLe_refl (x : ExtDec) : extDecLe x x = true := by
  cases x with
  | negInf => rfl
  | posInf => rfl
  | finite d => exact decLe_refl d

theorem extDecLe_trans {a b c : ExtDec}
    (hab : extDecLe a b = true) (hbc : extDecLe b c = true) : extDecLe a c = true := by
  cases a with
  | negInf => simp [extDecLe]
  | posInf =>
    cases b with
    | negInf => simp [extDecLe] at hab
    | finite _ => simp [extDecLe] at hab
    | posInf =>
      cases c with
      | posInf => simp [extDecLe]
      | negInf => simp [extDecLe] at hbc
      | finite _ => simp [extDecLe] at hbc
  | finite da =>
    cases c with
    | posInf => simp [extDecLe]
    | negInf =>
      cases b with
      | negInf => simp [extDecLe] at hab
      | finite _ => simp [extDecLe] at hbc
      | posInf => simp [extDecLe] at hbc
    | finite dc =>
      cases b with
      | negInf => simp [extDecLe] at hab
      | posInf => simp [extDecLe] at hbc
      | finite db =>
        exact decLe_trans hab hbc

/-! ## List & Option Helpers -/

def listSubset (xs ys : List String) : Bool :=
  xs.all (fun x => ys.contains x)

theorem listSubset_sound {xs ys : List String} (h : listSubset xs ys = true) :
    ∀ x, x ∈ xs → x ∈ ys := by
  intro x hx
  unfold listSubset at h
  rw [List.all_eq_true] at h
  exact List.contains_iff_mem.mp (h x hx)

theorem listSubset_trans {xs ys zs : List String}
    (h1 : listSubset xs ys = true) (h2 : listSubset ys zs = true) :
    listSubset xs zs = true := by
  unfold listSubset
  rw [List.all_eq_true]
  intro x hx
  exact List.contains_iff_mem.mpr (listSubset_sound h2 x (listSubset_sound h1 x hx))

/-- Optional ceiling attenuation for decimals: if parent has a bound, child must be ≤ parent. -/
def optDecLe (child parent : Option DecNum) : Bool :=
  match parent, child with
  | none, _ => true
  | some _, none => false
  | some p, some c => decLe c p

theorem optDecLe_refl (x : Option DecNum) : optDecLe x x = true := by
  cases x with
  | none => rfl
  | some d => exact decLe_refl d

theorem optDecLe_trans {a b c : Option DecNum}
    (hab : optDecLe a b = true) (hbc : optDecLe b c = true) : optDecLe a c = true := by
  cases c with
  | none => simp [optDecLe]
  | some cv =>
    cases b with
    | none => simp [optDecLe] at hbc
    | some bv =>
      cases a with
      | none => simp [optDecLe] at hab
      | some av => exact decLe_trans hab hbc

/-- Optional ceiling attenuation for integer timestamps (`expires_at`). -/
def optIntLe (child parent : Option Int) : Bool :=
  match parent, child with
  | none, _ => true
  | some _, none => false
  | some p, some c => decide (c ≤ p)

theorem optIntLe_refl (x : Option Int) : optIntLe x x = true := by
  cases x with
  | none => rfl
  | some i => simp [optIntLe]

theorem optIntLe_trans {a b c : Option Int}
    (hab : optIntLe a b = true) (hbc : optIntLe b c = true) : optIntLe a c = true := by
  cases c with
  | none => simp [optIntLe]
  | some cv =>
    cases b with
    | none => simp [optIntLe] at hbc
    | some bv =>
      cases a with
      | none => simp [optIntLe] at hab
      | some av =>
        simp only [optIntLe, decide_eq_true_eq] at hab hbc ⊢
        exact Int.le_trans hab hbc

/-! ## Section 1: Executable Capability-Chain Decision Core -/

/-- Capability token input to the Layer 1 decision core.
    `macValid` is supplied by the trusted cryptographic boundary outside Lean. -/
structure CapToken where
  tokenId : String
  parentTokenId : Option String
  holder : String
  actions : List String
  resources : List String
  recipients : List String
  maxAmount : Option DecNum
  expiresAt : Option Int
  singleUse : Bool
  macValid : Bool
  deriving DecidableEq, Repr

/-- Pairwise attenuation check mirroring `tcb-rs` `check_capability_status`. -/
def attenuatesB (child parent : CapToken) : Bool :=
  listSubset child.actions parent.actions &&
  listSubset child.resources parent.resources &&
  listSubset child.recipients parent.recipients &&
  optDecLe child.maxAmount parent.maxAmount &&
  (match child.maxAmount with | none => true | some m => decNonNeg m) &&
  optIntLe child.expiresAt parent.expiresAt &&
  (!parent.singleUse || child.singleUse)

theorem attenuatesB_action {c p : CapToken} (h : attenuatesB c p = true) {a : String}
    (ha : a ∈ c.actions) : a ∈ p.actions := by
  unfold attenuatesB at h
  simp only [Bool.and_eq_true] at h
  exact listSubset_sound h.1.1.1.1.1.1 a ha

theorem attenuatesB_resource {c p : CapToken} (h : attenuatesB c p = true) {r : String}
    (hr : r ∈ c.resources) : r ∈ p.resources := by
  unfold attenuatesB at h
  simp only [Bool.and_eq_true] at h
  exact listSubset_sound h.1.1.1.1.1.2 r hr

theorem attenuatesB_recipient {c p : CapToken} (h : attenuatesB c p = true) {r : String}
    (hr : r ∈ c.recipients) : r ∈ p.recipients := by
  unfold attenuatesB at h
  simp only [Bool.and_eq_true] at h
  exact listSubset_sound h.1.1.1.1.2 r hr

theorem attenuatesB_maxAmount {c p : CapToken} (h : attenuatesB c p = true) :
    optDecLe c.maxAmount p.maxAmount = true := by
  unfold attenuatesB at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2

theorem attenuatesB_expiresAt {c p : CapToken} (h : attenuatesB c p = true) :
    optIntLe c.expiresAt p.expiresAt = true := by
  unfold attenuatesB at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2

theorem attenuatesB_singleUse {c p : CapToken} (h : attenuatesB c p = true)
    (hp : p.singleUse = true) : c.singleUse = true := by
  unfold attenuatesB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  cases h.2 with
  | inl hf => rw [hp] at hf; contradiction
  | inr ht => exact ht

/-- Check whether a list of capabilities contains duplicate `tokenId`s. -/
def hasDuplicateIdsAux (seen : List String) : List CapToken → Bool
  | [] => false
  | c :: rest =>
    if seen.contains c.tokenId then true
    else hasDuplicateIdsAux (c.tokenId :: seen) rest

def hasDuplicateIds (caps : List CapToken) : Bool :=
  hasDuplicateIdsAux [] caps

/-- Lookup a capability token by `tokenId`. -/
def lookupCap (caps : List CapToken) (id : String) : Option CapToken :=
  caps.find? (fun c => c.tokenId == id)

theorem lookupCap_mem {caps : List CapToken} {id : String} {c : CapToken}
    (h : lookupCap caps id = some c) : c ∈ caps ∧ c.tokenId = id := by
  unfold lookupCap at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [beq_iff_eq] at hp
  exact ⟨hm, hp⟩

/-- Check expiry of a single token at tick `now`. -/
def notExpiredB (now : Int) (c : CapToken) : Bool :=
  match c.expiresAt with
  | none => true
  | some e => decide (now ≤ e)

/-- Recursive ancestry walker with explicit `seen` cycle set and structural fuel. -/
def decideChainFrom (caps : List CapToken) (now : Int) (revoked consumed : List String)
    (isLeaf : Bool) (curId : String) (seen : List String) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if seen.contains curId then false
    else
      match lookupCap caps curId with
      | none => false
      | some cur =>
        let leafConsumedOk := !isLeaf || !(consumed.contains curId)
        let nodeOk :=
          cur.macValid &&
          leafConsumedOk &&
          !(revoked.contains curId) &&
          notExpiredB now cur
        if !nodeOk then false
        else
          match cur.parentTokenId with
          | none => true
          | some pid =>
            let seen' := curId :: seen
            if seen'.contains pid then false
            else
              match lookupCap caps pid with
              | none => false
              | some parent =>
                attenuatesB cur parent &&
                decideChainFrom caps now revoked consumed false pid seen' fuel

/-- Executable capability-chain decision procedure.
    If `leafId = some id`, checks the chain from `id`; if `none`, checks every token in `caps`. -/
def decideCapabilityChain (caps : List CapToken) (leafId : Option String)
    (now : Int) (revoked consumed : List String) : Bool :=
  if hasDuplicateIds caps then false
  else
    let fuel := caps.length + 1
    match leafId with
    | some lid => decideChainFrom caps now revoked consumed true lid [] fuel
    | none => caps.all (fun c => decideChainFrom caps now revoked consumed true c.tokenId [] fuel)

/-! ### Machine-Checked Soundness Theorems for `decideCapabilityChain` -/

/-- Cycle rejection: if `curId` was already visited in `seen`, `decideChainFrom` rejects. -/
theorem decideChainFrom_rejects_cycle
    (caps : List CapToken) (now : Int) (revoked consumed : List String)
    (isLeaf : Bool) (curId : String) (seen : List String) (fuel : Nat)
    (hcyc : curId ∈ seen) :
    decideChainFrom caps now revoked consumed isLeaf curId seen fuel = false := by
  cases fuel with
  | zero => rfl
  | succ f =>
    unfold decideChainFrom
    have hc : seen.contains curId = true := List.contains_iff_mem.mpr hcyc
    rw [hc]
    rfl

/-- Duplicate-ID rejection: if `decideCapabilityChain` accepts, `caps` has no duplicate IDs. -/
theorem decideCapabilityChain_no_duplicates
    {caps : List CapToken} {leafId : Option String} {now : Int}
    {revoked consumed : List String}
    (hok : decideCapabilityChain caps leafId now revoked consumed = true) :
    hasDuplicateIds caps = false := by
  unfold decideCapabilityChain at hok
  cases hd : hasDuplicateIds caps with
  | false => rfl
  | true => simp [hd] at hok

/-- Core inductive soundness of `decideChainFrom`:
    If `decideChainFrom` accepts starting at `curId`, then `curId` resolves to a token
    `cur ∈ caps` and reaches a root token `root ∈ caps` (`root.parentTokenId = none`)
    such that:
    - `cur` and `root` are both unrevoked, unexpired at `now`, and have `macValid = true`;
    - if `isLeaf = true`, then `curId ∉ consumed`;
    - `cur` transitively attenuates `root` across actions, resources, recipients,
      `maxAmount`, `expiresAt`, and `singleUse`. -/
theorem decideChainFrom_sound
    (caps : List CapToken) (now : Int) (revoked consumed : List String)
    (fuel : Nat) :
    ∀ (isLeaf : Bool) (curId : String) (seen : List String),
      decideChainFrom caps now revoked consumed isLeaf curId seen fuel = true →
      ∃ cur root : CapToken,
        lookupCap caps curId = some cur ∧
        cur ∈ caps ∧
        root ∈ caps ∧
        root.parentTokenId = none ∧
        cur.macValid = true ∧
        root.macValid = true ∧
        curId ∉ revoked ∧
        root.tokenId ∉ revoked ∧
        (isLeaf = true → curId ∉ consumed) ∧
        notExpiredB now cur = true ∧
        notExpiredB now root = true ∧
        (∀ a, a ∈ cur.actions → a ∈ root.actions) ∧
        (∀ r, r ∈ cur.resources → r ∈ root.resources) ∧
        (∀ r, r ∈ cur.recipients → r ∈ root.recipients) ∧
        optDecLe cur.maxAmount root.maxAmount = true ∧
        optIntLe cur.expiresAt root.expiresAt = true ∧
        (root.singleUse = true → cur.singleUse = true) := by
  induction fuel with
  | zero =>
    intro _ _ _ h
    simp [decideChainFrom] at h
  | succ f ih =>
    intro isLeaf curId seen hok
    unfold decideChainFrom at hok
    cases hseen : seen.contains curId with
    | true => rw [hseen] at hok; simp at hok
    | false =>
      rw [hseen] at hok
      simp only [Bool.false_eq_true, ↓reduceIte] at hok
      cases hcur : lookupCap caps curId with
      | none => rw [hcur] at hok; simp at hok
      | some cur =>
        rw [hcur] at hok
        dsimp only at hok
        have ⟨hcurMem, hcurId⟩ := lookupCap_mem hcur
        cases hnode : (cur.macValid && (!isLeaf || !consumed.contains curId) &&
                       !revoked.contains curId && notExpiredB now cur) with
        | false => rw [hnode] at hok; simp at hok
        | true =>
          rw [hnode] at hok
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnode
          have hmac : cur.macValid = true := hnode.1.1.1
          have hconsB : (!isLeaf || !consumed.contains curId) = true := hnode.1.1.2
          have hrevF : revoked.contains curId = false := hnode.1.2
          have hexp : notExpiredB now cur = true := hnode.2
          have hrev : curId ∉ revoked := by
            intro hm
            have := List.contains_iff_mem.mpr hm
            rw [hrevF] at this; contradiction
          have hcons : isLeaf = true → curId ∉ consumed := by
            intro hleaf hm
            rw [hleaf] at hconsB
            simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hconsB
            have := List.contains_iff_mem.mpr hm
            rw [hconsB] at this; contradiction
          cases hpar : cur.parentTokenId with
          | none =>
            exact ⟨cur, cur, rfl, hcurMem, hcurMem, hpar, hmac, hmac, hrev, hcurId ▸ hrev,
              hcons, hexp, hexp,
              (fun _ ha => ha), (fun _ hr => hr), (fun _ hr => hr),
              optDecLe_refl cur.maxAmount, optIntLe_refl cur.expiresAt, (fun hs => hs)⟩
          | some pid =>
            rw [hpar] at hok
            dsimp only at hok
            cases hseen' : (curId :: seen).contains pid with
            | true => rw [hseen'] at hok; simp at hok
            | false =>
              rw [hseen'] at hok
              simp only [Bool.false_eq_true, ↓reduceIte] at hok
              cases hparent : lookupCap caps pid with
              | none => rw [hparent] at hok; simp at hok
              | some parent =>
                rw [hparent] at hok
                simp only [Bool.and_eq_true] at hok
                have hatt : attenuatesB cur parent = true := hok.1
                have hrec : decideChainFrom caps now revoked consumed false pid (curId :: seen) f = true := hok.2
                obtain ⟨p', root, hp'Lookup, _, hrootMem, hrootNone, _, hrootMac,
                        _, hrootRev, _, _, hrootExp,
                        hpAct, hpRes, hpRec, hpAmt, hpExp, hpSingle⟩ :=
                  ih false pid (curId :: seen) hrec
                rw [hparent] at hp'Lookup
                injection hp'Lookup with hpEq
                subst hpEq
                exact ⟨cur, root, rfl, hcurMem, hrootMem, hrootNone, hmac, hrootMac,
                  hrev, hrootRev, hcons, hexp, hrootExp,
                  (fun a ha => hpAct a (attenuatesB_action hatt ha)),
                  (fun r hr => hpRes r (attenuatesB_resource hatt hr)),
                  (fun r hr => hpRec r (attenuatesB_recipient hatt hr)),
                  optDecLe_trans (attenuatesB_maxAmount hatt) hpAmt,
                  optIntLe_trans (attenuatesB_expiresAt hatt) hpExp,
                  (fun hs => attenuatesB_singleUse hatt (hpSingle hs))⟩

/-! ## Section 2: Executable Action-Proof Decision Core -/

/-- Action proof input to the Layer 1 decision core.
    Cryptographic verification flags (`proofMacValid`, digest/root/history match flags)
    are supplied by the trusted cryptographic boundary outside Lean. -/
structure ActionProofInput where
  action : String
  agentId : String
  capabilityId : String
  proofMacValid : Bool
  policyDigestMatch : Bool
  stateRootMatch : Bool
  historyHashMatch : Bool
  capDigestMatch : Bool
  deriving DecidableEq, Repr

/-- Executable Layer 1 action-proof decision procedure. -/
def decideActionProof (proof : ActionProofInput) (caps : List CapToken)
    (now : Int) (revoked consumed : List String) : Bool :=
  proof.proofMacValid &&
  proof.policyDigestMatch &&
  proof.stateRootMatch &&
  proof.historyHashMatch &&
  proof.capDigestMatch &&
  match lookupCap caps proof.capabilityId with
  | none => false
  | some leaf =>
    (leaf.holder == proof.agentId) &&
    leaf.actions.contains proof.action &&
    decideCapabilityChain caps (some proof.capabilityId) now revoked consumed

/-- End-to-end soundness of `decideActionProof`:
    If `decideActionProof` returns `true`, then all cryptographic boundary flags hold,
    `caps` has no duplicate IDs, and there exist resolved `leaf` and `root` tokens in `caps`
    such that `leaf` is bound to `proof.agentId`, authorizes `proof.action`, is unrevoked
    and unconsumed, and `root` authorizes `proof.action`, is unrevoked, and enforces
    `singleUse` monotonicity onto `leaf`. -/
theorem decideActionProof_sound
    {proof : ActionProofInput} {caps : List CapToken}
    {now : Int} {revoked consumed : List String}
    (hok : decideActionProof proof caps now revoked consumed = true) :
    proof.proofMacValid = true ∧
    proof.policyDigestMatch = true ∧
    proof.stateRootMatch = true ∧
    proof.historyHashMatch = true ∧
    proof.capDigestMatch = true ∧
    hasDuplicateIds caps = false ∧
    ∃ leaf root : CapToken,
      leaf ∈ caps ∧
      root ∈ caps ∧
      leaf.tokenId = proof.capabilityId ∧
      leaf.holder = proof.agentId ∧
      root.parentTokenId = none ∧
      proof.action ∈ leaf.actions ∧
      proof.action ∈ root.actions ∧
      leaf.tokenId ∉ consumed ∧
      leaf.tokenId ∉ revoked ∧
      root.tokenId ∉ revoked ∧
      notExpiredB now leaf = true ∧
      notExpiredB now root = true ∧
      (root.singleUse = true → leaf.singleUse = true) := by
  unfold decideActionProof at hok
  cases hleaf : lookupCap caps proof.capabilityId with
  | none => simp [hleaf] at hok
  | some leaf =>
    simp only [hleaf, Bool.and_eq_true, beq_iff_eq] at hok
    have hmac := hok.1.1.1.1.1
    have hpol := hok.1.1.1.1.2
    have hsr := hok.1.1.1.2
    have hhh := hok.1.1.2
    have hcd := hok.1.2
    have hholder : leaf.holder = proof.agentId := hok.2.1.1
    have hactLeaf : proof.action ∈ leaf.actions := List.contains_iff_mem.mp hok.2.1.2
    have hchain : decideCapabilityChain caps (some proof.capabilityId) now revoked consumed = true := hok.2.2
    have hnodup := decideCapabilityChain_no_duplicates hchain
    unfold decideCapabilityChain at hchain
    rw [hnodup] at hchain
    simp only [Bool.false_eq_true, ↓reduceIte] at hchain
    obtain ⟨cur, root, hcurLookup, hcurMem, hrootMem, hrootNone, _, _,
            hcurRev, hrootRev, hcurCons, hcurExp, hrootExp,
            hactTrans, _, _, _, _, hsingle⟩ :=
      decideChainFrom_sound caps now revoked consumed (caps.length + 1) true proof.capabilityId [] hchain
    rw [hleaf] at hcurLookup
    injection hcurLookup with heq
    subst heq
    have ⟨_, hleafId⟩ := lookupCap_mem hleaf
    exact ⟨hmac, hpol, hsr, hhh, hcd, hnodup,
      ⟨leaf, root, hcurMem, hrootMem, hleafId, hholder, hrootNone,
       hactLeaf, hactTrans proof.action hactLeaf,
       hleafId ▸ hcurCons rfl, hleafId ▸ hcurRev, hrootRev,
       hcurExp, hrootExp, hsingle⟩⟩

/-! ## Section 3: Executable Policy-Refinement & Lineage Decision Core -/

/-- Policy view mirroring `tcb-rs` `PolicyView`. -/
structure PolicyView where
  allowedActions : List String
  resourceAllowlist : List String
  recipientAllowlist : List String
  amountMin : DecNum
  amountMax : DecNum
  amountActions : List String
  privilegedArgs : List String
  actionPrivilegedArgs : List (String × List String)
  requireTrustedProvenance : Bool
  deriving DecidableEq, Repr

/-- Action amount interval: `[amountMin, amountMax]` for `amountActions`, `(-∞, +∞)` otherwise. -/
def policyInterval (p : PolicyView) (a : String) : ExtDec × ExtDec :=
  if p.amountActions.contains a then
    (.finite p.amountMin, .finite p.amountMax)
  else
    (.negInf, .posInf)

/-- Privileged argument set for action `a`: global `privilegedArgs` plus per-action overrides. -/
def privilegedFor (p : PolicyView) (a : String) : List String :=
  p.privilegedArgs ++
    (p.actionPrivilegedArgs.filter (fun pair => pair.1 == a)).foldr (fun pair acc => pair.2 ++ acc) []

/-- Live actions in `p`: allowed actions whose interval is non-empty (`lo ≤ hi`). -/
def liveActions (p : PolicyView) : List String :=
  p.allowedActions.filter (fun a =>
    let iv := policyInterval p a
    extDecLe iv.1 iv.2)

/-- Executable structural policy refinement check mirroring `tcb-rs` `refinement_check`. -/
def decidePolicyRefinement (base refined : PolicyView) : Bool :=
  let live := liveActions refined
  if live.isEmpty then true
  else
    listSubset live base.allowedActions &&
    listSubset refined.resourceAllowlist base.resourceAllowlist &&
    listSubset refined.recipientAllowlist base.recipientAllowlist &&
    live.all (fun a =>
      let rIv := policyInterval refined a
      let bIv := policyInterval base a
      (!(base.amountActions.contains a) || refined.amountActions.contains a) &&
      extDecLe bIv.1 bIv.2 &&
      extDecLe bIv.1 rIv.1 &&
      extDecLe rIv.2 bIv.2 &&
      (!base.requireTrustedProvenance ||
        (refined.requireTrustedProvenance &&
         listSubset (privilegedFor base a) (privilegedFor refined a))))

/-- Operational semantics of a policy admitting a concrete action tuple. -/
def policyAdmits (p : PolicyView) (a res rec : String) (amt : ExtDec)
    (trustedArgs : List String) : Prop :=
  a ∈ p.allowedActions ∧
  res ∈ p.resourceAllowlist ∧
  rec ∈ p.recipientAllowlist ∧
  extDecLe (policyInterval p a).1 amt = true ∧
  extDecLe amt (policyInterval p a).2 = true ∧
  (p.requireTrustedProvenance = true → ∀ m, m ∈ privilegedFor p a → m ∈ trustedArgs)

/-- Soundness of `decidePolicyRefinement`:
    If `decidePolicyRefinement base refined = true`, then every concrete action admitted
    by `refined` is also admitted by `base` (monotonic non-relaxation). -/
theorem decidePolicyRefinement_sound
    {base refined : PolicyView} {a res rec : String} {amt : ExtDec}
    {trustedArgs : List String}
    (href : decidePolicyRefinement base refined = true)
    (hadm : policyAdmits refined a res rec amt trustedArgs) :
    policyAdmits base a res rec amt trustedArgs := by
  obtain ⟨ha, hres, hrec, hlo, hhi, hprov⟩ := hadm
  have hliveLoHi : extDecLe (policyInterval refined a).1 (policyInterval refined a).2 = true :=
    extDecLe_trans hlo hhi
  have haLive : a ∈ liveActions refined := by
    unfold liveActions
    rw [List.mem_filter]
    exact ⟨ha, hliveLoHi⟩
  unfold decidePolicyRefinement at href
  have hnotEmpty : (liveActions refined).isEmpty = false := by
    cases h : liveActions refined with
    | nil => rw [h] at haLive; cases haLive
    | cons _ _ => rfl
  simp only [hnotEmpty, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at href
  have hActSub := listSubset_sound href.1.1.1 a haLive
  have hResSub := listSubset_sound href.1.1.2 res hres
  have hRecSub := listSubset_sound href.1.2 rec hrec
  have hAll := href.2
  rw [List.all_eq_true] at hAll
  have hForA := hAll a haLive
  simp only [Bool.and_eq_true] at hForA
  have hBLoRLo : extDecLe (policyInterval base a).1 (policyInterval refined a).1 = true := hForA.1.1.2
  have hRHiBHi : extDecLe (policyInterval refined a).2 (policyInterval base a).2 = true := hForA.1.2
  have hProvCheck := hForA.2
  refine ⟨hActSub, hResSub, hRecSub, extDecLe_trans hBLoRLo hlo, extDecLe_trans hhi hRHiBHi, ?_⟩
  intro hBaseProv m hm
  simp only [hBaseProv, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hProvCheck
  exact hprov hProvCheck.1 m (listSubset_sound hProvCheck.2 m hm)

/-- Policy anchor input for lineage verification.
    Cryptographic flags (`sigValid`, `hashValid`, `prevHashValid`, `seqValid`)
    are supplied by the trusted cryptographic boundary outside Lean. -/
structure PolicyAnchorInput where
  policy : PolicyView
  sigValid : Bool
  hashValid : Bool
  prevHashValid : Bool
  seqValid : Bool
  deriving DecidableEq, Repr

def decidePolicyLineageAux (root prev : PolicyView) : List PolicyAnchorInput → Bool
  | [] => true
  | anc :: rest =>
    anc.sigValid &&
    anc.hashValid &&
    anc.prevHashValid &&
    anc.seqValid &&
    decidePolicyRefinement prev anc.policy &&
    decidePolicyRefinement root anc.policy &&
    decidePolicyLineageAux root anc.policy rest

/-- Executable policy-lineage decision procedure. -/
def decidePolicyLineage : List PolicyAnchorInput → Bool
  | [] => false
  | root :: rest =>
    root.sigValid &&
    root.hashValid &&
    root.prevHashValid &&
    root.seqValid &&
    decidePolicyLineageAux root.policy root.policy rest

private theorem decidePolicyLineageAux_sound
    (root prev : PolicyView) (rest : List PolicyAnchorInput)
    (hok : decidePolicyLineageAux root prev rest = true)
    (hprev : ∀ a res rec amt t, policyAdmits prev a res rec amt t → policyAdmits root a res rec amt t) :
    ∀ anc ∈ rest, ∀ a res rec amt t,
      policyAdmits anc.policy a res rec amt t → policyAdmits root a res rec amt t := by
  induction rest generalizing prev with
  | nil =>
    intro _ hmem; cases hmem
  | cons hd tl ih =>
    unfold decidePolicyLineageAux at hok
    simp only [Bool.and_eq_true] at hok
    have hRefRoot : decidePolicyRefinement root hd.policy = true := hok.1.2
    have hTail : decidePolicyLineageAux root hd.policy tl = true := hok.2
    have hHd : ∀ a res rec amt t,
        policyAdmits hd.policy a res rec amt t → policyAdmits root a res rec amt t :=
      fun _ _ _ _ _ hadm => decidePolicyRefinement_sound hRefRoot hadm
    intro anc hmem
    cases hmem with
    | head => exact hHd
    | tail _ htl => exact ih hd.policy hTail hHd anc htl

/-- Soundness of `decidePolicyLineage`:
    If `decidePolicyLineage (root :: rest) = true`, then every action admitted by any
    anchor in `root :: rest` is admitted by `root.policy`. -/
theorem decidePolicyLineage_sound
    {root : PolicyAnchorInput} {rest : List PolicyAnchorInput}
    (hok : decidePolicyLineage (root :: rest) = true) :
    ∀ anc ∈ (root :: rest), ∀ a res rec amt t,
      policyAdmits anc.policy a res rec amt t → policyAdmits root.policy a res rec amt t := by
  unfold decidePolicyLineage at hok
  simp only [Bool.and_eq_true] at hok
  have hAux := decidePolicyLineageAux_sound root.policy root.policy rest hok.2 (fun _ _ _ _ _ h => h)
  intro anc hmem
  cases hmem with
  | head => exact fun _ _ _ _ _ h => h
  | tail _ htl => exact hAux anc htl

end VerboundSpec.DecisionCore
