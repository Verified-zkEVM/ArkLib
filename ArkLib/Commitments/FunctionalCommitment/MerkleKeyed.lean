/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: cgmello
-/
module

public import ArkLib.Commitments.FunctionalCommitment.JointBinding
public import ArkLib.Commitments.FunctionalCommitment.Merkle
public import VCVio.CryptoFoundations.HardnessAssumptions.CollisionResistance
public import VCVio.CryptoFoundations.MerkleTree.Inductive.Binding

/-!
# Merkle trees over a keyed hash as a functional commitment

This file presents VCVio's inductive Merkle tree over a keyed hash family
`H : KeyedHashFamily K (α × α) α` as a functional commitment with no shared oracle
(`emptySpec0`). Setup samples a key `k ← H.keygen`, nodes are hashed with `H.hash k`, and an
opening at a leaf index is its authentication path, checked by recomputing the root. Leaves are
raw digests, as in `FunctionalCommitment.Merkle`.

Binding holds in the standard model: it reduces to the keyed collision resistance of `H`, with an
explicit reduction. `ArkLib.Commitments.FunctionalCommitment.MerkleBinding` bounds binding of
`FunctionalCommitment.Merkle.functionalCommitment` in the random-oracle model instead.

## Main definitions

* `FunctionalCommitment.KeyedMerkle.functionalCommitment`: the keyed Merkle tree as a
  functional commitment to `LeafData α s`, with verifier `FunctionalCommitment.KeyedMerkle.check`.
* `FunctionalCommitment.KeyedMerkle.findPairCollision`: search the claims of a binding adversary
  for two accepted claims at one leaf index with different values, and walk their authentication
  paths to a hash collision.
* `FunctionalCommitment.KeyedMerkle.reduction`: the keyed collision finder built from a plain
  binding adversary.

## Main statements

* `FunctionalCommitment.KeyedMerkle.correctness`: adaptive correctness with error `0`.
* `FunctionalCommitment.KeyedMerkle.findPairCollision_isSome`: if every claim opens to one root
  and no leaf data answers all claims, the search finds a collision.
* `FunctionalCommitment.KeyedMerkle.plainFixedClaimBindingAdvantage_le_keyedCRAdvantage`: the
  plain fixed-claim binding advantage of `B` is at most the keyed collision-resistance advantage
  of `reduction H s B`.
* `FunctionalCommitment.KeyedMerkle.fixedClaimBindingAdvantage_le_keyedCRAdvantage`: the same for
  every fixed-claim adversary, through `toPlainAdversary`.
* `FunctionalCommitment.KeyedMerkle.fixedClaimBinding` and
  `FunctionalCommitment.KeyedMerkle.functionBinding`: the class forms, with function binding
  through `FixedClaimBinding.toFunctionBinding` and `noOpeningChallenges_oneMessage`.

## Implementation notes

The reduction runs the binding adversary on the key and compares its claims pair by pair. For
two claims at one leaf index, it walks their authentication paths with
`InductiveMerkleTree.findCollision` until it finds two distinct inputs with the same hash. The
search compares leaf indices with `FunctionalCommitment.KeyedMerkle.decEqLeafIndex`, so the
reduction is computable. The bounds relate advantages and say nothing about running time: a
bound in terms of time is left to a cost model for `OracleComp`. The search makes at most `L²`
path walks, and each walk recomputes subtree roots, so it evaluates the hash `O(depth²)` times.

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

open OracleComp OracleSpec Interactive Interaction BinaryTree InductiveMerkleTree
  CollisionResistance MeasureTheory
open scoped ENNReal

namespace FunctionalCommitment.KeyedMerkle

variable {K α : Type} (H : KeyedHashFamily K (α × α) α) (s : Skeleton)

/-- The node hash under the key `k`, in the curried form of the Merkle tree API. -/
def hashFn (k : K) : α → α → α := fun l r => H.hash k (l, r)

/-! ### Collision search -/

/-- Decide whether two leaf indices of the same skeleton are equal, constructor by constructor. -/
def decEqLeafIndex : {s : Skeleton} → (a b : SkeletonLeafIndex s) → Decidable (a = b)
  | _, .ofLeaf, .ofLeaf => isTrue rfl
  | _, .ofLeft a, .ofLeft b =>
    match decEqLeafIndex a b with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse fun e => h (by cases e; rfl)
  | _, .ofLeft _, .ofRight _ => isFalse fun e => by cases e
  | _, .ofRight _, .ofLeft _ => isFalse fun e => by cases e
  | _, .ofRight a, .ofRight b =>
    match decEqLeafIndex a b with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse fun e => h (by cases e; rfl)

/-- Leaf indices of a skeleton have decidable equality, by `decEqLeafIndex`. -/
instance : DecidableEq (SkeletonLeafIndex s) := decEqLeafIndex

/-- A claim as a plain binding adversary outputs it: a leaf index, a claimed leaf value and an
authentication path. -/
abbrev PlainClaim := (idx : SkeletonLeafIndex s) × α × List.Vector α idx.depth

variable [DecidableEq α]

/-- Walk the paths of two claims at the same leaf index with `findCollision`. Claims at different
indices give `none`. -/
def pairCollision (h : α → α → α) :
    PlainClaim (α := α) s → PlainClaim (α := α) s → Option (α × α × α × α)
  | ⟨idx₁, x, p₁⟩, ⟨idx₂, y, p₂⟩ =>
    if hidx : idx₁ = idx₂ then findCollision h idx₁ p₁ (hidx ▸ p₂) x y else none

/-- Search all ordered pairs of claims for a collision. -/
def findPairCollision (h : α → α → α) {L : ℕ}
    (claims : Fin L → PlainClaim (α := α) s) : Option (α × α × α × α) :=
  (List.finRange L).findSome? fun i =>
    (List.finRange L).findSome? fun j => pairCollision s h (claims i) (claims j)

variable {s} in
/-- Two claims at the same leaf index give `findCollision` on their paths. -/
theorem pairCollision_mk_same (h : α → α → α) (idx : SkeletonLeafIndex s) (x y : α)
    (p₁ p₂ : List.Vector α idx.depth) :
    pairCollision s h ⟨idx, x, p₁⟩ ⟨idx, y, p₂⟩ = findCollision h idx p₁ p₂ x y :=
  dite_eq_left rfl

variable {s} in
/-- Two claims at different leaf indices give `none`. -/
theorem pairCollision_mk_ne (h : α → α → α) {idx₁ idx₂ : SkeletonLeafIndex s} (x y : α)
    (p₁ : List.Vector α idx₁.depth) (p₂ : List.Vector α idx₂.depth) (hidx : idx₁ ≠ idx₂) :
    pairCollision s h ⟨idx₁, x, p₁⟩ ⟨idx₂, y, p₂⟩ = none :=
  dite_eq_right hidx

variable {s} in
/-- Every tuple that `pairCollision` returns is a collision for `h`. -/
theorem pairCollision_sound (h : α → α → α) {c₁ c₂ : PlainClaim (α := α) s}
    {l₁ r₁ l₂ r₂ : α} (hc : pairCollision s h c₁ c₂ = some (l₁, r₁, l₂, r₂)) :
    Collision h l₁ r₁ l₂ r₂ := by
  obtain ⟨idx₁, x, p₁⟩ := c₁
  obtain ⟨idx₂, y, p₂⟩ := c₂
  by_cases hidx : idx₁ = idx₂
  · subst hidx
    rw [pairCollision_mk_same] at hc
    exact findCollision_sound h _ _ _ _ _ _ _ _ _ hc
  · rw [pairCollision_mk_ne h x y p₁ p₂ hidx] at hc
    cases hc

variable {s} in
/-- Every tuple that `findPairCollision` returns is a collision for `h`. -/
theorem findPairCollision_sound (h : α → α → α) {L : ℕ} {claims : Fin L → PlainClaim (α := α) s}
    {l₁ r₁ l₂ r₂ : α} (hc : findPairCollision s h claims = some (l₁, r₁, l₂, r₂)) :
    Collision h l₁ r₁ l₂ r₂ := by
  obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some hc
  obtain ⟨j, -, hj⟩ := List.exists_of_findSome?_eq_some hi
  exact pairCollision_sound h hj

variable {s} in
/-- If every claim opens to `root` and no leaf data answers all claims, the search finds a
collision. -/
theorem findPairCollision_isSome (h : α → α → α) {L : ℕ} (root : α)
    (claims : Fin L → PlainClaim (α := α) s)
    (hacc : ∀ i, getPutativeRootWithHash (claims i).1 (claims i).2.1 (claims i).2.2 h = root)
    (hnc : ¬ ConsistentData (I := Merkle.leafInterface α s)
      fun i => ⟨(claims i).1, (claims i).2.1⟩) :
    ∃ c, findPairCollision s h claims = some c := by
  cases hf : findPairCollision s h claims with
  | some c => exact ⟨c, rfl⟩
  | none =>
    exfalso
    refine hnc (Merkle.exists_leafData_of_agree α s root _ fun i j hij => ?_)
    by_contra hne
    have hnone : pairCollision s h (claims i) (claims j) = none := by
      simp only [findPairCollision, List.findSome?_eq_none_iff] at hf
      exact hf i (List.mem_finRange i) j (List.mem_finRange j)
    have hi := hacc i
    have hj := hacc j
    rcases hci : claims i with ⟨qi, xi, πi⟩
    rcases hcj : claims j with ⟨qj, xj, πj⟩
    rw [hci] at hi hij hne hnone
    rw [hcj] at hj hij hne hnone
    subst hij
    obtain ⟨l₁, r₁, l₂, r₂, hfind, -⟩ :=
      getPutativeRootWithHash_binding_collision h _ πi πj xi xj hne (hi.trans hj.symm)
    rw [pairCollision_mk_same, hfind] at hnone
    cases hnone

/-! ### The scheme -/

/-- Read a collision search result as a pair of hash inputs. Without a result it returns a pair
of equal inputs, which is never a collision. -/
def toPair (root : α) : Option (α × α × α × α) → (α × α) × (α × α)
  | some (l₁, r₁, l₂, r₂) => ((l₁, r₁), (l₂, r₂))
  | none => ((root, root), (root, root))

/-- The Merkle check under the key `k`: recompute the root from the leaf value and the
authentication path, and compare it with the commitment. It makes no oracle query. -/
def check (k : K) (root : α) (idx : SkeletonLeafIndex s) (leaf : α)
    (proof : List.Vector α idx.depth) : OracleComp emptySpec0 Bool :=
  pure (decide (getPutativeRootWithHash idx leaf proof (hashFn H k) = root))

/-- The Merkle tree over the keyed hash `H` as a functional commitment. Setup samples a key,
commit builds the hash tree and returns its root, and the opening proof at `idx` is the
authentication path. It is reducible so that lemmas about `oneMessage` apply to it. -/
abbrev functionalCommitment :
    FunctionalCommitment emptySpec0 (LeafData α s) (Merkle.leafInterface α s) :=
  oneMessage (PP := K) (Cm := α) (Aux := FullData α s)
    (Proof := fun idx => List.Vector α idx.depth)
    (liftComp H.keygen (unifSpec + emptySpec0))
    (fun k d => pure ((buildMerkleTreeWithHash d (hashFn H k)).getRootValue,
      buildMerkleTreeWithHash d (hashFn H k)))
    (fun _ _ _ tree idx => pure (generateProof tree idx))
    (check H s)

/-- The keyed Merkle functional commitment satisfies adaptive correctness with error `0` for every
initial state, ambient implementation, challenge sampler and set of data choosers. -/
theorem correctness {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl emptySpec0 (StateT σ ProbComp))
    (chal : (functionalCommitment H s).ChallengeSampler)
    (Adv : Set (functionalCommitment H s).DataChooser) :
    (functionalCommitment H s).Correctness init impl chal Adv 0 := by
  refine correctness_oneMessage _ _ _ _ ?_ init impl chal Adv
  intro pp _ d ca hca q π hπ b hb
  simp only [support_pure, Set.mem_singleton_iff] at hca hπ
  subst hca hπ
  simp only [check, support_pure, Set.mem_singleton_iff] at hb
  subst hb
  simp only [decide_eq_true_eq]
  exact functional_completeness q d (hashFn H pp)

/-! ### The reduction -/

/-- The reduction from a plain binding adversary `B` to keyed collision resistance: run `B` on
the key, then search its claims for a collision with `findPairCollision`. -/
def reduction {L : ℕ}
    (B : PlainAdversary emptySpec0 K α (I := Merkle.leafInterface α s)
      (fun idx => List.Vector α idx.depth) L) :
    KeyedCRAdversary K (α × α) := fun k =>
  (fun out => toPair out.1 (findPairCollision s (hashFn H k) out.2)) <$>
    simulateQ coinsImpl (B k)

variable {s} in
/-- A winning outcome of the plain game under the key `k` makes the reduction's pair a collision
for `H.hash k`. -/
theorem toPair_collision_of_win (k : K) {L : ℕ} (root : α)
    (claims : Fin L → PlainClaim (α := α) s)
    (hacc : ∀ i, getPutativeRootWithHash (claims i).1 (claims i).2.1 (claims i).2.2
      (hashFn H k) = root)
    (hnc : ¬ ConsistentData (I := Merkle.leafInterface α s)
      fun i => ⟨(claims i).1, (claims i).2.1⟩) :
    (toPair root (findPairCollision s (hashFn H k) claims)).1 ≠
        (toPair root (findPairCollision s (hashFn H k) claims)).2 ∧
      H.hash k (toPair root (findPairCollision s (hashFn H k) claims)).1 =
        H.hash k (toPair root (findPairCollision s (hashFn H k) claims)).2 := by
  obtain ⟨⟨l₁, r₁, l₂, r₂⟩, hc⟩ := findPairCollision_isSome (hashFn H k) root claims hacc hnc
  rw [hc]
  exact findPairCollision_sound (hashFn H k) hc

variable {s} in
/-- If the outcome of the plain game for the key `k` and the adversary output `out` wins, the
reduction's pair is a collision for `H.hash k`. -/
theorem collision_of_wins (k : K) {L : ℕ} (out : α × (Fin L → PlainClaim (α := α) s))
    (hw : BindingOutcome.Wins (I := Merkle.leafInterface α s)
      (⟨fun i => ⟨(out.2 i).1, (out.2 i).2.1⟩,
        decide (∀ i, decide (getPutativeRootWithHash (out.2 i).1 (out.2 i).2.1 (out.2 i).2.2
          (hashFn H k) = out.1) = true)⟩ : BindingOutcome (Merkle.leafInterface α s) L)) :
    (toPair out.1 (findPairCollision s (hashFn H k) out.2)).1 ≠
        (toPair out.1 (findPairCollision s (hashFn H k) out.2)).2 ∧
      H.hash k (toPair out.1 (findPairCollision s (hashFn H k) out.2)).1 =
        H.hash k (toPair out.1 (findPairCollision s (hashFn H k) out.2)).2 :=
  toPair_collision_of_win H k out.1 out.2
    (fun i => by simpa using of_decide_eq_true hw.1 i) hw.2

/-- Comparing events of two continuations with different result types on every possible output
compares the composed events. -/
private theorem evalDist_bind_apply_mono_of_support₂
    {ι : Type} {α' β γ : Type} {spec : OracleSpec.{0, 0} ι} [OracleSpec.AnswerMeasure spec]
    [MeasurableSpace β] [MeasurableSpace γ]
    (mx : OracleComp spec α') (f : α' → OracleComp spec β) (g : α' → OracleComp spec γ)
    {S : Set β} {T : Set γ} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hfg : ∀ a ∈ support mx, 𝒟[f a] S ≤ 𝒟[g a] T) :
    𝒟[mx >>= f] S ≤ 𝒟[mx >>= g] T := by
  induction mx using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using hfg a (by simp)
  | query_bind t k ih =>
    let : MeasurableSpace (spec.Range t) := ⊤
    rw [bind_assoc, bind_assoc, evalDist_bind_of_discrete, evalDist_bind_of_discrete,
      Measure.bind_apply hS Measurable.of_discrete.aemeasurable,
      Measure.bind_apply hT Measurable.of_discrete.aemeasurable]
    exact lintegral_mono fun u ↦ ih u fun a ha ↦
      hfg a (MonadAttach.mem_support_bind.mpr ⟨u, by simp, ha⟩)

/-- The plain fixed-claim binding advantage of `B` is at most the keyed collision-resistance
advantage of `reduction H s B`, for every initial state and ambient implementation. -/
theorem plainFixedClaimBindingAdvantage_le_keyedCRAdvantage {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl emptySpec0 (StateT σ ProbComp)) (L : ℕ)
    (B : PlainAdversary emptySpec0 K α (I := Merkle.leafInterface α s)
      (fun idx => List.Vector α idx.depth) L) :
    plainFixedClaimBindingAdvantage (liftComp H.keygen (unifSpec + emptySpec0)) (check H s)
        init impl L B ≤
      keyedCRAdvantage H (reduction H s B) := by
  rw [plainFixedClaimBindingAdvantage, runGame_emptySpec0, _root_.map_bind,
    OracleComp.prEvent_bind_const, keyedCRAdvantage, keyedCRExperiment, prEvent_def]
  simp only [plainFixedClaimBindingGame, reduction, check, liftComp_pure, Fin.mOfFn_pure,
    LawfulMonad.pure_bind, simulateQ_bind, simulateQ_pure, coinsImpl,
    QueryImpl.simulateQ_add_liftComp_left, simulateQ_ofLift_eq_self,
    _root_.map_bind, map_pure, bind_map_left]
  refine evalDist_bind_apply_mono_of_support₂ _ _ _ (measurableSet_singleton _)
    (measurableSet_singleton _) fun k _ => ?_
  refine evalDist_bind_apply_mono_of_support₂ _ _ _ (measurableSet_singleton _)
    (measurableSet_singleton _) fun out _ => ?_
  have himp := collision_of_wins H k out
  simp only [evalDist_pure, Measure.dirac_apply, Set.indicator]
  split_ifs <;> simp_all

/-! ### Binding -/

/-- Every fixed-claim adversary `A` against the keyed Merkle commitment has binding advantage at
most the keyed collision-resistance advantage of `reduction H s (toPlainAdversary A)`. -/
theorem fixedClaimBindingAdvantage_le_keyedCRAdvantage {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl emptySpec0 (StateT σ ProbComp))
    (chal : (functionalCommitment H s).ChallengeSampler) (L : ℕ)
    (A : (functionalCommitment H s).FixedClaimAdversary L) :
    (functionalCommitment H s).fixedClaimBindingAdvantage init impl chal L A ≤
      keyedCRAdvantage H (reduction H s (toPlainAdversary A)) := by
  change (oneMessage _ _ _ (check H s)).fixedClaimBindingAdvantage init impl chal L A ≤ _
  rw [fixedClaimBindingAdvantage_oneMessage]
  exact plainFixedClaimBindingAdvantage_le_keyedCRAdvantage H s init impl L _

/-- Fixed-claim binding against a class `Adv` whose reductions land in a class `C` of keyed
collision finders, each with advantage at most `ε`. -/
theorem fixedClaimBinding {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl emptySpec0 (StateT σ ProbComp))
    (chal : (functionalCommitment H s).ChallengeSampler) (L : ℕ)
    (Adv : Set ((functionalCommitment H s).FixedClaimAdversary L))
    (C : Set (KeyedCRAdversary K (α × α))) (ε : ℝ≥0∞)
    (hC : ∀ B ∈ C, keyedCRAdvantage H B ≤ ε)
    (hAdv : ∀ A ∈ Adv, reduction H s (toPlainAdversary A) ∈ C) :
    (functionalCommitment H s).FixedClaimBinding init impl chal L Adv ε := fun A hA =>
  (fixedClaimBindingAdvantage_le_keyedCRAdvantage H s init impl chal L A).trans
    (hC _ (hAdv A hA))

/-- Function binding against joint adversaries whose fixed-claim translations reduce into a class
`C` of keyed collision finders, each with advantage at most `ε`. One-message openings have no
challenges, so later claims gain nothing from earlier ones. -/
theorem functionBinding {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl emptySpec0 (StateT σ ProbComp))
    (chal : (functionalCommitment H s).ChallengeSampler) (L : ℕ)
    (J : Set ((functionalCommitment H s).JointAdversary L))
    (C : Set (KeyedCRAdversary K (α × α))) (ε : ℝ≥0∞)
    (hC : ∀ B ∈ C, keyedCRAdvantage H B ≤ ε)
    (hJ : ∀ A ∈ J, reduction H s (toPlainAdversary
      (A.toFixedClaim (noOpeningChallenges_oneMessage _ _ _ _))) ∈ C) :
    (functionalCommitment H s).FunctionBinding init impl chal L J ε :=
  (fixedClaimBinding H s init impl chal L
      {A | reduction H s (toPlainAdversary A) ∈ C} C ε hC fun _ hA => hA).toFunctionBinding
    (noOpeningChallenges_oneMessage _ _ _ _) hJ

end FunctionalCommitment.KeyedMerkle
