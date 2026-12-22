/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.HonestTraversal
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.QueryBounds

/-!
# The honest permutation budget of the compiler

The compiler spends one rate-block budget per encoded move along the selected protocol branch.
Add the salt absorption budget to get a worst-case bound for the complete tagged prover.
The source prover's local and ambient computation is included in the traversal.

## Main results

* `runProverFromStartTagged_bound` gives the full execution bound from `Codec.HasHonestBudget`.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {U : Type} [SpongeUnit U] [SpongeSize U]

/-- The number of rate blocks covering `n` units, `⌈n / R⌉`. -/
def rateBlocks (U : Type) [SpongeSize U] (n : Nat) : Nat :=
  (n + SpongeSize.R U - 1) / SpongeSize.R U

/-- Every branch of the codec fits within the given honest permutation budget, before salt
absorption. Each occurrence spends the rate blocks of its encoded length. -/
def Codec.HasHonestBudget : (protocol : ProtocolSpec) → Codec protocol U → Nat → Prop
  | .pure _, _, _ => True
  | .liftBind (.message X) rest, codec, bound =>
      let length := codec.messageSize ⟨.inl (), rfl⟩
      let cost := rateBlocks U length
      cost ≤ bound ∧
        ∀ message : X, Codec.HasHonestBudget (rest message) (codec.child message) (bound - cost)
  | .liftBind (.challenge _) rest, codec, bound =>
      let length := codec.challengeSize ⟨.inl (), rfl⟩
      let cost := rateBlocks U length
      cost ≤ bound ∧ Codec.HasHonestBudget (rest ()) (codec.child ()) (bound - cost)

namespace HonestBudget

variable {ι StmtIn : Type} {ambient : OracleSpec ι}

/-- Honest calls of the tagged prover: normal and programmed forward permutation calls. -/
abbrev HonestCall (q : (CapacityMonitor.HonestSpec (TaggedProver.Full ambient StmtIn U)
    (CanonicalSpongeState U)).Domain) : Prop :=
  q.isRight = true

/-- The forward permutation slot as a decidable predicate. -/
def forwardSlot : (TaggedProver.Full ambient StmtIn U).Domain → Bool
  | .inr (.inr (.inr (.inl _))) => true
  | _ => false

omit [SpongeUnit U] in
/-- A routed computation without forward calls makes no honest call. -/
private theorem route_free {α : Type} {X : OracleComp (TaggedProver.Full ambient StmtIn U) α}
    (hX : AllQueriesSatisfy X
      (fun t => ¬ HonestTraversal.IsForward (ambient := ambient) t)) :
    IsQueryBoundP (simulateQ TaggedProver.route X)
      (HonestCall (ambient := ambient) (StmtIn := StmtIn) (U := U)) 0 := by
  have h := (isQueryBoundP_zero_iff (simulateQ TaggedProver.route X)
    (fun t => Sum.isLeft t = true)).mpr (HonestTraversal.allQueries_route_left hX)
  convert h using 2 with t
  cases t <;> simp [HonestCall]

omit [SpongeUnit U] in
/-- A lifted forward-permutation computation makes as many forward calls as permutation calls. -/
private theorem lift_forward {α : Type}
    {X : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α} {n : Nat}
    (hX : IsTotalQueryBound X n) :
    IsQueryBoundP (liftForwardPermutation (ambient := ambient) (StmtIn := StmtIn) X)
      (fun t => forwardSlot (ambient := ambient) (StmtIn := StmtIn) (U := U) t = true) n := by
  unfold liftForwardPermutation
  simpa only [Nat.mul_one] using IsQueryBoundP.simulateQ_of_step_le_total (step := 1) hX
    (q := fun t => forwardSlot (ambient := ambient) (StmtIn := StmtIn) (U := U) t = true)
    fun t => (isQueryBoundP_query_iff _ _ _).mpr fun _ => Nat.one_pos

omit [SpongeUnit U] in
/-- Normal routing of forward calls charges one honest call per forward call. -/
private theorem route_forward {α : Type} {X : OracleComp (TaggedProver.Full ambient StmtIn U) α}
    {n : Nat} (hX : IsQueryBoundP X
      (fun t => forwardSlot (ambient := ambient) (StmtIn := StmtIn) (U := U) t = true) n) :
    IsQueryBoundP (simulateQ TaggedProver.route X)
      (HonestCall (ambient := ambient) (StmtIn := StmtIn) (U := U)) n := by
  refine hX.simulateQ_of_step (fun t ht => ?_) (fun t ht => ?_)
  · rcases t with q | q | q | q | q <;> simp_all [forwardSlot, TaggedProver.route,
      isQueryBoundP_query_iff]
  · rcases t with q | q | q | q | q <;> simp_all [forwardSlot, TaggedProver.route,
      isQueryBoundP_query_iff]

omit [SpongeUnit U] in
/-- Programming routing of forward calls charges one honest call per forward call. -/
private theorem routeProgram_forward {α : Type}
    {X : OracleComp (TaggedProver.Full ambient StmtIn U) α}
    {n : Nat} (hX : IsQueryBoundP X
      (fun t => forwardSlot (ambient := ambient) (StmtIn := StmtIn) (U := U) t = true) n) :
    IsQueryBoundP (simulateQ TaggedProver.routeProgram X)
      (HonestCall (ambient := ambient) (StmtIn := StmtIn) (U := U)) n := by
  refine hX.simulateQ_of_step (fun t ht => ?_) (fun t ht => ?_)
  · rcases t with q | q | q | q | q <;> simp_all [forwardSlot,
      TaggedProver.routeProgram, isQueryBoundP_query_iff]
  · rcases t with q | q | q | q | q <;> simp_all [forwardSlot,
      TaggedProver.routeProgram, isQueryBoundP_query_iff]

/-- Every move on the prover's sampled path uses its branch budget. The terminal computation
is included and makes no counted permutation call. -/
private theorem runProverSpongeTagged_bound {Out : Type} : (protocol : ProtocolSpec) →
    (codec : Codec protocol U) → (bound : Nat) → Codec.HasHonestBudget protocol codec bound →
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) →
    (sponge : CanonicalDuplexSponge U) →
    IsQueryBoundP (TaggedProver.runProverSpongeTagged (StmtIn := StmtIn) protocol codec
      prover sponge) (HonestCall (ambient := ambient) (StmtIn := StmtIn) (U := U)) bound
  | .pure _, _, bound, _, prover, sponge => by
    rw [TaggedProver.runProverSpongeTagged]
    exact (isQueryBoundP_bind (route_free (HonestTraversal.allQueries_liftAmbient prover))
      fun _ _ => isQueryBoundP_pure _ _ 0).mono (Nat.zero_le bound)
  | .liftBind (.message X) rest, codec, bound, hbound, prover, sponge => by
    simp only [Codec.HasHonestBudget] at hbound
    obtain ⟨hCost, hRest⟩ := hbound
    rw [TaggedProver.runProverSpongeTagged]
    refine isQueryBoundP_bind_le
      (p := HonestCall (ambient := ambient) (StmtIn := StmtIn) (U := U)) (n := 0)
      (route_free (HonestTraversal.allQueries_liftAmbient _)) (m := bound)
      (fun result _ => ?_) (Nat.zero_add _).le
    rcases result with ⟨message, nextProver⟩
    dsimp only
    let cost := rateBlocks U (codec.messageSize ⟨.inl (), rfl⟩)
    refine isQueryBoundP_bind_le
      (p := HonestCall (ambient := ambient) (StmtIn := StmtIn) (U := U))
      (n := cost) (m := bound - cost) ?_ (fun next _ => ?_) (Nat.add_sub_of_le hCost).le
    · refine route_forward (lift_forward ?_)
      simpa only [cost, rateBlocks, Vector.length_toList] using
        DuplexSponge.absorb_isTotalQueryBound_blocks sponge
          (codec.encode ⟨.inl (), rfl⟩ message).toList
    · have h := runProverSpongeTagged_bound (rest message) (codec.child message)
        (bound - cost) (hRest message) nextProver next
      exact (isQueryBoundP_bind h (fun z _ => by
        rcases z with ⟨path, out⟩
        exact isQueryBoundP_pure _ _ 0)).mono (Nat.add_zero _).le
  | .liftBind (.challenge C) rest, codec, bound, hbound, prover, sponge => by
    simp only [Codec.HasHonestBudget] at hbound
    obtain ⟨hCost, hRest⟩ := hbound
    rw [TaggedProver.runProverSpongeTagged]
    refine isQueryBoundP_bind_le
      (p := HonestCall (ambient := ambient) (StmtIn := StmtIn) (U := U)) (n := 0)
      (route_free (HonestTraversal.allQueries_liftAmbient _)) (m := bound)
      (fun continuations _ => ?_) (Nat.zero_add _).le
    let cost := rateBlocks U (codec.challengeSize ⟨.inl (), rfl⟩)
    refine isQueryBoundP_bind_le
      (p := HonestCall (ambient := ambient) (StmtIn := StmtIn) (U := U))
      (n := cost) (m := bound - cost) ?_ (fun z _ => ?_) (Nat.add_sub_of_le hCost).le
    · refine routeProgram_forward (lift_forward ?_)
      exact DuplexSponge.squeeze_isTotalQueryBound_blocks sponge
        (codec.challengeSize ⟨.inl (), rfl⟩)
    · rcases z with ⟨encoded, next⟩
      have h := runProverSpongeTagged_bound (rest ()) (codec.child ())
        (bound - cost) hRest (continuations (codec.decode ⟨.inl (), rfl⟩ encoded)) next
      exact (isQueryBoundP_bind h (fun z _ => by
        rcases z with ⟨path, out⟩
        exact isQueryBoundP_pure _ _ 0)).mono (Nat.add_zero _).le

/-- The complete tagged prover, including salt absorption, makes at most
`⌈δ / R⌉ + bound` permutation calls on every execution. -/
theorem runProverFromStartTagged_bound {δ : Nat} {Out : Type} {protocol : ProtocolSpec}
    (codec : Codec protocol U) (bound : Nat) (hbound : Codec.HasHonestBudget protocol codec bound)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ)) (stmt : StmtIn)
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) :
    IsQueryBoundP (TaggedProver.runProverFromStartTagged codec sampleSalt stmt
      prover) (HonestCall (ambient := ambient) (StmtIn := StmtIn) (U := U))
      (rateBlocks U δ + bound) := by
  unfold TaggedProver.runProverFromStartTagged
  refine isQueryBoundP_bind_le
    (p := HonestCall (ambient := ambient) (StmtIn := StmtIn) (U := U)) (n := 0)
    (route_free (HonestTraversal.allQueries_start stmt))
    (m := rateBlocks U δ + bound) (fun sponge0 _ => ?_) (Nat.zero_add _).le
  refine isQueryBoundP_bind_le
    (p := HonestCall (ambient := ambient) (StmtIn := StmtIn) (U := U)) (n := 0)
    (route_free (HonestTraversal.allQueries_liftAmbient _))
    (m := rateBlocks U δ + bound) (fun salt _ => ?_) (Nat.zero_add _).le
  refine isQueryBoundP_bind_le
    (p := HonestCall (ambient := ambient) (StmtIn := StmtIn) (U := U))
    (n := rateBlocks U δ) (m := bound) ?_ (fun sponge _ => ?_) le_rfl
  · refine route_forward (lift_forward ?_)
    simpa only [rateBlocks, Vector.length_toList] using
      DuplexSponge.absorb_isTotalQueryBound_blocks sponge0 salt.toList
  · have h := runProverSpongeTagged_bound (StmtIn := StmtIn) protocol codec bound hbound
      prover sponge
    exact (isQueryBoundP_bind h (fun z _ => by
      rcases z with ⟨path, out⟩
      exact isQueryBoundP_pure _ _ 0)).mono (Nat.add_zero _).le

end HonestBudget

end Interactive.DuplexSponge
