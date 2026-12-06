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

When every encoded length depends only on its position in a static schedule, the honest DSFS
prover makes at most `⌈δ / R⌉ + Σ ⌈ℓᵢ / R⌉` forward permutation calls, where `ℓᵢ` ranges over
the encoded lengths of all prover messages and verifier challenges. This is the fixed honest
budget `H` of the first zero-knowledge hybrid.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

namespace StaticProtocol

/-- Encoded lengths at the positions of a static schedule, in schedule order. -/
def Sizes : StaticProtocol → Type
  | .done => Unit
  | .message _ tail => Nat × tail.Sizes
  | .challenge _ tail => Nat × tail.Sizes

end StaticProtocol

variable {U : Type} [SpongeUnit U] [SpongeSize U]

/-- The number of rate blocks covering `n` units, `⌈n / R⌉`. -/
def rateBlocks (U : Type) [SpongeSize U] (n : Nat) : Nat :=
  (n + SpongeSize.R U - 1) / SpongeSize.R U

/-- Every encoded length of the codec is the one listed for its schedule position, whatever the
earlier prover messages were. -/
def Codec.HasSizes : (schedule : StaticProtocol) → Codec schedule.toProtocol U →
    schedule.Sizes → Prop
  | .done, _, _ => True
  | .message X tail, codec, (n, rest) =>
      codec.messageSize (⟨.inl (), rfl⟩ : MessageNode (StaticProtocol.message X tail).toProtocol)
        = n ∧ ∀ message : X, Codec.HasSizes tail (codec.child message) rest
  | .challenge C tail, codec, (n, rest) =>
      codec.challengeSize (⟨.inl (), rfl⟩ :
        ChallengeNode plainRoles (StaticProtocol.challenge C tail).toProtocol) = n ∧
        Codec.HasSizes tail (codec.child ()) rest

/-- The rate blocks of all positions of a static schedule. -/
def honestBudget (U : Type) [SpongeSize U] : (schedule : StaticProtocol) → schedule.Sizes → Nat
  | .done, _ => 0
  | .message _ tail, (n, rest) => rateBlocks U n + honestBudget U tail rest
  | .challenge _ tail, (n, rest) => rateBlocks U n + honestBudget U tail rest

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

/-- The tagged honest prover after the salt stays within the schedule budget. -/
private theorem runProverSpongeTagged_bound : (schedule : StaticProtocol) →
    (codec : Codec schedule.toProtocol U) → (sizes : schedule.Sizes) →
    Codec.HasSizes schedule codec sizes →
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type} →
    (prover : Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut) →
    (sponge : CanonicalDuplexSponge U) →
    IsQueryBoundP (TaggedProver.runProverSpongeTagged (StmtIn := StmtIn) schedule codec
      prover sponge) (HonestCall (ambient := ambient) (StmtIn := StmtIn) (U := U))
      (honestBudget U schedule sizes)
  | .done, _, _, _, _, _, _ => isQueryBoundP_pure _ _ _
  | .message X tail, codec, (n, rest), ⟨hn, hrest⟩, _, prover, sponge => by
      simp only [TaggedProver.runProverSpongeTagged, honestBudget]
      refine isQueryBoundP_bind_le
        (p := HonestCall (ambient := ambient) (StmtIn := StmtIn) (U := U))
        (n := 0)
        (route_free (HonestTraversal.allQueries_liftAmbient _)) (m := rateBlocks U n +
          honestBudget U tail rest) (fun z _ => ?_) (Nat.zero_add _).le
      rcases z with ⟨message, nextProver⟩
      dsimp only
      split
      · refine isQueryBoundP_bind_le
          (p := HonestCall (ambient := ambient) (StmtIn := StmtIn) (U := U))
          (n := rateBlocks U n) (m := honestBudget U tail rest) ?_
          (fun next _ => ?_) le_rfl
        · refine route_forward (lift_forward ?_)
          have h := DuplexSponge.absorb_isTotalQueryBound_blocks sponge
            (codec.encode ⟨.inl (), rfl⟩ message).toList
          simpa [rateBlocks, hn] using h
        · exact (isQueryBoundP_bind (runProverSpongeTagged_bound tail (codec.child message) rest
            (hrest message) nextProver next) fun _ _ => isQueryBoundP_pure _ _ 0).mono
            (Nat.add_zero _).le
      · simp only [LawfulMonad.pure_bind]
        exact (isQueryBoundP_bind (runProverSpongeTagged_bound tail (codec.child message) rest
          (hrest message) nextProver sponge) fun _ _ => isQueryBoundP_pure _ _ 0).mono
          (by omega)
  | .challenge C tail, codec, (n, rest), ⟨hn, hrest⟩, _, prover, sponge => by
      simp only [TaggedProver.runProverSpongeTagged, honestBudget]
      split
      · exact isQueryBoundP_pure _ _ _
      · refine isQueryBoundP_bind_le
          (p := HonestCall (ambient := ambient) (StmtIn := StmtIn) (U := U))
          (n := 0)
          (route_free (HonestTraversal.allQueries_liftAmbient _)) (m := rateBlocks U n +
            honestBudget U tail rest) (fun continuations _ => ?_) (Nat.zero_add _).le
        refine isQueryBoundP_bind_le
          (p := HonestCall (ambient := ambient) (StmtIn := StmtIn) (U := U))
          (n := rateBlocks U n) (m := honestBudget U tail rest) ?_
          (fun z _ => ?_) le_rfl
        · refine routeProgram_forward (lift_forward ?_)
          have h := DuplexSponge.squeeze_isTotalQueryBound_blocks sponge
            (codec.challengeSize ⟨.inl (), rfl⟩)
          simpa [rateBlocks, hn] using h
        · exact (isQueryBoundP_bind (runProverSpongeTagged_bound tail (codec.child ()) rest
            hrest _ z.2) fun _ _ => isQueryBoundP_pure _ _ 0).mono (Nat.add_zero _).le

/-- The complete tagged honest prover, including the salt absorption, stays within
`⌈δ / R⌉` plus the schedule budget. -/
theorem runProverFromStartTagged_bound {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U) (sizes : schedule.Sizes)
    (hsizes : Codec.HasSizes schedule codec sizes)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ)) (stmt : StmtIn)
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut) :
    IsQueryBoundP (TaggedProver.runProverFromStartTagged schedule codec sampleSalt stmt
      prover) (HonestCall (ambient := ambient) (StmtIn := StmtIn) (U := U))
      (rateBlocks U δ + honestBudget U schedule sizes) := by
  unfold TaggedProver.runProverFromStartTagged
  refine isQueryBoundP_bind_le
    (p := HonestCall (ambient := ambient) (StmtIn := StmtIn) (U := U))
    (n := 0)
    (route_free (HonestTraversal.allQueries_start stmt))
    (m := rateBlocks U δ + honestBudget U schedule sizes) (fun sponge0 _ => ?_)
    (Nat.zero_add _).le
  refine isQueryBoundP_bind_le
    (p := HonestCall (ambient := ambient) (StmtIn := StmtIn) (U := U))
    (n := 0)
    (route_free (HonestTraversal.allQueries_liftAmbient _))
    (m := rateBlocks U δ + honestBudget U schedule sizes) (fun salt _ => ?_) (Nat.zero_add _).le
  refine isQueryBoundP_bind_le
    (p := HonestCall (ambient := ambient) (StmtIn := StmtIn) (U := U))
    (n := rateBlocks U δ) (m := honestBudget U schedule sizes) ?_
    (fun sponge _ => ?_) le_rfl
  · refine route_forward (lift_forward ?_)
    simpa [rateBlocks] using DuplexSponge.absorb_isTotalQueryBound_blocks sponge0 salt.toList
  · exact (isQueryBoundP_bind (runProverSpongeTagged_bound schedule codec sizes hsizes prover
      sponge) fun _ _ => isQueryBoundP_pure _ _ 0).mono (Nat.add_zero _).le

end HonestBudget

end Interactive.DuplexSponge
