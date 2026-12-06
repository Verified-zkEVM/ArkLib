/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.HybridHandler
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.ProgrammedHonestSponge
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.Defs

/-!
# The tagged honest prover under the hybrid handler

Under a stateless ambient world, the hybrid handler runs the context-tagged honest prover like
`ProgrammedHonestSponge.hybridSponge`: prover steps and the salt use the source handler, the
statement hash starts the sponge, absorption reads the fixed permutation, and every challenge
squeeze draws fresh recorded states, which the handler appends to its programmed edges.
-/

@[expose] public section

namespace Interactive.DuplexSponge.HybridProver

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec Oracle
open HybridHandler
  Interactive.NARG PermutationProgramming ProgrammedHonestSponge ProgrammedSqueeze

variable {ι StmtIn U : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]

/-- Statement-hash queries answered by a fixed hash function. -/
def hashImpl (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) :
    QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) ProbComp :=
  ⟨fun q => pure (hash q)⟩

/-- The hybrid handler for a stateless ambient world, applied to tagged queries. A proof device,
noncomputable through `hybridHandler`. -/
noncomputable def honestHandler (ambImpl : QueryImpl ambient ProbComp)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) :
    QueryImpl (CapacityMonitor.HonestSpec (TaggedProver.Full ambient StmtIn U)
      (CanonicalSpongeState U)) (StateT (PUnit × PermutationProgram U) ProbComp) :=
  hybridHandler (StatefulOracle.ofStateless ambImpl) hash p ∘ₛ ProgrammingRoute.route

omit [VCVCompatible StmtIn] [DecidableEq U] in
/-- Source prover steps run under the source handler and leave the state unchanged. -/
private theorem honestHandler_ambient (ambImpl : QueryImpl ambient ProbComp)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) {α : Type}
    (x : OracleComp (unifSpec + ambient) α) (st : PUnit × PermutationProgram U) :
    (simulateQ (honestHandler ambImpl hash p)
      (simulateQ TaggedProver.route (liftAmbient (StmtIn := StmtIn) (U := U) x))).run st =
      (fun r => (r, st)) <$> simulateQ (QueryImpl.id' unifSpec + ambImpl) x := by
  unfold liftAmbient
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  refine run_simulateQ_stateless _ _ (fun q st => ?_) x st
  rcases q with q | q
  · simp [honestHandler, hybridHandler, TaggedProver.route, ProgrammingRoute.route]
  · simp [honestHandler, hybridHandler, TaggedProver.route, ProgrammingRoute.route,
      QueryImpl.Stateful.ofStateless]

omit [VCVCompatible StmtIn] [DecidableEq U] in
/-- Normal forward permutation calls read the fixed permutation and leave the state
unchanged. -/
private theorem honestHandler_forward (ambImpl : QueryImpl ambient ProbComp)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) {α : Type}
    (x : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α)
    (st : PUnit × PermutationProgram U) :
    (simulateQ (honestHandler ambImpl hash p)
      (simulateQ TaggedProver.route
        (liftForwardPermutation (ambient := ambient) (StmtIn := StmtIn) x))).run st =
      (fun r => (r, st)) <$> simulateQ (fixedForward p) x := by
  unfold liftForwardPermutation
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  refine run_simulateQ_stateless _ _ (fun q st => ?_) x st
  simp [honestHandler, hybridHandler, TaggedProver.route, ProgrammingRoute.route,
    fixedForward]

omit [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U] in
/-- The lifted sponge start is the start with its hash call sent to the statement-hash slot. -/
private theorem liftM_start (stmt : StmtIn) :
    (liftM (DuplexSponge.start (U := U) (C := CanonicalSpongeState U) stmt) :
      OracleComp (TaggedProver.Full ambient StmtIn U) _) =
      simulateQ (⟨fun q => query (spec := TaggedProver.Full ambient StmtIn U)
        (.inr (.inr (.inl q)))⟩ : QueryImpl _ _) (DuplexSponge.start stmt) := by
  simp only [DuplexSponge.start, _root_.liftM_bind, _root_.liftM_pure, simulateQ_bind,
    simulateQ_pure]
  rfl

omit [VCVCompatible StmtIn] [DecidableEq U] in
/-- Starting the sponge reads the fixed hash and leaves the state unchanged. -/
private theorem honestHandler_start (ambImpl : QueryImpl ambient ProbComp)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) (stmt : StmtIn)
    (st : PUnit × PermutationProgram U) :
    (simulateQ (honestHandler ambImpl hash p)
      (simulateQ TaggedProver.route
        (liftM (DuplexSponge.start (U := U) (C := CanonicalSpongeState U) stmt) :
          OracleComp (TaggedProver.Full ambient StmtIn U) _))).run st =
      (fun r => (r, st)) <$> simulateQ (hashImpl hash) (DuplexSponge.start stmt) := by
  rw [liftM_start, ← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  refine run_simulateQ_stateless _ _ (fun q st => ?_) _ st
  simp [honestHandler, hybridHandler, TaggedProver.route, ProgrammingRoute.route,
    hashImpl]

/-- Equal computations are equal in distribution. -/
private theorem evalDistEq_of_eq {α : Type} {mx my : ProbComp α} (h : mx = my) : mx =ᵈ my :=
  h ▸ EvalDistEq.rfl

section Recorded

variable [FinEnum U] [Nonempty U]

noncomputable local instance : SampleableType (CanonicalSpongeState U) :=
  SampleableType.ofFintype _

omit [VCVCompatible StmtIn] [DecidableEq U] [FinEnum U] in
/-- A handler that answers each forward call with a fresh uniform state and appends its edge
runs a computation like the recorded execution. -/
private theorem run_simulateQ_recorded {σ : Type} (inst : SampleableType (CanonicalSpongeState U))
    (K : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U))
      (StateT (σ × PermutationProgram U) ProbComp))
    (hK : ∀ x u l, (K x).run (u, l) = (fun y => (y, (u, l ++ ([(x, y)] : PermutationProgram U))))
      <$> @uniformSample _ inst)
    {α : Type} (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α) (u : σ)
    (l : PermutationProgram U) :
    (simulateQ K oa).run (u, l) =ᵈ (fun r => (r.1, (u, l ++ r.2))) <$> runRecorded oa := by
  induction oa using OracleComp.inductionOn generalizing l with
  | pure a =>
    rw [runRecorded_pure]
    simp
  | query_bind x f ih =>
    have hquery : runRecorded (liftM (OracleSpec.query x)) = _ := runRecorded_query x
    rw [runRecorded_bind, hquery]
    simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, hK, bind_map_left, bind_assoc,
      LawfulMonad.pure_bind, _root_.map_bind]
    refine EvalDistEq.bind ?_ fun y => ?_
    · let : MeasurableSpace (CanonicalSpongeState U) := ⊤
      exact evalDistEq_iff_evalDist_eq.mpr (SampleableType.evalDist_uniformSample_inst_irrel _ _)
    · refine (ih y _).trans ?_
      simp only [map_eq_bind_pure_comp, Function.comp_def, List.append_assoc]
      exact EvalDistEq.rfl

omit [VCVCompatible StmtIn] [DecidableEq U] [FinEnum U] in
/-- Programmed squeezing under the hybrid handler is recorded squeezing, appended to the
programmed edges. -/
private theorem honestHandler_program (ambImpl : QueryImpl ambient ProbComp)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) {α : Type}
    (x : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α) (u : PUnit)
    (l : PermutationProgram U) :
    (simulateQ (honestHandler ambImpl hash p)
      (simulateQ TaggedProver.routeProgram
        (liftForwardPermutation (ambient := ambient) (StmtIn := StmtIn) x))).run (u, l) =ᵈ
      (fun r => (r.1, (u, l ++ r.2))) <$> runRecorded x := by
  unfold liftForwardPermutation
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  refine run_simulateQ_recorded inferInstance _ (fun x u l => ?_) x u l
  simp [honestHandler, hybridHandler, TaggedProver.routeProgram,
    ProgrammingRoute.route]

omit [VCVCompatible StmtIn] [DecidableEq U] [FinEnum U] in
/-- The tagged sponge run under the hybrid handler is `hybridSponge`, with its recorded edges
appended to the programmed edges. -/
private theorem tagged_run (ambImpl : QueryImpl ambient ProbComp)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) :
    (schedule : StaticProtocol) → (codec : Codec schedule.toProtocol U) →
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type} →
    (prover : Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut) →
    (sponge : CanonicalDuplexSponge U) → (u : PUnit) → (l : PermutationProgram U) →
    (simulateQ (honestHandler ambImpl hash p)
      (TaggedProver.runProverSpongeTagged (StmtIn := StmtIn) schedule codec prover
        sponge)).run (u, l) =ᵈ
      (fun r => (r.1, (u, l ++ r.2))) <$>
        hybridSponge (QueryImpl.id' unifSpec + ambImpl) p schedule codec prover sponge
  | .done, _, _, _, _, u, l => by
    simp only [TaggedProver.runProverSpongeTagged, hybridSponge,
      LawfulApplicative.map_pure, List.append_nil]
    exact EvalDistEq.rfl
  | .message X tail, codec, _, prover, sponge, u, l => by
    simp only [TaggedProver.runProverSpongeTagged, hybridSponge, simulateQ_bind,
      StateT.run_bind, _root_.map_bind]
    refine (EvalDistEq.bind_left (evalDistEq_of_eq
      (honestHandler_ambient ambImpl hash p prover (u, l))) _).trans ?_
    simp only [bind_map_left]
    refine EvalDistEq.bind_right _ fun step => ?_
    rcases step with ⟨message, nextProver⟩
    dsimp only
    cases hc : tail.hasChallengeBeforeMessage
    · simp only [Bool.false_eq_true, ite_false, LawfulMonad.pure_bind, simulateQ_bind,
        StateT.run_bind]
      refine ((tagged_run ambImpl hash p tail (codec.child message) nextProver sponge u l).bind_left
        _).trans ?_
      simp only [bind_map_left, _root_.map_bind]
      exact EvalDistEq.rfl
    · simp only [ite_true, simulateQ_bind, StateT.run_bind, honestHandler_forward,
        bind_map_left, _root_.map_bind]
      refine EvalDistEq.bind_right _ fun next => ?_
      refine ((tagged_run ambImpl hash p tail (codec.child message) nextProver next u l).bind_left
        _).trans ?_
      simp only [bind_map_left]
      exact EvalDistEq.rfl
  | .challenge C tail, codec, _, prover, sponge, u, l => by
    by_cases hmsg : tail.hasMessage = false
    · simp only [TaggedProver.runProverSpongeTagged, hmsg, ↓reduceDIte, hybridSponge,
        LawfulApplicative.map_pure, List.append_nil]
      exact EvalDistEq.rfl
    have htrue : tail.hasMessage = true := by simpa using hmsg
    simp only [TaggedProver.runProverSpongeTagged, hybridSponge, htrue,
      Bool.true_eq_false, dite_false, simulateQ_bind, StateT.run_bind, _root_.map_bind]
    refine (EvalDistEq.bind_left (evalDistEq_of_eq
      (honestHandler_ambient ambImpl hash p prover (u, l))) _).trans ?_
    simp only [bind_map_left]
    refine EvalDistEq.bind_right _ fun continuations => ?_
    unfold recordedSqueeze
    simp only [bind_assoc, LawfulMonad.pure_bind]
    refine (EvalDistEq.bind_left (honestHandler_program ambImpl hash p _ u l) _).trans ?_
    simp only [bind_map_left]
    refine EvalDistEq.bind_right _ fun result => ?_
    refine ((tagged_run ambImpl hash p tail (codec.child ())
      (continuations (codec.decode ⟨.inl (), rfl⟩ result.1.1)) result.1.2 u
      (l ++ result.2)).bind_left _).trans ?_
    simp only [bind_map_left, List.append_assoc]
    exact EvalDistEq.rfl

omit [VCVCompatible StmtIn] [DecidableEq U] in
/-- The tagged honest prover from the start, with a uniform salt, under the hybrid handler is
the hash start, a uniform salt, normal absorption of the salt, and `hybridSponge`, with its
recorded edges appended to the programmed edges. -/
theorem taggedFromStart_run (ambImpl : QueryImpl ambient ProbComp)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U) (stmt : StmtIn)
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut)
    (u : PUnit) (l : PermutationProgram U) :
    (simulateQ (honestHandler ambImpl hash p)
      (TaggedProver.runProverFromStartTagged schedule codec
        (liftM (uniformSalt (U := U) δ)) stmt prover)).run (u, l) =ᵈ
      (fun r => (r.1, (u, l ++ r.2))) <$> (do
        let sponge0 ← simulateQ (hashImpl hash) (DuplexSponge.start stmt)
        let salt ← uniformSalt (U := U) δ
        let sponge ← simulateQ (fixedForward p) (sponge0.absorb salt.toList)
        let r ← hybridSponge (QueryImpl.id' unifSpec + ambImpl) p schedule codec prover sponge
        pure ((salt, r.1), r.2)) := by
  simp only [TaggedProver.runProverFromStartTagged, simulateQ_bind, StateT.run_bind,
    _root_.map_bind]
  refine (EvalDistEq.bind_left (evalDistEq_of_eq
    (honestHandler_start ambImpl hash p stmt (u, l))) _).trans ?_
  simp only [bind_map_left]
  refine EvalDistEq.bind_right _ fun sponge0 => ?_
  refine (EvalDistEq.bind_left (evalDistEq_of_eq
    (honestHandler_ambient ambImpl hash p _ (u, l))) _).trans ?_
  simp only [bind_map_left, QueryImpl.simulateQ_add_liftM_left, simulateQ_id']
  refine EvalDistEq.bind_right _ fun salt => ?_
  refine (EvalDistEq.bind_left (evalDistEq_of_eq
    (honestHandler_forward ambImpl hash p _ (u, l))) _).trans ?_
  simp only [bind_map_left]
  refine EvalDistEq.bind_right _ fun sponge => ?_
  refine ((tagged_run ambImpl hash p schedule codec prover sponge u l).bind_left _).trans ?_
  simp only [bind_map_left, simulateQ_pure, StateT.run_pure]
  exact EvalDistEq.rfl

end Recorded

end Interactive.DuplexSponge.HybridProver
