/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.Perfect
public import ArkLib.Security.PrivateCoins
public import VCVio.EvalDist.EvalDistEq

/-!
# Reference execution and shared ambient state for duplex-sponge Fiat–Shamir

The reference prover records its transcript and final ambient state. The verifier reconstructs
that transcript and continues from the same ambient state. These laws are shared by the full-walk
and optimized completeness proofs.

`realFinalState` is a noncomputable distribution used in the proofs: it samples an entire
permutation through `SampleableType.ofFintype`. Execution with supplied sponge answers is defined
separately by `fixedFinalState` and does not use that abstract permutation sampler.

## Main definitions

* `DuplexSpongeFS.CompletenessError.recordedAcceptance` checks the recorded transcript in the
  ambient state left by the reference prover.

## Main results

* `DuplexSpongeFS.CompletenessError.referenceRun_forgetTranscript` erases proof instrumentation.
* `DuplexSpongeFS.CompletenessError.reference_verifies_recorded_with_state` identifies compiled
  verification with verification of the recorded transcript.
* `DuplexSpongeFS.CompletenessError.simulateQ_withStatefulOracle_assocRight` preserves execution
  when reassociating the private-coin and shared oracle interfaces.
* `DuplexSpongeFS.CompletenessError.withLeadingPrivateCoins_completeness_iff` transfers
  completeness across that reassociation.
* `DuplexSpongeFS.CompletenessError.completeness_iff_of_run'_eq` transfers completeness between
  arguments whose runs have the same law.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec MeasureTheory
open DuplexSpongeFS.ProofExecution (referenceRunDSFSSalted referenceRunDSFSSalted_zero
  referenceRunDSFSSalted_succ)
open scoped DuplexSpongeFS ProbabilityTheory

/-! ## Recording the transcript in the reference execution -/

namespace DuplexSpongeFS.CompletenessError

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn WitIn StmtOut WitOut U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U]

/-- Forget the recorded transcript from the output of a reference prefix. -/
def forgetTranscript {ι : Type} {oSpec : OracleSpec ι}
    (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) (i : Fin (n + 1))
    (z : pSpec.MessagesUpTo i × CanonicalDuplexSponge U × (pSpec.Transcript i × P.PrvState i)) :
    pSpec.MessagesUpTo i × CanonicalDuplexSponge U × P.PrvState i :=
  (z.1, z.2.1, z.2.2.2)

/-- Recording the transcript preserves the reference execution after erasing that transcript. -/
theorem referenceRun_forgetTranscript {ι : Type} {oSpec : OracleSpec ι}
    (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec)
    {δ : ℕ} (salt : Vector U δ) (stmt : StmtIn) (prvState : P.PrvState 0)
    (i : Fin (n + 1)) :
    forgetTranscript P i <$>
      referenceRunDSFSSalted P.withTranscript salt i stmt (default, prvState) =
      referenceRunDSFSSalted P salt i stmt prvState := by
  induction i using Fin.induction with
  | zero =>
    erw [referenceRunDSFSSalted_zero P.withTranscript, referenceRunDSFSSalted_zero P]
    dsimp only [Prover.withTranscript]
    simp only [map_bind, map_pure, forgetTranscript]
  | succ i ih =>
    erw [referenceRunDSFSSalted_succ P.withTranscript, referenceRunDSFSSalted_succ P]
    rw [← ih]
    simp only [Prover.processRoundDSFS, Prover.processRoundDSFSWith]
    dsimp only [Prover.withTranscript]
    simp only [map_bind, bind_map_left]
    apply bind_congr
    intro z
    dsimp only [forgetTranscript]
    split <;> rename_i hd
    · simp only [liftM_bind, liftM_pure, bind_assoc, pure_bind, map_bind]
      apply bind_congr
      intro sent
      split <;> simp [forgetTranscript]
    · simp only [liftM_bind, liftM_pure, bind_assoc, pure_bind, map_bind]
      apply bind_congr
      intro recv
      simp [forgetTranscript]

section UniformSalt

variable [VCVCompatible U]

/-- Sample one salt and retain the prover's final private state at fixed sponge answers. -/
def fixedFinalState (δ : ℕ) [SampleableType (Vector U δ)]
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id) (stmt : StmtIn) (wit : WitIn) :
    ProbComp (P.PrvState (Fin.last n)) := do
  let salt ← $ᵗ (Vector U δ)
  let result ← simulateQ (ScheduledExecution.interp (QueryImpl.id' unifSpec) f)
    (referenceRunDSFSSalted P salt (Fin.last n) stmt (P.input (stmt, wit)))
  pure result.2.2

/-- Real honest execution with a fixed hash function and a uniform permutation. -/
noncomputable def realFinalState (δ : ℕ) [SampleableType (Vector U δ)]
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (stmt : StmtIn) (wit : WitIn) : ProbComp (P.PrvState (Fin.last n)) := do
  let p ← duplexSpongePermutationOracleDistribution U
  fixedFinalState δ P (DuplexSpongeOracleFamily.realizationAnswer (hashTable, p)) stmt wit

end UniformSalt

end DuplexSpongeFS.CompletenessError

/-! ## Acceptance with a fixed salt and sponge realization -/

namespace DuplexSpongeFS.CompletenessError

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn StmtOut WitOut U σ : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U]
  [∀ i, SampleableType (pSpec.Challenge i)]

omit [SpongeUnit U] [SpongeSize U] [Codec pSpec U] in
/-- The interactive verifier receives the recorded transcript and shared state. -/
theorem interactive_acceptance_eq_tracked_with_state
    (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (stmt : StmtIn) (wit : WitIn) (s : σ) :
    let ambient : QueryImpl (oSpec + [pSpec.Challenge]ₒ'challengeOracleInterface)
      (StateT σ ProbComp) := impl.addLift challengeQueryImpl
    (simulateQ ambient (IP.run stmt wit)).run' s =
    ((simulateQ ambient
      (IP.prover.toReductionProver.withTranscript.runToRound (Fin.last n) stmt wit)).run s >>=
      fun z => (simulateQ impl (IP.verifier.verify stmt z.1.2.1)).run' z.2) := by
  simp only [InteractiveProtocol.Core.run, Prover.withTranscript_runToRound]
  dsimp only [Prover.withTranscript]
  simp only [simulateQ_map, simulateQ_bind, StateT.run'_bind', StateT.run_map, bind_map_left]
  apply bind_congr
  intro z
  rw [liftComp_eq_liftM, QueryImpl.simulateQ_addLift_liftM_left]
  rfl

private theorem reference_deriveTranscript_with_state {δ : ℕ}
    (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (stmt : StmtIn) (wit : WitIn) (salt : Vector U δ) (s : σ)
    (z : (pSpec.MessagesUpTo (Fin.last n) × CanonicalDuplexSponge U ×
      (pSpec.FullTranscript × P.PrvState (Fin.last n))) × σ)
    (hz : z ∈ support ((simulateQ (ScheduledExecution.interp impl f)
      (referenceRunDSFSSalted P.withTranscript salt (Fin.last n) stmt
        (P.withTranscript.input (stmt, wit)))).run s)) :
    ∃ sponge, simulateQ (ScheduledExecution.interp impl f) (liftComp
      (z.1.1.toMessages.deriveTranscriptDSFS (oSpec := oSpec) (U := U) stmt salt)
      (oSpec + duplexSpongeOracle StmtIn U)) = pure (sponge, z.1.2.2.1) := by
  let sponge := evalWithAnswerFn ⟨fun q => f (.inr (.inl q))⟩
    (ScheduledExecution.restoreSponge (Fin.last n) z.1.1 z.1.2.1)
  have hRun : ((z.1.1.toMessages, sponge, z.1.2.2), z.2) ∈ support
      ((simulateQ (ScheduledExecution.interp impl f)
        (ScheduledExecution.reconstructedRun P.withTranscript salt (Fin.last n) stmt
          (P.withTranscript.input (stmt, wit)))).run s) := by
    simp only [ScheduledExecution.reconstructedRun, simulateQ_bind, StateT.run_bind]
    refine (mem_support_bind_iff _ _ _).mpr ⟨z, hz, ?_⟩
    rw [ScheduledExecution.interp_forward]
    simp only [pure_bind, simulateQ_pure, StateT.run_pure]
    exact (mem_support_pure_iff _ _).mpr rfl
  exact ⟨sponge, deriveTranscript_withTranscript salt impl f P stmt wit s _ hRun⟩

/-- For each reference execution, the compiled verifier reconstructs the recorded transcript
and runs the original verifier in the shared state left by the reference prover. -/
theorem reference_verifies_recorded_with_state {δ : ℕ}
    (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (stmt : StmtIn) (wit : WitIn) (salt : Vector U δ) (s : σ)
    (z : (pSpec.MessagesUpTo (Fin.last n) × CanonicalDuplexSponge U ×
      (pSpec.FullTranscript × IP.prover.PrvState (Fin.last n))) × σ)
    (hz : z ∈ support ((simulateQ (ScheduledExecution.interp impl f)
      (referenceRunDSFSSalted IP.prover.toReductionProver.withTranscript salt (Fin.last n) stmt
        (IP.prover.toReductionProver.withTranscript.input (stmt, wit)))).run s)) :
    simulateQ (ScheduledExecution.interp impl f)
      (IP.verifier.duplexSpongeFiatShamir δ stmt (salt, z.1.1.toMessages)) =
      simulateQ impl (IP.verifier.verify stmt z.1.2.2.1) := by
  simp only [InteractiveVerifier.duplexSpongeFiatShamir,
    InteractiveVerifier.duplexSpongeFiatShamirForward,
    DuplexSpongeFS.verifyWithDerivedTranscript, liftComp_bind, simulateQ_bind]
  obtain ⟨sponge, hderive⟩ := reference_deriveTranscript_with_state IP.prover.toReductionProver
    impl f stmt wit salt s z hz
  conv_lhs =>
    enter [1]
    equals (pure (sponge, z.1.2.2.1) : StateT σ ProbComp
      (CanonicalDuplexSponge U × pSpec.FullTranscript)) =>
      exact hderive
  simp only [pure_bind, ← liftComp_eq_liftM]
  rw [liftComp_liftComp (spec₁ := oSpec)
    (spec₂ := oSpec + duplexSpongeForwardOracle StmtIn U)
    (spec₃ := oSpec + duplexSpongeOracle StmtIn U) (fun _ => rfl),
    ScheduledExecution.interp_liftComp_left]

omit [∀ i, SampleableType (pSpec.Challenge i)] in
/-- Tracking the prover's transcript does not change its payload or ambient state. -/
theorem reference_payload_eq_tracked_with_state {δ : ℕ}
    (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (stmt : StmtIn) (wit : WitIn) (salt : Vector U δ) (s : σ) :
    ((fun z => ((salt, z.1.1.toMessages), z.2)) <$>
      (simulateQ (ScheduledExecution.interp impl f)
        (referenceRunDSFSSalted P salt (Fin.last n) stmt (P.input (stmt, wit)))).run s) =
    ((fun z => ((salt, z.1.1.toMessages), z.2)) <$>
      (simulateQ (ScheduledExecution.interp impl f)
        (referenceRunDSFSSalted P.withTranscript salt (Fin.last n) stmt
          (P.withTranscript.input (stmt, wit)))).run s) := by
  have h := congrArg (fun program =>
    (fun z => ((salt, z.1.1.toMessages), z.2)) <$>
      (simulateQ (ScheduledExecution.interp impl f) program).run s)
    (referenceRun_forgetTranscript P salt stmt (P.input (stmt, wit)) (Fin.last n)).symm
  dsimp only [Prover.withTranscript] at h ⊢
  simpa only [simulateQ_map, StateT.run_map, Functor.map_map, forgetTranscript, Function.comp_def]
    using h

end DuplexSpongeFS.CompletenessError

/-! ## Initialization and uniform private salt -/

section StatefulOracle

variable {ι σ StmtIn WitIn U : Type} {oSpec : OracleSpec ι} [SpongeSize U]

namespace DuplexSpongeFS.CompletenessError

open DuplexSpongeOracleFamily (realizationAnswer sampleWithState withStatefulOracle)

/-- Fixing the sponge realization removes its state component while preserving the ambient run. -/
theorem simulateQ_withStatefulOracle_run' {α : Type}
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (oa : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (s : σ) (realization : DuplexSpongeOracleFamily StmtIn U) :
    (simulateQ (withStatefulOracle impl) oa).run' (s, realization) =
      (simulateQ (ScheduledExecution.interp impl (realizationAnswer realization)) oa).run'
        s := by
  have hr : (simulateQ (withStatefulOracle impl) oa).run (s, realization) =
      (fun z => (z.1, z.2, realization)) <$>
        (simulateQ (ScheduledExecution.interp impl (realizationAnswer realization)) oa).run
          s := by
    induction oa using OracleComp.inductionOn generalizing s with
    | pure a => simp
    | query_bind q k ih =>
      cases q with
      | inl q =>
        simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, withStatefulOracle,
          StateT.run_mk, ScheduledExecution.interp, QueryImpl.add_apply_inl, bind_map_left,
          map_bind]
        apply bind_congr
        intro x
        exact ih x.1 x.2
      | inr q =>
        simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, withStatefulOracle,
          StateT.run_mk, ScheduledExecution.interp, QueryImpl.add_apply_inr,
          pure_bind]
        exact ih _ s
  rw [StateT.run'_eq, hr, StateT.run'_eq, Functor.map_map]

section PrivateCoins

open scoped QueryImpl NNReal

/-- Reassociating the coin and public oracle interfaces preserves the interpreted computation. -/
theorem simulateQ_withStatefulOracle_assocRight {α : Type}
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (oa : OracleComp ((unifSpec + oSpec) + duplexSpongeOracle StmtIn U) α) :
    simulateQ (withStatefulOracle impl).withUniformCoins oa.assocRight =
      simulateQ (withStatefulOracle impl.withUniformCoins) oa := by
  let Target := StateT (σ × DuplexSpongeOracleFamily StmtIn U) ProbComp
  let app : QueryImpl oSpec Target := ⟨fun q => StateT.mk fun (s, realization) =>
    (fun z => (z.1, z.2, realization)) <$> (impl q).run s⟩
  let sponge : QueryImpl (duplexSpongeOracle StmtIn U) Target :=
    ⟨fun q => StateT.mk fun (s, realization) =>
      pure (realizationAnswer realization q, s, realization)⟩
  let coins := (QueryImpl.id' unifSpec).liftTarget Target
  have hApp : withStatefulOracle impl = app + sponge := by
    ext q : 1
    cases q <;> rfl
  have hCoins : withStatefulOracle impl.withUniformCoins = (coins + app) + sponge := by
    ext q : 1
    rcases q with (q | q) | q
    · apply StateT.ext
      rintro ⟨s, realization⟩
      let coin : ProbComp _ := liftM (unifSpec.query q)
      change ((fun z => (z.1, z.2, realization)) <$>
        (liftM coin : StateT σ ProbComp _).run s) = (do
          let value ← coin
          pure (value, s, realization))
      rw [StateT.run_monadLift]
      simp only [monadLift_self, map_bind, map_pure]
    · rfl
    · rfl
  rw [hApp, hCoins]
  exact simulateQ_assocRight coins app sponge oa

/-- Moving the private-coin slot to the front preserves completeness with the same error. -/
theorem withLeadingPrivateCoins_completeness_iff {Proof : Type}
    (argument : NonInteractiveArgument ((unifSpec + oSpec) + duplexSpongeOracle StmtIn U)
      StmtIn WitIn Proof)
    (init : ProbComp (σ × DuplexSpongeOracleFamily StmtIn U))
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (relation : Set (StmtIn × WitIn)) (ε : NNReal) :
    (withLeadingPrivateCoins argument).completeness init (withStatefulOracle impl) relation ε ↔
      argument.completeness init (withStatefulOracle impl.withUniformCoins) relation ε := by
  have hRun (stmt : StmtIn) (wit : WitIn) :
      simulateQ (withStatefulOracle impl).withUniformCoins
        ((withLeadingPrivateCoins argument).run stmt wit) =
      simulateQ (withStatefulOracle impl.withUniformCoins) (argument.run stmt wit) := by
    rw [← simulateQ_withStatefulOracle_assocRight]
    congr 1
    simp only [withLeadingPrivateCoins, NonInteractiveArgument.run, OracleComp.assocRight,
      simulateQ_bind]
  simp only [NonInteractiveArgument.Randomized.completeness,
    NonInteractiveArgument.completeness, hRun]

end PrivateCoins

/-- Two arguments over the same oracles have the same completeness if their runs have the same
law from every initial state. -/
theorem completeness_iff_of_run'_eq {κ τ Proof Proof' : Type} {spec : OracleSpec κ}
    {A : NonInteractiveArgument spec StmtIn WitIn Proof}
    {B : NonInteractiveArgument spec StmtIn WitIn Proof'}
    (init : ProbComp τ) (impl : QueryImpl spec (StateT τ ProbComp))
    (relation : Set (StmtIn × WitIn)) (ε : NNReal)
    (h : ∀ stmt wit t, (simulateQ impl (A.run stmt wit)).run' t =ᵈ
      (simulateQ impl (B.run stmt wit)).run' t) :
    A.completeness init impl relation ε ↔ B.completeness init impl relation ε := by
  simp only [NonInteractiveArgument.completeness]
  refine forall_congr' fun stmt => forall_congr' fun wit => imp_congr_right fun _ => ?_
  rw [← map_bind, ← map_bind,
    (EvalDistEq.bind_right init fun t => h stmt wit t).prEvent_eq (· = true)]

variable [SpongeUnit U]

section UniformSalt

variable {n : ℕ} {pSpec : ProtocolSpec n} [Codec pSpec U]

variable [VCVCompatible U] [VCVCompatible StmtIn] [∀ i, SampleableType (pSpec.Challenge i)]

/-- Check the recorded reference transcript in the ambient state left by the prover. -/
def recordedAcceptance (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    {δ : ℕ} (salt : Vector U δ) (stmt : StmtIn) (wit : WitIn) (s : σ) : ProbComp Bool := do
  let P := IP.prover.toReductionProver.withTranscript
  let z ← (simulateQ (ScheduledExecution.interp impl f)
    (referenceRunDSFSSalted P salt (Fin.last n) stmt (P.input (stmt, wit)))).run s
  (simulateQ impl (IP.verifier.verify stmt z.1.2.2.1)).run' z.2

end UniformSalt

end DuplexSpongeFS.CompletenessError

end StatefulOracle
