/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.Execution
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.Bounds

/-!
# Completeness of the full-walk DSFS prover

The full-walk runner agrees with the recorded reference execution, including its final ambient
state. These proofs establish fixed-salt perfect completeness and uniform-salt perfect and
quantitative completeness without requiring terminal handlers to preserve ambient state.

## Main results

* `DuplexSpongeFS.FullWalk.run_eq_reference` identifies the full walk with the reference runner.
* `DuplexSpongeFS.FullWalk.perfectCompleteness_fixed` handles fixed salt and sponge answers.
* `DuplexSpongeFS.FullWalk.uniform_perfectCompleteness` proves perfect completeness.
* `DuplexSpongeFS.FullWalk.uniform_completeness` bounds the completeness error.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped DuplexSpongeFS

namespace DuplexSpongeFS.FullWalk

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn StmtOut WitOut : Type}
  {U : Type} [SpongeUnit U] [SpongeSize U] [Codec pSpec U]

/-! ## Agreement with the reference runner -/

open ProofExecution (referenceRoundDSFS referenceRunDSFSSalted)

private theorem round_eq_bind (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) (j : Fin n)
    {α : Type} (mx : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (previous : α → OracleComp (oSpec + duplexSpongeOracle StmtIn U)
      (pSpec.MessagesUpTo j.castSucc × CanonicalDuplexSponge U × P.PrvState j.castSucc)) :
    P.processRoundDSFS j (mx >>= previous) = mx >>= fun a => P.processRoundDSFS j (previous a) := by
  simp only [Prover.processRoundDSFS, bind_assoc]

private theorem round_eq_reference (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (j : Fin n)
    (previous : OracleComp (oSpec + duplexSpongeOracle StmtIn U)
      (pSpec.MessagesUpTo j.castSucc × CanonicalDuplexSponge U × P.PrvState j.castSucc)) :
    P.processRoundDSFS j previous = referenceRoundDSFS P j previous := by
  simp only [Prover.processRoundDSFS, referenceRoundDSFS]
  apply bind_congr
  intro z
  split <;> split <;> (try split)
  all_goals first
    | exact absurd ((‹pSpec.dir j = .P_to_V›).symm.trans ‹pSpec.dir j = .V_to_P›)
        (by decide)
    | simp_all

/-- The full walk, started from the salted sponge, is the reference runner of
`ReferenceExecution.lean`. -/
theorem run_eq_reference (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) {δ : ℕ}
    (salt : Vector U δ) (stmt : StmtIn) (initialPrvState : P.PrvState 0) (i : Fin (n + 1)) :
    (do
      let sponge0 : CanonicalDuplexSponge U ← liftM (DuplexSponge.start stmt)
      let sponge ← sponge0.absorb salt.toList
      P.runToRoundDSFS sponge initialPrvState i :
        OracleComp (oSpec + duplexSpongeOracle StmtIn U) _) =
      referenceRunDSFSSalted P salt i stmt initialPrvState := by
  induction i using Fin.induction with
  | zero => simp [Prover.runToRoundDSFS, referenceRunDSFSSalted]
  | succ i ih =>
    simp only [Prover.runToRoundDSFS, referenceRunDSFSSalted, Fin.induction_succ] at ih ⊢
    rw [← ih, ← round_eq_reference]
    simp only [round_eq_bind]

/-- With a fixed salt, the full-walk prover outputs the salt and the messages of the reference
runner. -/
theorem prover_pure_salt (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec) {δ : ℕ}
    (salt : Vector U δ) (stmt : StmtIn) (wit : WitIn) :
    IP.prover.duplexSpongeFiatShamir δ (pure salt) stmt wit =
      (fun z => (salt, z.1.toMessages)) <$>
        referenceRunDSFSSalted IP.prover.toReductionProver salt (Fin.last n) stmt
          (IP.prover.toReductionProver.input (stmt, wit)) := by
  rw [← run_eq_reference]
  simp [InteractiveProver.duplexSpongeFiatShamir, Prover.generateDSFSPayload, Prover.runDSFS,
    InteractiveProver.toReductionProver, map_bind]

/-! ## Perfect completeness at a fixed salt and fixed sponge answers -/

variable {σ : Type} [∀ i, SampleableType (pSpec.Challenge i)]

/-- At a fixed salt and fixed sponge answers, the full-walk argument accepts with the law of the
interactive verifier on the reference runner's recorded transcript and final ambient state. -/
theorem acceptance_eq_recorded {δ : ℕ}
    (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (stmt : StmtIn) (wit : WitIn) (salt : Vector U δ) (s : σ) :
    (simulateQ (ScheduledExecution.interp impl f)
      ((IP.duplexSpongeFiatShamir δ (pure salt)).run stmt wit)).run' s =ᵈ
    ((simulateQ (ScheduledExecution.interp impl f)
      (referenceRunDSFSSalted IP.prover.toReductionProver.withTranscript salt
        (Fin.last n) stmt (IP.prover.toReductionProver.withTranscript.input (stmt, wit)))).run s >>=
      fun z => (simulateQ impl (IP.verifier.verify stmt z.1.2.2.1)).run' z.2) := by
  let : MeasurableSpace Bool := ⊤
  have hPayload :
      (simulateQ (ScheduledExecution.interp impl f)
        (IP.prover.duplexSpongeFiatShamir δ (pure salt) stmt wit)).run s =
      (fun z => ((salt, z.1.1.toMessages), z.2)) <$>
        ((simulateQ (ScheduledExecution.interp impl f)
          (referenceRunDSFSSalted IP.prover.toReductionProver.withTranscript salt
            (Fin.last n) stmt (IP.prover.toReductionProver.withTranscript.input (stmt, wit)))).run
              s) := by
    rw [prover_pure_salt, ← CompletenessError.reference_payload_eq_tracked_with_state]
    simp only [simulateQ_map, StateT.run_map]
  apply EvalDistEq.of_evalDist_eq
  simp only [NonInteractiveArgument.run, InteractiveProtocol.Core.duplexSpongeFiatShamir,
    simulateQ_bind, StateT.run'_bind']
  rw [hPayload, bind_map_left]
  apply OracleComp.evalDist_bind_congr_of_support
  intro z hz
  rw [CompletenessError.reference_verifies_recorded_with_state IP impl f stmt wit salt s z hz]

/-- The full-walk argument at a fixed salt is perfectly complete for any sponge answers and any
stateful ambient oracle whenever the interactive protocol is perfectly complete. -/
theorem perfectCompleteness_fixed {δ : ℕ}
    (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec)
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id) (salt : Vector U δ)
    (relation : Set (StmtIn × WitIn))
    (h : IP.completeness init impl relation 0) :
    (IP.duplexSpongeFiatShamir δ (pure salt)).completeness init
      (ScheduledExecution.interp impl f) relation 0 := by
  intro stmt wit hrel
  have hLaw := EvalDistEq.bind_right init fun s =>
    acceptance_eq_recorded IP impl f stmt wit salt s
  have hRecorded := ProofExecution.stateful_reference_perfectCompleteness
    salt IP init impl f relation h stmt wit hrel
  simpa only [ENNReal.coe_zero, tsub_zero, ← map_bind,
    hLaw.prEvent_eq (· = true)] using hRecorded.ge

/-! ## Uniform private salt and a random sponge realization -/

open DuplexSpongeOracleFamily (realizationAnswer sampleWithState withStatefulOracle)
open CompletenessError (simulateQ_withStatefulOracle_run' simulateQ_withStatefulOracle_assocRight)
open scoped NNReal

omit [∀ i, SampleableType (pSpec.Challenge i)] in
/-- The leading private-coin slot does not change completeness. -/
theorem uniform_completeness_iff (saltLength : ℕ)
    (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    [SampleableType (Vector U saltLength)]
    (init : ProbComp (σ × DuplexSpongeOracleFamily StmtIn U))
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (relation : Set (StmtIn × WitIn)) (ε : ℝ≥0) :
    (IP.duplexSpongeFiatShamirUniform saltLength).completeness init
      (withStatefulOracle impl) relation ε ↔
    NonInteractiveArgument.completeness
      (IP.duplexSpongeFiatShamir saltLength (samplePrivateUniform (Vector U saltLength)))
      init (withStatefulOracle impl.withUniformCoins) relation ε := by
  have hRun (stmt : StmtIn) (wit : WitIn) :
      simulateQ (withStatefulOracle impl).withUniformCoins
        ((IP.duplexSpongeFiatShamirUniform saltLength).run stmt wit) =
      simulateQ (withStatefulOracle impl.withUniformCoins)
        ((IP.duplexSpongeFiatShamir saltLength (samplePrivateUniform (Vector U saltLength))).run
          stmt wit) := by
    rw [← simulateQ_withStatefulOracle_assocRight]
    congr 1
    simp only [InteractiveProtocol.duplexSpongeFiatShamirUniform, NonInteractiveArgument.run,
      OracleComp.assocRight, simulateQ_bind]
  simp only [NonInteractiveArgument.Randomized.completeness,
    NonInteractiveArgument.completeness, hRun]

omit [∀ i, SampleableType (pSpec.Challenge i)] in
/-- A private salt draw leaves the ambient state of the fixed-salt run intact. -/
theorem run_split_private_salt (δ : ℕ) [SampleableType (Vector U δ)]
    (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id) (stmt : StmtIn) (wit : WitIn) (s : σ) :
    let ambient : QueryImpl _ (StateT σ ProbComp) := impl.withUniformCoins
    (simulateQ (ScheduledExecution.interp ambient f)
      ((IP.duplexSpongeFiatShamir δ (samplePrivateUniform (publicSpec := oSpec) (Vector U δ))).run
        stmt wit)).run' s =
    ($ᵗ (Vector U δ)) >>= fun salt =>
      (simulateQ (ScheduledExecution.interp ambient f)
        ((IP.duplexSpongeFiatShamir δ (pure salt)).run stmt wit)).run' s := by
  let ambient : QueryImpl _ (StateT σ ProbComp) := impl.withUniformCoins
  change (simulateQ (ScheduledExecution.interp ambient f) _).run' s = _
  have hStart := ScheduledExecution.interp_start ambient f stmt
  have hSalt := (QueryImpl.simulateQ_add_liftM_left ambient
    (⟨fun q => pure (f q)⟩ : QueryImpl _ (StateT σ ProbComp))
    (samplePrivateUniform (publicSpec := oSpec) (Vector U δ))).trans
    (simulateQ_samplePrivateUniform impl (Vector U δ))
  change simulateQ (ScheduledExecution.interp ambient f) _ = _ at hSalt
  simp only [ambient] at hStart hSalt ⊢
  simp only [NonInteractiveArgument.run, InteractiveProtocol.Core.duplexSpongeFiatShamir,
    InteractiveProver.duplexSpongeFiatShamir, Prover.generateDSFSPayload, simulateQ_bind,
    bind_assoc, pure_bind, monadLift_pure, hStart, hSalt,
    StateT.run'_eq, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_pure_comp,
    bind_map_left, map_bind]

variable [VCVCompatible U] [VCVCompatible StmtIn]

/-- **Full-walk perfect completeness.** With a uniform private salt and a random sponge
realization, the full-walk argument is perfectly complete whenever the interactive protocol is.
No preservation condition is imposed on the verifier message handlers. -/
theorem uniform_perfectCompleteness (δ : ℕ) [SampleableType (Vector U δ)]
    (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (relation : Set (StmtIn × WitIn))
    (h : IP.completeness init impl relation 0) :
    (IP.duplexSpongeFiatShamirUniform (U := U) δ).completeness
      (sampleWithState init) (withStatefulOracle impl) relation 0 := by
  apply (uniform_completeness_iff (U := U) δ IP _ impl relation 0).mpr
  intro stmt wit hrel
  simp only [sampleWithState, bind_assoc, pure_bind, simulateQ_withStatefulOracle_run',
    run_split_private_salt, ENNReal.coe_zero, tsub_zero, ← map_bind]
  apply le_of_eq
  symm
  apply prEvent_eq_one_of_forall_mem_support
  intro b hb
  simp only [mem_support_bind_iff] at hb
  obtain ⟨s, hs, realization, _, salt, _, hb⟩ := hb
  have hFixed := perfectCompleteness_fixed IP init impl.withUniformCoins
    (realizationAnswer realization) salt relation h stmt wit hrel
  simp only [ENNReal.coe_zero, tsub_zero, ← map_bind] at hFixed
  apply (prEvent_eq_one_iff _ (· = true)).mp (le_antisymm (prEvent_le_one _) hFixed) b
  simp only [mem_support_bind_iff]
  exact ⟨s, hs, hb⟩

/-- With a uniform salt and a random sponge realization, the full-walk argument accepts with the
law of the recorded reference acceptance. No hypothesis on the verifier message handlers. -/
theorem uniform_acceptance_eq_recorded (δ : ℕ) [SampleableType (Vector U δ)]
    (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (stmt : StmtIn) (wit : WitIn) :
    (do
      let initial ← sampleWithState init
      (simulateQ (withStatefulOracle impl.withUniformCoins)
        ((IP.duplexSpongeFiatShamir δ (samplePrivateUniform (Vector U δ))).run stmt wit)).run'
          initial) =ᵈ
    (do
      let s ← init
      let realization ← DuplexSpongeOracleFamily.sample StmtIn U
      let salt ← ($ᵗ (Vector U δ) : ProbComp (Vector U δ))
      CompletenessError.recordedAcceptance IP impl.withUniformCoins
        (realizationAnswer realization) salt stmt wit s) := by
  simp only [sampleWithState, bind_assoc, pure_bind, simulateQ_withStatefulOracle_run',
    run_split_private_salt]
  refine EvalDistEq.bind_right init fun s => ?_
  refine EvalDistEq.bind_right (DuplexSpongeOracleFamily.sample StmtIn U) fun realization => ?_
  refine EvalDistEq.bind_right ($ᵗ (Vector U δ) : ProbComp (Vector U δ)) fun salt => ?_
  exact acceptance_eq_recorded IP _ _ stmt wit salt s

/-- **Full-walk completeness error.** For an interactive protocol with completeness error `ε`,
the full-walk argument has completeness error at most `ε + min 1 (L² / |U|^C) + ∑ᵢ εᵢ`, the
bound of `duplex_sponge_fiat_shamir_payload_completeness`, with no hypothesis on the verifier
message handlers. -/
theorem uniform_completeness [∀ i, VCVCompatible (pSpec.Challenge i)]
    (δ : ℕ) [SampleableType (Vector U δ)]
    (bias : Codec.DecoderBias (inferInstance : Codec pSpec U))
    (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (relation : Set (StmtIn × WitIn)) (ε : ℝ≥0) (hnd : NondegenerateRounds pSpec)
    (h : IP.completeness init impl relation ε) :
    (IP.duplexSpongeFiatShamirUniform (U := U) δ).completeness
      (sampleWithState init) (withStatefulOracle impl) relation
      (ε + (CompletenessError.spongeLoss (pSpec := pSpec) (U := U) δ +
        ∑ i, bias.bound i)) :=
  (uniform_completeness_iff (U := U) δ IP _ impl relation _).mpr
    (CompletenessError.completeness_of_recordedAcceptance δ bias IP init impl relation ε hnd h _
      fun stmt wit => uniform_acceptance_eq_recorded δ IP init impl stmt wit)

end DuplexSpongeFS.FullWalk
