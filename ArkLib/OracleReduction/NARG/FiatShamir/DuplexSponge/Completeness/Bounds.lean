/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.Capacity
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.Execution
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.IIDExecution
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Nondegeneracy
import ArkLib.OracleReduction.Security.RbrGame

/-!
# Quantitative completeness of duplex-sponge Fiat–Shamir

Let `(T_DSFS, σ_DSFS)` and `(T_IP, σ_IP)` be the transcript and final ambient state in the
salted reference run and the interactive run. Under `NondegenerateRounds`, for a fixed initial
ambient state and hash function, their joint laws satisfy
`TV((T_DSFS, σ_DSFS), (T_IP, σ_IP)) ≤ spongeLoss δ + ∑ᵢ εᵢ`. Here `δ` is the salt length and
`εᵢ` is the decoder bias bound at verifier round `i`.
The same verifier continues from each pair, so the difference between the two acceptance
probabilities is bounded by the same right-hand side.

## Main results

* `DuplexSpongeFS.CompletenessError.finalState_distance_le` bounds the honest final-state distance
  at a fixed hash function by the capacity loss and the sum of decoder biases for nondegenerate
  rounds.
* `DuplexSpongeFS.CompletenessError.statefulCompleteness` adds the capacity loss and the sum of
  decoder biases to the interactive completeness error for nondegenerate rounds when omitted
  challenge handlers preserve the ambient state.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal ENNReal
open DuplexSpongeFS.ProofExecution (referenceRunDSFSSalted)
open DuplexSpongeFS.ProofExecution (referenceRoundDSFS)

/-! ## Ambient state in the prover execution -/

namespace Prover

open scoped DuplexSpongeFS

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι σ StmtIn WitIn StmtOut WitOut : Type}
  {oSpec : OracleSpec ι}

/-- Run the ambient handler inside the prover, retaining its state across rounds. -/
@[reducible] private def threadAmbient (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) :
    Prover unifSpec StmtIn (WitIn × σ) StmtOut WitOut pSpec where
  PrvState i := P.PrvState i × σ
  input z := (P.input (z.1, z.2.1), z.2.2)
  sendMessage i z := (fun out => (out.1.1, (out.1.2, out.2))) <$>
    (simulateQ impl (P.sendMessage i z.1)).run z.2
  receiveChallenge i z := (fun out c => (out.1 c, out.2)) <$>
    (simulateQ impl (P.receiveChallenge i z.1)).run z.2
  output z := Prod.fst <$> (simulateQ impl (P.output z.1)).run z.2

variable [∀ i, SampleableType (pSpec.Challenge i)]

private theorem threadAmbient_getChallenge (i : pSpec.ChallengeIdx) :
    simulateQ (QueryImpl.id' unifSpec + challengeQueryImpl)
      (liftComp (pSpec.getChallenge i) (unifSpec + [pSpec.Challenge]ₒ)) =
      ($ᵗ (pSpec.Challenge i)) := by
  rw [QueryImpl.simulateQ_add_liftComp_right]
  exact (simulateQ_spec_query (challengeQueryImpl (pSpec := pSpec)) ⟨i, ()⟩).trans rfl

/-- Reifying ambient state commutes with the interactive execution. -/
private theorem threadAmbient_runToRound (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (i : Fin (n + 1))
    (stmt : StmtIn) (wit : WitIn) (s : σ) :
    (fun z => (z.1.1, (z.1.2, z.2))) <$>
      (simulateQ (impl.addLift challengeQueryImpl : QueryImpl _ (StateT σ ProbComp))
        (P.runToRound i stmt wit)).run s =
    simulateQ (QueryImpl.id' unifSpec + challengeQueryImpl)
      ((threadAmbient P impl).runToRound i stmt (wit, s)) := by
  induction i using Fin.induction with
  | zero => simp [Prover.runToRound, threadAmbient]
  | succ i ih =>
    rw [Prover.runToRound_succ i stmt wit P,
      Prover.runToRound_succ i stmt (wit, s) (threadAmbient P impl),
      P.processRound_bind i _, (threadAmbient P impl).processRound_bind i _]
    simp only [simulateQ_bind, StateT.run_bind, map_bind]
    rw [← ih, bind_map_left]
    apply bind_congr
    rintro ⟨⟨tr, prv⟩, s'⟩
    cases hd : pSpec.dir i with
    | P_to_V =>
      rw [Prover.processRound_of_dir_eq_P_to_V _ hd,
        Prover.processRound_of_dir_eq_P_to_V _ hd]
      simp [threadAmbient, ← liftComp_eq_liftM, QueryImpl.addLift_def,
        QueryImpl.simulateQ_add_liftComp_left, simulateQ_id', Functor.map_map]
    | V_to_P =>
      rw [Prover.processRound_of_dir_eq_V_to_P _ hd,
        Prover.processRound_of_dir_eq_V_to_P _ hd]
      simp only [pure_bind, simulateQ_bind, StateT.run_bind, map_bind, ← liftComp_eq_liftM]
      rw [simulateQ_addLift_challengeQueryImpl_getChallenge impl ⟨i, hd⟩,
        threadAmbient_getChallenge ⟨i, hd⟩]
      simp [-liftComp_eq_liftM, QueryImpl.addLift_def, QueryImpl.simulateQ_add_liftComp_left,
        simulateQ_id', Functor.map_map, bind_map_left]

open DuplexSpongeFS

variable {U : Type} [SpongeUnit U] [SpongeSize U] [Codec pSpec U]

omit [∀ i, SampleableType (pSpec.Challenge i)] in
/-- Reifying ambient state commutes with scheduled DSFS execution for a fixed realization. -/
private theorem threadAmbient_referenceRunDSFSSalted
    (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    {δ : ℕ} (salt : Vector U δ) (i : Fin (n + 1)) (stmt : StmtIn)
    (prv : P.PrvState 0) (s : σ) :
    (fun z => (z.1.1, z.1.2.1, (z.1.2.2, z.2))) <$>
      (simulateQ (ScheduledExecution.interp impl f)
        (referenceRunDSFSSalted P salt i stmt prv)).run s =
    simulateQ (ScheduledExecution.interp (QueryImpl.id' unifSpec) f)
      (referenceRunDSFSSalted (P.threadAmbient impl) salt i stmt (prv, s)) := by
  induction i using Fin.induction with
  | zero =>
    simp only [referenceRunDSFSSalted, Fin.induction_zero, simulateQ_bind,
      ScheduledExecution.interp_start,
      ScheduledExecution.interp_forward, simulateQ_pure, pure_bind, StateT.run_pure, map_pure]
  | succ j ih =>
    simp only [referenceRunDSFSSalted, Fin.induction_succ] at ih ⊢
    simp only [referenceRoundDSFS, simulateQ_bind, StateT.run_bind, map_bind]
    rw [← ih, bind_map_left]
    apply bind_congr
    rintro ⟨⟨messages, sponge, prv'⟩, s'⟩
    split <;>
      simp only [simulateQ_bind, StateT.run_bind, ← liftComp_eq_liftM,
        ScheduledExecution.interp_liftComp_left, simulateQ_id', bind_map_left, map_bind]
    · by_cases h : HasLaterVerifierMessage pSpec j <;>
        simp [h, ScheduledExecution.interp_forward]
    · simp [ScheduledExecution.interp_forward]

end Prover

namespace DuplexSpongeFS.CompletenessError

/-! ## Final-state comparison under a fixed hash function -/

section FixedHash

open OracleComp.PermutationProgramming.Endpoints

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn WitIn StmtOut WitOut U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U]

noncomputable local instance comparisonUnitSampler :
    SampleableType U := SampleableType.ofFintype _
noncomputable local instance comparisonPermutationSampler :
    SampleableType (Equiv.Perm (CanonicalSpongeState U)) :=
  SampleableType.ofFintype _

private theorem simulateQ_reindex_iid {A : Type}
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U))
    (oa : OracleComp (TaggedExecution.spec StmtIn U) A) :
    simulateQ (eagerHybridAnswersWithAux (TaggedGame.auxiliaryImpl hashTable) p)
        (simulateQ TaggedGame.reindex oa) =
      simulateQ (iidImpl (duplexSpongeOracleQueryImpl (hashTable, p))) oa := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  apply QueryImpl.ext
  intro q
  rcases q with q | ((q | q) | q)
  · simp [QueryImpl.compose, TaggedGame.reindex, eagerHybridAnswersWithAux,
      TaggedGame.auxiliaryImpl, iidImpl]
  · rfl
  · cases q <;> rfl
  · simp [QueryImpl.compose, TaggedGame.reindex, eagerHybridAnswersWithAux,
      iidImpl, IIDSqueeze.iidForward]

variable [∀ i, VCVCompatible (pSpec.Challenge i)]
  [∀ i, SampleableType (pSpec.Challenge i)]
noncomputable local instance comparisonEncodedSampler :
    SampleableType (EncodedVerifierMessages (pSpec := pSpec) (U := U)) :=
  sampleableEncodedVerifierMessages

omit [∀ i, SampleableType (pSpec.Challenge i)] in
private theorem realSource_finalState (δ : ℕ) [SampleableType (Vector U δ)]
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec) (stmt : StmtIn) (wit : WitIn)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) :
    ((fun z => z.1.1.2.2.2) <$>
      eagerRealWithAux (TaggedGame.auxiliaryImpl hashTable) (source (U := U) δ P stmt wit)) =ᵈ
      realFinalState δ P hashTable stmt wit := by
  let : MeasurableSpace (P.PrvState (Fin.last n)) := ⊤
  apply EvalDistEq.of_evalDist_eq
  have h := congrArg (fun d => (fun z => z.2.2.2) <$> d)
    (eagerRealWithAux_output (TaggedGame.auxiliaryImpl hashTable)
      (source (U := U) δ P stmt wit))
  simp only [Functor.map_map, map_bind] at h
  rw [h]
  simp only [realFinalState, duplexSpongePermutationOracleDistribution]
  apply evalDist_bind_congr
  intro p
  have hanswer : eagerRealAnswersWithAux (TaggedGame.auxiliaryImpl hashTable) p =
      TaggedGame.realImpl (hashTable, p) := by
    apply QueryImpl.ext
    intro q
    rcases q with (q | q) | ((q | q) | q) <;> rfl
  rw [hanswer, source, TaggedGame.simulateQ_reindex_real]
  exact (TaggedExecution.saltedRun_real_finalState δ P
    (DuplexSpongeOracleFamily.realizationAnswer (hashTable, p)) stmt wit).evalDist_eq

omit [∀ i, VCVCompatible (pSpec.Challenge i)]
  [∀ i, SampleableType (pSpec.Challenge i)] in
private theorem hybridSource_finalState (δ : ℕ) [SampleableType (Vector U δ)]
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec) (stmt : StmtIn) (wit : WitIn)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (hnd : NondegenerateRounds pSpec) :
    ((fun z => z.1.1.2.2.2) <$>
      eagerHybridWithAux (TaggedGame.auxiliaryImpl hashTable) (source (U := U) δ P stmt wit)) =ᵈ
    (do
      let encoded ← uniformSample (EncodedVerifierMessages (pSpec := pSpec) (U := U))
        (h := sampleableEncodedVerifierMessages)
      plannedFinalState P stmt wit (decodeVerifierMessages encoded)) := by
  let : MeasurableSpace (P.PrvState (Fin.last n)) := ⊤
  apply EvalDistEq.of_evalDist_eq
  have h := congrArg (fun d => (fun z => z.2.2.2) <$> d)
    (eagerHybridWithAux_output (TaggedGame.auxiliaryImpl hashTable)
      (source (U := U) δ P stmt wit))
  simp only [Functor.map_map, map_bind] at h
  rw [h]
  let planned : ProbComp (P.PrvState (Fin.last n)) := do
    let encoded ← uniformSample (EncodedVerifierMessages (pSpec := pSpec) (U := U))
      (h := sampleableEncodedVerifierMessages)
    plannedFinalState P stmt wit (decodeVerifierMessages encoded)
  refine (evalDist_bind_congr _ _ (fun _ => planned) ?_).trans
    (OracleComp.evalDist_bind_const _ planned)
  intro p
  rw [source, simulateQ_reindex_iid]
  simp only [TaggedExecution.saltedRun, simulateQ_bind, simulateQ_pure,
    simulateQ_iid_coins, map_bind, map_pure]
  refine (evalDist_bind_congr _ _ (fun _ => planned) ?_).trans
    (OracleComp.evalDist_bind_const _ planned)
  intro salt
  simpa only [bind_pure_comp, planned] using
    (iid_finalState P (duplexSpongeOracleQueryImpl (hashTable, p)) stmt wit salt hnd).evalDist_eq

/-- The final-state distance is bounded by the capacity loss and the sum of decoder biases. -/
theorem finalState_distance_le (δ : ℕ) [SampleableType (Vector U δ)]
    (bias : Codec.DecoderBias (inferInstance : Codec pSpec U))
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec) (stmt : StmtIn) (wit : WitIn)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (hnd : NondegenerateRounds pSpec) :
    discreteTVDist
      (realFinalState δ P hashTable stmt wit)
      (Prod.snd <$> simulateQ (QueryImpl.id' unifSpec + challengeQueryImpl)
        (P.runToRound (Fin.last n) stmt wit)) ≤
      (spongeLoss (pSpec := pSpec) (U := U) δ : ℝ) +
        ∑ i, (bias.bound i : ℝ) := by
  rw [← discreteTVDist.congr_evalDistEq (realSource_finalState δ P stmt wit hashTable)
    EvalDistEq.rfl]
  let hybrid := (fun z => z.1.1.2.2.2) <$>
    eagerHybridWithAux (TaggedGame.auxiliaryImpl hashTable) (source (U := U) δ P stmt wit)
  refine (discreteTVDist.triangle _ hybrid _).trans (add_le_add ?_ ?_)
  · rw [discreteTVDist.comm]
    exact (discreteTVDist.map_le _ _ _).trans (source_distance_le δ P stmt wit hashTable)
  · rw [discreteTVDist.congr_evalDistEq (hybridSource_finalState δ P stmt wit hashTable hnd)
      (plannedFinalState_uniform P stmt wit).symm]
    exact decoded_finalState_distance_le (U := U) bias P stmt wit

end FixedHash

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι σ StmtIn WitIn U : Type} {oSpec : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U]

/-! ## Quantitative completeness -/

section QuantitativeCompleteness

open MeasureTheory

variable [∀ i, VCVCompatible (pSpec.Challenge i)]
  [∀ i, SampleableType (pSpec.Challenge i)]

/-- The transcript and ambient state passed to the verifier in the original interaction. -/
private noncomputable def interactiveTranscriptState
    (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (stmt : StmtIn) (wit : WitIn) (s : σ) :
    ProbComp (pSpec.FullTranscript × σ) :=
  let handler : QueryImpl _ (StateT σ ProbComp) := impl.addLift challengeQueryImpl
  (fun z => (z.1.2.1, z.2)) <$> (simulateQ handler
    (IP.prover.toReductionProver.withTranscript.runToRound (Fin.last n) stmt wit)).run s

/-- The reference transcript and ambient state under one fixed sponge realization and salt. -/
private def spongeTranscriptState (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    {δ : ℕ} (salt : Vector U δ) (stmt : StmtIn) (wit : WitIn) (s : σ) :
    ProbComp (pSpec.FullTranscript × σ) :=
  let P := IP.prover.toReductionProver.withTranscript
  (fun z => (z.1.2.2.1, z.2)) <$> (simulateQ (ScheduledExecution.interp impl f)
    (referenceRunDSFSSalted P salt (Fin.last n) stmt (P.input (stmt, wit)))).run s

/-- At fixed ambient state and hash function, bound the distance between the joint final laws. -/
private theorem stateful_finalState_distance_le (δ : ℕ) [SampleableType (Vector U δ)]
    (bias : Codec.DecoderBias (inferInstance : Codec pSpec U))
    (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (stmt : StmtIn) (wit : WitIn) (s : σ)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (hnd : NondegenerateRounds pSpec) :
    discreteTVDist (do
      let p ← duplexSpongePermutationOracleDistribution U
      let salt ← $ᵗ (Vector U δ)
      spongeTranscriptState IP impl
        (DuplexSpongeOracleFamily.realizationAnswer (hashTable, p)) salt stmt wit s)
      (interactiveTranscriptState IP impl stmt wit s) ≤
        (spongeLoss (pSpec := pSpec) (U := U) δ : ℝ) +
          ∑ i, (bias.bound i : ℝ) := by
  let P := IP.prover.toReductionProver.withTranscript
  let project (z : P.PrvState (Fin.last n) × σ) : pSpec.FullTranscript × σ := (z.1.1, z.2)
  have h := (discreteTVDist.map_le
    (realFinalState δ (P.threadAmbient impl) hashTable stmt (wit, s))
    (Prod.snd <$> simulateQ (QueryImpl.id' unifSpec + challengeQueryImpl)
      ((P.threadAmbient impl).runToRound (Fin.last n) stmt (wit, s))) project).trans
    (finalState_distance_le δ bias (P.threadAmbient impl) stmt (wit, s) hashTable hnd)
  rw [← P.threadAmbient_runToRound impl (Fin.last n) stmt wit s] at h
  simp only [Functor.map_map, project, P] at h
  convert h using 2
  · simp only [realFinalState, fixedFinalState, map_bind, map_pure]
    apply bind_congr
    intro p
    apply bind_congr
    intro salt
    rw [← P.threadAmbient_referenceRunDSFSSalted impl
      (DuplexSpongeOracleFamily.realizationAnswer (hashTable, p))
      salt (Fin.last n) stmt (P.input (stmt, wit)) s]
    simp only [spongeTranscriptState, P, bind_map_left]
    exact map_eq_bind_pure_comp ProbComp _ _
  · rfl

variable [VCVCompatible StmtIn]

/-- An argument whose acceptance law equals the recorded reference acceptance at every statement
has the capacity loss and decoder biases added to the IP error. -/
theorem completeness_of_recordedAcceptance (δ : ℕ) [SampleableType (Vector U δ)]
    (bias : Codec.DecoderBias (inferInstance : Codec pSpec U))
    (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (relation : Set (StmtIn × WitIn)) (ε : ℝ≥0) (hnd : NondegenerateRounds pSpec)
    (h : IP.completeness init impl relation ε) {Proof : Type}
    (A : NonInteractiveArgument ((unifSpec + oSpec) + duplexSpongeOracle StmtIn U)
      StmtIn WitIn Proof)
    (hlaw : ∀ stmt wit,
      (do
        let initial ← DuplexSpongeOracleFamily.sampleWithState init
        (simulateQ (DuplexSpongeOracleFamily.withStatefulOracle impl.withUniformCoins)
          (A.run stmt wit)).run' initial) =ᵈ
      (do
        let s ← init
        let realization ← DuplexSpongeOracleFamily.sample StmtIn U
        let salt ← ($ᵗ (Vector U δ) : ProbComp (Vector U δ))
        recordedAcceptance IP impl.withUniformCoins
          (DuplexSpongeOracleFamily.realizationAnswer realization) salt stmt wit s)) :
    A.completeness (DuplexSpongeOracleFamily.sampleWithState init)
      (DuplexSpongeOracleFamily.withStatefulOracle impl.withUniformCoins) relation
      (ε + (spongeLoss (pSpec := pSpec) (U := U) δ +
        ∑ i, bias.bound i)) := by
  intro stmt wit hrel
  let ambient : QueryImpl _ (StateT σ ProbComp) := impl.withUniformCoins
  let loss : ℝ≥0 := spongeLoss (pSpec := pSpec) (U := U) δ +
    ∑ i, bias.bound i
  let accept (z : pSpec.FullTranscript × σ) :=
    (simulateQ ambient (IP.verifier.verify stmt z.1)).run' z.2
  let ip := init >>= fun s => interactiveTranscriptState IP ambient stmt wit s >>= accept
  let real := init >>= fun s => duplexSpongeHashOracleDistribution StmtIn U >>= fun hashTable =>
    (do
      let p ← duplexSpongePermutationOracleDistribution U
      let salt ← $ᵗ (Vector U δ)
      spongeTranscriptState IP ambient
        (DuplexSpongeOracleFamily.realizationAnswer (hashTable, p)) salt stmt wit s) >>=
    accept
  have hip : 1 - (ε : ℝ≥0∞) ≤ Pr{let b ← ip}[b = true] := by
    have hp := h stmt wit hrel
    dsimp only at hp
    simp only [interactive_acceptance_eq_tracked_with_state] at hp
    simpa only [ip, interactiveTranscriptState, bind_map_left, accept, ambient, bind_assoc,
      ← map_bind] using hp
  have hlaw := hlaw stmt wit
  have hreal := hlaw.prEvent_eq (· = true)
  simp only [← map_bind] at hreal ⊢
  rw [hreal]
  suffices 1 - ((ε + loss : ℝ≥0) : ℝ≥0∞) ≤ Pr{let b ← real}[b = true] by
    simpa only [real, DuplexSpongeOracleFamily.sample, bind_assoc, pure_bind, spongeTranscriptState,
      bind_map_left, recordedAcceptance, accept, ambient] using this
  apply one_sub_le_prEvent_of_discreteTVDist_le ip real _ _ hip
  rw [discreteTVDist.comm]
  refine discreteTVDist.bind_bind_le_of_forall_le init _ _ (by positivity) fun s => ?_
  let hashes := duplexSpongeHashOracleDistribution StmtIn U
  have hipHash : (hashes >>= fun _ => interactiveTranscriptState IP ambient stmt wit s >>= accept)
      =ᵈ interactiveTranscriptState IP ambient stmt wit s >>= accept := by
    let : MeasurableSpace Bool := ⊤
    exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_const _ _)
  rw [discreteTVDist.congr_evalDistEq EvalDistEq.rfl hipHash.symm]
  refine discreteTVDist.bind_bind_le_of_forall_le hashes _ _ (by positivity) fun hashTable => ?_
  refine (discreteTVDist.bind_le _ _ accept).trans ?_
  simpa only [loss, NNReal.coe_add, NNReal.coe_sum] using
    stateful_finalState_distance_le δ bias IP ambient stmt wit s hashTable hnd

/-- The uniform-salt compiler adds the capacity loss and decoder biases to the IP error. -/
theorem statefulCompleteness (δ : ℕ) [SampleableType (Vector U δ)]
    (bias : Codec.DecoderBias (inferInstance : Codec pSpec U))
    (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (relation : Set (StmtIn × WitIn)) (ε : ℝ≥0) (hnd : NondegenerateRounds pSpec)
    (hTerminal : IP.PreservesTerminalState impl)
    (h : IP.completeness init impl relation ε) :
    (IP.duplexSpongeFiatShamirUniform (U := U) δ).completeness
      (DuplexSpongeOracleFamily.sampleWithState init)
      (DuplexSpongeOracleFamily.withStatefulOracle impl) relation
      (ε + (spongeLoss (pSpec := pSpec) (U := U) δ +
        ∑ i, bias.bound i)) :=
  (uniform_completeness_iff (U := U) δ IP _ impl relation _).mpr
    (completeness_of_recordedAcceptance δ bias IP init impl relation ε hnd h _
      fun stmt wit => uniform_payload_acceptance_eq_recorded (U := U) δ IP init impl hTerminal
        stmt wit)

end QuantitativeCompleteness

end DuplexSpongeFS.CompletenessError
