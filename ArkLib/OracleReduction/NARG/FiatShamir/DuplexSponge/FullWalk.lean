/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.Execution
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.Bounds

/-!
# Full-walk duplex-sponge Fiat–Shamir prover (experiment)

The compiled prover in `Construction.lean` stops after the last prover message. It never runs the
prover's challenge handlers for trailing verifier rounds. If those handlers change the state of a
stateful ambient oracle, the compiled verifier sees a different ambient state from the one the
interactive verifier sees, and completeness needs `InteractiveProtocol.PreservesTerminalState`.

This file defines a prover that walks every round, as the interactive completeness experiment
`InteractiveProtocol.Core.run` does:

* every challenge round squeezes the sponge, decodes the challenge and calls the prover's
  challenge handler;
* a prover message is absorbed when some later round is a challenge round (the general-schedule
  form of "If `i < k`" in steps 4(b)–(d) of [CO25, Construction 4.3]);
* the verifier is the existing compiled verifier.

The definitions here are written from [CO25, Construction 4.3] and from the verifier's
transcript reconstruction `ProtocolSpec.Messages.deriveTranscriptDSFSAux`. The theorem
`run_eq_reference` checks that they agree with the proof-only reference runner of
`ReferenceExecution.lean`; the completeness theorems mention only the definitions in this file,
the existing verifier and the existing completeness notions.

## Main results

* `perfectCompleteness_fixed`: at a fixed salt and fixed sponge answers, the full-walk argument is
  perfectly complete whenever the interactive protocol is. No hypothesis on the challenge
  handlers.
* `uniform_perfectCompleteness`: the same for a uniform private salt and a random sponge
  realization, in the experiment of `duplex_sponge_fiat_shamir_perfect_completeness`.
* `uniform_completeness`: the completeness-error bound of
  `duplex_sponge_fiat_shamir_payload_completeness`, without the hypothesis on the challenge
  handlers.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped DuplexSpongeFS

namespace DuplexSpongeFS.FullWalk

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn StmtOut WitOut : Type}
  {U : Type} [SpongeUnit U] [SpongeSize U] [Codec pSpec U]

/-! ## Definitions -/

/-- One round of the full walk. A prover round sends the message and absorbs its encoding when a
later challenge round exists. A challenge round squeezes, decodes and calls the prover's
challenge handler. -/
def round (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) (j : Fin n)
    (previous : OracleComp (oSpec + duplexSpongeOracle StmtIn U)
      (pSpec.MessagesUpTo j.castSucc × CanonicalDuplexSponge U × P.PrvState j.castSucc)) :
    OracleComp (oSpec + duplexSpongeOracle StmtIn U)
      (pSpec.MessagesUpTo j.succ × CanonicalDuplexSponge U × P.PrvState j.succ) := do
  let (messages, sponge, prvState) ← previous
  match hd : pSpec.dir j with
  | .P_to_V => do
    let (message, nextPrvState) ← P.sendMessage ⟨j, hd⟩ prvState
    let sponge ← if HasLaterVerifierMessage pSpec j then
        sponge.absorb ((Codec.instSerializeMessage ⟨j, hd⟩).serialize message).toList
      else pure sponge
    return (messages.concat hd message, sponge, nextPrvState)
  | .V_to_P => do
    let receive ← P.receiveChallenge ⟨j, hd⟩ prvState
    let (challenge, sponge) ← sponge.squeeze (verifierMessageSize ⟨j, hd⟩)
    return (messages.extend hd, sponge,
      receive ((Codec.instDeserializeChallenge ⟨j, hd⟩).deserialize challenge))

/-- Run the full walk from an initialized sponge through the first `i` rounds. -/
def run (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (sponge : CanonicalDuplexSponge U) (initialPrvState : P.PrvState 0) (i : Fin (n + 1)) :
    OracleComp (oSpec + duplexSpongeOracle StmtIn U)
      (pSpec.MessagesUpTo i × CanonicalDuplexSponge U × P.PrvState i) :=
  Fin.induction (pure (default, sponge, initialPrvState)) (round P) i

/-- [CO25, Construction 4.3] prover with the full walk: start the sponge on the statement,
sample and absorb the salt, run every round, and output the salt and the prover messages. -/
def prover {δ : ℕ} (P : InteractiveProver oSpec StmtIn WitIn pSpec)
    (sampleSalt : OracleComp oSpec (Vector U δ)) (stmt : StmtIn) (wit : WitIn) :
    OracleComp (oSpec + duplexSpongeOracle StmtIn U)
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) := do
  let sponge0 : CanonicalDuplexSponge U ← liftM (DuplexSponge.start stmt)
  let salt ← sampleSalt
  let sponge ← sponge0.absorb salt.toList
  let result ← run P.toReductionProver sponge (P.toReductionProver.input (stmt, wit)) (Fin.last n)
  pure (salt, result.1.toMessages)

/-- The full-walk argument: the full-walk prover with the existing compiled verifier. -/
def argument (δ : ℕ) (protocol : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec)
    (sampleSalt : OracleComp oSpec (Vector U δ)) :
    NonInteractiveArgument (oSpec + duplexSpongeOracle StmtIn U)
      StmtIn WitIn (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) where
  prover := prover protocol.prover sampleSalt
  verifier := protocol.verifier.duplexSpongeFiatShamir δ

/-- The full-walk argument with a uniform private salt, laid out as
`InteractiveProtocol.duplexSpongeFiatShamirUniform`. -/
def uniformArgument (saltLength : ℕ) (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    [SampleableType (Vector U saltLength)] :
    NonInteractiveArgument.Randomized (oSpec + duplexSpongeOracle StmtIn U)
      StmtIn WitIn (DSFSTypedNARGString pSpec U saltLength) :=
  let A := argument saltLength IP (samplePrivateUniform (Vector U saltLength))
  { prover := fun stmt wit => (A.prover stmt wit).assocRight
    verifier := fun stmt proof => (A.verifier stmt proof).assocRight }

/-! ## Agreement with the reference runner -/

open ProofExecution (referenceRoundDSFS referenceRunDSFSSalted)

private theorem round_eq_bind (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) (j : Fin n)
    {α : Type} (mx : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (previous : α → OracleComp (oSpec + duplexSpongeOracle StmtIn U)
      (pSpec.MessagesUpTo j.castSucc × CanonicalDuplexSponge U × P.PrvState j.castSucc)) :
    round P j (mx >>= previous) = mx >>= fun a => round P j (previous a) := by
  simp only [round, bind_assoc]

private theorem round_eq_reference (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (j : Fin n)
    (previous : OracleComp (oSpec + duplexSpongeOracle StmtIn U)
      (pSpec.MessagesUpTo j.castSucc × CanonicalDuplexSponge U × P.PrvState j.castSucc)) :
    round P j previous = referenceRoundDSFS P j previous := by
  simp only [round, referenceRoundDSFS]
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
      run P sponge initialPrvState i :
        OracleComp (oSpec + duplexSpongeOracle StmtIn U) _) =
      referenceRunDSFSSalted P salt i stmt initialPrvState := by
  induction i using Fin.induction with
  | zero => simp [run, referenceRunDSFSSalted]
  | succ i ih =>
    simp only [run, referenceRunDSFSSalted, Fin.induction_succ] at ih ⊢
    rw [← ih, ← round_eq_reference]
    simp only [round_eq_bind]

/-- With a fixed salt, the full-walk prover outputs the salt and the messages of the reference
runner. -/
theorem prover_pure_salt (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec) {δ : ℕ}
    (salt : Vector U δ) (stmt : StmtIn) (wit : WitIn) :
    prover IP.prover (pure salt) stmt wit =
      (fun z => (salt, z.1.toMessages)) <$>
        referenceRunDSFSSalted IP.prover.toReductionProver salt (Fin.last n) stmt
          (IP.prover.toReductionProver.input (stmt, wit)) := by
  rw [← run_eq_reference]
  simp [prover, map_bind]

/-! ## Perfect completeness at a fixed salt and fixed sponge answers -/

variable {σ : Type} [∀ i, SampleableType (pSpec.Challenge i)]

omit [∀ i, SampleableType (pSpec.Challenge i)] in
private theorem reference_payload_eq_tracked {δ : ℕ}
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
    (CompletenessError.referenceRun_forgetTranscript P salt stmt (P.input (stmt, wit))
      (Fin.last n)).symm
  dsimp only [Prover.withTranscript] at h ⊢
  simpa only [simulateQ_map, StateT.run_map, Functor.map_map,
    CompletenessError.forgetTranscript, Function.comp_def] using h

/-- At a fixed salt and fixed sponge answers, the full-walk argument accepts with the law of the
interactive verifier on the reference runner's recorded transcript and final ambient state. -/
theorem acceptance_eq_recorded {δ : ℕ}
    (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (stmt : StmtIn) (wit : WitIn) (salt : Vector U δ) (s : σ) :
    (simulateQ (ScheduledExecution.interp impl f)
      ((argument δ IP (pure salt)).run stmt wit)).run' s =ᵈ
    ((simulateQ (ScheduledExecution.interp impl f)
      (referenceRunDSFSSalted IP.prover.toReductionProver.withTranscript salt
        (Fin.last n) stmt (IP.prover.toReductionProver.withTranscript.input (stmt, wit)))).run s >>=
      fun z => (simulateQ impl (IP.verifier.verify stmt z.1.2.2.1)).run' z.2) := by
  let : MeasurableSpace Bool := ⊤
  have hPayload :
      (simulateQ (ScheduledExecution.interp impl f) (prover IP.prover (pure salt) stmt wit)).run s =
      (fun z => ((salt, z.1.1.toMessages), z.2)) <$>
        ((simulateQ (ScheduledExecution.interp impl f)
          (referenceRunDSFSSalted IP.prover.toReductionProver.withTranscript salt
            (Fin.last n) stmt (IP.prover.toReductionProver.withTranscript.input (stmt, wit)))).run
              s) := by
    rw [prover_pure_salt, ← reference_payload_eq_tracked]
    simp only [simulateQ_map, StateT.run_map]
  apply EvalDistEq.of_evalDist_eq
  simp only [NonInteractiveArgument.run, argument, simulateQ_bind, StateT.run'_bind']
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
    (argument δ IP (pure salt)).completeness init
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
    (uniformArgument saltLength IP).completeness init
      (withStatefulOracle impl) relation ε ↔
    NonInteractiveArgument.completeness
      (argument saltLength IP (samplePrivateUniform (Vector U saltLength)))
      init (withStatefulOracle impl.withUniformCoins) relation ε := by
  have hRun (stmt : StmtIn) (wit : WitIn) :
      simulateQ (withStatefulOracle impl).withUniformCoins
        ((uniformArgument saltLength IP).run stmt wit) =
      simulateQ (withStatefulOracle impl.withUniformCoins)
        ((argument saltLength IP (samplePrivateUniform (Vector U saltLength))).run
          stmt wit) := by
    rw [← simulateQ_withStatefulOracle_assocRight]
    congr 1
    simp only [uniformArgument, NonInteractiveArgument.run, OracleComp.assocRight, simulateQ_bind]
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
      ((argument δ IP (samplePrivateUniform (publicSpec := oSpec) (Vector U δ))).run
        stmt wit)).run' s =
    ($ᵗ (Vector U δ)) >>= fun salt =>
      (simulateQ (ScheduledExecution.interp ambient f)
        ((argument δ IP (pure salt)).run stmt wit)).run' s := by
  let ambient : QueryImpl _ (StateT σ ProbComp) := impl.withUniformCoins
  change (simulateQ (ScheduledExecution.interp ambient f) _).run' s = _
  have hStart := ScheduledExecution.interp_start ambient f stmt
  have hSalt := (QueryImpl.simulateQ_add_liftM_left ambient
    (⟨fun q => pure (f q)⟩ : QueryImpl _ (StateT σ ProbComp))
    (samplePrivateUniform (publicSpec := oSpec) (Vector U δ))).trans
    (simulateQ_samplePrivateUniform impl (Vector U δ))
  change simulateQ (ScheduledExecution.interp ambient f) _ = _ at hSalt
  simp only [ambient] at hStart hSalt ⊢
  simp only [NonInteractiveArgument.run, argument, prover, simulateQ_bind,
    bind_assoc, pure_bind, monadLift_pure, hStart, hSalt,
    StateT.run'_eq, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_pure_comp,
    bind_map_left, map_bind]

variable [VCVCompatible U] [VCVCompatible StmtIn]

/-- **Full-walk perfect completeness.** With a uniform private salt and a random sponge
realization, the full-walk argument is perfectly complete whenever the interactive protocol is.
Compare `duplex_sponge_fiat_shamir_perfect_completeness`, which needs
`InteractiveProtocol.PreservesTerminalState`. -/
theorem uniform_perfectCompleteness (δ : ℕ) [SampleableType (Vector U δ)]
    (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (relation : Set (StmtIn × WitIn))
    (h : IP.completeness init impl relation 0) :
    (uniformArgument (U := U) δ IP).completeness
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
law of the recorded reference acceptance. No hypothesis on the challenge handlers. -/
theorem uniform_acceptance_eq_recorded (δ : ℕ) [SampleableType (Vector U δ)]
    (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (stmt : StmtIn) (wit : WitIn) :
    (do
      let initial ← sampleWithState init
      (simulateQ (withStatefulOracle impl.withUniformCoins)
        ((argument δ IP (samplePrivateUniform (Vector U δ))).run stmt wit)).run' initial) =ᵈ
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
bound of `duplex_sponge_fiat_shamir_payload_completeness`, with no hypothesis on the challenge
handlers. -/
theorem uniform_completeness [∀ i, VCVCompatible (pSpec.Challenge i)]
    (δ : ℕ) [SampleableType (Vector U δ)]
    (bias : Codec.DecoderBias (inferInstance : Codec pSpec U))
    (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (relation : Set (StmtIn × WitIn)) (ε : ℝ≥0) (hnd : NondegenerateRounds pSpec)
    (h : IP.completeness init impl relation ε) :
    (uniformArgument (U := U) δ IP).completeness
      (sampleWithState init) (withStatefulOracle impl) relation
      (ε + (CompletenessError.spongeLoss (pSpec := pSpec) (U := U) δ +
        ∑ i, bias.bound i)) :=
  (uniform_completeness_iff (U := U) δ IP _ impl relation _).mpr
    (CompletenessError.completeness_of_recordedAcceptance δ bias IP init impl relation ε hnd h _
      fun stmt wit => uniform_acceptance_eq_recorded δ IP init impl stmt wit)

end DuplexSpongeFS.FullWalk
