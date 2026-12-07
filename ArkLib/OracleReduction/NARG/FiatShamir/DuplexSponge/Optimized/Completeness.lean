/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.Bounds
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Optimized.MessageLaw
public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv

/-!
# Conditional completeness of the optimized DSFS prover

Omitted verifier message handlers must preserve the ambient state. Under this condition, the
optimized prover has the reference runner's payload and final ambient-state distribution. The common
reference-execution bounds then give perfect and quantitative completeness.

## Main definitions

* `ProverRound.PreservesTerminalState` states preservation for each omitted verifier message
  handler.
* `InteractiveProtocol.PreservesTerminalState` includes uniform private coins.

## Main results

* `DuplexSpongeFS.Optimized.ProofExecution.proof_prover_messages_with_state` compares optimized
  execution with the reference execution, including the final ambient state.
* `DuplexSpongeFS.Optimized.Completeness.uniform_perfect_completeness` proves perfect completeness.
* `DuplexSpongeFS.Optimized.Completeness.uniform_completeness` bounds the completeness error.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec MeasureTheory
open DuplexSpongeFS.ProofExecution (referenceRoundDSFS referenceRunDSFSSalted)
open scoped DuplexSpongeFS ProbabilityTheory

/-! ## Terminal prover rounds and payload distribution -/

/-- The verifier message handlers omitted from the optimized DSFS prover leave the shared
ambient state unchanged for every private prover state. -/
def ProverRound.PreservesTerminalState
    {n : ℕ} {pSpec : ProtocolSpec n} {ι σ : Type} {oSpec : OracleSpec ι}
    (P : ProverRound oSpec pSpec) (impl : QueryImpl oSpec (StateT σ ProbComp)) : Prop :=
  ∀ (i : pSpec.ChallengeIdx), (proverMessageEnd pSpec).val ≤ i.1.val →
    ∀ prvState, StateT.StatePreserving (simulateQ impl (P.receiveChallenge i prvState))

/-- A final prover message leaves no omitted verifier messages. -/
theorem ProverRound.PreservesTerminalState.of_lastIsProverMessage
    {n : ℕ} {pSpec : ProtocolSpec (n + 1)} {ι σ : Type} {oSpec : OracleSpec ι}
    (P : ProverRound oSpec pSpec) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (h : pSpec.dir (Fin.last n) = .P_to_V) : P.PreservesTerminalState impl := by
  intro i hi
  have hEnd : n < (proverMessageEnd pSpec).val :=
    message_lt_proverMessageEnd pSpec ⟨Fin.last n, h⟩
  have hiBound := i.1.isLt
  exfalso
  omega

/-- Computations over the unit state preserve it. -/
theorem ProverRound.PreservesTerminalState.of_unit
    {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
    (P : ProverRound oSpec pSpec) (impl : QueryImpl oSpec (StateT Unit ProbComp)) :
    P.PreservesTerminalState impl := by
  intro i hi s initial output hOutput
  exact Subsingleton.elim _ _

/-- The omitted verifier message handlers preserve ambient state under uniform private sampling. -/
abbrev InteractiveProtocol.PreservesTerminalState
    {n : ℕ} {pSpec : ProtocolSpec n} {ι σ StmtIn WitIn : Type} {oSpec : OracleSpec ι}
    (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) : Prop :=
  IP.prover.toProverRound.PreservesTerminalState impl.withUniformCoins

namespace DuplexSpongeFS.Optimized.ProofExecution

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn U σ : Type} [SpongeUnit U] [SpongeSize U] [Codec pSpec U]

private theorem proverMessageEnd_le (i : Fin (n + 1))
    (h : ∀ k : pSpec.MessageIdx, k.1.val < i.val) : proverMessageEnd pSpec ≤ i := by
  exact Finset.sup_le fun k _ => Nat.succ_le_of_lt (h k)

private theorem run_bind_congr {α β : Type} {mx my : StateT σ ProbComp α}
    {f g : α → StateT σ ProbComp β}
    (s : σ) (h : mx.run s =ᵈ my.run s) (hk : ∀ a s', (f a).run s' =ᵈ (g a).run s') :
    (mx >>= f).run s =ᵈ (my >>= g).run s := by
  simp only [StateT.run_bind]
  exact (h.bind_left _).trans (EvalDistEq.bind_right _ fun z => hk z.1 z.2)

private theorem run_bind_preserving {α β : Type} (mx : StateT σ ProbComp α)
    (s : σ) (y : β) (h : StateT.StatePreserving mx) :
    (mx >>= fun _ => pure y).run s =ᵈ (pure (y, s) : ProbComp (β × σ)) := by
  let : MeasurableSpace (β × σ) := ⊤
  simp only [StateT.run_bind, StateT.run_pure]
  exact (EvalDistEq.bind_congr_of_support (mx.run s)
    (g := fun _ => pure (y, s)) fun z hz => by
      rw [h s z hz]).trans (EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_const _ _))

private theorem remaining_send (P : Prover oSpec StmtIn WitIn Bool Unit pSpec)
    (j : Fin n) (hd : pSpec.dir j = .P_to_V) (messages : pSpec.MessagesUpTo j.castSucc)
    (sponge : CanonicalDuplexSponge U) (prvState : P.PrvState j.castSucc) :
    remainingProverMessages P j.castSucc messages sponge prvState = (do
      let (message, nextState) ← P.sendMessage ⟨j, hd⟩ prvState
      let sponge ← if HasLaterVerifierMessage pSpec j then do
          sponge.absorb ((Codec.instSerializeMessage ⟨j, hd⟩).serialize message).toList
        else pure sponge
      remainingProverMessages P j.succ (messages.concat hd message) sponge nextState) := by
  rw [remainingProverMessages_step]
  simp only [referenceRoundDSFS, pure_bind]
  split
  · split <;> simp_all only [bind_assoc, pure_bind]
  · rename_i hv
    cases hd.symm.trans hv

private theorem remaining_receive (P : Prover oSpec StmtIn WitIn Bool Unit pSpec)
    (j : Fin n) (hd : pSpec.dir j = .V_to_P) (messages : pSpec.MessagesUpTo j.castSucc)
    (sponge : CanonicalDuplexSponge U) (prvState : P.PrvState j.castSucc) :
    remainingProverMessages P j.castSucc messages sponge prvState = (do
      let receive ← P.receiveChallenge ⟨j, hd⟩ prvState
      let (message, sponge) ← sponge.squeeze (verifierMessageSize ⟨j, hd⟩)
      remainingProverMessages P j.succ (messages.extend hd) sponge
        (receive ((Codec.instDeserializeChallenge ⟨j, hd⟩).deserialize message))) := by
  rw [remainingProverMessages_step]
  simp only [referenceRoundDSFS, pure_bind]
  split
  · rename_i hp
    cases hd.symm.trans hp
  · simp only [bind_assoc, pure_bind]

private theorem remaining_done (P : Prover oSpec StmtIn WitIn Bool Unit pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ht : P.toProverRound.PreservesTerminalState impl)
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (i : Fin (n + 1)) (messages : pSpec.MessagesUpTo i)
    (sponge : CanonicalDuplexSponge U) (prvState : P.PrvState i)
    (h : ∀ k : pSpec.MessageIdx, k.1.val < i.val) (s : σ) :
    (simulateQ (ScheduledExecution.interp impl f)
      (remainingProverMessages P i messages sponge prvState)).run s =ᵈ
      (pure (MessagesUpTo.completeMessages i messages h, s) : ProbComp _) := by
  induction i using Fin.reverseInduction generalizing sponge s with
  | last =>
    simp only [remainingProverMessages, Fin.reverseInduction_last]
    exact EvalDistEq.rfl
  | cast j ih =>
    have hd : pSpec.dir j = .V_to_P := by
      cases he : pSpec.dir j with
      | V_to_P => rfl
      | P_to_V => have := h ⟨j, he⟩; simp at this
    have hnext : ∀ k : pSpec.MessageIdx, k.1.val < j.succ.val := fun k => by
      have := h k
      simp only [Fin.val_castSucc, Fin.val_succ] at *
      omega
    rw [remaining_receive P j hd]
    simp only [simulateQ_bind, ScheduledExecution.interp_forward, pure_bind]
    have hs := ht ⟨j, hd⟩ (proverMessageEnd_le j.castSucc h) prvState
    rw [← liftComp_eq_liftM, ScheduledExecution.interp_liftComp_left]
    refine (run_bind_congr s EvalDistEq.rfl fun receive s' => ?_).trans
      (run_bind_preserving _ s _ hs)
    rw [StateT.run_pure]
    simpa only [MessagesUpTo.completeMessages_extend j hd messages h hnext] using
      ih (messages.extend hd) _ _ hnext s'

private theorem remaining_sponge_irrel (P : Prover oSpec StmtIn WitIn Bool Unit pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ht : P.toProverRound.PreservesTerminalState impl)
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (i : Fin (n + 1)) (messages : pSpec.MessagesUpTo i)
    (sponge₁ sponge₂ : CanonicalDuplexSponge U) (prvState : P.PrvState i)
    (h : ∀ k : Fin n, i.val ≤ k.val → pSpec.dir k = .V_to_P →
      ∀ l : pSpec.MessageIdx, ¬ k < l.1) (s : σ) :
    (simulateQ (ScheduledExecution.interp impl f)
      (remainingProverMessages P i messages sponge₁ prvState)).run s =ᵈ
    (simulateQ (ScheduledExecution.interp impl f)
      (remainingProverMessages P i messages sponge₂ prvState)).run s := by
  induction i using Fin.reverseInduction generalizing sponge₁ sponge₂ s with
  | last =>
    simp only [remainingProverMessages, Fin.reverseInduction_last]
    exact EvalDistEq.rfl
  | cast j ih =>
    have hnext : ∀ k : Fin n, j.succ.val ≤ k.val → pSpec.dir k = .V_to_P →
        ∀ l : pSpec.MessageIdx, ¬ k < l.1 := by
      intro k hk hd l
      apply h k (by simp only [Fin.val_succ, Fin.val_castSucc] at *; omega) hd l
    cases hd : pSpec.dir j with
    | V_to_P =>
      have hdone : ∀ l : pSpec.MessageIdx, l.1.val < j.castSucc.val := by
        intro l
        have hn := h j (by rfl) hd l
        have hne : j ≠ l.1 := by intro he; have := l.2; rw [← he, hd] at this; cases this
        have hnv : j.val ≠ l.1.val := fun he => hne (Fin.ext he)
        simp only [Fin.lt_def, Fin.val_castSucc] at *
        omega
      exact (remaining_done P impl ht f _ _ _ _ hdone s).trans
        (remaining_done P impl ht f _ _ _ _ hdone s).symm
    | P_to_V =>
      rw [remaining_send P j hd, remaining_send P j hd]
      by_cases ha : HasLaterVerifierMessage pSpec j
      · simp only [ha, ↓reduceIte, simulateQ_bind, ScheduledExecution.interp_forward,
          pure_bind]
        exact run_bind_congr s EvalDistEq.rfl fun result s' => ih _ _ _ _ hnext s'
      · simp only [ha, ↓reduceIte, simulateQ_bind, pure_bind]
        exact run_bind_congr s EvalDistEq.rfl fun result s' => ih _ _ _ _ hnext s'

private theorem process_then_remaining (P : Prover oSpec StmtIn WitIn Bool Unit pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ht : P.toProverRound.PreservesTerminalState impl)
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (j : Fin n) (messages : pSpec.MessagesUpTo j.castSucc)
    (sponge : CanonicalDuplexSponge U) (prvState : P.PrvState j.castSucc) (s : σ) :
    (simulateQ (ScheduledExecution.interp impl f) (do
      let result ← P.processRoundDSFSOptimized j (pure (messages, sponge, prvState))
      remainingProverMessages P j.succ result.1 result.2.1 result.2.2)).run s =ᵈ
    (simulateQ (ScheduledExecution.interp impl f)
      (remainingProverMessages P j.castSucc messages sponge prvState)).run s := by
  simp only [Prover.processRoundDSFSOptimized, pure_bind]
  split
  · rename_i hd
    rw [remaining_send P j hd]
    by_cases ha : needsNARGAbsorption pSpec j
    · have hb : HasLaterVerifierMessage pSpec j := by
        obtain ⟨k, hk, hd, _⟩ := ha
        exact ⟨k, hk, hd⟩
      simp only [ha, hb, ↓reduceIte, bind_assoc, pure_bind]
      exact EvalDistEq.rfl
    · have hnone : ∀ k : Fin n, j.succ.val ≤ k.val → pSpec.dir k = .V_to_P →
          ∀ l : pSpec.MessageIdx, ¬ k < l.1 := by
        intro k hk hd l hl
        apply ha
        exact ⟨k, by simp only [Fin.lt_def, Fin.val_succ] at *; omega, hd, l, hl⟩
      by_cases hb : HasLaterVerifierMessage pSpec j
      · simp only [ha, hb, ↓reduceIte, simulateQ_bind, ScheduledExecution.interp_forward,
          pure_bind, bind_assoc]
        exact run_bind_congr s EvalDistEq.rfl fun result s' =>
          remaining_sponge_irrel P impl ht f _ _ _ _ _ hnone s'
      · simp only [ha, hb, ↓reduceIte, bind_assoc, pure_bind]
        exact EvalDistEq.rfl
  · rename_i hd
    rw [remaining_receive P j hd]
    simp only [bind_assoc, pure_bind]
    exact EvalDistEq.rfl

private theorem runToRound_then_remaining (P : Prover oSpec StmtIn WitIn Bool Unit pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ht : P.toProverRound.PreservesTerminalState impl)
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (i : Fin (n + 1)) (hi : i ≤ proverMessageEnd pSpec) (sponge : CanonicalDuplexSponge U)
    (initialState : P.PrvState 0) (s : σ) :
    (simulateQ (ScheduledExecution.interp impl f) (do
      let result ← P.runToRoundDSFSOptimized i hi sponge initialState
      remainingProverMessages P i result.1 result.2.1 result.2.2)).run s =ᵈ
    (simulateQ (ScheduledExecution.interp impl f)
      (remainingProverMessages P 0 default sponge initialState)).run s := by
  induction i using Fin.induction with
  | zero =>
    simp only [Prover.runToRoundDSFSOptimized, Fin.induction_zero, pure_bind]
    exact EvalDistEq.rfl
  | succ j ih =>
    have hprev := (Fin.castSucc_le_succ j).trans hi
    let prefixRun := simulateQ (ScheduledExecution.interp impl f)
      (P.runToRoundDSFSOptimized j.castSucc hprev sponge initialState)
    have h := run_bind_congr s (mx := prefixRun) (my := prefixRun) EvalDistEq.rfl
      (f := fun result => simulateQ (ScheduledExecution.interp impl f) (do
        let next ← P.processRoundDSFSOptimized j (pure result)
        remainingProverMessages P j.succ next.1 next.2.1 next.2.2))
      (g := fun result => simulateQ (ScheduledExecution.interp impl f)
        (remainingProverMessages P j.castSucc result.1 result.2.1 result.2.2))
      (fun result s' => process_then_remaining P impl ht f j result.1 result.2.1 result.2.2 s')
    refine EvalDistEq.trans ?_ (ih hprev)
    simpa only [prefixRun, Prover.runToRoundDSFSOptimized, Fin.induction_succ,
      Prover.processRoundDSFSOptimized,
      simulateQ_bind, bind_assoc, pure_bind] using h

private theorem runDSFS_eq_remaining (P : Prover oSpec StmtIn WitIn Bool Unit pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ht : P.toProverRound.PreservesTerminalState impl)
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (sponge : CanonicalDuplexSponge U) (initialState : P.PrvState 0) (s : σ) :
    (simulateQ (ScheduledExecution.interp impl f) (P.runDSFSOptimized sponge initialState)).run s =ᵈ
    (simulateQ (ScheduledExecution.interp impl f)
      (remainingProverMessages P 0 default sponge initialState)).run s := by
  let i := proverMessageEnd pSpec
  have h := runToRound_then_remaining P impl ht f i le_rfl sponge initialState s
  refine EvalDistEq.trans ?_ h
  simp only [Prover.runDSFSOptimized, i, simulateQ_bind, simulateQ_pure]
  apply run_bind_congr s EvalDistEq.rfl
  intro result s'
  rw [StateT.run_pure]
  exact (remaining_done P impl ht f _ _ _ _ (message_lt_proverMessageEnd pSpec) s').symm

/-- The optimized and reference provers satisfy `(payload_opt, σ_opt) =ᵈ (payload_ref, σ_ref)`,
where each `σ` is the final ambient state. The runs share the fixed public answers, salt,
and initial ambient state.
The omitted verifier message handlers preserve the ambient state. -/
theorem proof_prover_messages_with_state (P : Prover oSpec StmtIn WitIn Bool Unit pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ht : P.toProverRound.PreservesTerminalState impl)
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    {δ : ℕ} (salt : Vector U δ) (stmt : StmtIn) (wit : WitIn) (s : σ) :
    (simulateQ (ScheduledExecution.interp impl f)
      (P.generateDSFSPayloadOptimized (pure salt) stmt (P.input (stmt, wit)) id)).run s =ᵈ
      (fun z => ((salt, z.1.1.toMessages), z.2)) <$>
        (simulateQ (ScheduledExecution.interp impl f)
          (referenceRunDSFSSalted P salt (Fin.last n) stmt (P.input (stmt, wit)))).run s := by
  have hr := run_then_remainingProverMessages (U := U) P salt stmt (P.input (stmt, wit)) 0
  change _ = (do
    let result ← referenceRunDSFSSalted P salt (Fin.last n) stmt (P.input (stmt, wit))
    pure result.1.toMessages) at hr
  have ho := congrArg (fun oa => ((simulateQ (ScheduledExecution.interp impl f)
    (do let messages ← oa; pure (salt, messages))).run s)) hr
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    bind_assoc, pure_bind] at ho
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  rw [← ho]
  simp only [Prover.generateDSFSPayloadOptimized, referenceRunDSFSSalted, Fin.induction_zero,
    simulateQ_bind, simulateQ_pure, monadLift_pure, bind_assoc, pure_bind, StateT.run_bind]
  apply EvalDistEq.bind_right
  intro start
  apply EvalDistEq.bind_right
  intro absorbed
  exact (runDSFS_eq_remaining P impl ht f absorbed.1 (P.input (stmt, wit)) absorbed.2).bind_left _

end DuplexSpongeFS.Optimized.ProofExecution

namespace DuplexSpongeFS.Optimized.Completeness

open DuplexSpongeFS.CompletenessError

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn U σ : Type} [SpongeUnit U] [SpongeSize U] [Codec pSpec U]

section Fixed

variable [∀ i, SampleableType (pSpec.Challenge i)]

/-- If a compiled prover and its tracked reference run agree on the payload and ambient state,
the compiled argument has the acceptance distribution of the recorded transcript. -/
private theorem payload_acceptance_eq_recorded_with_state_of_payload {δ : ℕ}
    (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (stmt : StmtIn) (wit : WitIn) (salt : Vector U δ) (s : σ)
    (hPayload :
      (simulateQ (ScheduledExecution.interp impl f)
        (IP.prover.duplexSpongeFiatShamirOptimized δ (pure salt) stmt wit)).run s =ᵈ
      (fun z => ((salt, z.1.1.toMessages), z.2)) <$>
        ((simulateQ (ScheduledExecution.interp impl f)
          (referenceRunDSFSSalted IP.prover.toReductionProver.withTranscript salt
            (Fin.last n) stmt (IP.prover.toReductionProver.withTranscript.input (stmt, wit)))).run
              s)) :
    (simulateQ (ScheduledExecution.interp impl f)
      ((IP.duplexSpongeFiatShamirOptimized δ (pure salt)).run stmt wit)).run' s =ᵈ
    ((simulateQ (ScheduledExecution.interp impl f)
      (referenceRunDSFSSalted IP.prover.toReductionProver.withTranscript salt
        (Fin.last n) stmt (IP.prover.toReductionProver.withTranscript.input (stmt, wit)))).run s >>=
      fun z => (simulateQ impl (IP.verifier.verify stmt z.1.2.2.1)).run' z.2) := by
  let : MeasurableSpace Bool := ⊤
  apply EvalDistEq.of_evalDist_eq
  simp only [NonInteractiveArgument.run, InteractiveProtocol.Core.duplexSpongeFiatShamirOptimized,
    simulateQ_bind, StateT.run'_bind']
  rw [(hPayload.bind_left _).evalDist_eq, bind_map_left]
  apply OracleComp.evalDist_bind_congr_of_support
  intro z hz
  rw [reference_verifies_recorded_with_state IP impl f stmt wit salt s z hz]

/-- At a fixed salt and fixed sponge realization, compiled acceptance has the same law as
the original verifier checking the reference prover's recorded transcript and ambient state. -/
theorem payload_acceptance_eq_recorded_with_state {δ : ℕ}
    (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (hTerminal : IP.prover.toProverRound.PreservesTerminalState impl)
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (stmt : StmtIn) (wit : WitIn) (salt : Vector U δ) (s : σ) :
    (simulateQ (ScheduledExecution.interp impl f)
      ((IP.duplexSpongeFiatShamirOptimized δ (pure salt)).run stmt wit)).run' s =ᵈ
    ((simulateQ (ScheduledExecution.interp impl f)
      (referenceRunDSFSSalted IP.prover.toReductionProver.withTranscript salt
        (Fin.last n) stmt (IP.prover.toReductionProver.withTranscript.input (stmt, wit)))).run s >>=
      fun z => (simulateQ impl (IP.verifier.verify stmt z.1.2.2.1)).run' z.2) := by
  apply payload_acceptance_eq_recorded_with_state_of_payload
  rw [← reference_payload_eq_tracked_with_state IP.prover.toReductionProver
    impl f stmt wit salt s]
  exact ProofExecution.proof_prover_messages_with_state
    IP.prover.toReductionProver impl hTerminal f salt stmt wit s

/-- The fixed-salt compiler is perfectly complete for any supplied realization and ambient state
distribution whenever the original protocol is perfectly complete. -/
theorem payload_perfectCompleteness_fixed {δ : ℕ}
    (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec)
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id) (salt : Vector U δ)
    (relation : Set (StmtIn × WitIn))
    (hTerminal : IP.prover.toProverRound.PreservesTerminalState impl)
    (h : IP.completeness init impl relation 0) :
    (IP.duplexSpongeFiatShamirOptimized δ (pure salt)).completeness init
      (ScheduledExecution.interp impl f) relation 0 := by
  intro stmt wit hrel
  have hLaw := EvalDistEq.bind_right init fun s =>
    payload_acceptance_eq_recorded_with_state IP impl hTerminal f stmt wit salt s
  have hRecorded := DuplexSpongeFS.ProofExecution.stateful_reference_perfectCompleteness
    salt IP init impl f relation h stmt wit hrel
  simpa only [ENNReal.coe_zero, tsub_zero, ← map_bind,
    hLaw.prEvent_eq (· = true)] using hRecorded.ge

end Fixed

section UniformSalt

open DuplexSpongeOracleFamily (realizationAnswer sampleWithState withStatefulOracle)
open scoped QueryImpl NNReal

/-- The leading private-coin interface preserves completeness with the same error. -/
theorem uniform_completeness_iff
    {n : ℕ} {pSpec : ProtocolSpec n} [Codec pSpec U]
    (saltLength : ℕ) (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    [SampleableType (Vector U saltLength)]
    (init : ProbComp (σ × DuplexSpongeOracleFamily StmtIn U))
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (relation : Set (StmtIn × WitIn)) (ε : ℝ≥0) :
    (IP.duplexSpongeFiatShamirUniformOptimized saltLength).completeness init
      (withStatefulOracle impl) relation ε ↔
    NonInteractiveArgument.completeness
      (IP.duplexSpongeFiatShamirOptimized saltLength (samplePrivateUniform (Vector U saltLength)))
      init (withStatefulOracle impl.withUniformCoins) relation ε := by
  have hRun (stmt : StmtIn) (wit : WitIn) :
      simulateQ (withStatefulOracle impl).withUniformCoins
        ((IP.duplexSpongeFiatShamirUniformOptimized saltLength).run stmt wit) =
      simulateQ (withStatefulOracle impl.withUniformCoins)
        ((IP.duplexSpongeFiatShamirOptimized saltLength
          (samplePrivateUniform (Vector U saltLength))).run stmt wit) := by
    rw [← simulateQ_withStatefulOracle_assocRight]
    congr 1
    simp only [InteractiveProtocol.duplexSpongeFiatShamirUniformOptimized,
      NonInteractiveArgument.run, OracleComp.assocRight, simulateQ_bind]
  simp only [NonInteractiveArgument.Randomized.completeness,
    NonInteractiveArgument.completeness, hRun]

/-- A private salt draw leaves the initial ambient state of the fixed-salt execution intact. -/
theorem payload_run_split_private_salt (δ : ℕ) [SampleableType (Vector U δ)]
    (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id) (stmt : StmtIn) (wit : WitIn) (s : σ) :
    let ambient : QueryImpl _ (StateT σ ProbComp) := impl.withUniformCoins
    (simulateQ (ScheduledExecution.interp ambient f)
      ((IP.duplexSpongeFiatShamirOptimized δ
        (samplePrivateUniform (publicSpec := oSpec) (Vector U δ))).run stmt wit)).run' s =
    ($ᵗ (Vector U δ)) >>= fun salt =>
      (simulateQ (ScheduledExecution.interp ambient f)
        ((IP.duplexSpongeFiatShamirOptimized δ (pure salt)).run stmt wit)).run' s := by
  let ambient : QueryImpl _ (StateT σ ProbComp) := impl.withUniformCoins
  change (simulateQ (ScheduledExecution.interp ambient f) _).run' s = _
  have hStart := ScheduledExecution.interp_start ambient f stmt
  have hSalt := (QueryImpl.simulateQ_add_liftM_left ambient
    (⟨fun q => pure (f q)⟩ : QueryImpl _ (StateT σ ProbComp))
    (samplePrivateUniform (publicSpec := oSpec) (Vector U δ))).trans
    (simulateQ_samplePrivateUniform impl (Vector U δ))
  change simulateQ (ScheduledExecution.interp ambient f) _ = _ at hSalt
  simp only [ambient] at hStart hSalt ⊢
  simp only [NonInteractiveArgument.run, InteractiveProtocol.Core.duplexSpongeFiatShamirOptimized,
    InteractiveProver.duplexSpongeFiatShamirOptimized, Prover.generateDSFSPayloadOptimized,
    simulateQ_bind,
    bind_assoc, pure_bind, id_eq, monadLift_pure, hStart, hSalt,
    StateT.run'_eq, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_pure_comp,
    bind_map_left, map_bind]

variable [VCVCompatible U] [VCVCompatible StmtIn] [∀ i, SampleableType (pSpec.Challenge i)]

/-- The optimized uniform-salt argument and the recorded reference have the same acceptance law. -/
theorem uniform_payload_acceptance_eq_recorded (δ : ℕ) [SampleableType (Vector U δ)]
    (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (hTerminal : IP.prover.toProverRound.PreservesTerminalState impl.withUniformCoins)
    (stmt : StmtIn) (wit : WitIn) :
    let ambient : QueryImpl _ (StateT σ ProbComp) := impl.withUniformCoins
    (do
      let initial ← sampleWithState init
      (simulateQ (withStatefulOracle ambient)
        ((IP.duplexSpongeFiatShamirOptimized δ
          (samplePrivateUniform (Vector U δ))).run stmt wit)).run' initial) =ᵈ
    (do
      let s ← init
      let realization ← DuplexSpongeOracleFamily.sample StmtIn U
      let salt ← ($ᵗ (Vector U δ) : ProbComp (Vector U δ))
      recordedAcceptance IP ambient (realizationAnswer realization) salt stmt wit s) := by
  dsimp only
  simp only [sampleWithState, bind_assoc, pure_bind,
    simulateQ_withStatefulOracle_run', payload_run_split_private_salt]
  refine EvalDistEq.bind_right init fun s => ?_
  refine EvalDistEq.bind_right (DuplexSpongeOracleFamily.sample StmtIn U) fun realization => ?_
  refine EvalDistEq.bind_right ($ᵗ (Vector U δ) : ProbComp (Vector U δ)) fun salt => ?_
  exact payload_acceptance_eq_recorded_with_state IP _ hTerminal _ stmt wit salt s

/-- The uniform-salt compiler preserves perfect completeness with stateful ambient oracles. -/
theorem uniform_perfect_completeness (δ : ℕ) [SampleableType (Vector U δ)]
    (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (relation : Set (StmtIn × WitIn))
    (hTerminal : IP.PreservesTerminalState impl)
    (h : IP.completeness init impl relation 0) :
    (IP.duplexSpongeFiatShamirUniformOptimized (U := U) δ).completeness
      (sampleWithState init) (withStatefulOracle impl) relation 0 := by
  apply (uniform_completeness_iff (U := U) δ IP _ impl relation 0).mpr
  intro stmt wit hrel
  simp only [sampleWithState, bind_assoc, pure_bind, simulateQ_withStatefulOracle_run',
    payload_run_split_private_salt, ENNReal.coe_zero, tsub_zero, ← map_bind]
  apply le_of_eq
  symm
  apply prEvent_eq_one_of_forall_mem_support
  intro b hb
  simp only [mem_support_bind_iff] at hb
  obtain ⟨s, hs, realization, _, salt, _, hb⟩ := hb
  have hFixed := payload_perfectCompleteness_fixed IP init impl.withUniformCoins
    (realizationAnswer realization) salt relation hTerminal h stmt wit hrel
  simp only [ENNReal.coe_zero, tsub_zero, ← map_bind] at hFixed
  apply (prEvent_eq_one_iff _ (· = true)).mp (le_antisymm (prEvent_le_one _) hFixed) b
  simp only [mem_support_bind_iff]
  exact ⟨s, hs, hb⟩

variable [∀ i, VCVCompatible (pSpec.Challenge i)]

/-- The uniform-salt compiler adds the capacity loss and decoder biases to the IP error. -/
theorem uniform_completeness (δ : ℕ) [SampleableType (Vector U δ)]
    (bias : Codec.DecoderBias (inferInstance : Codec pSpec U))
    (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (relation : Set (StmtIn × WitIn)) (ε : ℝ≥0) (hnd : NondegenerateRounds pSpec)
    (hTerminal : IP.PreservesTerminalState impl)
    (h : IP.completeness init impl relation ε) :
    (IP.duplexSpongeFiatShamirUniformOptimized (U := U) δ).completeness
      (DuplexSpongeOracleFamily.sampleWithState init)
      (DuplexSpongeOracleFamily.withStatefulOracle impl) relation
      (ε + (spongeLoss (pSpec := pSpec) (U := U) δ +
        ∑ i, bias.bound i)) :=
  (uniform_completeness_iff (U := U) δ IP _ impl relation _).mpr
    (completeness_of_recordedAcceptance δ bias IP init impl relation ε hnd h _
      fun stmt wit => uniform_payload_acceptance_eq_recorded (U := U) δ IP init impl hTerminal
        stmt wit)

end UniformSalt

end DuplexSpongeFS.Optimized.Completeness
