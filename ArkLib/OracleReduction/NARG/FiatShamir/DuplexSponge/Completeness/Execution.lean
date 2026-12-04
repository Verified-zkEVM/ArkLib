/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.Perfect
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.MessageLaw
public import ArkLib.Security.PrivateCoins
public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv

/-!
# Honest execution for duplex-sponge Fiat–Shamir

The reference prover records the transcript in its private state. Under a fixed sponge
realization, its payload and final ambient state have the same joint law as those of the
optimized prover when omitted challenge handlers preserve the ambient state. The verifier
then continues from that shared state. Sampling a private salt leaves it unchanged.

## Main definitions

* `ProverRound.PreservesTerminalState` requires each omitted challenge handler to preserve the
  ambient state for every corresponding private prover state.
  `InteractiveProtocol.PreservesTerminalState` uses uniform private coins.

## Main results

* `DuplexSpongeFS.ProofExecution.proof_prover_messages_with_state` equates the joint payload and
  ambient-state laws of the optimized and reference provers at a fixed salt and fixed public sponge
  answers.
* `DuplexSpongeFS.CompletenessError.reference_verifies_recorded_with_state` identifies compiled
  verification on a supported reference payload with verification of the recorded transcript.
* `DuplexSpongeFS.CompletenessError.payload_perfectCompleteness_fixed` gives perfect completeness
  for a fixed salt and realization. Averaging yields perfect completeness for the uniform compiler.
* `DuplexSpongeFS.CompletenessError.uniform_payload_acceptance_eq_recorded` compares the
  uniform-salt compiler with the recorded reference experiment for quantitative bounds.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec MeasureTheory
open DuplexSpongeFS.ProofExecution (referenceRoundDSFS referenceRunDSFSSalted)
open scoped DuplexSpongeFS ProbabilityTheory

/-! ## Terminal prover rounds and payload distribution -/

/-- The challenge handlers omitted from the optimized DSFS prover leave the shared
ambient state unchanged for every private prover state. -/
def ProverRound.PreservesTerminalState
    {n : ℕ} {pSpec : ProtocolSpec n} {ι σ : Type} {oSpec : OracleSpec ι}
    (P : ProverRound oSpec pSpec) (impl : QueryImpl oSpec (StateT σ ProbComp)) : Prop :=
  ∀ (i : pSpec.ChallengeIdx), (proverMessageEnd pSpec).val ≤ i.1.val →
    ∀ prvState, StateT.StatePreserving (simulateQ impl (P.receiveChallenge i prvState))

/-- A final prover message leaves no omitted challenges. -/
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

/-- The omitted challenge handlers preserve ambient state under uniform private sampling. -/
abbrev InteractiveProtocol.PreservesTerminalState
    {n : ℕ} {pSpec : ProtocolSpec n} {ι σ StmtIn WitIn : Type} {oSpec : OracleSpec ι}
    (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) : Prop :=
  IP.prover.toProverRound.PreservesTerminalState impl.withUniformCoins

namespace DuplexSpongeFS.ProofExecution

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
      let result ← P.processRoundDSFS j (pure (messages, sponge, prvState))
      remainingProverMessages P j.succ result.1 result.2.1 result.2.2)).run s =ᵈ
    (simulateQ (ScheduledExecution.interp impl f)
      (remainingProverMessages P j.castSucc messages sponge prvState)).run s := by
  simp only [Prover.processRoundDSFS, pure_bind]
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
      let result ← P.runToRoundDSFS i hi sponge initialState
      remainingProverMessages P i result.1 result.2.1 result.2.2)).run s =ᵈ
    (simulateQ (ScheduledExecution.interp impl f)
      (remainingProverMessages P 0 default sponge initialState)).run s := by
  induction i using Fin.induction with
  | zero =>
    simp only [Prover.runToRoundDSFS, Fin.induction_zero, pure_bind]
    exact EvalDistEq.rfl
  | succ j ih =>
    have hprev := (Fin.castSucc_le_succ j).trans hi
    let prefixRun := simulateQ (ScheduledExecution.interp impl f)
      (P.runToRoundDSFS j.castSucc hprev sponge initialState)
    have h := run_bind_congr s (mx := prefixRun) (my := prefixRun) EvalDistEq.rfl
      (f := fun result => simulateQ (ScheduledExecution.interp impl f) (do
        let next ← P.processRoundDSFS j (pure result)
        remainingProverMessages P j.succ next.1 next.2.1 next.2.2))
      (g := fun result => simulateQ (ScheduledExecution.interp impl f)
        (remainingProverMessages P j.castSucc result.1 result.2.1 result.2.2))
      (fun result s' => process_then_remaining P impl ht f j result.1 result.2.1 result.2.2 s')
    refine EvalDistEq.trans ?_ (ih hprev)
    simpa only [prefixRun, Prover.runToRoundDSFS, Fin.induction_succ, Prover.processRoundDSFS,
      simulateQ_bind, bind_assoc, pure_bind] using h

private theorem runDSFS_eq_remaining (P : Prover oSpec StmtIn WitIn Bool Unit pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ht : P.toProverRound.PreservesTerminalState impl)
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (sponge : CanonicalDuplexSponge U) (initialState : P.PrvState 0) (s : σ) :
    (simulateQ (ScheduledExecution.interp impl f) (P.runDSFS sponge initialState)).run s =ᵈ
    (simulateQ (ScheduledExecution.interp impl f)
      (remainingProverMessages P 0 default sponge initialState)).run s := by
  let i := proverMessageEnd pSpec
  have h := runToRound_then_remaining P impl ht f i le_rfl sponge initialState s
  refine EvalDistEq.trans ?_ h
  simp only [Prover.runDSFS, i, simulateQ_bind, simulateQ_pure]
  apply run_bind_congr s EvalDistEq.rfl
  intro result s'
  rw [StateT.run_pure]
  exact (remaining_done P impl ht f _ _ _ _ (message_lt_proverMessageEnd pSpec) s').symm

/-- The optimized and reference provers satisfy `(payload_opt, σ_opt) =ᵈ (payload_ref, σ_ref)`,
where each `σ` is the final ambient state. The runs share the fixed public answers, salt,
and initial ambient state.
The omitted challenge handlers preserve the ambient state. -/
theorem proof_prover_messages_with_state (P : Prover oSpec StmtIn WitIn Bool Unit pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ht : P.toProverRound.PreservesTerminalState impl)
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    {δ : ℕ} (salt : Vector U δ) (stmt : StmtIn) (wit : WitIn) (s : σ) :
    (simulateQ (ScheduledExecution.interp impl f)
      (P.generateDSFSPayload (pure salt) stmt (P.input (stmt, wit)) id)).run s =ᵈ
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
  simp only [Prover.generateDSFSPayload, referenceRunDSFSSalted, Fin.induction_zero,
    simulateQ_bind, simulateQ_pure, monadLift_pure, bind_assoc, pure_bind, StateT.run_bind]
  apply EvalDistEq.bind_right
  intro start
  apply EvalDistEq.bind_right
  intro absorbed
  exact (runDSFS_eq_remaining P impl ht f absorbed.1 (P.input (stmt, wit)) absorbed.2).bind_left _

end DuplexSpongeFS.ProofExecution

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
    simp only [referenceRunDSFSSalted, Fin.induction_zero]
    dsimp only [Prover.withTranscript]
    simp only [map_bind, map_pure, forgetTranscript]
  | succ i ih =>
    simp only [referenceRunDSFSSalted, Fin.induction_succ] at ih ⊢
    rw [← ih]
    simp only [referenceRoundDSFS]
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
private theorem reference_payload_eq_tracked_with_state {δ : ℕ}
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

/-- If a compiled prover and its tracked reference run agree on the payload and ambient state,
the compiled argument has the acceptance distribution of the recorded transcript. -/
private theorem payload_acceptance_eq_recorded_with_state_of_payload {δ : ℕ}
    (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (stmt : StmtIn) (wit : WitIn) (salt : Vector U δ) (s : σ)
    (hPayload :
      (simulateQ (ScheduledExecution.interp impl f)
        (IP.prover.duplexSpongeFiatShamir δ (pure salt) stmt wit)).run s =ᵈ
      (fun z => ((salt, z.1.1.toMessages), z.2)) <$>
        ((simulateQ (ScheduledExecution.interp impl f)
          (referenceRunDSFSSalted IP.prover.toReductionProver.withTranscript salt
            (Fin.last n) stmt (IP.prover.toReductionProver.withTranscript.input (stmt, wit)))).run
              s)) :
    (simulateQ (ScheduledExecution.interp impl f)
      ((IP.duplexSpongeFiatShamir δ (pure salt)).run stmt wit)).run' s =ᵈ
    ((simulateQ (ScheduledExecution.interp impl f)
      (referenceRunDSFSSalted IP.prover.toReductionProver.withTranscript salt
        (Fin.last n) stmt (IP.prover.toReductionProver.withTranscript.input (stmt, wit)))).run s >>=
      fun z => (simulateQ impl (IP.verifier.verify stmt z.1.2.2.1)).run' z.2) := by
  let : MeasurableSpace Bool := ⊤
  apply EvalDistEq.of_evalDist_eq
  simp only [NonInteractiveArgument.run, InteractiveProtocol.Core.duplexSpongeFiatShamir,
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
      ((IP.duplexSpongeFiatShamir δ (pure salt)).run stmt wit)).run' s =ᵈ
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
    (IP.duplexSpongeFiatShamir δ (pure salt)).completeness init
      (ScheduledExecution.interp impl f) relation 0 := by
  intro stmt wit hrel
  have hLaw := EvalDistEq.bind_right init fun s =>
    payload_acceptance_eq_recorded_with_state IP impl hTerminal f stmt wit salt s
  have hRecorded := ProofExecution.stateful_reference_perfectCompleteness
    salt IP init impl f relation h stmt wit hrel
  simpa only [ENNReal.coe_zero, tsub_zero, ← map_bind,
    hLaw.prEvent_eq (· = true)] using hRecorded.ge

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

variable [SpongeUnit U]

/-- The leading private-coin interface preserves completeness with the same error. -/
theorem uniform_completeness_iff
    {n : ℕ} {pSpec : ProtocolSpec n} [Codec pSpec U]
    (saltLength : ℕ) (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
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
    simp only [InteractiveProtocol.duplexSpongeFiatShamirUniform,
      NonInteractiveArgument.run, OracleComp.assocRight, simulateQ_bind]
  simp only [NonInteractiveArgument.Randomized.completeness,
    NonInteractiveArgument.completeness, hRun]

end PrivateCoins

variable [SpongeUnit U]

section UniformSalt

variable {n : ℕ} {pSpec : ProtocolSpec n} [Codec pSpec U]

/-- A private salt draw leaves the initial ambient state of the fixed-salt execution intact. -/
theorem payload_run_split_private_salt (δ : ℕ) [SampleableType (Vector U δ)]
    (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id) (stmt : StmtIn) (wit : WitIn) (s : σ) :
    let ambient : QueryImpl _ (StateT σ ProbComp) := impl.withUniformCoins
    (simulateQ (ScheduledExecution.interp ambient f)
      ((IP.duplexSpongeFiatShamir δ
        (samplePrivateUniform (publicSpec := oSpec) (Vector U δ))).run stmt wit)).run' s =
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
    bind_assoc, pure_bind, id_eq, monadLift_pure, hStart, hSalt,
    StateT.run'_eq, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_pure_comp,
    bind_map_left, map_bind]

variable [VCVCompatible U] [VCVCompatible StmtIn] [∀ i, SampleableType (pSpec.Challenge i)]

/-- Check the recorded reference transcript in the ambient state left by the prover. -/
def recordedAcceptance (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    {δ : ℕ} (salt : Vector U δ) (stmt : StmtIn) (wit : WitIn) (s : σ) : ProbComp Bool := do
  let P := IP.prover.toReductionProver.withTranscript
  let z ← (simulateQ (ScheduledExecution.interp impl f)
    (referenceRunDSFSSalted P salt (Fin.last n) stmt (P.input (stmt, wit)))).run s
  (simulateQ impl (IP.verifier.verify stmt z.1.2.2.1)).run' z.2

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
        ((IP.duplexSpongeFiatShamir δ (samplePrivateUniform (Vector U δ))).run stmt wit)).run'
          initial) =ᵈ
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
theorem statefulPerfectCompleteness (δ : ℕ) [SampleableType (Vector U δ)]
    (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (relation : Set (StmtIn × WitIn))
    (hTerminal : IP.PreservesTerminalState impl)
    (h : IP.completeness init impl relation 0) :
    (IP.duplexSpongeFiatShamirUniform (U := U) δ).completeness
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

end UniformSalt

end DuplexSpongeFS.CompletenessError

end StatefulOracle
