/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.ReferenceExecution
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Optimized.Construction
public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv
import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.FullWalk

/-!
# Conditional completeness of the optimized DSFS prover

The optimized prover stops after the last prover message and skips absorptions that no later
prover message observes. If the omitted verifier message handlers preserve the ambient state, the
optimized prover's messages and final ambient state have the same law as the full walk's. The
optimized argument therefore inherits every completeness result of the full-walk argument.

## Main definitions

* `ProverRound.PreservesTerminalState` states preservation for each omitted verifier message
  handler.
* `InteractiveProtocol.PreservesTerminalState` includes uniform private coins.

## Main results

* `DuplexSpongeFS.Optimized.ProofExecution.runDSFSOptimized_eq_runDSFS` equates the laws of the
  optimized and full-walk message runs, including the final ambient state.
* `DuplexSpongeFS.Optimized.Completeness.run'_eq_fullWalk` lifts that equality to the compiled
  arguments for any salt sampler.
* `DuplexSpongeFS.Optimized.Completeness.payload_perfectCompleteness_fixed` handles a fixed salt
  and fixed sponge answers.
* `DuplexSpongeFS.Optimized.Completeness.uniform_completeness_iff` transfers completeness, with
  the same error, from the full-walk uniform-salt argument to the optimized one.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec MeasureTheory
open scoped DuplexSpongeFS ProbabilityTheory

/-! ## Terminal prover rounds and payload distribution -/

/-- The verifier message handlers omitted from the optimized DSFS prover leave the shared
ambient state unchanged for every private prover state. -/
def ProverRound.PreservesTerminalState
    {n : ℕ} {pSpec : ProtocolSpec n} {ι σ : Type} {oSpec : OracleSpec ι}
    (P : ProverRound oSpec pSpec) (impl : QueryImpl oSpec (StateT σ ProbComp)) : Prop :=
  ∀ (i : pSpec.ChallengeIdx), (proverMessageEnd pSpec).val ≤ i.val.val →
    ∀ prvState, StateT.StatePreserving (simulateQ impl (P.receiveChallenge i prvState))

/-- A final prover message leaves no omitted verifier messages. -/
theorem ProverRound.PreservesTerminalState.of_lastIsProverMessage
    {n : ℕ} {pSpec : ProtocolSpec (n + 1)} {ι σ : Type} {oSpec : OracleSpec ι}
    (P : ProverRound oSpec pSpec) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (h : pSpec.dir (Fin.last n) = .P_to_V) : P.PreservesTerminalState impl := by
  intro i hi
  have hEnd : n < (proverMessageEnd pSpec).val :=
    message_lt_proverMessageEnd pSpec ⟨Fin.last n, h⟩
  have hiBound := i.val.isLt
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

/-- Run the full walk from round `i` to the end and return the completed prover messages. -/
private def remainingProverMessages (P : Prover oSpec StmtIn WitIn Bool Unit pSpec)
    (i : Fin (n + 1)) : pSpec.MessagesUpTo i → CanonicalDuplexSponge U → P.PrvState i →
      OracleComp (oSpec + duplexSpongeOracle StmtIn U) pSpec.Messages :=
  Fin.reverseInduction
    (last := fun messages _sponge _lastPrvState => pure messages)
    (cast := fun j next messages sponge prvState => do
      let result ← P.processRoundDSFS j (pure (messages, sponge, prvState))
      next result.1 result.2.1 result.2.2) i

private theorem remainingProverMessages_step (P : Prover oSpec StmtIn WitIn Bool Unit pSpec)
    (j : Fin n) (messages : pSpec.MessagesUpTo j.castSucc)
    (sponge : CanonicalDuplexSponge U) (state : P.PrvState j.castSucc) :
    remainingProverMessages P j.castSucc messages sponge state = (do
      let result ← P.processRoundDSFS j (pure (messages, sponge, state))
      remainingProverMessages P j.succ result.1 result.2.1 result.2.2) := by
  simp only [remainingProverMessages, Fin.reverseInduction_castSucc]

private theorem runToRound_then_remainingProverMessages
    (P : Prover oSpec StmtIn WitIn Bool Unit pSpec) (sponge : CanonicalDuplexSponge U)
    (initialPrvState : P.PrvState 0) (i : Fin (n + 1)) :
    (do
      let result ← P.runToRoundDSFS sponge initialPrvState i
      remainingProverMessages P i result.1 result.2.1 result.2.2) =
      P.runDSFS sponge initialPrvState := by
  induction i using Fin.reverseInduction with
  | last =>
    simp only [remainingProverMessages, Fin.reverseInduction_last, Prover.runDSFS]
    rfl
  | cast j ih =>
    rw [← ih]
    simp only [Prover.runToRoundDSFS, Fin.induction_succ, remainingProverMessages_step,
      Prover.processRoundDSFS, Prover.processRoundDSFSWith, bind_assoc, pure_bind]

private theorem remainingProverMessages_zero (P : Prover oSpec StmtIn WitIn Bool Unit pSpec)
    (sponge : CanonicalDuplexSponge U) (initialPrvState : P.PrvState 0) :
    remainingProverMessages P 0 default sponge initialPrvState =
      P.runDSFS sponge initialPrvState := by
  simpa only [Prover.runToRoundDSFS, Fin.induction_zero, pure_bind] using
    runToRound_then_remainingProverMessages P sponge initialPrvState 0

private theorem proverMessageEnd_le (i : Fin (n + 1))
    (h : ∀ k : pSpec.MessageIdx, k.val.val < i.val) : proverMessageEnd pSpec ≤ i := by
  change Finset.univ.sup (fun j : pSpec.MessageIdx => j.val.val + 1) ≤ i.val
  exact Finset.sup_le fun k _ => h k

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
  simp only [Prover.processRoundDSFS, Prover.processRoundDSFSWith, pure_bind]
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
  simp only [Prover.processRoundDSFS, Prover.processRoundDSFSWith, pure_bind]
  split
  · rename_i hp
    cases hd.symm.trans hp
  · simp only [bind_assoc, pure_bind]

private theorem remaining_done (P : Prover oSpec StmtIn WitIn Bool Unit pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ht : P.toProverRound.PreservesTerminalState impl)
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (i : Fin (n + 1)) (messages : pSpec.MessagesUpTo i)
    (sponge : CanonicalDuplexSponge U) (prvState : P.PrvState i)
    (h : ∀ k : pSpec.MessageIdx, k.val.val < i.val) (s : σ) :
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
    have hnext : ∀ k : pSpec.MessageIdx, k.val.val < j.succ.val := fun k => by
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
      ∀ l : pSpec.MessageIdx, ¬ k < l.val) (s : σ) :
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
        ∀ l : pSpec.MessageIdx, ¬ k < l.val := by
      intro k hk hd l
      apply h k (by simp only [Fin.val_succ, Fin.val_castSucc] at *; omega) hd l
    cases hd : pSpec.dir j with
    | V_to_P =>
      have hdone : ∀ l : pSpec.MessageIdx, l.val.val < j.castSucc.val := by
        intro l
        have hn := h j (by rfl) hd l
        have hne : j ≠ l.val := by intro he; have := l.property; rw [← he, hd] at this; cases this
        have hnv : j.val ≠ l.val.val := fun he => hne (Fin.ext he)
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
  simp only [Prover.processRoundDSFSOptimized, Prover.processRoundDSFSWith, pure_bind]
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
          ∀ l : pSpec.MessageIdx, ¬ k < l.val := by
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
      Prover.processRoundDSFSOptimized, Prover.processRoundDSFSWith,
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

/-- If the omitted verifier message handlers preserve the ambient state, the optimized and
full-walk message runs have the same law of messages and final ambient state. -/
theorem runDSFSOptimized_eq_runDSFS (P : Prover oSpec StmtIn WitIn Bool Unit pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ht : P.toProverRound.PreservesTerminalState impl)
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (sponge : CanonicalDuplexSponge U) (initialPrvState : P.PrvState 0) (s : σ) :
    (simulateQ (ScheduledExecution.interp impl f)
      (P.runDSFSOptimized sponge initialPrvState)).run s =ᵈ
    (simulateQ (ScheduledExecution.interp impl f) (P.runDSFS sponge initialPrvState)).run s := by
  rw [← remainingProverMessages_zero]
  exact runDSFS_eq_remaining P impl ht f sponge initialPrvState s

/-- The payload routine has the same law with the optimized and full-walk message runs. -/
theorem generateDSFSPayload_runDSFSOptimized (P : Prover oSpec StmtIn WitIn Bool Unit pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (ht : P.toProverRound.PreservesTerminalState impl)
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id) {δ : ℕ}
    (sampleSalt : OracleComp oSpec (Vector U δ)) (stmt : StmtIn)
    (initialPrvState : P.PrvState 0) {α : Type}
    (finish : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ → α) (s : σ) :
    (simulateQ (ScheduledExecution.interp impl f)
      (P.generateDSFSPayload P.runDSFSOptimized sampleSalt stmt initialPrvState finish)).run s =ᵈ
    (simulateQ (ScheduledExecution.interp impl f)
      (P.generateDSFSPayload P.runDSFS sampleSalt stmt initialPrvState finish)).run s := by
  simp only [Prover.generateDSFSPayload, simulateQ_bind]
  refine run_bind_congr s EvalDistEq.rfl fun initialSponge s₁ => ?_
  refine run_bind_congr s₁ EvalDistEq.rfl fun salt s₂ => ?_
  refine run_bind_congr s₂ EvalDistEq.rfl fun sponge s₃ => ?_
  exact run_bind_congr s₃ (runDSFSOptimized_eq_runDSFS P impl ht f sponge initialPrvState s₃)
    fun _ _ => EvalDistEq.rfl

end DuplexSpongeFS.Optimized.ProofExecution

namespace DuplexSpongeFS.Optimized.Completeness

open CompletenessError

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn U σ : Type} [SpongeUnit U] [SpongeSize U] [Codec pSpec U]

/-- If the omitted verifier message handlers preserve the ambient state, the optimized and
full-walk arguments accept with the same law for any salt sampler and sponge answers. -/
theorem run'_eq_fullWalk {δ : ℕ} (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec)
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (hTerminal : IP.prover.toProverRound.PreservesTerminalState impl)
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (sampleSalt : OracleComp oSpec (Vector U δ)) (stmt : StmtIn) (wit : WitIn) (s : σ) :
    (simulateQ (ScheduledExecution.interp impl f)
      ((IP.duplexSpongeFiatShamirOptimized δ sampleSalt).run stmt wit)).run' s =ᵈ
    (simulateQ (ScheduledExecution.interp impl f)
      ((IP.duplexSpongeFiatShamir δ sampleSalt).run stmt wit)).run' s := by
  simp only [NonInteractiveArgument.run, InteractiveProtocol.Core.duplexSpongeFiatShamirOptimized,
    InteractiveProtocol.Core.duplexSpongeFiatShamir,
    InteractiveProver.duplexSpongeFiatShamirOptimized, InteractiveProver.duplexSpongeFiatShamir,
    simulateQ_bind, StateT.run'_eq]
  exact EvalDistEq.map_congr Prod.fst (ProofExecution.run_bind_congr s
    (ProofExecution.generateDSFSPayload_runDSFSOptimized IP.prover.toReductionProver impl
      hTerminal f sampleSalt stmt _ id s) fun _ _ => EvalDistEq.rfl)

/-- The fixed-salt optimized argument is perfectly complete for any sponge answers whenever the
interactive protocol is perfectly complete and the omitted handlers preserve the ambient state. -/
theorem payload_perfectCompleteness_fixed [∀ i, SampleableType (pSpec.Challenge i)] {δ : ℕ}
    (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec)
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id) (salt : Vector U δ)
    (relation : Set (StmtIn × WitIn))
    (hTerminal : IP.prover.toProverRound.PreservesTerminalState impl)
    (h : IP.completeness init impl relation 0) :
    (IP.duplexSpongeFiatShamirOptimized δ (pure salt)).completeness init
      (ScheduledExecution.interp impl f) relation 0 :=
  (completeness_iff_of_run'_eq init _ relation 0 fun stmt wit s =>
    run'_eq_fullWalk IP impl hTerminal f (pure salt) stmt wit s).mpr
    (FullWalk.perfectCompleteness_fixed IP init impl f salt relation h)

open DuplexSpongeOracleFamily (withStatefulOracle)

/-- With a uniform private salt and a random sponge realization, the optimized argument has the
completeness error of the full-walk argument when the omitted handlers preserve the ambient
state. -/
theorem uniform_completeness_iff (δ : ℕ) [SampleableType (Vector U δ)]
    (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    (init : ProbComp (σ × DuplexSpongeOracleFamily StmtIn U))
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (hTerminal : IP.PreservesTerminalState impl)
    (relation : Set (StmtIn × WitIn)) (ε : NNReal) :
    (IP.duplexSpongeFiatShamirUniformOptimized (U := U) δ).completeness init
      (withStatefulOracle impl) relation ε ↔
    (IP.duplexSpongeFiatShamirUniform (U := U) δ).completeness init
      (withStatefulOracle impl) relation ε :=
  (withLeadingPrivateCoins_completeness_iff _ init impl relation ε).trans <|
    (completeness_iff_of_run'_eq init _ relation ε fun stmt wit ⟨s, realization⟩ => by
      rw [simulateQ_withStatefulOracle_run', simulateQ_withStatefulOracle_run']
      exact run'_eq_fullWalk IP impl.withUniformCoins hTerminal _ _ stmt wit s).trans
    (withLeadingPrivateCoins_completeness_iff _ init impl relation ε).symm

end DuplexSpongeFS.Optimized.Completeness
