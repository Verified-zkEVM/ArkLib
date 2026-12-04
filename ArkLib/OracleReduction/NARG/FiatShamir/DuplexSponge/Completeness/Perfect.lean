/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Michele Orrù, Chung Thai Nguyen, Yuxi Zheng
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.ReferenceExecution
public import VCVio.OracleComp.SimSemantics.StateT.Measure

/-!
# Perfect completeness of duplex-sponge Fiat–Shamir

For a fixed sponge realization and salt, transcript reconstruction recovers the verifier
messages recorded by the prover. Each reference run has the transcript and ambient state
of a possible honest interactive run, which suffices to preserve perfect completeness.

## Main results

* `DuplexSpongeFS.deriveTranscript_withTranscript` recovers both the reconstructed sponge and the
  recorded transcript for every supported final observation of the reference prover.
* `DuplexSpongeFS.ProofExecution.stateful_reference_perfectCompleteness` proves that the original
  verifier accepts with probability one on the reference transcript and ambient state when the
  interactive protocol has perfect completeness and the statement and witness satisfy its relation.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open DuplexSpongeFS.ProofExecution (referenceRoundDSFS referenceRunDSFSSalted)
open scoped NNReal ProbabilityTheory DuplexSpongeFS

namespace DuplexSpongeFS

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn StmtOut WitOut σ : Type} {δ : ℕ}
  {U : Type} [SpongeSize U] [codec : Codec pSpec U]

/-! ### Transcript reconstruction for a fixed sponge realization -/

private theorem lift_forward_liftM {α : Type}
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α) :
    liftComp (liftM oa : OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U) α)
        (oSpec + duplexSpongeOracle StmtIn U) =
      liftComp oa (oSpec + duplexSpongeOracle StmtIn U)
        (h := dsfsForwardPermutationLift) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    simp only [monadLift_bind, liftComp_bind, ih]
    rfl

variable [SpongeUnit U]

/-- Reconstruct the transcript from an initialized sponge using only the permutation. -/
private def forwardRounds (s : CanonicalDuplexSponge U) (messages : pSpec.Messages)
    (i : Fin (n + 1)) :
    OracleComp (forwardPermutationOracle (CanonicalSpongeState U))
      (CanonicalDuplexSponge U × pSpec.Transcript i) :=
  Fin.induction
    (pure (s, fun j => j.elim0))
    (fun j ih => do
      let ⟨sponge, transcript⟩ ← ih
      match hd : pSpec.dir j with
      | .V_to_P =>
        let idx : pSpec.ChallengeIdx := ⟨j, hd⟩
        let ⟨raw, next⟩ ← sponge.squeeze (verifierMessageSize idx)
        return (next, transcript.concat (codec.decode idx raw))
      | .P_to_V =>
        let idx : pSpec.MessageIdx := ⟨j, hd⟩
        let next ← sponge.absorb (codec.encode idx (messages idx)).toList
        return (next, transcript.concat (messages idx))) i

/-- The forward-only runner reuses exactly the existing DSFS round computation,
including its final state, cursors, outputs and all permutation queries. -/
private theorem forwardRounds_eq_deriveTranscript {ι : Type} {oSpec : OracleSpec ι} {Stmt : Type}
    (s : CanonicalDuplexSponge U) (messages : pSpec.Messages) (i : Fin (n + 1)) :
    (liftM (forwardRounds s messages i) :
      OracleComp (oSpec + duplexSpongeForwardOracle Stmt U) _) =
    messages.deriveTranscriptDSFSAux (StmtIn := Stmt) s i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    dsimp only [forwardRounds] at ih
    simp only [forwardRounds, ProtocolSpec.Messages.deriveTranscriptDSFSAux, Fin.induction_succ]
    rw [liftM_bind, ih]
    apply bind_congr
    rintro ⟨sponge, transcript⟩
    split
    · rename_i hd
      split
      · simp only [liftM_bind, liftM_pure]
        rfl
      · rename_i hd'
        cases hd.symm.trans hd'
    · rename_i hd
      split
      · rename_i hd'
        cases hd.symm.trans hd'
      · simp only [liftM_bind, liftM_pure]
        rfl

private abbrev reconstruct
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (sponge : CanonicalDuplexSponge U) (messages : pSpec.Messages) (i : Fin (n + 1)) :=
  evalWithAnswerFn ⟨fun q => f (.inr (.inl q))⟩ (forwardRounds sponge messages i)

private theorem reconstruct_verifierMessage
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (sponge : CanonicalDuplexSponge U) (messages : pSpec.Messages)
    (i : Fin n) (hd : pSpec.dir i = .V_to_P) :
    reconstruct f sponge messages i.succ =
      let t := reconstruct f sponge messages i.castSucc
      let sq := evalWithAnswerFn ⟨fun q => f (.inr (.inl q))⟩
        (t.1.squeeze (verifierMessageSize ⟨i, hd⟩))
      (sq.2, t.2.concat ((Codec.instDeserializeChallenge ⟨i, hd⟩).deserialize sq.1)) := by
  simp only [reconstruct, forwardRounds, Fin.induction_succ, evalWithAnswerFn_bind]
  split
  · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    rfl
  · rename_i he
    exact False.elim (by simp [hd] at he)

private theorem reconstruct_proverMessage
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (sponge : CanonicalDuplexSponge U) (messages : pSpec.Messages)
    (i : Fin n) (hd : pSpec.dir i = .P_to_V) :
    reconstruct f sponge messages i.succ =
      let t := reconstruct f sponge messages i.castSucc
      let sp := evalWithAnswerFn ⟨fun q => f (.inr (.inl q))⟩
        (t.1.absorb ((Codec.instSerializeMessage ⟨i, hd⟩).serialize (messages ⟨i, hd⟩)).toList)
      (sp, t.2.concat (messages ⟨i, hd⟩)) := by
  simp only [reconstruct, forwardRounds, Fin.induction_succ, evalWithAnswerFn_bind]
  split
  · rename_i he
    exact False.elim (by simp [hd] at he)
  · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    rfl

/-! ### Honest execution with a stateful ambient oracle -/

omit [SpongeUnit U] in
private theorem sim_forward {α : Type}
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α) :
    simulateQ (ScheduledExecution.interp impl f)
      (liftComp oa (oSpec + duplexSpongeOracle StmtIn U)
        (h := dsfsForwardPermutationLift)) =
      pure (evalWithAnswerFn ⟨fun q => f (.inr (.inl q))⟩ oa) :=
  ScheduledExecution.interp_forward impl f oa

private theorem sim_reconstructedRun_verifierMessage
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) (i : Fin n)
    (hd : pSpec.dir i = .V_to_P)
    (salt : Vector U δ) (stmt : StmtIn) (state : P.PrvState 0) :
    simulateQ (ScheduledExecution.interp impl f)
      (ScheduledExecution.reconstructedRun P salt i.succ stmt state) = (do
      let r ← simulateQ (ScheduledExecution.interp impl f)
        (ScheduledExecution.reconstructedRun P salt i.castSucc stmt state)
      let recv ← simulateQ impl (P.receiveChallenge ⟨i, hd⟩ r.2.2)
      let sq := evalWithAnswerFn ⟨fun q => f (.inr (.inl q))⟩
        (r.2.1.squeeze (verifierMessageSize ⟨i, hd⟩))
      pure (r.1.extend hd, sq.2,
        recv ((Codec.instDeserializeChallenge ⟨i, hd⟩).deserialize sq.1))) := by
  rw [ScheduledExecution.reconstructedRun_succ]
  simp only [simulateQ_bind]
  apply bind_congr
  intro r
  split
  · simp only [simulateQ_bind, ← liftComp_eq_liftM,
    ScheduledExecution.interp_liftComp_left, sim_forward,
      pure_bind, simulateQ_pure]
  · rename_i he
    exact False.elim (by simp [hd] at he)

private theorem sim_reconstructedRun_proverMessage
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) (i : Fin n)
    (hd : pSpec.dir i = .P_to_V)
    (salt : Vector U δ) (stmt : StmtIn) (state : P.PrvState 0) :
    simulateQ (ScheduledExecution.interp impl f)
      (ScheduledExecution.reconstructedRun P salt i.succ stmt state) = (do
      let r ← simulateQ (ScheduledExecution.interp impl f)
        (ScheduledExecution.reconstructedRun P salt i.castSucc stmt state)
      let sent ← simulateQ impl (P.sendMessage ⟨i, hd⟩ r.2.2)
      let sp := evalWithAnswerFn ⟨fun q => f (.inr (.inl q))⟩
        (r.2.1.absorb ((Codec.instSerializeMessage ⟨i, hd⟩).serialize sent.1).toList)
      pure (r.1.concat hd sent.1, sp, sent.2)) := by
  rw [ScheduledExecution.reconstructedRun_succ]
  simp only [simulateQ_bind]
  apply bind_congr
  intro r
  split
  · rename_i he
    exact False.elim (by simp [hd] at he)
  · simp only [simulateQ_bind, ← liftComp_eq_liftM,
    ScheduledExecution.interp_liftComp_left, sim_forward,
      pure_bind, simulateQ_pure]

private abbrev saltedInitial
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (stmt : StmtIn) (salt : Vector U δ) : CanonicalDuplexSponge U :=
  let sponge := evalWithAnswerFn ⟨fun q => f (.inl q)⟩ (DuplexSponge.start stmt)
  evalWithAnswerFn ⟨fun q => f (.inr (.inl q))⟩ (sponge.absorb salt.toList)

variable [∀ i, SampleableType (pSpec.Challenge i)]

omit [SpongeSize U] in
private theorem sim_ip_ambient {α : Type}
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (oa : OracleComp oSpec α) :
    simulateQ (QueryImpl.addLift impl (challengeQueryImpl (pSpec := pSpec)) :
      QueryImpl (oSpec + [pSpec.Challenge]ₒ'challengeOracleInterface) (StateT σ ProbComp))
      (liftComp oa (oSpec + [pSpec.Challenge]ₒ'challengeOracleInterface)) = simulateQ impl oa := by
  exact QueryImpl.simulateQ_liftComp_left_eq_of_apply _ impl (fun _ => rfl) oa

private theorem reconstruct_runToRound_stateful (salt : Vector U δ)
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (stmt : StmtIn) (wit : WitIn) (i : Fin (n + 1)) (messages : pSpec.Messages)
    (s : σ) (z : (pSpec.MessagesUpTo i × CanonicalDuplexSponge U × P.PrvState i) × σ)
    (hz : z ∈ support ((simulateQ (ScheduledExecution.interp impl f)
      (ScheduledExecution.reconstructedRun (U := U) P salt i stmt (P.input (stmt, wit)))).run s))
    (hm : messages.take i = z.1.1) :
    let initial := saltedInitial f stmt salt
    let t := reconstruct f initial messages i
    t.1 = z.1.2.1 ∧ ((t.2, z.1.2.2), z.2) ∈ support
      ((simulateQ (QueryImpl.addLift impl (challengeQueryImpl (pSpec := pSpec)) :
        QueryImpl (oSpec + [pSpec.Challenge]ₒ'challengeOracleInterface) (StateT σ ProbComp))
        (P.runToRound i stmt wit)).run s) := by
  induction i using Fin.induction with
  | zero =>
    simp only [ScheduledExecution.reconstructedRun_zero, simulateQ_bind,
      ScheduledExecution.interp_start, sim_forward, simulateQ_pure, pure_bind,
      StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst z
    simp only [reconstruct, forwardRounds,
      Fin.induction_zero, evalWithAnswerFn_pure, Prover.runToRound,
      simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff, true_and]
    congr 2
  | succ i ih =>
    by_cases hd : pSpec.dir i = .V_to_P
    · rw [sim_reconstructedRun_verifierMessage impl f P i hd salt stmt (P.input (stmt, wit))] at hz
      simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨r, hr, recv, hrecv, rfl⟩ := hz
      have hp := ih r hr (Messages.take_castSucc_of_take_succ_eq_extend _ hd messages hm)
      dsimp only
      rw [reconstruct_verifierMessage f _ messages i hd]
      dsimp only at hp ⊢
      rw [hp.1]
      refine ⟨rfl, ?_⟩
      rw [Prover.runToRound_succ, Prover.processRound_of_dir_eq_V_to_P i hd,
        simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
      refine ⟨_, hp.2, ?_⟩
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
      let c := (Codec.instDeserializeChallenge ⟨i, hd⟩).deserialize
        (evalWithAnswerFn ⟨fun q => f (.inr (.inl q))⟩
          (r.1.2.1.squeeze (verifierMessageSize ⟨i, hd⟩))).1
      refine ⟨(c, r.2), ?_, ?_⟩
      · rw [← liftComp_eq_liftM]
        rw [QueryImpl.simulateQ_liftComp_right_eq_of_apply _
          ((challengeQueryImpl (pSpec := pSpec)).liftTarget (StateT σ ProbComp))
          (fun _ => rfl)]
        rw [simulateQ_liftTarget]
        simp only [StateT.run_liftM]
        have hq := simulateQ_HasQuery_query (challengeQueryImpl (pSpec := pSpec)) ⟨⟨i, hd⟩, ()⟩
        change simulateQ (challengeQueryImpl (pSpec := pSpec))
          (pSpec.getChallenge ⟨i, hd⟩) = _ at hq
        rw [hq]
        simp [challengeQueryImpl]
      · refine ⟨recv, ?_, ?_⟩
        · simpa only [← liftComp_eq_liftM, sim_ip_ambient] using hrecv
        · simp [c]
    · have hd : pSpec.dir i = .P_to_V := by cases he : pSpec.dir i <;> simp_all
      rw [sim_reconstructedRun_proverMessage impl f P i hd salt stmt (P.input (stmt, wit))] at hz
      simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨r, hr, sent, hsent, rfl⟩ := hz
      have hp := ih r hr (Messages.take_castSucc_of_take_succ_eq_concat _ hd _ messages hm)
      have ha := Messages.get_of_take_succ_eq_concat _ hd _ messages hm
      dsimp only
      rw [reconstruct_proverMessage f _ messages i hd]
      dsimp only at hp ⊢
      rw [hp.1, ha]
      refine ⟨rfl, ?_⟩
      rw [Prover.runToRound_succ, Prover.processRound_of_dir_eq_P_to_V i hd,
        simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
      refine ⟨_, hp.2, ?_⟩
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
      refine ⟨sent, ?_, ?_⟩
      · simpa only [← liftComp_eq_liftM, sim_ip_ambient] using hsent
      · simp

omit [∀ i, SampleableType (pSpec.Challenge i)] in
private theorem sim_reconstruct
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (sponge : CanonicalDuplexSponge U) (messages : pSpec.Messages) (i : Fin (n + 1)) :
    simulateQ (ScheduledExecution.interp impl f) (liftComp
      (messages.deriveTranscriptDSFSAux (oSpec := oSpec) (StmtIn := StmtIn) sponge i)
      (oSpec + duplexSpongeOracle StmtIn U)) =
      pure (reconstruct f sponge messages i) := by
  rw [← forwardRounds_eq_deriveTranscript, lift_forward_liftM]
  exact sim_forward impl f _

omit [∀ i, SampleableType (pSpec.Challenge i)] in
private theorem sim_derive (salt : Vector U δ)
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (stmt : StmtIn) (messages : pSpec.Messages) :
    simulateQ (ScheduledExecution.interp impl f) (liftComp
      (messages.deriveTranscriptDSFS (oSpec := oSpec) (U := U) stmt salt)
      (oSpec + duplexSpongeOracle StmtIn U)) =
      pure (reconstruct f (saltedInitial f stmt salt) messages (Fin.last n)) := by
  unfold ProtocolSpec.Messages.deriveTranscriptDSFS
  have hb := liftComp_bind (oSpec + duplexSpongeOracle StmtIn U)
    (liftM (DuplexSponge.start stmt) : OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U)
      (CanonicalDuplexSponge U))
    (fun sponge0 => do
      let sponge ← liftM (DuplexSponge.absorb sponge0 salt.toList)
      messages.deriveTranscriptDSFSAux (oSpec := oSpec) (StmtIn := StmtIn) sponge (Fin.last n))
  refine (congrArg (simulateQ (ScheduledExecution.interp impl f)) hb).trans ?_
  rw [simulateQ_bind]
  change (simulateQ (ScheduledExecution.interp impl f) (liftM (DuplexSponge.start stmt) :
    OracleComp (oSpec + duplexSpongeOracle StmtIn U) (CanonicalDuplexSponge U)) >>= _) = _
  rw [ScheduledExecution.interp_start, pure_bind]
  simp only [liftComp_bind, simulateQ_bind, lift_forward_liftM, sim_forward, pure_bind,
    sim_reconstruct, saltedInitial]


/-- On an honest run, reconstruction recovers the transcript recorded in private prover state.
This quantitative-useful equality retains the execution law rather than just acceptance support.
-/
theorem deriveTranscript_withTranscript (salt : Vector U δ)
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (stmt : StmtIn) (wit : WitIn) (s : σ)
    (z : (pSpec.Messages × CanonicalDuplexSponge U ×
      (pSpec.FullTranscript × P.PrvState (Fin.last n))) × σ)
    (hz : z ∈ support ((simulateQ (ScheduledExecution.interp impl f)
      (ScheduledExecution.reconstructedRun (U := U) P.withTranscript salt (Fin.last n) stmt
        (P.withTranscript.input (stmt, wit)))).run s)) :
    simulateQ (ScheduledExecution.interp impl f) (liftComp
      (z.1.1.deriveTranscriptDSFS (oSpec := oSpec) (U := U) stmt salt)
      (oSpec + duplexSpongeOracle StmtIn U)) = pure (z.1.2.1, z.1.2.2.1) := by
  have hr := reconstruct_runToRound_stateful salt impl f P.withTranscript stmt wit
    (Fin.last n) z.1.1 s z hz (by rfl)
  obtain ⟨hsponge, hrun⟩ := hr
  rw [Prover.withTranscript_runToRound] at hrun
  dsimp only [Prover.withTranscript] at hrun
  simp only [simulateQ_map, StateT.run_map, support_map] at hrun
  obtain ⟨y, _hy, heq⟩ := hrun
  have htranscript := (congrArg (fun x => x.1.1) heq).symm.trans
    (congrArg (fun x => x.1.2.1) heq)
  rw [sim_derive]
  exact congrArg pure (Prod.ext hsponge htranscript)

end DuplexSpongeFS

namespace DuplexSpongeFS.ProofExecution

/-- The fixed-salt reference execution preserves perfect completeness for each sponge
realization, with the verifier using the shared state left by the prover. -/
theorem stateful_reference_perfectCompleteness
    {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
    {StmtIn WitIn U σ : Type} {δ : ℕ} [SpongeUnit U] [SpongeSize U] [Codec pSpec U]
    [∀ i, SampleableType (pSpec.Challenge i)]
    (salt : Vector U δ) (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec)
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id) (relation : Set (StmtIn × WitIn))
    (h : IP.completeness init impl relation 0) (stmt : StmtIn) (wit : WitIn)
    (hrel : (stmt, wit) ∈ relation) :
    Pr{let b ← (do
      let s ← init
      let z ← (simulateQ (ScheduledExecution.interp impl f)
        (referenceRunDSFSSalted IP.prover.toReductionProver.withTranscript salt (Fin.last n) stmt
          (IP.prover.toReductionProver.withTranscript.input (stmt, wit)))).run s
      (simulateQ impl (IP.verifier.verify stmt z.1.2.2.1)).run' z.2)}[b = true] = 1 := by
  have hc := h stmt wit hrel
  simp only [ENNReal.coe_zero, tsub_zero] at hc
  let interactive : ProbComp Bool := do
    let s ← init
    (simulateQ (QueryImpl.addLift impl (challengeQueryImpl (pSpec := pSpec)) :
      QueryImpl (oSpec + [pSpec.Challenge]ₒ) (StateT σ ProbComp)) (IP.run stmt wit)).run' s
  have hcOne : Pr{let b ← interactive}[b = true] = 1 := by
    apply le_antisymm (prEvent_le_one _)
    simpa only [interactive, map_bind] using hc
  have hc' := (prEvent_eq_one_iff interactive (· = true)).mp hcOne
  apply prEvent_eq_one_of_forall_mem_support
  intro b hb
  simp only [mem_support_bind_iff] at hb
  obtain ⟨s, hs, z, hz, hb⟩ := hb
  let P := IP.prover.toReductionProver
  let sponge := evalWithAnswerFn ⟨fun q => f (.inr (.inl q))⟩
    (ScheduledExecution.restoreSponge (Fin.last n) z.1.1 z.1.2.1)
  have hr : ((z.1.1, sponge, z.1.2.2), z.2) ∈ support
      ((simulateQ (ScheduledExecution.interp impl f)
        (ScheduledExecution.reconstructedRun (U := U) P.withTranscript salt (Fin.last n)
          stmt (P.withTranscript.input (stmt, wit)))).run s) := by
    simp only [ScheduledExecution.reconstructedRun, simulateQ_bind, StateT.run_bind,
      mem_support_bind_iff]
    refine ⟨z, hz, ?_⟩
    rw [ScheduledExecution.interp_forward]
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff]
    exact ⟨_, rfl, rfl⟩
  have hrun := (reconstruct_runToRound_stateful salt impl f P.withTranscript stmt wit
    (Fin.last n) z.1.1 s ((z.1.1, sponge, z.1.2.2), z.2) hr rfl).2
  rw [Prover.withTranscript_runToRound] at hrun
  dsimp only [Prover.withTranscript] at hrun
  simp only [simulateQ_map, StateT.run_map, support_map] at hrun
  obtain ⟨ip, hip, heq⟩ := hrun
  have ht : ip.1.1 = z.1.2.2.1 := congrArg (fun x => x.1.2.1) heq
  have hstate : ip.2 = z.2 := congrArg Prod.snd heq
  apply hc' b
  simp only [interactive, InteractiveProtocol.Core.run, simulateQ_bind, StateT.run'_eq,
    StateT.run_bind, map_bind, mem_support_bind_iff]
  refine ⟨s, hs, ip, hip, ?_⟩
  rw [sim_ip_ambient, ht, hstate]
  simpa only [StateT.run'_eq] using hb

end DuplexSpongeFS.ProofExecution
