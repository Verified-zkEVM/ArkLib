/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michele Orrù, Chung Thai Nguyen, Yuxi Zheng
-/
module

public import ArkLib.OracleReduction.ProtocolSpec.PrefixLemmas
public import VCVio.OracleComp.QueryTracking.QueryLog

/-!
# Characterization of the (logged) SR/FS transcript derivation

The FS/SR transcript derivation `deriveTranscriptSR` queries the challenge oracle once per
challenge round, in round order. This file characterizes it and its `loggingOracle`-wrapped run
through an explicit form `chalTupleUpTo` that returns the challenge tuple. The transcript
(`Transcript.ofMessagesChallenges`) and the canonical query log (`canonChalLog`) are pure
read-outs of that tuple.

Given the statement and prover messages, `challengesOfLog_canonChalLog` recovers the challenges
from the canonical derivation log. This reconstruction supports the Fiat-Shamir extraction
argument in **[CO25, Theorem 3.19]**.
Containing those entries in a larger log is not enough by itself, because lookup returns the
first answer for a query and an earlier entry may answer the same query differently.
`challengesOfLog_append_canonChalLog` recovers the challenges from a larger log
`earlier ++ canonical ++ later` when `earlier` answers none of the challenge queries; entries in
`later` never take precedence.

All statements are generic in the `Statement` keying the challenge oracle (for salted
Fiat-Shamir, instantiate `Statement := StmtIn × Salt`).
-/

@[expose] public section

open OracleComp OracleSpec

universe u

namespace ProtocolSpec

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι} {Statement : Type}

/-- A typed challenge-oracle log entry. Keeping the dependent pair behind this constructor avoids
unfolding the newer `ProtocolSpec.take` representation during log rewrites. -/
def canonChalEntry (stmt : Statement) (m : pSpec.Messages) (i : Fin n)
    (h : pSpec.dir i = .V_to_P) (c : pSpec.Challenge ⟨i, h⟩) :
    (t : (srVerifierMessageOracle Statement pSpec).Domain) ×
      (srVerifierMessageOracle Statement pSpec).Range t :=
  ⟨⟨⟨i, h⟩, (stmt, m.take i.castSucc)⟩, c⟩

/-- Decidable equality on the query domain of the state-restoration / Fiat-Shamir challenge
oracle. This replaces the bundled `OracleSpec.DecidableEq (srVerifierMessageOracle Statement pSpec)`
instance that the retired bundled class provided. -/
instance instDecidableEqSRChallengeDomain [DecidableEq Statement]
    [∀ i, DecidableEq (pSpec.Message i)] :
    DecidableEq ((i : pSpec.ChallengeIdx) × (challengeOracleInterfaceSR Statement pSpec i).Query) :=
  inferInstanceAs (DecidableEq ((i : pSpec.ChallengeIdx) ×
    (Statement × pSpec.MessagesUpTo i.1.castSucc)))

/-- Query the FS challenge oracle at every challenge round before `j` (in round order),
returning the tuple of sampled challenges.  Explicit form of the transcript derivation
`deriveTranscriptSR`: see `Messages.deriveTranscriptSR_eq_chalTupleUpTo`. -/
def chalTupleUpTo (stmt : Statement) (m : pSpec.Messages) (j : Fin (n + 1)) :
    OracleComp (oSpec + srVerifierMessageOracle Statement pSpec) (pSpec.ChallengesUpTo j) :=
  Fin.induction
    (pure (fun ⟨i, _⟩ => i.elim0))
    (fun i ih => do
      let cs ← ih
      match hDir : pSpec.dir i with
      | .V_to_P => do
        let c ← getChallengeSR (oSpec := oSpec) ⟨i, hDir⟩ (stmt, m.take i.castSucc)
        return cs.concat hDir c
      | .P_to_V => return cs.extend hDir)
    j

/-- The canonical challenge-oracle query log of the transcript derivation up to round `j`: one
entry per challenge round `i < j`, keyed by the statement and message prefix and answered by
that round's challenge. -/
def canonChalLog (stmt : Statement) (m : pSpec.Messages) (j : Fin (n + 1))
    (cs : pSpec.ChallengesUpTo j) : QueryLog (srVerifierMessageOracle Statement pSpec) :=
  Fin.induction (motive := fun j => pSpec.ChallengesUpTo j →
      QueryLog (srVerifierMessageOracle Statement pSpec))
    (fun _ => [])
    (fun i ih cs =>
      match hDir : pSpec.dir i with
      | .V_to_P =>
        ih (show pSpec.ChallengesUpTo i.castSucc from
          ChallengesUpTo.take (k := i.succ) (Fin.last i.1).castSucc cs) ++
          [canonChalEntry stmt m i hDir (ChallengesUpTo.last cs hDir)]
      | .P_to_V => ih (show pSpec.ChallengesUpTo i.castSucc from
          ChallengesUpTo.take (k := i.succ) (Fin.last i.1).castSucc cs))
    j cs

/-- The canonical derivation log after appending a challenge round. -/
lemma canonChalLog_concat (stmt : Statement) (m : pSpec.Messages)
    {i : Fin n} (cs : pSpec.ChallengesUpTo i.castSucc) (h : pSpec.dir i = .V_to_P)
    (c : pSpec.Challenge ⟨i, h⟩) :
    canonChalLog stmt m i.succ (ChallengesUpTo.concat cs h c)
      = canonChalLog stmt m i.castSucc cs
        ++ [canonChalEntry stmt m i h c] := by
  simp only [canonChalLog, Fin.induction_succ]
  split
  · rename_i hDir
    rw [ChallengesUpTo.take_concat]
    have hproof : hDir = h := Subsingleton.elim _ _
    cases hproof
    rw [ChallengesUpTo.last_concat]
  · rename_i hDir
    exact absurd (h.symm.trans hDir) (by simp)

/-- The canonical derivation log is unchanged by appending a message round. -/
lemma canonChalLog_extend (stmt : Statement) (m : pSpec.Messages)
    {i : Fin n} (cs : pSpec.ChallengesUpTo i.castSucc) (h : pSpec.dir i = .P_to_V) :
    canonChalLog stmt m i.succ (ChallengesUpTo.extend cs h)
      = canonChalLog stmt m i.castSucc cs := by
  simp only [canonChalLog, Fin.induction_succ]
  split
  · rename_i hDir
    exact absurd (h.symm.trans hDir) (by simp)
  · rename_i hDir
    rw [ChallengesUpTo.take_extend]

/-- Logging a right-summand (challenge-oracle) query in the sum ambient records the
`Sum.inr` entry. -/
lemma withQueryLog_getChallengeSR_inr
    (i : pSpec.ChallengeIdx) (input : Statement × pSpec.MessagesUpTo i.1.castSucc) :
    (getChallengeSR (oSpec := oSpec) i input).withQueryLog
      = getChallengeSR (oSpec := oSpec) i input >>= fun u =>
          pure (u, [⟨Sum.inr ⟨i, input⟩, u⟩]) := by
  unfold getChallengeSR
  exact OracleComp.withQueryLog_query
    (spec := oSpec + srVerifierMessageOracle Statement pSpec)
    (Sum.inr (⟨i, input⟩ : (srVerifierMessageOracle Statement pSpec).Domain))

/-- **Logged transcript-derivation characterization.** Derive the challenges before round `j`,
then combine them with the supplied prover messages to return the transcript and canonical log.
The log contains only challenge-oracle queries, embedded with `QueryLog.inr`. -/
lemma logged_deriveTranscriptSRAux_eq (stmt : Statement) (m : pSpec.Messages)
    (j : Fin (n + 1)) :
    (simulateQ loggingOracle
      (MessagesUpTo.deriveTranscriptSRAux (oSpec := oSpec) (StmtIn := Statement)
        stmt ⟨n, Nat.lt_succ_self n⟩ (Messages.asUpTo m) j)).run
    = chalTupleUpTo (oSpec := oSpec) (pSpec := pSpec) stmt m j >>= fun cs =>
        pure (Transcript.ofMessagesChallenges (m.take j) cs,
          QueryLog.inr (canonChalLog stmt m j cs)) := by
  induction j using Fin.induction with
  | zero =>
    delta MessagesUpTo.deriveTranscriptSRAux chalTupleUpTo canonChalLog
    simp only [Fin.induction_zero]
    simp only [simulateQ_pure, WriterT.run_pure, pure_bind, QueryLog.inr, List.map_nil]
    exact congrArg (fun t => (pure (t, []) : OracleComp _ _))
      (Subsingleton.elim (α := pSpec.Transcript 0) _ _)
  | succ i ih =>
    unfold MessagesUpTo.deriveTranscriptSRAux chalTupleUpTo at ih ⊢
    simp only [Fin.induction_succ, Fin.castLE_refl]
    refine Eq.trans (OracleComp.withQueryLog_bind _ _) ?_
    refine Eq.trans (congrArg (fun z : OracleComp (oSpec + srVerifierMessageOracle Statement pSpec)
      (pSpec.Transcript i.castSucc × QueryLog (oSpec + srVerifierMessageOracle Statement pSpec)) =>
        z >>= _) ih) ?_
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun cs => ?_
    split <;> split
    · -- challenge round: one query, one appended log entry
      rename_i hDir hDir'
      have hproof : hDir = hDir' := Subsingleton.elim _ _
      cases hproof
      rw [OracleComp.withQueryLog_bind, withQueryLog_getChallengeSR_inr]
      simp only [bind_assoc, pure_bind, OracleComp.withQueryLog_pure, map_pure, Prod.map,
        map_bind]
      refine bind_congr fun c => ?_
      rw [Transcript.ofMessagesChallenges_concat_challenge, canonChalLog_concat]
      simp only [QueryLog.inr, List.map_append, List.map_cons, List.map_nil, id]
      rfl
    · rename_i hDir hDir'
      exact absurd (hDir.symm.trans hDir') (by simp)
    · rename_i hDir hDir'
      exact absurd (hDir.symm.trans hDir') (by simp)
    · -- message round: no query, log unchanged
      rename_i hDir hDir'
      have hproof : hDir = hDir' := Subsingleton.elim _ _
      cases hproof
      rw [OracleComp.withQueryLog_pure]
      simp only [map_pure, Prod.map, pure_bind, List.append_nil, id]
      unfold Messages.asUpTo Messages.get
      rw [Transcript.ofMessagesChallenges_concat_message, canonChalLog_extend]
      rfl

/-- Value-marginal of the characterization: the (unlogged) transcript derivation is the
challenge-tuple computation followed by the transcript read-out. -/
lemma Messages.deriveTranscriptSR_eq_chalTupleUpTo (stmt : Statement)
    (m : pSpec.Messages) :
    (Messages.deriveTranscriptSR (oSpec := oSpec) stmt m : OracleComp _ _)
      = chalTupleUpTo (oSpec := oSpec) (pSpec := pSpec) stmt m ⟨n, Nat.lt_succ_self n⟩
          >>= fun cs =>
          pure (Transcript.ofMessagesChallenges (m.take ⟨n, Nat.lt_succ_self n⟩) cs) := by
  have h := congrArg (fun z => Prod.fst <$> z)
    (logged_deriveTranscriptSRAux_eq (oSpec := oSpec) stmt m ⟨n, Nat.lt_succ_self n⟩)
  simp only [loggingOracle.fst_map_run_simulateQ] at h
  exact h.trans (Eq.trans (map_bind _ _ _) (bind_congr fun cs => map_pure _ _))

section Reconstruction

variable [DecidableEq Statement] [∀ i, DecidableEq (pSpec.Message i)]

/-- **Reconstruction identity**: looking up the round-`r` key in the canonical derivation log
(up to round `j`) returns the round-`r` challenge when `r < j`, and nothing otherwise. -/
lemma lookup?_canonChalLog (stmt : Statement)
    (m : pSpec.Messages) (j : Fin (n + 1)) (cs : pSpec.ChallengesUpTo j)
    (r : pSpec.ChallengeIdx) :
    (canonChalLog stmt m j cs).lookup? ⟨r, (stmt, m.take r.1.castSucc)⟩
      = if h : r.1.1 < j.1 then some (ChallengesUpTo.getAt cs r h) else none := by
  induction j using Fin.induction with
  | zero =>
    rw [show canonChalLog stmt m 0 cs = [] from rfl]
    rw [dite_eq_right (by simp)]
    rfl
  | succ i ih =>
    simp only [canonChalLog, Fin.induction_succ]
    split
    · -- challenge round `i`: the log gains the round-`i` entry at the end
      rename_i hDir
      rw [show (Fin.induction (motive := fun j => pSpec.ChallengesUpTo j →
            QueryLog (srVerifierMessageOracle Statement pSpec)) _ _ i.castSucc)
          = canonChalLog stmt m i.castSucc from rfl]
      rw [QueryLog.lookup?_append, ih]
      simp only [Fin.val_castSucc, Fin.val_succ]
      by_cases hlt : r.1.1 < i.1
      · rw [dite_eq_left hlt, dite_eq_left (by omega)]
        rfl
      · rw [dite_eq_right hlt]
        by_cases heq : r.1.1 = i.1
        · -- the appended entry answers exactly the round-`i` key
          rcases r with ⟨r1, hr⟩
          obtain rfl : r1 = i := Fin.ext heq
          rw [dite_eq_left (by omega)]
          rw [QueryLog.lookup?_cons]
          have hkey :
              (canonChalEntry stmt m r1 hDir (ChallengesUpTo.last cs hDir)).fst =
                ⟨⟨r1, hr⟩, (stmt, m.take r1.castSucc)⟩ := by rfl
          rw [dite_eq_left hkey]
          unfold canonChalEntry ChallengesUpTo.last ChallengesUpTo.getAt
          rfl
        · rw [dite_eq_right (by omega)]
          rw [QueryLog.lookup?_cons]
          rw [dite_eq_right (fun hkey => heq (by
            have := congrArg (fun d : (srVerifierMessageOracle Statement pSpec).Domain =>
              d.1.1.1) hkey
            simpa only [canonChalEntry] using this.symm))]
          rfl
    · -- message round `i`: the log is unchanged, and `r ≠ i` since `r` is a challenge round
      rename_i hDir
      rw [show (Fin.induction (motive := fun j => pSpec.ChallengesUpTo j →
            QueryLog (srVerifierMessageOracle Statement pSpec)) _ _ i.castSucc)
          = canonChalLog stmt m i.castSucc from rfl]
      rw [ih]
      simp only [Fin.val_castSucc, Fin.val_succ]
      have hne : r.1.1 ≠ i.1 := by
        intro hval
        obtain ⟨r1, hr⟩ := r
        obtain rfl : r1 = i := Fin.ext hval
        exact absurd (hr.symm.trans hDir) (by simp)
      by_cases hlt : r.1.1 < i.1
      · rw [dite_eq_left hlt, dite_eq_left (by omega)]
        rfl
      · rw [dite_eq_right hlt, dite_eq_right (by omega)]

variable [∀ i, Inhabited (pSpec.Challenge i)]

/-- Reconstruct the challenges of an FS/SR transcript from a challenge-oracle query log:
the round-`i` challenge is the logged answer at the round-`i` key (the statement together
with the message prefix), defaulting when the key was never queried.

This is the Fiat-Shamir extractor's transcript reconstruction, reading the challenges off the
verifier's trace. It is computable and scans the log once per round. No extraction-time
bound is established by this definition. -/
def Messages.challengesOfLog (stmt : Statement) (m : pSpec.Messages)
    (log : QueryLog (srVerifierMessageOracle Statement pSpec)) :
    pSpec.Challenges :=
  fun i => (log.lookup? ⟨i, (stmt, m.take i.1.castSucc)⟩).getD (default : pSpec.Challenge i)

/-- **Exactness of the reconstruction**: reading the challenges off the canonical derivation
log recovers exactly the derived challenge tuple. -/
lemma Messages.challengesOfLog_canonChalLog (stmt : Statement) (m : pSpec.Messages)
    (cs : pSpec.ChallengesUpTo ⟨n, Nat.lt_succ_self n⟩) :
    Messages.challengesOfLog stmt m (canonChalLog stmt m ⟨n, Nat.lt_succ_self n⟩ cs)
      = (show pSpec.Challenges from fun r => cs ⟨⟨r.1.1, r.1.2⟩, r.2⟩) := by
  funext r
  change ((canonChalLog stmt m _ cs).lookup? _).getD _ = _
  rw [lookup?_canonChalLog]
  rw [dite_eq_left (by exact r.1.2)]
  unfold ChallengesUpTo.getAt
  rfl

/-- A canonical derivation log still determines the challenges inside a larger log if the
preceding entries leave each challenge key unanswered. Later entries cannot override a match. -/
lemma Messages.challengesOfLog_append_canonChalLog (stmt : Statement) (m : pSpec.Messages)
    (cs : pSpec.ChallengesUpTo ⟨n, Nat.lt_succ_self n⟩)
    (earlier later : QueryLog (srVerifierMessageOracle Statement pSpec))
    (hEarlier : ∀ r : pSpec.ChallengeIdx,
      earlier.lookup? ⟨r, (stmt, m.take r.1.castSucc)⟩ = none) :
    Messages.challengesOfLog stmt m
      (earlier ++ (canonChalLog stmt m ⟨n, Nat.lt_succ_self n⟩ cs ++ later))
      = (show pSpec.Challenges from fun r => cs ⟨⟨r.1.1, r.1.2⟩, r.2⟩) := by
  funext r
  simp only [Messages.challengesOfLog, QueryLog.lookup?_append, hEarlier r, lookup?_canonChalLog,
    dite_eq_left r.1.2]
  rfl

end Reconstruction

end ProtocolSpec

namespace ProtocolSpec

section HandlerAgreement

variable {ι : Type} {oSpec : OracleSpec ι} {StmtIn : Type}
  {n : ℕ} {pSpec : ProtocolSpec n}

private theorem simulateQ_getChallengeSR {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl (oSpec + srVerifierMessageOracle StmtIn pSpec) m)
    (i : pSpec.ChallengeIdx) (input : StmtIn × pSpec.MessagesUpTo i.1.castSucc) :
    simulateQ impl (getChallengeSR i input) = impl (.inr ⟨i, input⟩) :=
  simulateQ_spec_query _ _

private theorem simulateQ_chalTupleUpTo_eq
    {κ : Type} {otherSpec : OracleSpec κ} {m : Type → Type} [Monad m] [LawfulMonad m]
    (left : QueryImpl (oSpec + srVerifierMessageOracle StmtIn pSpec) m)
    (right : QueryImpl (otherSpec + srVerifierMessageOracle StmtIn pSpec) m)
    (h : ∀ q, left (.inr q) = right (.inr q))
    (x : StmtIn) (messages : pSpec.Messages) (j : Fin (n + 1)) :
    simulateQ left (chalTupleUpTo x messages j) =
      simulateQ right (chalTupleUpTo x messages j) := by
  induction j using Fin.induction with
  | zero =>
    rfl
  | succ j ih =>
    simp only [chalTupleUpTo, Fin.induction_succ, simulateQ_bind] at ih ⊢
    rw [ih]
    refine bind_congr fun cs => ?_
    split
    · simp only [simulateQ_bind, simulateQ_getChallengeSR, h]
      rfl
    · rfl

/-- Transcript reconstruction only queries the verifier-message oracle. -/
theorem simulateQ_deriveTranscriptSR_eq
    {κ : Type} {otherSpec : OracleSpec κ} {m : Type → Type} [Monad m] [LawfulMonad m]
    (left : QueryImpl (oSpec + srVerifierMessageOracle StmtIn pSpec) m)
    (right : QueryImpl (otherSpec + srVerifierMessageOracle StmtIn pSpec) m)
    (h : ∀ q, left (.inr q) = right (.inr q)) (x : StmtIn) (messages : pSpec.Messages) :
    simulateQ left (messages.deriveTranscriptSR x) =
      simulateQ right (messages.deriveTranscriptSR x) := by
  let j : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hLeft := congrArg (simulateQ left (α := Transcript j pSpec))
    (Messages.deriveTranscriptSR_eq_chalTupleUpTo x messages)
  have hRight := congrArg (simulateQ right (α := Transcript j pSpec))
    (Messages.deriveTranscriptSR_eq_chalTupleUpTo x messages)
  refine hLeft.trans (Eq.trans ?_ hRight.symm)
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_chalTupleUpTo_eq left right h]

end HandlerAgreement
end ProtocolSpec

open ProtocolSpec

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι} {StmtIn : Type}

/-- Reconstruction replays a transcript whenever its challenge keys return the recorded
answers without changing the simulation state. -/
lemma simulateQ_deriveTranscriptSRAux {μ : Type → Type} [Monad μ] [LawfulMonad μ]
    {ρ : Type} (handler : QueryImpl (oSpec + srVerifierMessageOracle StmtIn pSpec) (StateT ρ μ))
    {k : Fin (n + 1)} (tr : pSpec.Transcript k) (stmt : StmtIn) (state : ρ)
    (hit : ∀ (i : Fin k) (h : pSpec.dir (i.castLE (by omega)) = .V_to_P),
      (handler (.inr ⟨⟨i.castLE (by omega), h⟩, stmt,
        tr.toMessagesUpTo.take i.castSucc⟩)).run state = pure (tr i, state))
    (j : Fin (k + 1)) :
    (simulateQ handler (tr.toMessagesUpTo.deriveTranscriptSRAux stmt k j)).run state =
      pure ((fun i : Fin j => tr (i.castLE (by omega))), state) := by
  induction j using Fin.induction with
  | zero =>
    erw [MessagesUpTo.deriveTranscriptSRAux_zero, simulateQ_pure, StateT.run_pure]
    congr 2
    funext i
    exact i.elim0
  | succ j ih =>
    erw [MessagesUpTo.deriveTranscriptSRAux_succ, simulateQ_bind, StateT.run_bind, ih,
      pure_bind]
    split <;> rename_i h
    · erw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, hit j h,
        pure_bind, simulateQ_pure, StateT.run_pure]
      congr 2
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · exact Transcript.concat_last _ _
      · exact Fin.snoc_castSucc ..
    · erw [simulateQ_pure, StateT.run_pure]
      congr 2
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · exact Transcript.concat_last _ _
      · exact Fin.snoc_castSucc ..

/-- Reconstruction reads the prover messages and supplies each challenge from the table when
the handler returns the corresponding entry and preserves the initial state. -/
lemma simulateQ_deriveTranscriptSR_of_table {μ : Type → Type} [Monad μ] [LawfulMonad μ]
    {ρ : Type} (handler : QueryImpl (oSpec + srVerifierMessageOracle StmtIn pSpec) (StateT ρ μ))
    (messages : pSpec.Messages) (stmt : StmtIn)
    (table : QueryImpl (srVerifierMessageOracle StmtIn pSpec) Id) (state : ρ)
    (hit : ∀ q, (handler (.inr q)).run state = pure (table q, state)) :
    (simulateQ handler (messages.deriveTranscriptSR stmt)).run state =
      pure (messages.transcriptOfTable stmt table, state) := by
  let tr := MessagesUpTo.transcriptOfTable (k := Fin.last n) messages stmt table
  have hm : tr.toMessagesUpTo = messages := by
    funext i
    exact MessagesUpTo.transcriptOfTable_message _ _ _ i.1 i.2
  have replay := simulateQ_deriveTranscriptSRAux handler tr stmt state (j := Fin.last n)
  rw [hm] at replay
  apply replay
  intro i h
  rw [hit]
  dsimp only [tr]
  erw [MessagesUpTo.transcriptOfTable_challenge _ _ _ _ h]
  rfl
