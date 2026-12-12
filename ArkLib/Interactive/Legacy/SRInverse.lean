/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Legacy.SRCompletion
public import ArkLib.Interactive.Legacy.SRRoute
public import ArkLib.Interactive.Security.StateRestoration.Plain

/-!
# Raising a single-salt state-restoration prover

The key equivalence sends each legacy move to one salted challenge node. The legacy prover's
message tuple and salt determine the tree path it returns.
-/

@[expose] public section

namespace Interactive.Legacy

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec _root_.ProtocolSpec

variable {n : ℕ} {α : Type} {StmtIn Salt : Type} {pSpec : _root_.ProtocolSpec n}

local notation "K" => keyedChallengeSpec StmtIn (saltedProtocol Salt pSpec)
local notation "L" => srVerifierMessageOracle (StmtIn × Salt) pSpec

/-- The legacy challenge answer is the answer at the associated salted challenge node. -/
def srInverseAnswer (q : (L).Domain) : (K).Range ((srKeyEquiv StmtIn Salt pSpec).symm q) ≃
    (L).Range q :=
  let key := srKeyEquiv StmtIn Salt pSpec
  (srAnswerEquiv StmtIn Salt pSpec (key.symm q)).trans
    (Equiv.cast (congrArg (L).Range (key.apply_symm_apply q)))

/-- Answer each legacy move with one query at the corresponding salted challenge node. -/
def srNativeRoute (StmtIn Salt : Type) (pSpec : _root_.ProtocolSpec n) :
    QueryImpl (unifSpec + (emptySpec.{0, 0} + srVerifierMessageOracle (StmtIn × Salt) pSpec))
      (OracleComp (unifSpec +
        (emptySpec.{0, 0} + keyedChallengeSpec StmtIn (saltedProtocol Salt pSpec)))) := by
  let target := unifSpec + ([]ₒ + keyedChallengeSpec StmtIn (saltedProtocol Salt pSpec))
  exact ⟨fun
    | .inl q => liftM (target.query (.inl q))
    | .inr (.inl q) => nomatch q
    | .inr (.inr q) => srInverseAnswer q <$>
        liftM (target.query (.inr (.inr ((srKeyEquiv StmtIn Salt pSpec).symm q))))⟩

/-- The native route preserves the legacy bound on the number of moves. -/
theorem srNativeRoute_queryBound
    (p : OracleComp (unifSpec + ([]ₒ + L)) α) {Q : ℕ}
    (hp : p.IsQueryBoundP (publicQuerySelector
      (Verifier.StateRestoration.isSrChallengeMove (Salt := Salt) (oSpec := []ₒ))) Q) :
    (simulateQ (srNativeRoute StmtIn Salt pSpec) p).IsQueryBoundP (srCounts StmtIn Salt pSpec)
      Q := by
  apply hp.simulateQ_of_step
  · rintro (q | q | q) h
    · exact h.elim
    · exact q.elim
    · dsimp only [srNativeRoute, QueryImpl.mk_apply]
      erw [isQueryBoundP_map_iff, isQueryBoundP_query_iff]
      exact fun _ => Nat.one_pos
  · rintro (q | q | q) h
    · dsimp only [srNativeRoute, QueryImpl.mk_apply]
      erw [isQueryBoundP_query_iff]
      exact fun h => h.elim
    · exact q.elim
    · exact (h True.intro).elim

private theorem srRoute_roundTrip_at (q : (K).Domain) (r : (L).Domain)
    (h : srKeyEquiv StmtIn Salt pSpec q = r) :
    (fun x : (L).Range (srKeyEquiv StmtIn Salt pSpec q) => cast (congrArg (L).Range h)
      (srAnswerEquiv StmtIn Salt pSpec q ((srAnswerEquiv StmtIn Salt pSpec q).symm x))) <$>
      (liftM ((unifSpec + ([]ₒ + L)).query (.inr (.inr (srKeyEquiv StmtIn Salt pSpec q)))) :
        OracleComp (unifSpec + (emptySpec.{0, 0} + L)) _) =
      liftM ((unifSpec + ([]ₒ + L)).query (.inr (.inr r))) := by
  subst r
  have same (x : (L).Range (srKeyEquiv StmtIn Salt pSpec q)) :
      srAnswerEquiv StmtIn Salt pSpec q ((srAnswerEquiv StmtIn Salt pSpec q).symm x) = x :=
    (srAnswerEquiv StmtIn Salt pSpec q).apply_symm_apply x
  simp only [cast_eq, same, id_map']

/-- Translating a legacy program to the salted interface and back recovers the program. -/
theorem simulateQ_srLegacyRoute_srNativeRoute (p : OracleComp (unifSpec + ([]ₒ + L)) α) :
    simulateQ (srLegacyRoute StmtIn Salt pSpec) (simulateQ (srNativeRoute StmtIn Salt pSpec) p)
      = p := by
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := QueryImpl.id' _), simulateQ_id']
  rintro (q | q | q)
  · exact simulateQ_spec_query (srLegacyRoute StmtIn Salt pSpec) (.inl q)
  · exact q.elim
  · simp only [srNativeRoute, srLegacyRoute, QueryImpl.mk_apply, simulateQ_map,
      simulateQ_spec_query, Functor.map_map]
    exact srRoute_roundTrip_at ((srKeyEquiv StmtIn Salt pSpec).symm q) q
      ((srKeyEquiv StmtIn Salt pSpec).apply_symm_apply q)

private def srReadBranch (pSpec : _root_.ProtocolSpec n) (j : Fin n) (messages : pSpec.Messages) :
    PlainPoly.B (plainRound pSpec j) :=
  (plainBranchEquiv (pSpec.dir j) (pSpec.«Type» j)).symm (fun hd => messages ⟨j, hd⟩)

private def srMessagesPathFrom (pSpec : _root_.ProtocolSpec n) (messages : pSpec.Messages) :
    (k m : ℕ) → (h : k + m = n) → Path (suffix pSpec k m h)
  | _, 0, _ => ⟨⟩
  | k, m + 1, _ =>
    ⟨srReadBranch pSpec ⟨k, by omega⟩ messages,
      srMessagesPathFrom pSpec messages (k + 1) m (by omega)⟩

/-- A legacy message tuple determines a path through the embedded plain tree. -/
@[no_expose] def srMessagesPath (pSpec : _root_.ProtocolSpec n) (messages : pSpec.Messages) :
    Path (protocol pSpec) :=
  srMessagesPathFrom pSpec messages 0 n (Nat.zero_add n)

private theorem srPathMessagesFrom_messagesPathFrom (messages : pSpec.Messages) :
    (k m : ℕ) → (h : k + m = n) →
    srPathMessagesFrom pSpec k m h (messages.take ⟨k, by omega⟩)
      (srMessagesPathFrom pSpec messages k m h) = messages
  | k, 0, h => by
    have hk : k = n := by omega
    subst k
    rfl
  | k, m + 1, h => by
    let j : Fin n := ⟨k, by omega⟩
    change srPathMessagesFrom pSpec (k + 1) m _
      (srPrefixStep pSpec j (messages.take j.castSucc) (srReadBranch pSpec j messages))
      (srMessagesPathFrom pSpec messages (k + 1) m _) = _
    have hstep := (srPrefixEquiv pSpec j).apply_symm_apply (messages.take j.succ)
    change srPrefixStep pSpec j (messages.take j.castSucc) (srReadBranch pSpec j messages) =
      messages.take j.succ at hstep
    rw [hstep]
    exact srPathMessagesFrom_messagesPathFrom messages (k + 1) m (by omega)

/-- Reading the prover messages from a path constructed from a message tuple returns that tuple. -/
theorem srPathMessages_messagesPath (messages : pSpec.Messages) :
    srPathMessages pSpec (srMessagesPath pSpec messages) = messages := by
  change srPathMessagesFrom pSpec 0 n (Nat.zero_add n) default
    (srMessagesPathFrom pSpec messages 0 n (Nat.zero_add n)) = _
  erw [show (default : pSpec.MessagesUpTo 0) = messages.take 0 from Subsingleton.elim _ _]
  exact srPathMessagesFrom_messagesPathFrom messages 0 n (Nat.zero_add n)

/-- Simulate a legacy prover on the salted tree and return its salt and message path. -/
def raiseSRProver (P : IP.SRProver StmtIn pSpec (Salt := Salt)) :
    SRProver []ₒ StmtIn (saltedProtocol Salt pSpec) (fun _ _ => Unit) :=
  (fun ⟨⟨stmt, salt⟩, messages⟩ => ⟨stmt, ⟨salt, srMessagesPath pSpec messages⟩, ()⟩) <$>
    simulateQ (srNativeRoute StmtIn Salt pSpec) P

/-- Raising a legacy prover with budget `Q` gives a native prover with the same budget. -/
theorem raiseSRProver_bound (P : IP.SRProver StmtIn pSpec (Salt := Salt)) {Q : ℕ}
    (h : P.IsQueryBoundP (publicQuerySelector
      (Verifier.StateRestoration.isSrChallengeMove (Salt := Salt) (oSpec := []ₒ))) Q) :
    (raiseSRProver P).IsQueryBoundP (srCounts StmtIn Salt pSpec) Q := by
  rw [raiseSRProver, isQueryBoundP_map_iff]
  exact srNativeRoute_queryBound P h

end Interactive.Legacy
