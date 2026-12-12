/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Legacy.SRKeys
public import ArkLib.Interactive.Legacy.Verifier
public import ArkLib.Interactive.Security.StateRestoration.Completion

/-!
# Completing the salted legacy protocol

A path in the legacy protocol tree records the prover messages. A fixed challenge table
fills both the tree path and the legacy messages with the same challenge values.
-/

@[expose] public section

namespace Interactive.Legacy

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec _root_.ProtocolSpec

variable {n : ℕ} {pSpec : _root_.ProtocolSpec n}

private def branchMessage (j : Fin n) :
    (d : Direction) → pSpec.dir j = d → pSpec.MessagesUpTo j.castSucc →
    PlainPoly.B (plainPos d (pSpec.«Type» j)) → pSpec.MessagesUpTo j.succ
  | .P_to_V, h, pre, x => pre.concat h x
  | .V_to_P, h, pre, _ => pre.extend h

/-- Read the messages from a suffix path and its preceding message prefix. -/
def srPathMessagesFrom (pSpec : _root_.ProtocolSpec n) :
    (k m : ℕ) → (h : k + m = n) → pSpec.MessagesUpTo ⟨k, by omega⟩ →
    Path (suffix pSpec k m h) → pSpec.Messages
  | k, 0, h, pre, _ => by
    have hk : k = n := by omega
    exact fun i => pre ⟨⟨i.val.val, hk.symm ▸ i.val.isLt⟩, i.property⟩
  | k, m + 1, h, pre, path =>
    srPathMessagesFrom pSpec (k + 1) m (by omega)
      (srPrefixStep pSpec ⟨k, by omega⟩ pre path.1) path.2

/-- Read the prover messages from a legacy protocol path. -/
def srPathMessages (pSpec : _root_.ProtocolSpec n) (path : Path (protocol pSpec)) :
    pSpec.Messages :=
  srPathMessagesFrom pSpec 0 n (Nat.zero_add n) default path

/-- If every challenge draw is pure, completion is the pure computation of the view built
from those challenge answers and the prover messages in the path. -/
theorem completeWith_pure {M : Type → Type} [Monad M] [LawfulMonad M]
    (protocol : ProtocolSpec) (path : Path protocol)
    (draw : (c : ChallengeNode plainRoles protocol) → challengeSpec plainRoles protocol c) :
    completeWith (m := M) protocol path (fun q => pure (draw q)) =
      pure (completeWith (m := Id) protocol path draw) := by
  induction protocol using FreeM.rec with
  | pure _ =>
    cases path
    rfl
  | liftBind a rest ih =>
    obtain ⟨b, path⟩ := path
    cases a with
    | message X =>
      rw [completeWith, completeWith]
      erw [ih b path (childDraw (m := Id) plainRoles (.message X) rest draw b)]
      exact LawfulApplicative.map_pure _ _
    | challenge C =>
      cases b
      rw [completeWith, completeWith]
      change (pure (rootDraw (m := Id) plainRoles (.challenge C) rest draw rfl) >>= _) = _
      rw [LawfulMonad.pure_bind]
      erw [ih () path (childDraw (m := Id) plainRoles (.challenge C) rest draw ())]
      exact LawfulApplicative.map_pure _ _

private theorem completeRound_tail {T : Type} (d : Direction) (tail : ProtocolSpec)
    (path : Path (.liftBind (plainPos d T) fun _ => tail))
    (draw : (c : ChallengeNode plainRoles (.liftBind (plainPos d T) fun _ => tail)) →
      challengeSpec plainRoles (.liftBind (plainPos d T) fun _ => tail) c) :
    (completeWith (m := Id) (.liftBind (plainPos d T) fun _ => tail) path draw).val.2 =
      (completeWith (m := Id) tail path.2
        (childDraw (m := Id) plainRoles (plainPos d T) _ draw path.1)).val := by
  cases d <;> obtain ⟨b, path⟩ := path
  · rfl
  · cases b
    rfl

private theorem completeRound_challenge {T : Type} (d : Direction) (tail : ProtocolSpec)
    (path : Path (.liftBind (plainPos d T) fun _ => tail))
    (draw : (c : ChallengeNode plainRoles (.liftBind (plainPos d T) fun _ => tail)) →
      challengeSpec plainRoles (.liftBind (plainPos d T) fun _ => tail) c)
    (hown : owner plainRoles (plainPos d T) = .receiver) :
    (completeWith (m := Id) (.liftBind (plainPos d T) fun _ => tail) path draw).val.1 =
      rootDraw (m := Id) plainRoles (plainPos d T) _ draw hown := by
  cases d
  · nomatch hown
  · obtain ⟨⟨⟩, path⟩ := path
    rfl

private theorem transcriptOfTable_branchMessage {X : Type}
    (table : QueryImpl (srVerifierMessageOracle X pSpec) Id) (x : X) (j : Fin n)
    (d : Direction) (hd : pSpec.dir j = d) (pre : pSpec.MessagesUpTo j.castSucc)
    (branch : PlainPoly.B (plainPos d (pSpec.«Type» j)))
    (move : Move plainRoles (plainPos d (pSpec.«Type» j)))
    (hb : plainRoles.toFunB _ move = branch)
    (hc : ∀ hown : owner plainRoles (plainPos d (pSpec.«Type» j)) = .receiver,
      plainMoveEquiv d (pSpec.«Type» j) move =
        table ⟨⟨j, hd.trans (dir_eq_of_owner hown)⟩, x, pre⟩) :
    (pre.transcriptOfTable x table).concat (plainMoveEquiv d (pSpec.«Type» j) move) =
      (branchMessage j d hd pre branch).transcriptOfTable x table := by
  cases d
  · change move = branch at hb
    subst branch
    exact (MessagesUpTo.transcriptOfTable_concat pre hd move x table).symm
  · rw [hc rfl]
    exact (MessagesUpTo.transcriptOfTable_extend pre hd x table).symm

private theorem branchMessage_castSucc (j : Fin n) (d : Direction) (hd : pSpec.dir j = d)
    (pre : pSpec.MessagesUpTo j.castSucc) (x : PlainPoly.B (plainPos d (pSpec.«Type» j)))
    (i : Fin j) (hi : pSpec.dir (i.castLE (by omega)) = .P_to_V) :
    branchMessage j d hd pre x ⟨i.castSucc, hi⟩ = pre ⟨i, hi⟩ := by
  cases d
  · dsimp only [branchMessage, MessagesUpTo.concat, MessagesUpTo.concat']
    erw [Fin.dconcat_castSucc]
  · dsimp only [branchMessage, MessagesUpTo.extend, MessagesUpTo.concat']
    erw [Fin.dconcat_castSucc]

private theorem branchMessage_last (j : Fin n) (d : Direction) (hd : pSpec.dir j = d)
    (pre : pSpec.MessagesUpTo j.castSucc) (x : PlainPoly.B (plainPos d (pSpec.«Type» j)))
    (hj : pSpec.dir j = .P_to_V) :
    branchMessage j d hd pre x ⟨Fin.last j, hj⟩ =
      plainBranchEquiv d (pSpec.«Type» j) x (hd.symm.trans hj) := by
  cases d
  · dsimp only [branchMessage, MessagesUpTo.concat, MessagesUpTo.concat']
    erw [Fin.dconcat_last]
    rfl
  · cases hd.symm.trans hj

private theorem srPrefixStep_eq_branchMessage (j : Fin n)
    (pre : pSpec.MessagesUpTo j.castSucc) (x : PlainPoly.B (plainRound pSpec j)) :
    srPrefixStep pSpec j pre x = branchMessage j (pSpec.dir j) rfl pre x := by
  funext ⟨i, hi⟩
  refine Fin.lastCases ?_ (fun q => ?_) i hi
  · intro hj
    rw [branchMessage_last j (pSpec.dir j) rfl pre x hj]
    dsimp only [srPrefixStep]
    erw [Fin.lastCases_last]
    rfl
  · intro hq
    rw [branchMessage_castSucc j (pSpec.dir j) rfl pre x q hq]
    dsimp only [srPrefixStep]
    erw [Fin.lastCases_castSucc]

private def drawSRTableFrom {StmtIn Salt : Type}
    (table : QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) (x : StmtIn × Salt)
    (k m : ℕ) (h : k + m = n) (pre : pSpec.MessagesUpTo ⟨k, by omega⟩)
    (c : ChallengeNode plainRoles (suffix pSpec k m h)) :
    challengeSpec plainRoles (suffix pSpec k m h) c :=
  (challengeMove k m h c).symm (table (toLegacyKeyFrom x k m h pre c))

private theorem decodePlainFrom_completeTable {StmtIn Salt : Type}
    (table : QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) (x : StmtIn × Salt) :
    (k m : ℕ) → (h : k + m = n) → (pre : pSpec.MessagesUpTo ⟨k, by omega⟩) →
    (path : Path (suffix pSpec k m h)) →
    decodePlainFrom pSpec k m h (pre.transcriptOfTable x table)
      (completeWith (m := Id) _ path (drawSRTableFrom table x k m h pre)).val =
    (srPathMessagesFrom pSpec k m h pre path).transcriptOfTable x table
  | k, 0, h, pre, path => by
    obtain rfl : k = n := by omega
    rfl
  | k, m + 1, h, pre, path => by
    let j : Fin n := ⟨k, by omega⟩
    let tail := suffix pSpec (k + 1) m (by omega)
    let draw := drawSRTableFrom table x k (m + 1) h pre
    let view := completeWith (m := Id) (suffix pSpec k (m + 1) h) path draw
    have htail := completeRound_tail (pSpec.dir j) tail path draw
    have hpre : (pre.transcriptOfTable x table).concat
        (plainMoveEquiv (pSpec.dir j) (pSpec.«Type» j) view.val.1) =
        (srPrefixStep pSpec j pre path.1).transcriptOfTable x table := by
      rw [srPrefixStep_eq_branchMessage]
      refine transcriptOfTable_branchMessage table x j (pSpec.dir j) rfl pre path.1
          view.val.1 (congrArg Sigma.fst view.property) fun hown => ?_
      change plainMoveEquiv (pSpec.dir j) (pSpec.«Type» j)
        (completeWith (m := Id) (.liftBind (plainRound pSpec j) fun _ => tail)
          path draw).val.1 = _
      rw [completeRound_challenge (pSpec.dir j) tail path draw hown]
      let c : ChallengeNode plainRoles (suffix pSpec k (m + 1) h) := ⟨.inl ⟨⟩, hown⟩
      exact (challengeMove k (m + 1) h c).apply_symm_apply (table (toLegacyKeyFrom x
        k (m + 1) h pre c))
    change decodePlainFrom pSpec (k + 1) m _
      ((pre.transcriptOfTable x table).concat
        (plainMoveEquiv (pSpec.dir j) (pSpec.«Type» j) view.val.1)) view.val.2 =
      (srPathMessagesFrom pSpec (k + 1) m _ (srPrefixStep pSpec j pre path.1)
        path.2).transcriptOfTable x table
    rw [hpre]
    change view.val.2 = _ at htail
    rw [htail]
    exact decodePlainFrom_completeTable table x (k + 1) m (by omega)
      (srPrefixStep pSpec j pre path.1) path.2

/-- Completion followed by legacy decoding returns the transcript of the selected messages
under the same table. -/
theorem decode_completeWith_srTable {StmtIn Salt : Type} {M : Type → Type} [Monad M] [LawfulMonad M]
    (table : QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) (stmt : StmtIn)
    (path : Path (saltedProtocol Salt pSpec)) :
    (fun view => decode pSpec view.val.2) <$>
      completeWith (m := M) (saltedProtocol Salt pSpec) path (fun c =>
        pure ((srAnswerEquiv StmtIn Salt pSpec (stmt, c)).symm (table (srKeyEquiv StmtIn Salt pSpec
          (stmt, c))))) = pure ((srPathMessages pSpec path.2).transcriptOfTable (stmt, path.1)
            table) := by
  obtain ⟨salt, path⟩ := path
  rw [completeWith_pure, LawfulApplicative.map_pure]
  congr 1
  let draw (c : ChallengeNode plainRoles (protocol pSpec)) :=
    drawSRTableFrom table (stmt, salt) 0 n (Nat.zero_add n) (default : pSpec.MessagesUpTo 0) c
  change decode pSpec (completeWith (m := Id) (protocol pSpec) path draw).val = _
  rw [decode_eq]
  have hpre : (default : pSpec.Transcript 0) =
      (default : pSpec.MessagesUpTo 0).transcriptOfTable (stmt, salt) table := by
    exact Subsingleton.elim _ _
  erw [hpre]
  exact decodePlainFrom_completeTable table (stmt, salt) 0 n (Nat.zero_add n) default path

end Interactive.Legacy
