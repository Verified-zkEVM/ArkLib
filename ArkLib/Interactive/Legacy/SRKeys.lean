/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Legacy.Prover
public import ArkLib.Interactive.Security.StateRestoration.Game

/-!
# Challenge keys for salted legacy protocols

A challenge branch in a plain tree has type `Unit`. The node thus records the salt
and the preceding prover messages, which are exactly the data in a legacy challenge key.
-/

@[expose] public section

namespace Interactive.Legacy

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec _root_.ProtocolSpec

variable {n : ℕ} {pSpec : _root_.ProtocolSpec n}

/-- At a plain position, a branch supplies a value exactly when the prover sends a message. -/
def plainBranchEquiv (d : Direction) (T : Type) :
    PlainPoly.B (plainPos d T) ≃ (d = .P_to_V → T) := by
  cases d with
  | P_to_V =>
    exact ⟨fun x _ => x, fun x => x rfl, fun _ => rfl, fun _ => by ext; rfl⟩
  | V_to_P =>
    exact ⟨(fun _ h => nomatch h), fun _ => (), fun x => by cases x; rfl,
      fun _ => by funext h; cases h⟩

/-- Append the branch at a plain round to the prefix of prover messages. -/
def srPrefixStep (pSpec : _root_.ProtocolSpec n) (j : Fin n)
    (pre : pSpec.MessagesUpTo j.castSucc) (x : PlainPoly.B (plainRound pSpec j)) :
    pSpec.MessagesUpTo j.succ := fun ⟨i, hi⟩ =>
  Fin.lastCases
    (motive := fun r => ∀ _ : pSpec.dir (r.castLE j.isLt) = .P_to_V,
      pSpec.«Type» (r.castLE j.isLt))
    (plainBranchEquiv (pSpec.dir j) (pSpec.«Type» j) x)
    (fun r h => pre ⟨r, h⟩) i hi

/-- Split the messages through round `j` into the preceding prefix and the branch at `j`. -/
def srPrefixEquiv (pSpec : _root_.ProtocolSpec n) (j : Fin n) :
    (pSpec.MessagesUpTo j.castSucc × PlainPoly.B (plainRound pSpec j)) ≃
      pSpec.MessagesUpTo j.succ where
  toFun pp := srPrefixStep pSpec j pp.1 pp.2
  invFun msgs :=
    (fun i => msgs ⟨i.val.castSucc, i.property⟩,
      (plainBranchEquiv (pSpec.dir j) (pSpec.«Type» j)).symm
        (fun h => msgs ⟨Fin.last j.val, h⟩))
  left_inv := by
    rintro ⟨pre, x⟩
    apply Prod.ext
    · funext i
      rcases i with ⟨i, hi⟩
      dsimp only [srPrefixStep]
      erw [Fin.lastCases_castSucc]
    · apply (plainBranchEquiv (pSpec.dir j) (pSpec.«Type» j)).injective
      funext hd
      dsimp only [srPrefixStep]
      erw [Fin.lastCases_last, Equiv.apply_symm_apply]
  right_inv := by
    intro msgs
    funext i
    rcases i with ⟨i, hi⟩
    refine Fin.lastCases ?_ (fun r => ?_) i hi
    · intro hd
      dsimp only [srPrefixStep]
      erw [Fin.lastCases_last, Equiv.apply_symm_apply]
    · intro hd
      dsimp only [srPrefixStep]
      erw [Fin.lastCases_castSucc]

/-- The messages before a challenge node, accumulated from the supplied prefix. -/
def srMessagesFrom : (k m : ℕ) → (h : k + m = n) →
    pSpec.MessagesUpTo ⟨k, by omega⟩ →
    (c : ChallengeNode plainRoles (suffix pSpec k m h)) →
    pSpec.MessagesUpTo (challengeRound k m h c).val.castSucc
  | _, 0, _, _, c => c.val.elim
  | _k, _m + 1, _, pre, ⟨.inl _, _⟩ => pre
  | k, m + 1, _, pre, ⟨.inr ⟨x, c⟩, hc⟩ =>
    srMessagesFrom (k + 1) m (by omega) (srPrefixStep pSpec ⟨k, by omega⟩ pre x) ⟨c, hc⟩

/-- Build the legacy key for a node of the suffix after a given prefix. -/
def toLegacyKeyFrom {StmtIn Salt : Type} (ctx : StmtIn × Salt) (k m : ℕ) (h : k + m = n)
    (pre : pSpec.MessagesUpTo ⟨k, by omega⟩)
    (c : ChallengeNode plainRoles (suffix pSpec k m h)) :
    (srVerifierMessageOracle (StmtIn × Salt) pSpec).Domain :=
  ⟨challengeRound k m h c, ctx, srMessagesFrom k m h pre c⟩

private theorem srRound_le : (k m : ℕ) → (h : k + m = n) →
    (c : ChallengeNode plainRoles (suffix pSpec k m h)) → k ≤ (challengeRound k m h c).val.val
  | _, 0, _, c => c.val.elim
  | _, _ + 1, _, ⟨.inl _, _⟩ => Nat.le_refl _
  | k, m + 1, _, ⟨.inr ⟨_, c⟩, hc⟩ => Nat.le_of_succ_le (srRound_le (k + 1) m _ ⟨c, hc⟩)

private def srPrefixRestrict (k : ℕ) (i : Fin (n + 1)) (h : k ≤ i.val)
    (messages : pSpec.MessagesUpTo i) : pSpec.MessagesUpTo ⟨k, by omega⟩ :=
  fun j => messages ⟨j.val.castLE h, j.property⟩

/-- Recover a challenge node in a suffix and the messages before the suffix. -/
@[no_expose] def srNodeFrom : (k m : ℕ) → (h : k + m = n) →
    (i : pSpec.ChallengeIdx) → k ≤ i.val.val → pSpec.MessagesUpTo i.val.castSucc →
    pSpec.MessagesUpTo ⟨k, by omega⟩ × ChallengeNode plainRoles (suffix pSpec k m h)
  | k, 0, _, i, hi, _ => False.elim (by have := i.val.isLt; omega)
  | k, m + 1, _, i, hi, pre =>
    if he : k = i.val.val then
      (srPrefixRestrict k i.val.castSucc hi pre,
        ⟨.inl ⟨⟩, ((plainLayout pSpec).owner_iff _).mpr
          ((Fin.ext he : (⟨k, by omega⟩ : Fin n) = i.val) ▸ i.property)⟩)
    else
      let next := srNodeFrom (k + 1) m (by omega) i (by omega) pre
      let branch := (srPrefixEquiv pSpec ⟨k, by omega⟩).symm next.1
      (branch.1, ChallengeNode.child branch.2 next.2)

private theorem srNodeFrom_round_messages : (k m : ℕ) → (h : k + m = n) →
    (pre : pSpec.MessagesUpTo ⟨k, by omega⟩) →
    (c : ChallengeNode plainRoles (suffix pSpec k m h)) →
    srNodeFrom k m h (challengeRound k m h c) (srRound_le k m h c)
      (srMessagesFrom k m h pre c) = (pre, c)
  | _, 0, _, _, c => c.val.elim
  | k, m + 1, h, pre, ⟨.inl u, hc⟩ => by
    cases u
    let node : ChallengeNode plainRoles (suffix pSpec k (m + 1) h) := ⟨.inl ⟨⟩, hc⟩
    let i := challengeRound k (m + 1) h node
    have hi : k = i.val.val := rfl
    change srNodeFrom k (m + 1) h i (srRound_le k (m + 1) h node) pre = _
    erw [srNodeFrom.eq_2, dite_eq_left hi]
    rfl
  | k, m + 1, h, pre, ⟨.inr ⟨x, c⟩, hc⟩ => by
    let child : ChallengeNode plainRoles (suffix pSpec (k + 1) m (by omega)) := ⟨c, hc⟩
    let j := challengeRound (k + 1) m (by omega) child
    have hj : k ≠ j.val.val := Nat.ne_of_lt (srRound_le (k + 1) m (by omega) child)
    change srNodeFrom k (m + 1) h j _ (srMessagesFrom (k + 1) m (by omega)
      (srPrefixStep pSpec ⟨k, by omega⟩ pre x) child) = _
    erw [srNodeFrom.eq_2, dite_eq_right hj]
    rw [srNodeFrom_round_messages]
    change (_, _) = (_, _)
    rw [show (srPrefixEquiv pSpec ⟨k, by omega⟩).symm
        (srPrefixStep pSpec ⟨k, by omega⟩ pre x) = (pre, x) from
      (srPrefixEquiv pSpec ⟨k, by omega⟩).symm_apply_apply (pre, x)]
    rfl

private def srLabelFrom (k m : ℕ) (h : k + m = n)
    (pair : pSpec.MessagesUpTo ⟨k, by omega⟩ × ChallengeNode plainRoles (suffix pSpec k m h)) :
    (i : pSpec.ChallengeIdx) × pSpec.MessagesUpTo i.val.castSucc :=
  ⟨challengeRound k m h pair.2, srMessagesFrom k m h pair.1 pair.2⟩

private theorem srLabelFrom_node : (k m : ℕ) → (h : k + m = n) →
    (i : pSpec.ChallengeIdx) → (hi : k ≤ i.val.val) →
    (pre : pSpec.MessagesUpTo i.val.castSucc) →
    srLabelFrom k m h (srNodeFrom k m h i hi pre) = ⟨i, pre⟩
  | k, 0, _, i, hi, _ => False.elim (by have := i.val.isLt; omega)
  | k, m + 1, h, i, hi, pre => by
    by_cases he : k = i.val.val
    · obtain ⟨⟨j, hj⟩, hd⟩ := i
      change k = j at he
      subst j
      rw [srNodeFrom, dite_eq_left rfl]
      rfl
    · rw [srNodeFrom, dite_eq_right he]
      let next := srNodeFrom (k + 1) m (by omega) i (by omega) pre
      change srLabelFrom k (m + 1) h (_, _) = _
      rw [← srLabelFrom_node (k + 1) m (by omega) i (by omega) pre]
      have hprefix := (srPrefixEquiv pSpec ⟨k, by omega⟩).apply_symm_apply next.1
      change srPrefixStep pSpec ⟨k, by omega⟩ _ _ = next.1 at hprefix
      change
        (⟨challengeRound (k + 1) m (by omega) next.2,
          srMessagesFrom (k + 1) m (by omega) (srPrefixStep pSpec ⟨k, by omega⟩
            ((srPrefixEquiv pSpec ⟨k, by omega⟩).symm next.1).1
            ((srPrefixEquiv pSpec ⟨k, by omega⟩).symm next.1).2) next.2⟩ : Sigma _) =
        srLabelFrom (k + 1) m (by omega) next
      rw [hprefix]
      rfl

/-- A challenge node of the salted tree consists of a salt and an embedded challenge node. -/
def saltNodeEquiv (Salt : Type) (pSpec : _root_.ProtocolSpec n) :
    ChallengeNode plainRoles (saltedProtocol Salt pSpec) ≃
      Salt × ChallengeNode plainRoles (protocol pSpec) where
  toFun
    | ⟨.inl _, impossible⟩ => nomatch impossible
    | ⟨.inr ⟨salt, node⟩, h⟩ => (salt, ⟨node, h⟩)
  invFun pair := ChallengeNode.child pair.1 pair.2
  left_inv
    | ⟨.inl _, impossible⟩ => nomatch impossible
    | ⟨.inr ⟨_, _⟩, _⟩ => rfl
  right_inv _ := rfl

/-- Relabel a salted, statement-keyed challenge as a legacy round, context and message prefix. -/
def srKeyEquiv (StmtIn Salt : Type) (pSpec : _root_.ProtocolSpec n) :
    (keyedChallengeSpec StmtIn (saltedProtocol Salt pSpec)).Domain ≃
      (srVerifierMessageOracle (StmtIn × Salt) pSpec).Domain where
  toFun q :=
    let pair := saltNodeEquiv Salt pSpec q.2
    toLegacyKeyFrom (q.1, pair.1) 0 n (Nat.zero_add n) (fun i => i.val.elim0) pair.2
  invFun q :=
    (q.2.1.1, (saltNodeEquiv Salt pSpec).symm
      (q.2.1.2, (srNodeFrom 0 n (Nat.zero_add n) q.1 (Nat.zero_le _) q.2.2).2))
  left_inv := by
    rintro ⟨stmt, node⟩
    obtain ⟨⟨salt, child⟩, rfl⟩ := (saltNodeEquiv Salt pSpec).symm.surjective node
    change (stmt, (saltNodeEquiv Salt pSpec).symm (salt,
      (srNodeFrom 0 n (Nat.zero_add n) (challengeRound 0 n (Nat.zero_add n) child)
        (srRound_le 0 n (Nat.zero_add n) child)
        (srMessagesFrom 0 n (Nat.zero_add n) (fun i => i.val.elim0) child)).2)) = _
    rw [srNodeFrom_round_messages]
  right_inv := by
    rintro ⟨i, ⟨stmt, salt⟩, pre⟩
    let pair := srNodeFrom 0 n (Nat.zero_add n) i (Nat.zero_le _) pre
    have hempty : pair.1 = fun i => i.val.elim0 := by
      funext i
      exact i.val.elim0
    let mkKey : ((c : pSpec.ChallengeIdx) × pSpec.MessagesUpTo c.val.castSucc) →
        (srVerifierMessageOracle (StmtIn × Salt) pSpec).Domain :=
      fun p => ⟨p.1, (stmt, salt), p.2⟩
    change mkKey (srLabelFrom 0 n (Nat.zero_add n) (fun i => i.val.elim0, pair.2)) =
      mkKey ⟨i, pre⟩
    rw [← hempty]
    exact congrArg mkKey (srLabelFrom_node 0 n (Nat.zero_add n) i (Nat.zero_le _) pre)

/-- The answer at a salted node is the legacy challenge at the relabelled round. -/
def srAnswerEquiv (StmtIn Salt : Type) (pSpec : _root_.ProtocolSpec n)
    (q : (keyedChallengeSpec StmtIn (saltedProtocol Salt pSpec)).Domain) :
    (keyedChallengeSpec StmtIn (saltedProtocol Salt pSpec)).Range q ≃
      (srVerifierMessageOracle (StmtIn × Salt) pSpec).Range (srKeyEquiv StmtIn Salt pSpec q) :=
  match q with
  | ⟨_, ⟨.inl _, impossible⟩⟩ => nomatch impossible
  | ⟨_, ⟨.inr ⟨_, node⟩, h⟩⟩ => challengeMove 0 n (Nat.zero_add n) ⟨node, h⟩

/-- Translate a node beneath the salt using the original round chain and the empty prefix. -/
theorem srKeyEquiv_apply_child (StmtIn Salt : Type) (pSpec : _root_.ProtocolSpec n) (stmt : StmtIn)
    (salt : Salt)
    (node : ChallengeNode plainRoles (protocol pSpec)) :
    srKeyEquiv StmtIn Salt pSpec (stmt, ChallengeNode.child (P := PlainPoly) (roles := plainRoles)
      (a := .message Salt) (next := fun _ => protocol pSpec) salt node) =
      toLegacyKeyFrom (stmt, salt) 0 n (Nat.zero_add n) (fun i => i.val.elim0) node := by
  cases node
  rfl

end Interactive.Legacy
