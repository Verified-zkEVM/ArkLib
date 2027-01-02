/-
Copyright (c) 2027 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Security.SpecialSoundness.RoundByRound
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots

/-!
# Acceptance tests for special soundness and round-by-round soundness

1. **Polynomial identity testing.** The statement is a pair `(p, q)` of polynomials of degree at
   most `d`, the verifier draws one challenge `r` and accepts when `p(r) = q(r)`. Its knowledge
   state function has the bad challenges `{r | p ≠ q ∧ p(r) = q(r)}`, the roots of the nonzero
   polynomial `p - q`. There are at most `d` of them, so
   `specialSoundnessWithExtractor_threshold_of_card_badChallenge_lt` makes the protocol
   `(d + 1)`-special sound with the extractor `extractTree`.
2. From that, `rbrSoundnessUsing_of_specialSoundness` and
   `rbrKnowledgeSoundnessUsing_of_specialSoundness`, with `NodeShape.threshold_error_le`, give
   round-by-round soundness and knowledge soundness with error `d / |F|` under the uniform draw.
   At `F = ZMod 7` and `d = 1` the error is `1 / 7`.
3. A computable variant over `ZMod 7` with linear polynomials: `#eval` runs `extractTree` on a
   tree with two challenges. It returns `some PUnit.unit` for the zero statement, where the state
   before the challenge is true, and `none` for a nonzero statement.
4. A computable knowledge state function whose step map keeps the challenge: the witness before
   the challenge is a root of `a X + b`, and the state after the challenge `r` is `a r + b = 0`.
   On the same tree, `#eval` shows that `extractTree` returns the challenge of the first child
   that is a root, and returns the second child's challenge when the first is not a root.

Parts of this file were produced with Claude (Anthropic).
-/

open PFunctor FreeM Interactive Interaction Interaction.TwoParty.Lens OracleComp OracleSpec
  Polynomial
open scoped ENNReal

namespace Interactive.SpecialSoundnessRoundByRoundTests

/-! ### Polynomial identity testing -/

section Identity

variable (F : Type) [Field F] (d : ℕ)

/-- One challenge in `F` and nothing else. -/
abbrev identitySpec : ProtocolSpec := .liftBind (.challenge F) (fun _ => .pure ⟨⟩)

/-- A pair of polynomials of degree at most `d`. -/
abbrev PolyPair : Type := {pq : F[X] × F[X] // pq.1.natDegree ≤ d ∧ pq.2.natDegree ≤ d}

/-- The verifier accepts the challenge `r` for the statement `(p, q)` when `p(r) = q(r)`. -/
def identityAccepts (stmt : PolyPair F d) (tr : Transcript (identitySpec F)) (_ : Unit) : Prop :=
  stmt.val.1.eval (show F from tr.1) = stmt.val.2.eval (show F from tr.1)

/-- The knowledge state function of polynomial identity testing. Before the challenge the state
is `p = q`, after the challenge `r` it is `p(r) = q(r)`. All witnesses are `()`. -/
def identityKnowledge :
    KnowledgeStateFunction plainRoles (identitySpec F) (PolyPair F d) (fun _ _ => Unit)
      (fun _ => Unit) (fun stmt _ => stmt.val.1 = stmt.val.2) (identityAccepts F d) where
  Witness _ {_} _ _ := Unit
  toFun stmt {_} pathPrefix history _ := match pathPrefix, history with
    | .root _, _ => stmt.val.1 = stmt.val.2
    | .down _ _, history =>
      stmt.val.1.eval (show F from history.1.val) = stmt.val.2.eval (show F from history.1.val)
  extractRoot _ _ := some ()
  extractStep _ {_ _} _ _ _ _ := ()
  extractLeaf _ _ _ _ := ()
  emptyTranscript _ _ h := ⟨(), rfl, h⟩
  proverMove pathPrefix _ _ h := by
    cases pathPrefix with
    | root => exact nomatch h
    | down _ tail => cases tail
  fullTranscript pathPrefix history _ _ h := by
    cases pathPrefix with
    | down _ tail =>
      cases tail
      rcases history with ⟨⟨x, _⟩, ⟨⟩⟩
      exact h

/-- Before the challenge, the state of `identityKnowledge` is `p = q`. -/
theorem identityKnowledge_toFun_root (stmt : PolyPair F d)
    (history : PartialTranscriptAt plainRoles (.root (identitySpec F))) (w : Unit) :
    (identityKnowledge F d).toFun stmt (.root _) history w ↔ stmt.val.1 = stmt.val.2 :=
  Iff.rfl

/-- After the challenge `r`, the state of `identityKnowledge` is `p(r) = q(r)`. -/
theorem identityKnowledge_toFun_snoc (stmt : PolyPair F d)
    (history : PartialTranscriptAt plainRoles (.root (identitySpec F)))
    (x : Move plainRoles (.challenge F)) (w : Unit) :
    (identityKnowledge F d).toFun stmt (.down (plainRoles.toFunB _ x) (.root _))
        (PartialTranscriptAt.snoc plainRoles (.root _) history x) w ↔
      stmt.val.1.eval (show F from x) = stmt.val.2.eval (show F from x) :=
  Iff.rfl

/-- **The bad challenges are roots of `p - q`**, so there are fewer than `d + 1` of them. -/
theorem identityKnowledge_encard_badChallenge_lt (stmt : PolyPair F d)
    (history : PartialTranscriptAt plainRoles (.root (identitySpec F))) :
    ((identityKnowledge F d).badChallenge (.root _) history stmt).encard < ((d + 1 : ℕ) : ℕ∞) := by
  classical
  by_cases hpq : stmt.val.1 = stmt.val.2
  · have hempty : (identityKnowledge F d).badChallenge (.root _) history stmt = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_, hne, _⟩ =>
        hne ((identityKnowledge_toFun_root F d stmt history _).mpr hpq)
    rw [hempty, Set.encard_empty]
    exact_mod_cast Nat.succ_pos d
  · have hp : stmt.val.1 - stmt.val.2 ≠ 0 := sub_ne_zero.mpr hpq
    have hdeg : (stmt.val.1 - stmt.val.2).natDegree ≤ d :=
      (natDegree_sub_le _ _).trans (max_le stmt.property.1 stmt.property.2)
    calc ((identityKnowledge F d).badChallenge (.root _) history stmt).encard
        ≤ (((stmt.val.1 - stmt.val.2).roots.toFinset : Finset F) : Set F).encard := by
          refine Set.encard_le_encard fun x ⟨_, _, hx⟩ => ?_
          have hx' : stmt.val.1.eval (show F from x) = stmt.val.2.eval (show F from x) :=
            (identityKnowledge_toFun_snoc F d stmt history x _).mp hx
          simp [mem_roots hp, hx']
      _ = ((stmt.val.1 - stmt.val.2).roots.toFinset.card : ℕ∞) :=
          Set.encard_coe_eq_coe_finsetCard _
      _ < ((d + 1 : ℕ) : ℕ∞) := by
          have h₁ := Multiset.toFinset_card_le (stmt.val.1 - stmt.val.2).roots
          have h₂ := card_roots' (stmt.val.1 - stmt.val.2)
          exact_mod_cast (by omega : (stmt.val.1 - stmt.val.2).roots.toFinset.card < d + 1)

open Classical in
/-- **Polynomial identity testing is `(d + 1)`-special sound** with the tree extractor of its
knowledge state function: `d + 1` accepting transcripts with distinct challenges give `p = q`. -/
theorem identity_kSpecialSoundnessWithExtractor :
    kSpecialSoundnessWithExtractor plainRoles (fun _ => d + 1)
      (fun stmt o => ∃ w, o = some w ∧ stmt.val.1 = stmt.val.2) (identityAccepts F d)
      ((identityKnowledge F d).extractTree (TreeShape.threshold fun _ => d + 1)) := by
  refine (identityKnowledge F d).specialSoundnessWithExtractor_threshold_of_card_badChallenge_lt
    _ fun stmt a next pathPrefix h history => ?_
  cases pathPrefix with
  | down _ tail => cases tail
  | root => exact identityKnowledge_encard_badChallenge_lt F d stmt history

variable [Fintype F] [SampleableType F]

/-- The uniform draw of the one challenge. -/
def uniformDraw : QueryImpl (challengeSpec plainRoles (identitySpec F)) ProbComp where
  toFun
  | ⟨.inl _, _⟩ => (show ProbComp F from $ᵗ F)
  | ⟨.inr ⟨_, i⟩, _⟩ => i.elim

omit [Field F] in
/-- The node shape `threshold (d + 1)` has error at most `d / |F|` under the uniform draw. -/
theorem identity_error_le {a : PlainPos} {next : PlainPoly.B a → ProtocolSpec}
    (pathPrefix : Cursor.Spine (identitySpec F) (.liftBind a next))
    (h : owner plainRoles a = .receiver) :
    (((TreeShape.threshold fun _ => d + 1).at pathPrefix).rootShape.error
      (sampleAt plainRoles (uniformDraw F) pathPrefix h)) ≤ (d : ℝ≥0∞) / Fintype.card F := by
  cases pathPrefix with
  | down _ tail => cases tail
  | root =>
    rw [show sampleAt plainRoles (uniformDraw F) (.root _) h = ($ᵗ F : ProbComp F) from
      LawfulFunctor.id_map _]
    exact NodeShape.threshold_error_le (C := F) (d + 1)

/-- **Round-by-round soundness of polynomial identity testing with error `d / |F|`**, from its
`(d + 1)`-special soundness (`rbrSoundnessUsing_of_specialSoundness`). -/
theorem identity_rbrSoundnessUsing :
    rbrSoundnessUsing plainRoles (identitySpec F)
      {stmt | ∃ o : Option Unit, ∃ w, o = some w ∧ stmt.val.1 = stmt.val.2}
      (fun stmt tr => ∃ w, identityAccepts F d stmt tr w) (uniformDraw F)
      (fun _ => (d : ℝ≥0∞) / Fintype.card F) :=
  rbrSoundnessUsing_of_specialSoundness
    (specialSoundness_of_withExtractor (identity_kSpecialSoundnessWithExtractor F d)) _ _
    fun pathPrefix h => identity_error_le F d pathPrefix h

/-- **Round-by-round knowledge soundness of polynomial identity testing with error `d / |F|`**,
from its `(d + 1)`-special soundness (`rbrKnowledgeSoundnessUsing_of_specialSoundness`). -/
theorem identity_rbrKnowledgeSoundnessUsing :
    rbrKnowledgeSoundnessUsing plainRoles (identitySpec F)
      (fun stmt (o : Option Unit) => ∃ w, o = some w ∧ stmt.val.1 = stmt.val.2)
      (identityAccepts F d)
      (uniformDraw F) (fun _ => (d : ℝ≥0∞) / Fintype.card F) :=
  rbrKnowledgeSoundnessUsing_of_specialSoundness
    (specialSoundness_of_withExtractor (identity_kSpecialSoundnessWithExtractor F d)) _ _
    fun pathPrefix h => identity_error_le F d pathPrefix h

end Identity

section ZModSeven

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

local instance : SampleableType (ZMod 7) := inferInstanceAs (SampleableType (Fin 7))

/-- For linear polynomials over `ZMod 7`, the error `d / |F|` is `1 / 7`. -/
theorem identity_error_zmod_seven :
    ((1 : ℕ) : ℝ≥0∞) / (Fintype.card (ZMod 7) : ℝ≥0∞) = 1 / 7 := by
  simp

/-- **Round-by-round soundness of linear identity testing over `ZMod 7` with error `1 / 7`.** -/
theorem identity_rbrSoundnessUsing_zmod_seven :
    rbrSoundnessUsing plainRoles (identitySpec (ZMod 7))
      {stmt | ∃ o : Option Unit, ∃ w, o = some w ∧ stmt.val.1 = stmt.val.2}
      (fun stmt tr => ∃ w, identityAccepts (ZMod 7) 1 stmt tr w) (uniformDraw (ZMod 7))
      (fun _ => 1 / 7) := by
  have h := identity_rbrSoundnessUsing (ZMod 7) 1
  rwa [identity_error_zmod_seven] at h

/-- **Round-by-round knowledge soundness of linear identity testing over `ZMod 7` with error
`1 / 7`.** -/
theorem identity_rbrKnowledgeSoundnessUsing_zmod_seven :
    rbrKnowledgeSoundnessUsing plainRoles (identitySpec (ZMod 7))
      (fun stmt (o : Option Unit) => ∃ w, o = some w ∧ stmt.val.1 = stmt.val.2)
      (identityAccepts (ZMod 7) 1) (uniformDraw (ZMod 7)) (fun _ => 1 / 7) := by
  have h := identity_rbrKnowledgeSoundnessUsing (ZMod 7) 1
  rwa [identity_error_zmod_seven] at h

end ZModSeven

/-! ### A computable tree extractor -/

section Linear

/-- One challenge in `ZMod 7`. -/
abbrev linearSpec : ProtocolSpec := .liftBind (.challenge (ZMod 7)) (fun _ => .pure ⟨⟩)

/-- The state of linear identity testing for the statement `(a, b)`, the polynomial `a X + b`:
before the challenge `a = 0 ∧ b = 0`, after the challenge `r` the check `a r + b = 0`. -/
def linearState (stmt : ZMod 7 × ZMod 7) : {t : ProtocolSpec} →
    (pathPrefix : Cursor.Spine linearSpec t) → PartialTranscriptAt plainRoles pathPrefix → Bool
  | _, .root _, _ => decide (stmt.1 = 0 ∧ stmt.2 = 0)
  | _, .down _ _, history => decide (stmt.1 * (show ZMod 7 from history.1.val) + stmt.2 = 0)

/-- The knowledge state function of linear identity testing, with a Boolean state. -/
def linearKnowledge :
    KnowledgeStateFunction plainRoles linearSpec (ZMod 7 × ZMod 7) (fun _ _ => Unit)
      (fun _ => Unit) (fun stmt _ => stmt.1 = 0 ∧ stmt.2 = 0)
      (fun stmt (tr : Transcript linearSpec) _ => stmt.1 * (show ZMod 7 from tr.1) + stmt.2 = 0)
      where
  Witness _ {_} _ _ := Unit
  toFun stmt {_} pathPrefix history _ := linearState stmt pathPrefix history = true
  extractRoot _ _ := some ()
  extractStep _ {_ _} _ _ _ _ := ()
  extractLeaf _ _ _ _ := ()
  emptyTranscript _ _ h := ⟨(), rfl, of_decide_eq_true h⟩
  proverMove pathPrefix _ _ h := by
    cases pathPrefix with
    | root => exact nomatch h
    | down _ tail => cases tail
  fullTranscript pathPrefix history _ _ h := by
    cases pathPrefix with
    | down _ tail =>
      cases tail
      rcases history with ⟨⟨x, _⟩, ⟨⟩⟩
      exact decide_eq_true h

/-- The state of `linearKnowledge` is decidable. -/
instance linearKnowledge_decidable (stmt : ZMod 7 × ZMod 7) {t : PlainPoly.FreeM Unit}
    (pathPrefix : Cursor.Spine linearSpec t) (history : PartialTranscriptAt plainRoles pathPrefix)
    (w : linearKnowledge.Witness stmt pathPrefix history) :
    Decidable (linearKnowledge.toFun stmt pathPrefix history w) :=
  inferInstanceAs (Decidable (linearState stmt pathPrefix history = true))

/-- A tree with the two challenges `1` and `2`. -/
def linearTree :
    TranscriptTree plainRoles linearSpec (TreeShape.threshold fun _ => 2) fun _ => Unit :=
  TranscriptTree.node (fun j : Fin 2 => (![1, 2] j : ZMod 7)) fun _ => ()

-- The zero statement: the state before the challenge is true, and extraction succeeds.
/-- info: some PUnit.unit -/
#guard_msgs in
#eval linearKnowledge.extractTree (TreeShape.threshold fun _ => 2) (0, 0) linearTree

-- The statement `X + 6`, whose root `1` is the first challenge: the state before the challenge
-- is false at every child, and extraction fails.
/-- info: none -/
#guard_msgs in
#eval linearKnowledge.extractTree (TreeShape.threshold fun _ => 2) (1, 6) linearTree

/-- The state of root extraction for the statement `(a, b)`: before the challenge, the witness
`w` satisfies `a w + b = 0`; after the challenge `r`, `a r + b = 0`. -/
def rootState (stmt : ZMod 7 × ZMod 7) : {t : ProtocolSpec} →
    (pathPrefix : Cursor.Spine linearSpec t) → PartialTranscriptAt plainRoles pathPrefix →
    ZMod 7 → Bool
  | _, .root _, _, w => decide (stmt.1 * w + stmt.2 = 0)
  | _, .down _ _, history, _ =>
    decide (stmt.1 * (show ZMod 7 from history.1.val) + stmt.2 = 0)

/-- The knowledge state function of root extraction. The input witness is a root of `a X + b`.
The step map keeps the challenge, so the witness extracted below a child is the child's
challenge, and it makes the state before the challenge true exactly when it is a root. -/
def rootKnowledge :
    KnowledgeStateFunction plainRoles linearSpec (ZMod 7 × ZMod 7) (fun _ _ => Unit)
      (fun _ => ZMod 7) (fun stmt w => stmt.1 * w + stmt.2 = 0)
      (fun stmt (tr : Transcript linearSpec) _ => stmt.1 * (show ZMod 7 from tr.1) + stmt.2 = 0)
      where
  Witness _ {_} _ _ := ZMod 7
  toFun stmt {_} pathPrefix history w := rootState stmt pathPrefix history w = true
  extractRoot _ w := some w
  extractStep _ {_ _} pathPrefix _ x _ := by
    cases pathPrefix with
    | root => exact (show ZMod 7 from x)
    | down _ tail => cases tail
  extractLeaf _ pathPrefix history _ := by
    cases pathPrefix with
    | down _ tail =>
      cases tail
      exact (show ZMod 7 from history.1.val)
  emptyTranscript _ w h := ⟨w, rfl, of_decide_eq_true h⟩
  proverMove pathPrefix _ _ h := by
    cases pathPrefix with
    | root => exact nomatch h
    | down _ tail => cases tail
  fullTranscript pathPrefix history _ _ h := by
    cases pathPrefix with
    | down _ tail =>
      cases tail
      rcases history with ⟨⟨x, _⟩, ⟨⟩⟩
      exact decide_eq_true h

/-- The state of `rootKnowledge` is decidable. -/
instance rootKnowledge_decidable (stmt : ZMod 7 × ZMod 7) {t : PlainPoly.FreeM Unit}
    (pathPrefix : Cursor.Spine linearSpec t) (history : PartialTranscriptAt plainRoles pathPrefix)
    (w : rootKnowledge.Witness stmt pathPrefix history) :
    Decidable (rootKnowledge.toFun stmt pathPrefix history w) :=
  inferInstanceAs (Decidable (rootState stmt pathPrefix history w = true))

-- The statement `X + 5` has the root `2`. The first challenge `1` is not a root, so the step map
-- of the first child fails the state before the challenge, and the witness is the second child's
-- challenge `2`.
/-- info: some 2 -/
#guard_msgs in
#eval rootKnowledge.extractTree (TreeShape.threshold fun _ => 2) (1, 5) linearTree

-- The statement `X + 6` has the root `1`, the first challenge, so the first child is taken.
/-- info: some 1 -/
#guard_msgs in
#eval rootKnowledge.extractTree (TreeShape.threshold fun _ => 2) (1, 6) linearTree

-- The statement `0` has every challenge as a root, so both children qualify and the first one
-- in enumeration order, the challenge `1`, is taken.
/-- info: some 1 -/
#guard_msgs in
#eval rootKnowledge.extractTree (TreeShape.threshold fun _ => 2) (0, 0) linearTree

-- The statement `X + 1` has the root `6`, which is not a challenge of the tree: no child
-- qualifies.
/-- info: none -/
#guard_msgs in
#eval rootKnowledge.extractTree (TreeShape.threshold fun _ => 2) (1, 1) linearTree

end Linear

end Interactive.SpecialSoundnessRoundByRoundTests
