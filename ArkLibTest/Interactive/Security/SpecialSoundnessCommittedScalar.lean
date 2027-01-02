/-
Copyright (c) 2027 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Security.SpecialSoundness.CommittedScalar

/-!
# Acceptance tests for the committed round

The toy instance commits to a natural number `w` by `w % 4`, and an opening is short when
`w < 10`. So `7` and `3` are two distinct short openings of the commitment `3`. The challenges lie
in `Fin 5`, the check at the challenge `c` is `c * w = c * s`, and the input relation asks for
`w = s` with `w < 10`.

1. Two distinct challenges make one of them nonzero, so a short opening that passes both checks
   is the statement (`toyRecover`). The committed round is then 2-special sound for this
   instance, in the generic form and for the verifier of the script.
2. `#eval` runs the extractor on two trees with the challenges `0` and `1`. Both conform to the
   threshold shape `2`, and both are accepting: every leaf satisfies the output relation, the
   hypothesis of the soundness theorem. On the tree whose two leaves hold the opening `7`, at the
   statement `7`, it returns `Sum.inl 7`. On the tree whose leaves hold `7` and `3`, at the
   statement `3`, it returns the collision `Sum.inr (7, 3)`, which is one of the commitment.
3. The exported verifier, run with the empty ambient oracle, accepts and outputs the statement,
   the commitment and the challenge.
4. The reduction is complete with error `0` when the honest opening is the witness.

Parts of this file were produced with Claude (Anthropic).
-/

open Interactive Interactive.CommittedScalar CoordinateWise OracleComp OracleSpec

namespace Interactive.CommittedScalarTests

/-! ### The toy instance -/

/-- Shortness of the toy instance: `w < 10`. -/
abbrev toyShort (w : ℕ) : Prop := w < 10

/-- The toy commitment: `w ↦ w % 4` on natural numbers, binding for short openings only up to
collisions such as `7` and `3`. -/
abbrev toyCommitment : BindingCommitment ℕ toyShort where
  TCom := ℕ
  com w := w % 4

/-- The check of the toy instance at the challenge `c`: `c * w = c * s`. -/
abbrev toyCheck (s : ℕ) (c : Fin 5) (w : ℕ) : Prop := c.val * w = c.val * s

/-- The input relation of the toy instance: the witness is the statement, and it is short. -/
def toyRelation : Set (ℕ × ℕ) := {p | p.2 = p.1 ∧ p.2 < 10}

/-- **Recovery for the toy instance.** Of two distinct challenges one is nonzero, so a short
opening that passes the check at both is the statement. -/
theorem toyRecover (s w : ℕ) (c : Fin 2 → Fin 5) (hc : Function.Injective c)
    (hcheck : ∀ j, toyCheck s (c j) w) (hw : toyShort w) : (s, id w) ∈ toyRelation := by
  have hne : c 0 ≠ c 1 := fun h => absurd (hc h) (by decide)
  obtain ⟨j, hj⟩ : ∃ j, (c j).val ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Fin.ext ((h 0).trans (h 1).symm))
  exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hj) (hcheck j), hw⟩

/-- The extractor of the toy instance, for the threshold shape `2`. -/
abbrev toyExtractor :=
  extractor ℕ (Fin 5) (k := 2) (by decide) toyCommitment.TCom (id : ℕ → ℕ)

/-- **The toy committed round is 2-special sound**: from two accepting leaves with distinct
challenges the extractor returns the statement or a collision of `toyCommitment`. -/
theorem toy_kSpecialSound :
    kSpecialSoundnessWithExtractor plainRoles (fun _ => 2)
      (orBreak (fun s w => (s, w) ∈ toyRelation) fun _ p => p ∈ toyCommitment.Collision)
      (fun s (tr : Transcript (protocolSpec toyCommitment.TCom (Fin 5))) w =>
        ((s, tr.1, tr.2.1), w) ∈ CommittedScalar.rel toyCommitment toyCheck)
      toyExtractor :=
  extractor_kSpecialSound _ toyCommitment id toyCheck _ toyRecover

/-- **The verifier of the toy committed round is 2-special sound**, for every ambient world. -/
theorem toy_verifier_specialSound (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) :
    (verifier (Fin 5) toyCommitment (Stmt := ℕ)).specialSoundnessWithExtractor world
      (TreeShape.threshold fun _ => 2)
      (orBreakRelation toyRelation {p | p.2 ∈ toyCommitment.Collision})
      (CommittedScalar.rel toyCommitment toyCheck) toyExtractor :=
  verifier_specialSound _ toyCommitment id toyCheck toyRelation toyRecover world

/-! ### Running the extractor -/

/-- A tree of the toy round with the commitment `3`, the challenges `0` and `1`, and the leaf
openings `w 0` and `w 1`. -/
def toyTree (w : Fin 2 → ℕ) :
    TranscriptTree plainRoles (protocolSpec toyCommitment.TCom (Fin 5))
      (TreeShape.threshold fun _ => 2) fun _ => ℕ :=
  TranscriptTree.node (fun _ => (3 : ℕ)) fun _ =>
    TranscriptTree.node (fun j : Fin 2 => (![0, 1] j : Fin 5)) fun j => w j

/-- The toy tree has two distinct challenges, so it conforms to the threshold shape `2`. -/
theorem toyTree_conforms (w : Fin 2 → ℕ) : (toyTree w).Conforms :=
  (TranscriptTree.conforms_message_iff _).mpr <| (TranscriptTree.conforms_challenge_iff _).mpr
    ⟨show Function.Injective fun j : Fin 2 => (![0, 1] j : Fin 5) by decide, fun _ => trivial⟩

/-- **The tree with two openings `7` is accepting at the statement `7`**: at both challenges
`0` and `1` the opening `7` opens the commitment `3 = 7 % 4`, passes `c * 7 = c * 7` and is
short. This is the hypothesis of `toy_kSpecialSound`. -/
theorem toyTree_equal_allLeaves :
    (toyTree ![7, 7]).AllLeaves
      fun (tr : Transcript (protocolSpec toyCommitment.TCom (Fin 5))) w =>
        ((7, tr.1, tr.2.1), w) ∈ CommittedScalar.rel toyCommitment toyCheck := by
  intro ⟨⟩
  exact Fin.forall_fin_two.mpr
    ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩

/-- **The tree with the openings `7` and `3` is accepting at the statement `3`**: both open the
commitment `3`, both are short, the opening `7` passes the check `0 * 7 = 0 * 3` at the
challenge `0`, and the opening `3` passes `1 * 3 = 1 * 3` at the challenge `1`. This is the
hypothesis of `toy_kSpecialSound`. -/
theorem toyTree_collision_allLeaves :
    (toyTree ![7, 3]).AllLeaves
      fun (tr : Transcript (protocolSpec toyCommitment.TCom (Fin 5))) w =>
        ((3, tr.1, tr.2.1), w) ∈ CommittedScalar.rel toyCommitment toyCheck := by
  intro ⟨⟩
  exact Fin.forall_fin_two.mpr
    ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩

-- On the accepting tree with two openings `7` at the statement `7`, the extractor returns the
-- witness `7`.
/-- info: Sum.inl 7 -/
#guard_msgs in
#eval toyExtractor 7 (toyTree ![7, 7])

-- On the accepting tree with the openings `7` and `3` at the statement `3`, the extractor returns
-- the two openings.
/-- info: Sum.inr (7, 3) -/
#guard_msgs in
#eval toyExtractor 3 (toyTree ![7, 3])

/-- The openings `7` and `3` are a collision of the toy commitment. -/
example : ((7, 3) : ℕ × ℕ) ∈ toyCommitment.Collision :=
  (toyCommitment.mem_Collision 7 3).mpr (by decide)

/-! ### The verifier -/

-- The exported verifier, run with the empty ambient oracle: on the statement `7` and the
-- transcript `(3, 1)` it accepts and outputs `(7, 3, 1)`.
/-- info: some (7, 3, 1) -/
#guard_msgs in
#eval (simulateQ (QueryImpl.empty : QueryImpl []ₒ Id)
  (((verifier (Fin 5) toyCommitment (Stmt := ℕ)).verify 7 ⟨(3 : ℕ), (1 : Fin 5), ⟨⟩⟩).run) :
  Option (CommittedScalar.Statement ℕ toyCommitment.TCom (Fin 5)))

/-! ### Completeness -/

/-- **The toy committed round is perfectly complete** when the honest opening is the witness, for
every oracle that answers the challenge. -/
theorem toy_reduction_perfectlyComplete
    (oracle : StatefulOracle unifSpec
      (([]ₒ : OracleSpec PEmpty.{1}) + challengeSpec plainRoles
        (protocolSpec toyCommitment.TCom (Fin 5)))) :
    (reduction (Fin 5) toyCommitment fun (_ : ℕ) (wit : ℕ) => wit).completenessWithOracle oracle
      toyRelation (CommittedScalar.rel toyCommitment toyCheck) 0 :=
  reduction_perfectlyComplete toyCommitment _ toyCheck toyRelation
    (fun _ _ h c => congrArg (c.val * ·) h.1) (fun _ _ h => h.2) oracle

/-- **The toy committed round is perfectly complete with uniform challenges**
(`Reduction.completeness`). -/
theorem toy_reduction_perfectCompleteness
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) :
    (reduction (Fin 5) toyCommitment fun (_ : ℕ) (wit : ℕ) => wit).completeness world
      toyRelation (CommittedScalar.rel toyCommitment toyCheck) 0 :=
  reduction_perfectCompleteness toyCommitment _ toyCheck toyRelation
    (fun _ _ h c => congrArg (c.val * ·) h.1) (fun _ _ h => h.2) world

end Interactive.CommittedScalarTests
