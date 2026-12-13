/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Whir.FoldingRound.Scalar
import ArkLib.ProofSystem.Whir.Security
import Mathlib.Algebra.Field.ZMod

/-!
# Tests of the WHIR security statements

Checks of `ArkLib.ProofSystem.Whir.Security` over `ZMod 17`.

* **The candidate list.** `candidates` is a computable filter. On a six-point domain with the
  encoding of lines `m 0 + m 1 * x`, a word that follows one line on three points and another line
  on the other three has the two lines as candidates at threshold `3`, only the first line at
  threshold `4`, and none at threshold `6`.
* **An out-of-domain sample that separates.** The two lines meet at one point of the field. At any
  other challenge the answers differ, and no two candidates collide (`oodCollision`). The answers
  of the first line leave only that line among the candidates, so `MultiCandidate` fails.
* **An out-of-domain sample that collides.** At the point where the lines meet, both give the same
  answer, so both lines satisfy the claims of the answer, `MultiCandidate` holds, and
  `oodCollision_of_multiCandidate` gives the collision.
* **The row lift.** The scalar fold has `growth = 0`, so it satisfies `RowLiftCompat` at every
  level (`RowLiftCompat.of_growth_zero`).
* **The statements.** The lemma `oodCollision_of_multiCandidate` and the degree lemma
  `rowsSupportLT_two_pow` apply at these fixtures. `#print axioms` of every theorem of the module
  is guarded. A theorem whose proof is open lists `sorryAx`.

## References

* `ArkLib.ProofSystem.Whir.Security`: the statements under test.
-/

namespace WhirSecurityTest

open Whir Interactive

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The test field. -/
abbrev F17 := ZMod 17

/-- A six-point domain `{1, …, 6}`. -/
def dom17 : Fin 6 ↪ F17 := ⟨fun i => (i.val : F17) + 1, by decide⟩

/-- The monomial encoding of messages of length `2 ^ 1`: the line `m 0 + m 1 * x`. -/
def E1 : ProductEncoding F17 1 (Fin 6) := ProductEncoding.monomial dom17 1

/-- The message of the line `a + b * x`. -/
def line (a b : F17) : Fin (2 ^ (0 + 1)) → F17 := ![a, b]

/-- A word with one row. It follows the line `1 + 2 * x` at the first three positions and the line
`3 + 5 * x` at the other three. The two lines meet at the position with field value `5`. -/
def w : Fin 6 → Fin (2 ^ 0) → F17 := fun x _ =>
  if x.val < 3 then 1 + 2 * dom17 x else 3 + 5 * dom17 x

/-! ## The candidate list -/

example : candidates E1.toEvaluableCode 0 3 w = {line 1 2, line 3 5} := by decide

example : candidates E1.toEvaluableCode 0 4 w = {line 1 2} := by decide

example : candidates E1.toEvaluableCode 0 6 w = ∅ := by decide

example : (candidates E1.toEvaluableCode 0 3 w).card = 2 := by decide

/-! ## Out-of-domain samples -/

/-- The univariate out-of-domain sample of the monomial encoding: the answer at `y` is the value of
the line at `y`. -/
def P1 : OutOfDomainSample F17 1 F17 Unit := OutOfDomainSample.monomial dom17 1

/-- At the challenge `4` the two lines give different answers, so the challenge separates them. -/
example : oodAnswer P1 [()] 4 (line 1 2) ≠ oodAnswer P1 [()] 4 (line 3 5) := by decide

/-- At the challenge `5`, where the lines meet, the answers agree. -/
example : oodAnswer P1 [()] 5 (line 1 2) = oodAnswer P1 [()] 5 (line 3 5) := by decide

/-- The challenge `4` is not a collision for the two candidates. -/
example : ¬ oodCollision (k := 0) (c := 1) P1 (candidates E1.toEvaluableCode 0 3 w) 4 := by
  unfold oodCollision AgreeOnWeights
  decide

/-- The challenge `5` is a collision for the two candidates. -/
example : oodCollision (k := 0) (c := 1) P1 (candidates E1.toEvaluableCode 0 3 w) 5 := by
  unfold oodCollision AgreeOnWeights
  decide

/-- The single answer index covers the sample. -/
theorem covers_unit : CoversIdx [()] := fun _ => by simp

/-- The word of the fixture, read from any oracle data. -/
abbrev wordOf {B : OracleBundle} (_ : List (LinearClaim F17 (0 + 1)) × B.Data) :
    Fin 6 → Fin (2 ^ 0) → F17 := w

/-- The first line is a candidate at threshold `3`. -/
theorem line12_mem : line 1 2 ∈ candidates E1.toEvaluableCode 0 3 w := by decide

/-- The second line is a candidate at threshold `3`. -/
theorem line35_mem : line 3 5 ∈ candidates E1.toEvaluableCode 0 3 w := by decide

/-- At the challenge `5`, the first line satisfies the claims of its own answer. -/
theorem line12_holds_five :
    AllHold (oodClaims P1 [()] 5 (oodAnswer P1 [()] 5 (line 1 2))) (line 1 2) := by
  unfold AllHold oodClaims
  decide

/-- At the challenge `5`, the second line satisfies the claims of the first line's answer. -/
theorem line35_holds_five :
    AllHold (oodClaims P1 [()] 5 (oodAnswer P1 [()] 5 (line 1 2))) (line 3 5) := by
  unfold AllHold oodClaims
  decide

/-- At the colliding challenge `5`, both lines satisfy the claims of the answer of the first line,
so two distinct candidates satisfy the claims, and `MultiCandidate` holds. -/
theorem multiCandidate_at_five {B : OracleBundle} (o : B.Data) :
    MultiCandidate E1.toEvaluableCode 0 3 wordOf (fun y => y.1)
      ([] ++ oodClaims P1 [()] 5 (oodAnswer P1 [()] 5 (line 1 2)), o) :=
  ⟨line 1 2, line 3 5, by decide, ⟨line12_mem, line12_holds_five⟩,
    ⟨line35_mem, line35_holds_five⟩⟩

/-- `MultiCandidate` after the step gives the collision at `5`, by
`oodCollision_of_multiCandidate`. -/
example {B : OracleBundle} (o : B.Data) :
    oodCollision (k := 0) (c := 1) P1 (candidates E1.toEvaluableCode 0 3 w) 5 :=
  oodCollision_of_multiCandidate (k := 0) (c := 1) (B := B) P1 [()] covers_unit
    E1.toEvaluableCode 3 (fun _ => w) [] o 5 (oodAnswer P1 [()] 5 (line 1 2))
    (multiCandidate_at_five o)

/-- At the separating challenge `4`, the first line is the only candidate that satisfies the claims
of its own answer. -/
theorem filter_at_four : ((candidates E1.toEvaluableCode 0 3 w).filter fun m =>
    AllHold (oodClaims P1 [()] 4 (oodAnswer P1 [()] 4 (line 1 2))) m) = {line 1 2} := by
  unfold AllHold oodClaims
  decide

/-- At the separating challenge `4`, two distinct candidates cannot both satisfy the claims of the
answer of the first line, so `MultiCandidate` fails. -/
theorem not_multiCandidate_at_four {B : OracleBundle} (o : B.Data) :
    ¬ MultiCandidate E1.toEvaluableCode 0 3 wordOf (fun y => y.1)
      ([] ++ oodClaims P1 [()] 4 (oodAnswer P1 [()] 4 (line 1 2)), o) := by
  rintro ⟨m₁, m₂, hne, h₁, h₂⟩
  have key : ∀ m, CandidateRel E1.toEvaluableCode 0 3 wordOf (fun y => y.1)
      ([] ++ oodClaims P1 [()] 4 (oodAnswer P1 [()] 4 (line 1 2)), o) m → m = line 1 2 := by
    intro m hm
    have hmem : m ∈ (candidates E1.toEvaluableCode 0 3 w).filter fun m =>
        AllHold (oodClaims P1 [()] 4 (oodAnswer P1 [()] 4 (line 1 2))) m :=
      Finset.mem_filter.mpr ⟨hm.1, hm.2⟩
    rw [filter_at_four] at hmem
    simpa using hmem
  exact hne ((key m₁ h₁).trans (key m₂ h₂).symm)

/-- Every message has rows below `2 ^ c`, so with `d + 1 = 2 ^ c` the degree hypothesis of the
folding round is no restriction on the message. -/
example (m : Fin (2 ^ (3 + 2)) → F17) : RowsSupportLT 3 (2 ^ 2) m := rowsSupportLT_two_pow 3 m

/-- The scalar fold has no growth. -/
example : (FoldingRound.scalar F17 (Fin 6) 1).growth = 0 := rfl

/-- The scalar fold satisfies the row-lift compatibility of the fold round at every level, from
its completeness and `growth = 0`. -/
theorem scalar_rowLiftCompat (j d : ℕ) : (FoldingRound.scalar F17 (Fin 6) 1).RowLiftCompat E1 j d :=
  FoldingRound.RowLiftCompat.of_growth_zero (FoldingRound.scalar_complete E1 j) rfl

/-! ## Axioms -/

/-- info: 'Whir.lowPart_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Whir.lowPart_append

/-- info: 'Whir.highPart_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Whir.highPart_append

/-- info: 'Whir.append_lowPart_highPart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Whir.append_lowPart_highPart

/-- info: 'Whir.commitKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.commitKnowledgeStateFunction_extractAlong

/-- info: 'Whir.commit_rbrKnowledgeSoundness' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.commit_rbrKnowledgeSoundness

/-- info: 'Whir.commitOverflowKnowledgeStateFunction_extractAlong' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Whir.commitOverflowKnowledgeStateFunction_extractAlong

/-- info: 'Whir.commitOverflowKnowledgeStateFunction_extractAlong_honest' depends on axioms:
[propext,
 sorryAx,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Whir.commitOverflowKnowledgeStateFunction_extractAlong_honest

/-- info: 'Whir.commitOverflow_rbrKnowledgeSoundness' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.commitOverflow_rbrKnowledgeSoundness

/-- info: 'Whir.mem_candidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.mem_candidates

/-- info: 'Whir.EvaluableCode.interleavedWord_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.EvaluableCode.interleavedWord_injective

/-- info: 'Whir.image_candidates_eq_interleavedAgreementList' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.image_candidates_eq_interleavedAgreementList

/-- info: 'Whir.card_candidates_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.card_candidates_eq

/-- info: 'Whir.card_candidates_le_johnson' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.card_candidates_le_johnson

/-- info: 'Whir.card_candidates_le_johnson_productEncoding' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.card_candidates_le_johnson_productEncoding

/-- info: 'Whir.MultiCandidate.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.MultiCandidate.mono

/-- info: 'Whir.oodCollision_of_multiCandidate' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodCollision_of_multiCandidate

/-- info: 'Whir.oodBlockCollision_of_multiCandidate' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodBlockCollision_of_multiCandidate

/-- info: 'Whir.oodStep_knowledgeTerminal' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodStep_knowledgeTerminal

/-- info: 'Whir.oodStepKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodStepKnowledgeStateFunction_extractAlong

/-- info: 'Whir.prob_oodStepBad_le' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.prob_oodStepBad_le

/-- info: 'Whir.oodStepKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodStepKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.oodStep_rbrKnowledgeSoundness' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodStep_rbrKnowledgeSoundness

/-- info: 'Whir.oodStepOut_rbrKnowledgeSoundness' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodStepOut_rbrKnowledgeSoundness

/-- info: 'Whir.oodBlock_knowledgeTerminal' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodBlock_knowledgeTerminal

/-- info: 'Whir.oodBlockKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodBlockKnowledgeStateFunction_extractAlong

/-- info: 'Whir.prob_oodBlockBad_le' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.prob_oodBlockBad_le

/-- info: 'Whir.oodBlockKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodBlockKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.oodBlock_rbrKnowledgeSoundness' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodBlock_rbrKnowledgeSoundness

/-- info: 'Whir.oodSeq_rbrKnowledgeSoundness' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodSeq_rbrKnowledgeSoundness

/-- info: 'Whir.rowsSupportLT_two_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Whir.rowsSupportLT_two_pow

/-- info: 'Whir.FoldingRound.McaBoundAt.of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.FoldingRound.McaBoundAt.of_subsingleton

/-- info: 'Whir.foldRound_knowledgeTerminal' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.foldRound_knowledgeTerminal

/-- info: 'Whir.foldRoundKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.foldRoundKnowledgeStateFunction_extractAlong

/-- info: 'Whir.prob_foldRoundBad_le' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.prob_foldRoundBad_le

/-- info: 'Whir.foldRoundKnowledgeStateFunction_locallyBounded' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Whir.foldRoundKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.foldRound_rbrKnowledgeSoundness' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.foldRound_rbrKnowledgeSoundness

/-- info: 'Whir.foldLoop_rbrKnowledgeSoundness' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.foldLoop_rbrKnowledgeSoundness

/-- info: 'Interactive.Choreo.badEventsKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, sorryAx, Quot.sound] -/
#guard_msgs in
#print axioms Interactive.Choreo.badEventsKnowledgeStateFunction_extractAlong

/-- info: 'WhirSecurityTest.covers_unit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WhirSecurityTest.covers_unit

/-- info: 'WhirSecurityTest.line12_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WhirSecurityTest.line12_mem

/-- info: 'WhirSecurityTest.line35_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WhirSecurityTest.line35_mem

/-- info: 'WhirSecurityTest.line12_holds_five' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WhirSecurityTest.line12_holds_five

/-- info: 'WhirSecurityTest.line35_holds_five' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WhirSecurityTest.line35_holds_five

/-- info: 'WhirSecurityTest.multiCandidate_at_five' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WhirSecurityTest.multiCandidate_at_five

/-- info: 'WhirSecurityTest.filter_at_four' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WhirSecurityTest.filter_at_four

/-- info: 'WhirSecurityTest.not_multiCandidate_at_four' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WhirSecurityTest.not_multiCandidate_at_four

/-- info: 'Whir.FoldingRound.RowLiftCompat.of_growth_zero' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.FoldingRound.RowLiftCompat.of_growth_zero

/-- info: 'WhirSecurityTest.scalar_rowLiftCompat' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WhirSecurityTest.scalar_rowLiftCompat

end WhirSecurityTest
