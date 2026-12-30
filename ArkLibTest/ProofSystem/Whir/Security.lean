/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.EpsCa
import ArkLib.ProofSystem.Whir.FoldingRound.Affine
import ArkLib.ProofSystem.Whir.FoldingRound.Scalar
import ArkLib.ProofSystem.Whir.Security
import Mathlib.Algebra.Field.ZMod

/-!
# Tests of the WHIR security statements

Checks of `ArkLib.ProofSystem.Whir.Security` over `ZMod 17` and `ZMod 3`.

* **The candidate list.** `candidates` is a computable filter. On a six-point domain with the
  encoding of lines `m 0 + m 1 * x`, a word that follows one line on three points and another line
  on the other three has the two lines as candidates at threshold `3`, only the first line at
  threshold `4`, and none at threshold `6`. The Johnson bound at threshold `4` gives at most
  six candidates, using that two distinct lines agree on at most one point. The unique-decoding
  certificate at threshold `4` gives at most one candidate.
* **An out-of-domain sample that separates.** The two lines meet at one point of the field. At any
  other challenge the answers differ, and no two candidates collide (`oodCollision`). The answers
  of the first line leave only that line among the candidates, so `MultiCandidate` fails.
  Even that line fails `oodOutRel` when `keep` is false.
* **An out-of-domain sample that collides.** At the point where the lines meet, both give the same
  answer, so both lines satisfy the claims of the answer, `MultiCandidate` holds, and
  `oodCollision_of_multiCandidate` gives the collision.
* **The row lift.** The scalar fold has `growth = 0`, so it satisfies `RowLiftCompat` at every
  level (`RowLiftCompat.of_growth_zero`).
* **The executable fold extractor.** `foldRoundExtract` runs over `ZMod 3`. It returns the unique
  candidate that folds to the target, returns `0` when no candidate does, and takes the threshold
  `A - R.loss` of a fold with positive loss. `foldRoundKnowledgeStateFunction` compiles without
  `noncomputable`. Over `ZMod 17` the affine test corrupts a column without changing its fold,
  and the scalar test recovers eight coefficients in a nonmonomial basis.
* **The folding loop.** A single scalar round on a one-point domain tests knowledge soundness,
  the error at each challenge node, and extraction along the zero transcript.
* **Six-point folds.** The scalar round has total error `8 / 17 < 1`. An affine round
  lifts a threshold of five to four. Both use the same unique-decoding certificate.
* **Sequences and blocks of samples.** The error of a two-step sequence is the sample error at the
  first challenge and `0` at the second. A block of two samples has the error `1 / 289`.
  The block collides only when both challenges are `5`.
* **Plain commit.** The stage preserves a Boolean witness independently of the new oracle word.
* **A unique candidate.** At threshold `4` with no claims, the first line is the unique candidate
  (`UniqueCandidateRel`), and a sequence of no steps is knowledge sound for it
  (`oodSeq_rbrKnowledgeSoundness_unique` at `s = 0`). The named state functions of the unique
  candidate compile without `noncomputable`, and the extractor of the sequence of no steps returns
  its witness.
* **The overflow read-back.** The extractor of `commitOverflow` returns the low entries followed by
  the high entries, whatever the oracle word holds.
* **The statements.** The lemma `oodCollision_of_multiCandidate` and the degree lemma
  `rowsSupportLT_two_pow` apply at these fixtures. `#print axioms` of every theorem of the module
  is guarded.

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

/-- The sequence and the block start with two candidates. -/
private theorem card_at_three : (candidates E1.toEvaluableCode 0 3 w).card = 2 := by decide

/-- At threshold four the Johnson bound applies with equality in the threshold hypothesis. The
product encoding discharges the bound `1` on the agreement of two distinct lines. -/
example : (candidates E1.toEvaluableCode 0 4 w).card ≤ 6 := by
  have hsqrt : Real.sqrt ((1 / 2 : ℝ) ^ 2) = 1 / 2 := Real.sqrt_sq (by norm_num)
  have h := E1.card_candidates_le_johnson (by decide) 0 4 (r := (1 / 2) ^ 2) (η := 1 / 6)
    (by norm_num) (by norm_num) (by norm_num) (by rw [hsqrt]; norm_num) w
  rw [hsqrt] at h
  norm_num at h
  exact_mod_cast h

/-- Two distinct lines agree on at most one point. -/
example : Code.agree (E1.toEvaluableCode.enc (line 1 2)) (E1.toEvaluableCode.enc (line 3 5)) ≤ 1 :=
  E1.agree_le ⟨_, rfl⟩ ⟨_, rfl⟩ (by decide)

/-- At threshold four on six points, the unique-decoding certificate for lines holds, since
`6 + 1 < 2 * 4`, and it bounds the list by one. -/
example : (candidates E1.toEvaluableCode 0 4 w).card ≤ 1 :=
  ListBoundCert.card_candidates_le E1 (by decide) (.unique (by decide) (by decide) le_rfl) 0 w

/-- At threshold three the unique-decoding condition `6 + 1 < 2 * 3` fails, and the list has two
candidates. -/
example : ¬ (6 + 1 < 2 * 3) ∧ (candidates E1.toEvaluableCode 0 3 w).card = 2 :=
  ⟨by decide, card_at_three⟩

/-- A certificate places its threshold above the degree and at most the domain size. -/
example : 1 < 4 ∧ 4 ≤ 6 :=
  have h : ListBoundCert 6 1 4 1 := .unique (by decide) (by decide) le_rfl
  ⟨h.lt (by decide), h.le⟩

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
  have key : ∀ m, (([] ++ oodClaims P1 [()] 4 (oodAnswer P1 [()] 4 (line 1 2)), o), m) ∈
      CandidateRel E1.toEvaluableCode 0 3 wordOf (fun y => y.1) → m = line 1 2 := by
    intro m hm
    have hmem : m ∈ (candidates E1.toEvaluableCode 0 3 w).filter fun m =>
        AllHold (oodClaims P1 [()] 4 (oodAnswer P1 [()] 4 (line 1 2))) m :=
      Finset.mem_filter.mpr ⟨hm.1, hm.2⟩
    rw [filter_at_four] at hmem
    simpa using hmem
  exact hne ((key m₁ h₁).trans (key m₂ h₂).symm)

/-- At `5`, two candidates survive, so the output relation holds even when `keep` is false. -/
example : ((oodClaims P1 [()] 5 (oodAnswer P1 [()] 5 (line 1 2)), ()), line 0 0) ∈
    oodOutRel (B := OracleBundle.empty) E1.toEvaluableCode 0 3 (fun _ => w) (fun _ _ => False) :=
  Or.inr (multiCandidate_at_five (B := OracleBundle.empty) ())

/-- At `4`, only one candidate survives, so the output relation fails when `keep` is false. -/
example : ((oodClaims P1 [()] 4 (oodAnswer P1 [()] 4 (line 1 2)), ()), line 0 0) ∉
    oodOutRel (B := OracleBundle.empty) E1.toEvaluableCode 0 3 (fun _ => w) (fun _ _ => False) := by
  rintro (⟨_, hkeep⟩ | hmulti)
  · exact hkeep
  · exact not_multiCandidate_at_four (B := OracleBundle.empty) () hmulti

/-- At `4`, even the surviving line fails the output relation when `keep` is false. -/
example : ((oodClaims P1 [()] 4 (oodAnswer P1 [()] 4 (line 1 2)), ()), line 1 2) ∉
    oodOutRel (B := OracleBundle.empty) E1.toEvaluableCode 0 3 (fun _ => w) (fun _ _ => False) := by
  rintro (⟨_, hkeep⟩ | hmulti)
  · exact hkeep
  · exact not_multiCandidate_at_four (B := OracleBundle.empty) () hmulti

/-- Every message has rows below `2 ^ c`, so with `d + 1 = 2 ^ c` the degree hypothesis of the
folding round is no restriction on the message. -/
example (m : Fin (2 ^ (3 + 2)) → F17) : RowsSupportLT 3 (2 ^ 2) m := rowsSupportLT_two_pow 3 m

/-- The scalar fold has no growth. -/
example : (FoldingRound.scalar F17 (Fin 6) 1).growth = 0 := rfl

/-- The scalar fold satisfies the row-lift compatibility of the fold round at every level, from
its completeness and `growth = 0`. -/
theorem scalar_rowLiftCompat (j d : ℕ) : (FoldingRound.scalar F17 (Fin 6) 1).RowLiftCompat E1 j d :=
  FoldingRound.RowLiftCompat.of_growth_zero (FoldingRound.scalar_complete E1 j) rfl

/-! ## The executable extractor of a folding round -/

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The field of the fold fixtures. -/
abbrev F3 := ZMod 3

/-- A three-point domain `{0, 1, 2}`. -/
def dom3 : Fin 3 ↪ F3 := ⟨fun i => (i.val : F3), by decide⟩

/-- The monomial encoding of lines over `ZMod 3`. -/
def E3 : ProductEncoding F3 1 (Fin 3) := ProductEncoding.monomial dom3 1

/-- The scalar fold over `ZMod 3`. -/
def R3 : FoldingRound F3 (Fin 3) 1 := FoldingRound.scalar F3 (Fin 3) 1

/-- The scalar fold with the agreement loss set to one, to tell the two thresholds apart. -/
def R3loss : FoldingRound F3 (Fin 3) 1 := { R3 with loss := 1 }

/-- The input statement of a fold of the fixtures: the zero claim and no history. -/
def x3 (R : FoldingRound F3 (Fin 3) 1) : FoldStmt R (0 + 1 + 1) × OracleBundle.empty.Data :=
  (⟨⟨0, 0⟩, []⟩, ())

/-- The transcript of one fold with the supplied challenge `r`. -/
def tr3 (R : FoldingRound F3 (Fin 3) 1) (pre : R.PreChal) (msg : R.Msg) (r : R.Chal) :
    OracleTranscript (foldRoundSpec R) :=
  ⟨pre, ⟨msg, ⟨r, ⟨⟩⟩⟩⟩

/-- The challenge `2` of the scalar fold. -/
def r3 : R3.Chal := (2 : F3)

/-- The challenge `2` of the scalar fold with loss. -/
def r3loss : R3loss.Chal := (2 : F3)

/-- The pre-challenge of the scalar fold, which carries no data. -/
def pre3 : R3.PreChal := PUnit.unit

/-- The pre-challenge of the scalar fold with loss. -/
def pre3loss : R3loss.PreChal := PUnit.unit

/-- A round message of the scalar fold, which the extractor does not read. -/
def msg3 : R3.Msg := ((0 : F3), (0 : F3))

/-- A round message of the scalar fold with loss. -/
def msg3loss : R3loss.Msg := ((0 : F3), (0 : F3))

/-- The message whose rows encode the lines `1` and `2 + x`. -/
def m3 : Fin (2 ^ (0 + 1 + 1)) → F3 := ![1, 2, 0, 1]

/-- The exact word of `m3`, with two rows. -/
def f3 : Fin 3 → Fin (2 ^ (0 + 1)) → F3 := E3.toEvaluableCode.interleavedWord 1 m3

/-- The same word with the first row changed at the first position, so that only two of the three
columns agree with `m3`. -/
def f3' : Fin 3 → Fin (2 ^ (0 + 1)) → F3 :=
  fun x u => if x = 0 ∧ u = 0 then f3 x u + 1 else f3 x u

/-- The fold of `m3` with the challenge `r3`. -/
def w3 : Fin (2 ^ (0 + 1)) → F3 := R3.foldMessage pre3 r3 (castMsg (Nat.add_right_comm 0 1 1) m3)

/-- The extractor of the fixtures: round `0`, threshold `A`, the word `f`, and the target `w`. -/
def ext3 (R : FoldingRound F3 (Fin 3) 1) (pre : R.PreChal) (msg : R.Msg) (r : R.Chal) (A : ℕ)
    (f : Fin 3 → Fin (2 ^ (0 + 1)) → F3) (w : Fin (2 ^ (0 + 1)) → F3) :
    Fin (2 ^ (0 + 1 + 1)) → F3 :=
  foldRoundExtract R E3 0 A (fun _ => f) (x3 R) (tr3 R pre msg r) w

/-- The state function of a folding round compiles without `noncomputable`: its extractor searches
a list. -/
def foldRoundKnowledgeStateFunction_computable := @Whir.foldRoundKnowledgeStateFunction

-- The message `m3` is the only candidate at threshold `3`, so the search finds it.
/-- info: true -/
#guard_msgs in
#eval ext3 R3 pre3 msg3 r3 3 f3 w3 == m3

-- The extractor is not the zero message here.
/-- info: true -/
#guard_msgs in
#eval ext3 R3 pre3 msg3 r3 3 f3 w3 != 0

-- A target that no candidate folds to makes the search fail, so the extractor returns zero.
/-- info: true -/
#guard_msgs in
#eval ext3 R3 pre3 msg3 r3 3 f3 (fun u => w3 u + 1) == 0

-- With loss `0` and the word `f3'`, no message agrees on all three columns, so the search fails.
/-- info: true -/
#guard_msgs in
#eval ext3 R3 pre3 msg3 r3 3 f3' w3 == 0

-- With loss `1` the search runs at threshold `3 - 1 = 2`, and it finds a message that folds to
-- `w3`.
/-- info: true -/
#guard_msgs in
#eval ext3 R3loss pre3loss msg3loss r3loss 3 f3' w3 != 0

-- The loss shifts the threshold: the same search at threshold `2` with no loss gives the same
-- message.
/-- info: true -/
#guard_msgs in
#eval ext3 R3loss pre3loss msg3loss r3loss 3 f3' w3 ==
  ext3 R3 pre3 msg3 r3 2 f3' w3

-- The message that the search returns is a candidate at threshold `2` and folds to `w3`.
/-- info: true -/
#guard_msgs in
#eval decide (ext3 R3loss pre3loss msg3loss r3loss 3 f3' w3 ∈
    candidates E3.toEvaluableCode 1 2 f3' ∧
  R3loss.foldMessage pre3loss r3loss (castMsg (Nat.add_right_comm 0 1 1)
    (ext3 R3loss pre3loss msg3loss r3loss 3 f3' w3)) = w3)

-- An empty candidate list forces the fallback for every target, even a genuine fold.
example : ext3 R3 pre3 msg3 r3 3 f3' w3 = 0 := by
  apply foldRoundExtract_eq_zero
  have he : candidates E3.toEvaluableCode 1 3 f3' = ∅ := by decide
  change ¬ ∃ m ∈ candidates E3.toEvaluableCode 1 3 f3', _
  rw [he]
  simp

/-! ## Decoding over a larger field -/

namespace Decode

private abbrev R := FoldingRound.affine F17 (Fin 6) 1 (MulX.monomial F17 1)
private def m : Fin (2 ^ (0 + 1 + 1)) → F17 := ![1, 2, 0, 3]
private def ch : R.Chal := ((3 : F17), (2 : F17))
private def w := R.foldMessage (j := 0) PUnit.unit ch m

-- At z = 1 the multiplier is 3 + 2z = 5. Adding (1, -5) preserves the folded value.
private def f (x : Fin 6) : Fin (2 ^ (0 + 1)) → F17 :=
  E1.toEvaluableCode.interleavedWord 1 m x + if x = 0 then ![1, -5] else 0

/-- info: true -/
#guard_msgs in
#eval
  let S := agreeSet R E1 0 PUnit.unit ch f w
  S.sort (· ≤ ·) == [0, 1, 2, 3, 4, 5] &&
    (S.filter fun x => E1.toEvaluableCode.interleavedWord 1 m x ≠ f x) == {0}

-- The first two trials retain the corrupted position. Only the third recovers the witness.
/-- info: true -/
#guard_msgs in
#eval
  let trials := decodeTrials R E1 0 PUnit.unit ch f w
  trials.length == 3 && (trials.take 2).all (· != m) && trials.getLast? == some m

/-- info: true -/
#guard_msgs in
#eval foldRoundExtract (B := OracleBundle.empty) R E1 0 6 (fun _ => f)
  (⟨⟨0, 0⟩, []⟩, ()) ⟨PUnit.unit, (⟨0, 0, 0, 0⟩ : AffineMsg F17), ch, ⟨⟩⟩ w == m

private abbrev scalar := FoldingRound.scalar F17 (Fin 6) 2
private def E := ProductEncoding.powMultilinear dom17 2
private def large : Fin (2 ^ (0 + 1 + 2)) → F17 := ![1, 5, 2, 6, 3, 7, 4, 8]

-- A full message enumeration would contain 17 ^ 8 entries. One trial suffices.
/-- info: true -/
#guard_msgs in
#eval
  let word := E.toEvaluableCode.interleavedWord 1 large
  let target := scalar.foldMessage (j := 0) PUnit.unit (4 : F17) large
  (decodeTrials scalar E 0 PUnit.unit (4 : F17) word target).length == 1 &&
    foldRoundExtract (B := OracleBundle.empty) scalar E 0 6 (fun _ => word)
      (⟨⟨0, 0⟩, []⟩, ()) ⟨PUnit.unit, ((0 : F17), (0 : F17)), (4 : F17), ⟨⟩⟩ target == large

end Decode

/-! ## One scalar round on a one-point domain -/

namespace OnePoint

open Interactive.Choreo

/-- The scalar fold of two constant rows over `ZMod 3`. -/
private abbrev R := FoldingRound.scalar F3 (Fin 1) 0

local instance : SampleableType R.PreChal := inferInstanceAs (SampleableType PUnit.{1})
local instance : SampleableType R.Chal := inferInstanceAs (SampleableType F3)
local instance : Subsingleton R.PreChal := inferInstanceAs (Subsingleton PUnit.{1})

/-- The encoding evaluates each constant at zero. -/
private def E : ProductEncoding F3 0 (Fin 1) :=
  ProductEncoding.monomial ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩ 0

/-- Every column at every level is zero. -/
private def word (j : ℕ) (_ : FoldStmt R (j + 0) × OracleBundle.empty.Data) :
    Fin 1 → Fin (2 ^ j) → F3 := 0

/-- A scalar fold of zero columns gives zero columns for every challenge. -/
private theorem word_compat (j : ℕ) : FoldWordCompat R E j (word (j + 1)) (word j) := by
  intro _ _ _ _ ch _
  change F3 at ch
  change (0 : Fin (2 ^ j) → F3) = partialEvalLow ch 0
  funext u
  simp [partialEvalLow]

/-- Folding the recovered constant rows agrees with folding their evaluations. -/
private theorem row_compat (j : ℕ) : R.RowLiftCompat E j 0 :=
  FoldingRound.RowLiftCompat.of_growth_zero (FoldingRound.scalar_complete E j) rfl

/-- The scalar agreement errors, with no cutoff. -/
private noncomputable def errs : StageErrors where
  foldErr j := interleavedScalarMcaError E.dom (2 ^ j) 0 1 0
  missErr := 0

/-- One scalar round is knowledge sound at threshold one with a singleton candidate list. -/
example :
    (oracleVerifier (foldLoop (B := OracleBundle.empty) R 1)).rbrKnowledgeSoundness
      (foldRel R E 1 1 (word 1))
      (foldLoopOutRel R E 1 (word 0))
      (splitLoopError R 1 errs fun _ => 1) := by
  have hsec := FoldingRound.scalar_securityProperties E
  refine foldLoop_rbrKnowledgeSoundness (B := OracleBundle.empty) R E hsec 0 rfl (by decide)
    1 (fun _ => 1) (fun _ => rfl) word (fun j => row_compat j) (fun j => word_compat j)
    (fun _ => by decide) errs (fun _ => 1)
    (fun j => FoldingRound.McaBoundAt.of_subsingleton R (hsec.mca j 0 1)) ?_
  intro j _
  fin_cases j
  exact (show (candidates E.toEvaluableCode 1 1 0).card = 1 by decide).le

/-- Without a cutoff the pre-challenge has zero error. -/
example : splitLoopError R 1 errs (fun _ => 1) ⟨.inl ⟨⟩, rfl⟩ = 0 := rfl

/-- The challenge after the prover's message carries the agreement and claim errors. -/
example (msg : R.Msg) : splitLoopError R 1 errs (fun _ => 1)
    ⟨.inr ⟨⟨⟩, .inr ⟨msg, .inl ⟨⟩⟩⟩, rfl⟩ =
      foldChalError R (interleavedScalarMcaError E.dom (2 ^ 0) 0 1 0) 1 := rfl

-- On the zero transcript the loop extracts the zero input message from the zero witness.
/-- info: true -/
#guard_msgs in
#eval (foldLoopKnowledgeStateFunction (B := OracleBundle.empty) R E 0 rfl (by decide) 1
  (fun _ => 1) (fun _ => rfl) word (fun _ _ => False) (fun j => row_compat j)
  (fun j => (FoldingRound.scalar_securityProperties E).nonExceptionalWitnessLift j 0 1)
  (fun j => word_compat j) (fun _ => by decide)).extractAlong (⟨⟨0, 0⟩, []⟩, ())
    ⟨PUnit.unit, ((0 : F3), (0 : F3)), (0 : F3), ⟨⟩⟩ 0 == some 0

end OnePoint

/-! ## Cutoff boundaries -/

open scoped ENNReal in
-- Equality belongs to the unmarked side. A larger conditional error is marked.
example (δ r : ℝ≥0∞) (h : δ < r) :
    let e : StageErrors := { foldErr := fun _ => 0, missErr := 0, cutoff := fun _ => some δ }
    ¬ e.mark 0 δ ∧ e.mark 0 r :=
  ⟨lt_irrefl δ, h⟩

-- Zero is not a valid cutoff for a joint certificate, even with a zero error estimate.
example :
    let e : StageErrors := { foldErr := fun _ => 0, missErr := 0, cutoff := fun _ => some 0 }
    ¬ (FoldingRound.scalar F17 (Fin 6) 1).McaEstimate dom17 0 1 4 e :=
  fun h => (lt_irrefl _) h.1

/-! ## Scalar and affine rounds on the six-point domain -/

namespace SixPoint

open scoped ENNReal NNReal

private theorem cert : ListBoundCert (Fintype.card (Fin 6)) (2 ^ 1 - 1) 4 1 :=
  .unique (by decide) (by decide) le_rfl

private abbrev S := FoldingRound.scalar F17 (Fin 6) 1
private abbrev A := FoldingRound.affine F17 (Fin 6) 1 (MulX.monomial F17 1)

local instance : SampleableType S.PreChal := inferInstanceAs (SampleableType PUnit.{1})
local instance : SampleableType S.Chal := inferInstanceAs (SampleableType F17)
local instance : Subsingleton S.PreChal := inferInstanceAs (Subsingleton PUnit.{1})
local instance : SampleableType A.PreChal := inferInstanceAs (SampleableType PUnit.{1})
local instance : SampleableType A.Chal := inferInstanceAs (SampleableType (F17 × F17))
local instance : Subsingleton A.PreChal := inferInstanceAs (Subsingleton PUnit.{1})

private noncomputable def errs : StageErrors where
  foldErr _ := 6 / 17
  missErr := 0

-- The unique-decoding radius is one third. The corresponding threshold is four columns.
private theorem scalar_bound : S.McaEstimate E1.dom 0 1 4 errs := by
  refine FoldingRound.McaBoundAt.of_subsingleton S
    ((FoldingRound.scalar_mcaBound_scalarMcaError E1.dom 0 1 4).mono _ ?_)
  let δ : ℝ≥0 := 1 / 3
  have hδ : δ ≤ Code.relativeUniqueDecodingRadius (ι := Fin 6) (F := F17)
      (C := ReedSolomon.code E1.dom 2) := by
    rw [ReedSolomon.relativeUniqueDecodingRadius_RS_eq (by decide)]
    norm_num [δ]
    rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_div,
      NNReal.coe_sub (div_le_one_of_le₀ (by norm_num : (1 : ℝ≥0) ≤ 3) (by norm_num))]
    norm_num
  rw [ReedSolomon.scalarMcaError_zero_eq_mcaError E1.dom 1 4 (δ : ℝ) (by norm_num [δ])]
  refine (ProximityGap.rs_mcaError_le_of_le_relUDR (by norm_num [δ]) hδ).trans_eq ?_
  simp [errs, F17, ZMod.card]

private theorem scalar_word : FoldWordCompat (B := OracleBundle.empty) S E1 0
    (fun _ => 0) (fun _ => 0) := by
  intro _ _ _ _ ch _
  change F17 at ch
  change (0 : Fin (2 ^ 0) → F17) = partialEvalLow ch 0
  funext u
  simp [partialEvalLow]

example := foldRound_rbrKnowledgeSoundness (B := OracleBundle.empty) S E1 0 1 4
  (fun _ => 0) (fun _ => 0) (e := errs) (FoldingRound.scalar_securityProperties E1)
  rfl (by decide) (scalar_rowLiftCompat 0 1) scalar_bound scalar_word (by decide) (fun _ => 1)
  (fun _ => cert.card_candidates_le E1 (by decide) 1 0)

-- The pre-challenge costs zero and the claim check adds two more field elements to the bound.
example : splitRoundSum S errs (fun _ => 1) 0 = 8 / 17 ∧ (8 / 17 : ℝ≥0∞) < 1 := by
  change (0 : ℝ≥0∞) + (6 / 17 + 1 * ↑(2 : ℕ) / Fintype.card F17) = 8 / 17 ∧ _
  rw [ZMod.card]
  norm_num [← ENNReal.add_div]
  rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num

example (x : FoldStmt S (0 + 1 + 1) × OracleBundle.empty.Data)
    (tr : OracleTranscript (foldRoundSpec S)) :=
  foldRoundKnowledgeStateFunction_extractAlong (B := OracleBundle.empty) S E1 0 1 4
    (fun _ => 0) (fun _ => 0) errs.mark rfl (by decide) (scalar_rowLiftCompat 0 1)
    (FoldingRound.scalar_nonExceptionalWitnessLift E1.dom 0 1 4) scalar_word (by decide)
    x tr (line 1 2)

private theorem enc (m : Fin (2 ^ 1) → F17) (y : Fin 6) :
    E1.toEvaluableCode.enc m y = m 0 + m 1 * dom17 y := by
  unfold E1
  erw [ProductEncoding.monomial_enc_apply]
  simp [Fin.sum_univ_two]

-- The even row is constant by the strict degree bound. Its top coefficient must vanish.
private theorem affine_row : A.RowLiftCompat E1 0 1 := by
  intro pre ch Q m hd he x
  have hdeg : (Q 0).degree < ↑(1 : ℕ) := hd 0
  have hc : Q 0 = Polynomial.C ((Q 0).coeff 0) := by
    by_cases hq : Q 0 = 0
    · simp [hq]
    exact Polynomial.eq_C_of_natDegree_eq_zero
      (Nat.lt_one_iff.mp ((Polynomial.natDegree_lt_iff_degree_lt hq).mpr hdeg))
  have hrow : rows 1 (castMessageBits 0 m) 0 = line ((Q 0).coeff 0) 0 := by
    apply E1.enc_injective (by decide)
    funext y
    rw [he, hc, Polynomial.eval_C]
    rw [enc]
    simp [line]
  have h2 : m 2 = 0 := congrFun hrow 1
  funext u
  fin_cases u
  change affineFoldColumn 0 ch.1 ch.2 (dom17 x)
      (E1.toEvaluableCode.interleavedWord 1 (castMessageBits 0 m) x) 0 =
    E1.toEvaluableCode.interleavedWord 0
      (affineFoldMessage (MulX.monomial F17 1) 0 ch.1 ch.2 m) x 0
  simp only [EvaluableCode.interleavedWord, affineFoldColumn, Fin.odds, Fin.evens]
  rw [enc, enc, enc]
  simp [affineFoldMessage, mixedEven, MulX.mapRows, MulX.monomial, rows, ofRows,
    castMessageBits, partialEvalLow, h2]
  ring

private theorem affine_word : FoldWordCompat (B := OracleBundle.empty) A E1 0
    (fun _ => 0) (fun _ => 0) := by
  intro _ _ _ _ ch _
  funext u
  simp [A, FoldingRound.affine, affineFoldColumn, Fin.odds, Fin.evens]

private noncomputable def affineErrs : StageErrors where
  foldErr j := ReedSolomon.interleavedAffineMcaError E1.dom (2 ^ j) 1 5 1
  missErr := 0

-- Loss one changes the input threshold to four. The output still requires five agreements.
example : (Choreo.oracleVerifier (foldRoundAt (B := OracleBundle.empty) A 0)).rbrKnowledgeSoundness
    (foldRel A E1 1 4 (fun _ => 0))
    (foldRel A E1 0 5 (fun _ => 0))
    (splitRoundError A affineErrs (fun _ => 1) 0) := by
  have hs := FoldingRound.affine_securityProperties (MulX.monomial F17 1) E1
    (MulX.monomial_spec dom17)
  exact foldRound_rbrKnowledgeSoundness (B := OracleBundle.empty) A E1 0 1 5
    (fun _ => 0) (fun _ => 0) (e := affineErrs) hs rfl (by decide) affine_row
    (FoldingRound.McaBoundAt.of_subsingleton A (hs.mca 0 1 5)) affine_word (by decide)
    (fun _ => 1) (fun _ => cert.card_candidates_le E1 (by decide) 1 0)

end SixPoint

/-! ## Sequences and blocks of out-of-domain samples -/

/-- A computable caller can select the error at a challenge of the sequence. -/
def errorCaller := @Whir.oodSeqError

open Interactive.Choreo in
/-- The two-step sequence is knowledge sound for the predicate that fixes the first line. -/
example :
    (oracleVerifier (oodSeq (B := OracleBundle.empty) P1 2 [()])).rbrKnowledgeSoundness
      (oodInRel (k := 0) (c := 1) (fun _ m => m = line 1 2))
      (oodOutRel E1.toEvaluableCode 0 3 (fun _ => w) (fun _ m => m = line 1 2))
      (oodSeqError [()] 2 (ENNReal.ofReal (P1.collisionProbBound 2))) := by
  exact oodSeq_rbrKnowledgeSoundness (k := 0) (c := 1) (B := OracleBundle.empty) P1 [()]
    E1.toEvaluableCode 3 (fun _ => w) (fun _ m => m = line 1 2)
    (OutOfDomainSample.monomial_collisionBound dom17 1) 2 (by decide) 2 (fun _ => card_at_three.le)
    covers_unit

open Interactive.Choreo in
/-- The single challenge of a two-sample block has knowledge error `1 / 289`. -/
example :
    (oracleVerifier (oodBlock (B := OracleBundle.empty) P1 2 [()])).rbrKnowledgeSoundness
      (oodInRel (k := 0) (c := 1) (fun _ m => m = line 1 2))
      (oodOutRel E1.toEvaluableCode 0 3 (fun _ => w) (fun _ m => m = line 1 2))
      (fun _ => ENNReal.ofReal (↑(1 / 289 : ℚ))) := by
  have h := oodBlock_rbrKnowledgeSoundness (k := 0) (c := 1) (B := OracleBundle.empty) P1 2 [()]
    E1.toEvaluableCode 3 (fun _ => w) (fun _ m => m = line 1 2)
    (OutOfDomainSample.monomial_collisionBound dom17 1) 2 (fun _ => card_at_three.le) covers_unit
  have hprob : (P1.block 2).collisionProbBound 2 = 1 / 289 := by
    rw [OutOfDomainSample.collisionProbBound, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Nat.choose_self, show (P1.block 2).maxCollisions = 1 from rfl]
    norm_num
  rw [hprob] at h
  exact h

/-- At threshold `4`, the first line is the only candidate of the word of the fixture. -/
theorem candidates_four : candidates E1.toEvaluableCode 0 4 w = {line 1 2} := by decide

/-- At threshold `4` with no claims, the first line is the unique candidate. -/
theorem uniqueCandidateRel_line12 {B : OracleBundle} (o : B.Data) :
    (([], o), line 1 2) ∈ UniqueCandidateRel E1.toEvaluableCode 0 4 wordOf (fun y => y.1) := by
  have key : ∀ m, m ∈ candidates E1.toEvaluableCode 0 4 w ↔ m = line 1 2 := fun m => by
    rw [candidates_four, Finset.mem_singleton]
  refine ⟨⟨(key _).2 rfl, fun cl hcl => by simp at hcl⟩, fun m hm => (key m).1 hm.1⟩

open Interactive.Choreo in
/-- A sequence of no steps is knowledge sound for a unique candidate: the stage outputs its input
claims, and the only candidate at threshold `4` is the first line. -/
example :
    (oracleVerifier (oodSeq (B := OracleBundle.empty) P1 0 [()])).rbrKnowledgeSoundness
      (oodInRel (k := 0) (c := 1) (fun _ m => m ∈ candidates E1.toEvaluableCode 0 4 w))
      (UniqueCandidateRel E1.toEvaluableCode 0 4 (fun _ => w) (fun y => y.1))
      (oodSeqError [()] 0 (ENNReal.ofReal (P1.collisionProbBound 1))) :=
  oodSeq_rbrKnowledgeSoundness_unique (k := 0) (c := 1) (B := OracleBundle.empty) P1 [()]
    E1.toEvaluableCode 4 (fun _ => w) (OutOfDomainSample.monomial_collisionBound dom17 1) 0 1
    (fun _ => by rw [candidates_four]; simp) covers_unit

-- The first draw bounds collisions. A later draw only extends the pending list.
example := oodStep_rbrKnowledgeSoundness (k := 0) (B := OracleBundle.empty) P1 [()]
  E1.toEvaluableCode 3 (fun _ => w) (fun _ m => m = line 1 2)
  (OutOfDomainSample.monomial_collisionBound dom17 1) 2 (fun _ => card_at_three.le) covers_unit

example := oodStepOut_rbrKnowledgeSoundness (k := 0) (B := OracleBundle.empty) P1 [()]
  E1.toEvaluableCode 3 (fun _ => w) (fun _ m => m = line 1 2)

-- Requiring a unique output candidate also works at the two-line input threshold.
example := oodStep_rbrKnowledgeSoundness_unique (k := 0) (B := OracleBundle.empty) P1 [()]
  E1.toEvaluableCode 3 (fun _ => w) (OutOfDomainSample.monomial_collisionBound dom17 1)
  2 (fun _ => card_at_three.le) covers_unit

example := oodBlock_rbrKnowledgeSoundness_unique (k := 0) (B := OracleBundle.empty) P1 2 [()]
  E1.toEvaluableCode 3 (fun _ => w) (OutOfDomainSample.monomial_collisionBound dom17 1)
  2 (fun _ => card_at_three.le) covers_unit

-- At four the sample separates the lines. The extractors return the surviving line.
example := oodStepUniqueKnowledgeStateFunction_extractAlong (k := 0) (B := OracleBundle.empty)
  P1 [()] E1.toEvaluableCode 3 (fun _ => w) covers_unit ([], ())
  ⟨(4 : F17), oodAnswer P1 [()] 4 (line 1 2), ⟨⟩⟩ (line 1 2)

example := oodBlockUniqueKnowledgeStateFunction_extractAlong (k := 0) (B := OracleBundle.empty)
  P1 2 [()] E1.toEvaluableCode 3 (fun _ => w) covers_unit ([], ())
  ⟨(![5, 4] : Fin 2 → F17), (fun i : Fin 2 => oodAnswer P1 [()] (![5, 4] i) (line 1 2)), ⟨⟩⟩
  (line 1 2)

example := oodSeqUniqueKnowledgeStateFunction_extractAlong (k := 0) (B := OracleBundle.empty)
  P1 [()] E1.toEvaluableCode 3 (fun _ => w) 2 covers_unit ([], ())
  ⟨(5 : F17), oodAnswer P1 [()] 5 (line 1 2), (4 : F17), oodAnswer P1 [()] 4 (line 1 2), ⟨⟩⟩
  (line 1 2)

/-- The unique-candidate state function of a step compiles without `noncomputable`. -/
def testStepUnique := @Whir.oodStepUniqueKnowledgeStateFunction

/-- The unique-candidate state function of a block compiles without `noncomputable`. -/
def testBlockUnique := @Whir.oodBlockUniqueKnowledgeStateFunction

/-- The unique-candidate state function of a sequence compiles without `noncomputable`. -/
def testSeqUnique := @Whir.oodSeqUniqueKnowledgeStateFunction

-- The extractor of a sequence of no steps returns the output witness, here the first line.
/-- info: true -/
#guard_msgs in
#eval ((oodSeqUniqueKnowledgeStateFunction (B := OracleBundle.empty) (Chal := F17) P1 [()]
    E1.toEvaluableCode 4 (fun _ => w) 0 covers_unit).extractAlong ([], ()) ⟨⟩ (line 1 2)) ==
  some (line 1 2)

-- It is the identity, so it does not return the first line for another witness.
/-- info: true -/
#guard_msgs in
#eval ((oodSeqUniqueKnowledgeStateFunction (B := OracleBundle.empty) (Chal := F17) P1 [()]
    E1.toEvaluableCode 4 (fun _ => w) 0 covers_unit).extractAlong ([], ()) ⟨⟩ (line 3 5)) !=
  some (line 1 2)

/-- Both coordinates give the same answer on the two lines. -/
example : oodCollision (k := 0) (c := 1) (P1.block 2)
    (candidates E1.toEvaluableCode 0 3 w) ![5, 5] := by
  unfold oodCollision AgreeOnWeights
  decide

/-- A separating second coordinate rules out a block collision. -/
example : ¬ oodCollision (k := 0) (c := 1) (P1.block 2)
    (candidates E1.toEvaluableCode 0 3 w) ![5, 4] := by
  unfold oodCollision AgreeOnWeights
  decide

-- One sample of the monomial encoding has one collision, so two candidates give `1 / 17`.
/-- info: true -/
#guard_msgs in
#eval P1.collisionProbBound 2 == 1 / 17

-- A block of two samples draws a pair of challenges, so the bound is `1 / 17 ^ 2`.
/-- info: true -/
#guard_msgs in
#eval (P1.block 2).collisionProbBound 2 == 1 / 289

/-- In a sequence of two steps, the first challenge carries the error `e`. -/
theorem oodSeqError_first (e : ENNReal) (h) :
    oodSeqError (F := F17) (Chal := F17) [()] 2 e ⟨.inl ⟨⟩, h⟩ = e := rfl

/-- In a sequence of two steps, the second challenge carries the error `0`. -/
theorem oodSeqError_second (e : ENNReal) (ans : Fin 1 → F17) (h) :
    oodSeqError (F := F17) (Chal := F17) [()] 2 e ⟨.inr ⟨⟨⟩, .inr ⟨ans, .inl ⟨⟩⟩⟩, h⟩ = 0 := rfl

/-! ## Plain commit and overflow read-back -/

/-- The set of pairs whose Boolean witness equals the statement. -/
private def boolCommitRel : Set ((Bool × OracleBundle.empty.Data) × Bool) :=
  {q | q.2 = q.1.1}

/-- The set of pairs whose last coefficient equals the statement. -/
private def highCoeffRel : Set ((F17 × OracleBundle.empty.Data) × (Fin (2 ^ (0 + 1) + 2) → F17)) :=
  {q | q.2 3 = q.1.1}

open Interactive.Choreo in
/-- Plain commit preserves the Boolean statement-witness equality with zero error. -/
example :
    OracleVerifier.rbrKnowledgeSoundness (WitIn := Bool) (WitOut := Bool)
      (oracleVerifier (commit («X» := Bool) (B := OracleBundle.empty) E1.toEvaluableCode 0))
      boolCommitRel
      (commitOutRel (B := OracleBundle.empty) (F := F17) (ι' := Fin 6) 0 boolCommitRel)
      (fun _ => 0) :=
  commit_rbrKnowledgeSoundness («X» := Bool) (W := Bool) (B := OracleBundle.empty)
    E1.toEvaluableCode 0 boolCommitRel

/-- The new word imposes no restriction on the Boolean statement or witness. -/
example (b : Bool) (o : Fin 6 → Fin (2 ^ 0) → F17) (w : Bool) :
    ((b, ((), o)), w) ∈
      commitOutRel (B := OracleBundle.empty) (F := F17) (ι' := Fin 6) 0 boolCommitRel ↔ w = b :=
  Iff.rfl

/-- The extractor returns `true` even when the prover commits to the zero word. -/
example :
    (commitKnowledgeStateFunction («X» := Bool) (W := Bool) (B := OracleBundle.empty)
      E1.toEvaluableCode 0 boolCommitRel).extractAlong (true, ())
      ⟨fun _ _ => 0, ⟨⟩⟩ true = some true := by
  rw [commitKnowledgeStateFunction_extractAlong]

-- The clear coefficients constrain the recovered message even when the oracle is dishonest.
example := commitOverflow_rbrKnowledgeSoundness (B := OracleBundle.empty) («X» := F17)
  E1.toEvaluableCode 0 2 highCoeffRel

example := commitOverflowKnowledgeStateFunction_extractAlong_honest (B := OracleBundle.empty)
  E1.toEvaluableCode 0 2 highCoeffRel ((4 : F17), ()) ![1, 2, 3, 4]

-- Both projections of the extracted witness recover their respective sources.
example (lo hi : Fin 2 → F17) :
    ((commitOverflowKnowledgeStateFunction (B := OracleBundle.empty) («X» := Unit)
      E1.toEvaluableCode 0 2 Set.univ).extractAlong ((), ())
      ⟨fun _ _ => 0, ⟨hi, ⟨⟩⟩⟩ lo).map (fun m => (lowPart m, highPart m)) = some (lo, hi) := by
  rw [commitOverflowKnowledgeStateFunction_extractAlong, Option.map_some, lowPart_append,
    highPart_append]

/-- The extractor of the overflow stage appends the clear high part to the output witness, with the
low entries first. The oracle word of all zeros disagrees with the witness, and the read-back
does not look at it. -/
theorem overflow_readBack :
    (commitOverflowKnowledgeStateFunction (B := OracleBundle.empty) («X» := Unit)
      E1.toEvaluableCode 0 2 Set.univ).extractAlong ((), ())
      ⟨fun _ _ => 0, ⟨![3, 4], ⟨⟩⟩⟩ ![1, 2] = some ![1, 2, 3, 4] := by
  rw [commitOverflowKnowledgeStateFunction_extractAlong]
  exact congrArg some (by decide)

/-- The oracle word of the read-back fixture is not the word of the witness. -/
example : (fun (_ : Fin 6) (_ : Fin (2 ^ 0)) => (0 : F17)) ≠
    E1.toEvaluableCode.interleavedWord 0 ![1, 2] := by decide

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
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.commitKnowledgeStateFunction_extractAlong

/-- info: 'Whir.commit_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.commit_rbrKnowledgeSoundness

/-- info: 'Whir.commitOverflowKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.commitOverflowKnowledgeStateFunction_extractAlong

/-- info: 'Whir.commitOverflowKnowledgeStateFunction_extractAlong_honest' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Whir.commitOverflowKnowledgeStateFunction_extractAlong_honest

/-- info: 'Whir.commitOverflow_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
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

/-- info: 'Whir.ProductEncoding.card_candidates_le_johnson' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.ProductEncoding.card_candidates_le_johnson

/-- info: 'Whir.ProductEncoding.card_candidates_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.ProductEncoding.card_candidates_le_one

/-- info: 'Whir.ProductEncoding.agree_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.ProductEncoding.agree_le

/-- info: 'Whir.ListBoundCert.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.ListBoundCert.le

/-- info: 'Whir.ListBoundCert.lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.ListBoundCert.lt

/-- info: 'Whir.ListBoundCert.card_candidates_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.ListBoundCert.card_candidates_le

/-- info: 'Whir.MultiCandidate.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.MultiCandidate.mono

/-- info: 'Whir.oodCollision_of_multiCandidate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodCollision_of_multiCandidate

/-- info: 'Whir.oodBlockCollision_of_multiCandidate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodBlockCollision_of_multiCandidate

/-- info: 'Whir.oodStep_knowledgeTerminal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodStep_knowledgeTerminal

/-- info: 'Whir.oodStepKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodStepKnowledgeStateFunction_extractAlong

/-- info: 'Whir.prob_oodStepBad_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.prob_oodStepBad_le

/-- info: 'Whir.oodStepKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodStepKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.oodStep_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodStep_rbrKnowledgeSoundness

/-- info: 'Whir.oodStepOut_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodStepOut_rbrKnowledgeSoundness

/-- info: 'Whir.oodBlock_knowledgeTerminal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodBlock_knowledgeTerminal

/-- info: 'Whir.oodBlockKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodBlockKnowledgeStateFunction_extractAlong

/-- info: 'Whir.prob_oodBlockBad_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.prob_oodBlockBad_le

/-- info: 'Whir.oodBlockKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodBlockKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.oodBlock_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodBlock_rbrKnowledgeSoundness

/-- info: 'Whir.oodSeq_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodSeq_rbrKnowledgeSoundness

/-- info: 'Whir.rowsSupportLT_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.rowsSupportLT_two_pow

/-- info: 'Whir.FoldingRound.McaBoundAt.of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.FoldingRound.McaBoundAt.of_subsingleton

/-- info: 'Whir.mem_decodeTrials' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.mem_decodeTrials

/-- info: 'Whir.decodeTrials_length_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.decodeTrials_length_le

/-- info: 'Whir.exists_fold_candidate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.exists_fold_candidate

/-- info: 'Whir.ProductEncoding.eq_of_enc_eqOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.ProductEncoding.eq_of_enc_eqOn

/-- info: 'Whir.foldRound_knowledgeTerminal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.foldRound_knowledgeTerminal

/-- info: 'Whir.foldRoundKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.foldRoundKnowledgeStateFunction_extractAlong

/-- info: 'Whir.prob_marked_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.prob_marked_le

/-- info: 'Whir.splitRoundBadEvents_occurs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.splitRoundBadEvents_occurs

/-- info: 'Whir.prob_unmarked_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.prob_unmarked_le

/-- info: 'Whir.foldRoundKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.foldRoundKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.foldRound_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.foldRound_rbrKnowledgeSoundness

/-- info: 'Whir.foldLoop_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.foldLoop_rbrKnowledgeSoundness

/-- info: 'Interactive.Choreo.badEventsKnowledgeStateFunction_extractAlong' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound] -/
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
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.FoldingRound.RowLiftCompat.of_growth_zero

/-- info: 'WhirSecurityTest.scalar_rowLiftCompat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WhirSecurityTest.scalar_rowLiftCompat

/-- info: 'Whir.foldRoundExtract_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.foldRoundExtract_spec

/-- info: 'Whir.foldRoundExtract_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.foldRoundExtract_eq_zero

/-- info: 'Whir.foldLoopTail_knowledgeTerminal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.foldLoopTail_knowledgeTerminal

/-- info: 'Whir.foldLoopTailKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.foldLoopTailKnowledgeStateFunction_extractAlong

/-- info: 'Whir.foldLoopTailKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.foldLoopTailKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.foldLoopKnowledgeStateFunction_extractAlong_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.foldLoopKnowledgeStateFunction_extractAlong_zero

/-- info: 'Whir.foldLoopKnowledgeStateFunction_extractAlong_succ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.foldLoopKnowledgeStateFunction_extractAlong_succ

/-- info: 'Whir.foldLoopKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.foldLoopKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.oodStepOut_knowledgeTerminal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodStepOut_knowledgeTerminal

/-- info: 'Whir.oodStepOutKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodStepOutKnowledgeStateFunction_extractAlong

/-- info: 'Whir.oodStepOutKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodStepOutKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.oodSeqRel_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodSeqRel_of_eq_zero

/-- info: 'Whir.oodSeqRel_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodSeqRel_of_ne_zero

/-- info: 'Whir.oodSeqKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodSeqKnowledgeStateFunction_extractAlong

/-- info: 'Whir.oodSeqKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodSeqKnowledgeStateFunction_locallyBounded

/-- info: 'WhirSecurityTest.oodSeqError_first' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WhirSecurityTest.oodSeqError_first

/-- info: 'WhirSecurityTest.oodSeqError_second' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WhirSecurityTest.oodSeqError_second

/-- info: 'WhirSecurityTest.overflow_readBack' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WhirSecurityTest.overflow_readBack

/-- info: 'Whir.UniqueCandidateRel.candidateRel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.UniqueCandidateRel.candidateRel

/-- info: 'Whir.oodStep_rbrKnowledgeSoundness_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodStep_rbrKnowledgeSoundness_unique

/-- info: 'Whir.oodBlock_rbrKnowledgeSoundness_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodBlock_rbrKnowledgeSoundness_unique

/-- info: 'Whir.oodSeq_rbrKnowledgeSoundness_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodSeq_rbrKnowledgeSoundness_unique

/-- info: 'WhirSecurityTest.candidates_four' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WhirSecurityTest.candidates_four

/-- info: 'WhirSecurityTest.uniqueCandidateRel_line12' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WhirSecurityTest.uniqueCandidateRel_line12

/-- info: 'Whir.oodStepUniqueKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodStepUniqueKnowledgeStateFunction_extractAlong

/-- info: 'Whir.oodStepUniqueKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodStepUniqueKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.oodBlockUniqueKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodBlockUniqueKnowledgeStateFunction_extractAlong

/-- info: 'Whir.oodBlockUniqueKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodBlockUniqueKnowledgeStateFunction_locallyBounded

/-- info: 'Whir.oodSeqUniqueKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodSeqUniqueKnowledgeStateFunction_extractAlong

/-- info: 'Whir.oodSeqUniqueKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Whir.oodSeqUniqueKnowledgeStateFunction_locallyBounded

/--
info: 'Whir.foldRoundKnowledgeStateFunction_locallyBounded_anyUniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.foldRoundKnowledgeStateFunction_locallyBounded_anyUniform

/--
info: 'Whir.foldLoopKnowledgeStateFunction_locallyBounded_anyUniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.foldLoopKnowledgeStateFunction_locallyBounded_anyUniform

end WhirSecurityTest
