/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.RoundCheck

/-!
# Fold round check acceptance cases

This file tests the results of
`ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.RoundCheck`,
ported from leanVM.

The examples use the first level `(κ, R, k, Aend) = (10, 1, 6, 1478)` of the ladder with rate
exponent `1` and stack size `2^16`. Its six rounds have the witnesses `(m, D, B)`
`(313, 3331, 1472)`, `(129, 1346, 1472)`, `(81, 843, 1474)`, `(60, 591, 1475)`,
`(47, 469, 1476)` and `(38, 397, 1477)`. The checks run at the deployed field size
`qE = 2^128` and fold budget `foldBudget = 2^10`, and at other positive field sizes.

* The closed form `ReedSolomon.sixSum` matches the interpolation sum.
* `ReedSolomon.admissibleFast` agrees with `ReedSolomon.IntegerAffineParams` at the parameters
  `(n, d, A, m, D) = (2²⁰, 2¹⁸, 576717, 3, 49)` from Remark 5.3 of [CWYZ26], with `B` changed
  from `567980` to `560000`, and rejects the same
  tuples as `ReedSolomon.IntegerAffineParams` does.
* `ReedSolomon.foldRoundOK` accepts the rounds of the level at `qE`, and rejects the invalid
  field size `1`, an insufficient budget and each broken condition.
* `ReedSolomon.levelOK` rejects a level whose witness list has length other than `k`.
* The soundness theorems are applied to the deployed level.

## References

* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26]
-/

open ReedSolomon

namespace RoundCheckTest

/-! ## The deployed constants -/

/-- The deployed field size is `2^128`. -/
example : qE = 2 ^ 128 := rfl

/-- The deployed fold budget is `2^10 = 1024`. -/
example : foldBudget = 1024 := rfl

/-- The block length, degree bound and threshold of round `3` of the first level. -/
example : roundN 10 1 = 2048 ∧ roundD 10 6 = 1029 ∧ roundA 6 1478 3 = 1475 := by decide

/-! ## The closed form of the interpolation sums -/

/-- The closed form is six times the sum, in a small case with every term a natural product. -/
example : sixSum 20 3 9 5 = 6 * ((∑ j ∈ Finset.range 6, (20 - 3 * j) * (9 - j) : ℕ) : ℤ) := by
  decide +kernel

/-- The statement of `six_mul_sum_eq` at the same case. -/
example : 6 * ((∑ j ∈ Finset.range 6, (20 - 3 * j) * (9 - j) : ℕ) : ℤ) = sixSum 20 3 9 5 :=
  six_mul_sum_eq 20 3 9 5 (by norm_num) (by norm_num)

/-! ## The admissibility test -/

/-- The worked example passes the fast test. -/
example : admissibleFast (2 ^ 20) (2 ^ 18) 576717 3 49 560000 = true := by decide +kernel

/-- A passing fast test gives admissible parameters. -/
example : IntegerAffineParams (2 ^ 20) (2 ^ 18) 576717 3 49 560000 :=
  admissible_of_fast (by decide +kernel)

/-- With multiplicity `m = 1`, the interpolation has fewer unknowns than equations, so the fast
test fails. -/
example : admissibleFast (2 ^ 20) (2 ^ 18) 576717 1 49 560000 = false := by decide +kernel

/-- With `B = 2^19`, the strict Johnson condition `n (d + 1) < B²` fails, so the fast test
fails. -/
example : admissibleFast (2 ^ 20) (2 ^ 18) 576717 3 49 (2 ^ 19) = false := by decide +kernel

/-- The fast test and the admissibility predicate agree on a grid of small parameters. -/
example : (List.range 4).all (fun m ↦ (List.range 4).all fun D ↦ (List.range 9).all fun B ↦
    admissibleFast 8 1 7 (m + 1) (D + 1) (B + 1) ==
      decide (IntegerAffineParams 8 1 7 (m + 1) (D + 1) (B + 1))) = true := by
  decide +kernel

/-- The grid contains a passing tuple and a rejection at the strict Johnson threshold. -/
example : admissibleFast 8 1 7 1 1 5 = true ∧ admissibleFast 8 1 7 1 1 4 = false := by
  decide +kernel

/-! ## The check of one round -/

/-- Round `1` of the first level passes at the deployed field size and fold budget. -/
example : foldRoundOK qE 10 1 6 1478 1 313 3331 1472 foldBudget = true := by decide +kernel

/-- Rounds `2`, `3` and `6` of the first level pass at the deployed field size and budget. -/
example : foldRoundOK qE 10 1 6 1478 2 129 1346 1472 foldBudget = true ∧
    foldRoundOK qE 10 1 6 1478 3 81 843 1474 foldBudget = true ∧
    foldRoundOK qE 10 1 6 1478 6 38 397 1477 foldBudget = true := by decide +kernel

/-- The round check is stated at every positive field size: a field of `2^256` elements also
passes the round. -/
example : foldRoundOK (2 ^ 256) 10 1 6 1478 1 313 3331 1472 foldBudget = true := by
  decide +kernel

/-- The field size `q = 1` is an invalid input, since a field has distinct zero and one. The
check rejects it, since `n (n - 1) / 2 > 1`. -/
example : foldRoundOK 1 10 1 6 1478 1 313 3331 1472 foldBudget = false := by decide +kernel

/-- The binomial check rejects 27 and accepts equality at 28. -/
example : foldRoundOK 27 0 3 1 7 1 1 1 5 32 = false ∧
    foldRoundOK 28 0 3 1 7 1 1 1 5 32 = true := by decide +kernel

/-- A field of `2^64` elements is too small for the nonpersistent term of round `1`. -/
example : foldRoundOK (2 ^ 64) 10 1 6 1478 1 313 3331 1472 foldBudget = false := by
  decide +kernel

/-- A zero budget is insufficient, even before the natural subtraction. -/
example : foldRoundOK qE 10 1 6 1478 1 313 3331 1472 0 = false := by decide +kernel

/-- A budget of `2^2` is insufficient. -/
example : foldRoundOK qE 10 1 6 1478 1 313 3331 1472 4 = false := by decide +kernel

/-- The budget `2^9` already passes round `1` of the first level, and the budget `1` does not. -/
example : foldRoundOK qE 10 1 6 1478 1 313 3331 1472 (2 ^ 9) = true ∧
    foldRoundOK qE 10 1 6 1478 1 313 3331 1472 1 = false := by decide +kernel

/-- A threshold `B` at the agreement threshold `A` of round `1` fails admissibility. -/
example : foldRoundOK qE 10 1 6 1478 1 313 3331 1473 foldBudget = false := by decide +kernel

/-- The multiplicity `m = 1` fails admissibility. -/
example : foldRoundOK qE 10 1 6 1478 1 1 3331 1472 foldBudget = false := by decide +kernel

/-- The final threshold `Aend` too small for the Johnson gap `n d < (A - 1)²` fails. -/
example : foldRoundOK qE 10 1 6 1478 1 313 3331 1472 foldBudget = true ∧
    foldRoundOK qE 10 1 6 1000 1 313 3331 1472 foldBudget = false := by decide +kernel

/-! ## The check of one level -/

/-- The first level passes. -/
example : levelOK qE foldBudget
    (10, 1, 6, 1478, [(313, 3331, 1472), (129, 1346, 1472), (81, 843, 1474), (60, 591, 1475),
      (47, 469, 1476), (38, 397, 1477)]) = true := by decide +kernel

/-- A witness list shorter than `k` fails, even though every witness passes. -/
example : levelOK qE foldBudget
    (10, 1, 6, 1478, [(313, 3331, 1472), (129, 1346, 1472), (81, 843, 1474), (60, 591, 1475),
      (47, 469, 1476)]) = false := by decide +kernel

/-- A witness list longer than `k` fails, even though the first `k` witnesses pass. -/
example : levelOK qE foldBudget
    (10, 1, 6, 1478, [(313, 3331, 1472), (129, 1346, 1472), (81, 843, 1474), (60, 591, 1475),
      (47, 469, 1476), (38, 397, 1477), (38, 397, 1477)]) = false := by decide +kernel

/-- The empty witness list fails for `k > 0`. -/
example : levelOK qE foldBudget (10, 1, 6, 1478, []) = false := by decide +kernel

/-- With `k = 0` and no witnesses, the level passes vacuously. -/
example : levelOK qE foldBudget (10, 1, 0, 1478, []) = true := by decide +kernel

/-- An insufficient budget fails the level. -/
example : levelOK qE 4 (10, 1, 6, 1478, [(313, 3331, 1472), (129, 1346, 1472),
    (81, 843, 1474), (60, 591, 1475), (47, 469, 1476), (38, 397, 1477)]) = false := by
  decide +kernel

/-! ## The soundness theorems -/

/-- A passing round has admissible parameters, the Johnson gap and the fold row, at the deployed
field size. -/
example : IntegerAffineParams (roundN 10 1) (roundD 10 6) (roundA 6 1478 1) 313 3331 1472 :=
  (foldRoundOK_sound (q := qE) (by norm_num [qE])
    (show foldRoundOK qE 10 1 6 1478 1 313 3331 1472 foldBudget = true by decide +kernel)).1

/-- The fold row of a passing round, at the deployed field size `2^128`. -/
example : (qE : ℚ) * integerAffineCount qE (roundN 10 1) (roundD 10 6) (roundA 6 1478 1) 313
        3331 1472 +
      2 * (Code.pairwiseJohnsonListBound (roundN 10 1) (roundD 10 6) (roundA 6 1478 1 - 1) : ℚ) *
        (qE : ℚ) ^ 2 ≤ (foldBudget : ℚ) * (qE : ℚ) ^ 2 :=
  (foldRoundOK_sound (q := qE) (by norm_num [qE])
    (show foldRoundOK qE 10 1 6 1478 1 313 3331 1472 foldBudget = true by decide +kernel)).2.2

/-- The soundness theorem applies at every positive field size that passes the check. -/
example : IntegerAffineParams (roundN 10 1) (roundD 10 6) (roundA 6 1478 1) 313 3331 1472 :=
  (foldRoundOK_sound (q := 2 ^ 256) (by positivity)
    (show foldRoundOK (2 ^ 256) 10 1 6 1478 1 313 3331 1472 foldBudget = true by
      decide +kernel)).1

/-- A passing level has `k` witnesses. -/
example : [(313, 3331, 1472), (129, 1346, 1472), (81, 843, 1474), (60, 591, 1475),
      (47, 469, 1476), (38, 397, 1477)].length = 6 :=
  (levelOK_round
    (show levelOK qE foldBudget (10, 1, 6, 1478, [(313, 3331, 1472), (129, 1346, 1472),
      (81, 843, 1474), (60, 591, 1475), (47, 469, 1476), (38, 397, 1477)]) = true by
      decide +kernel) 1 (by decide)).1

/-- The round check read off the level at index `1` is the check of round `2`. -/
example : foldRoundOK qE 10 1 6 1478 (1 + 1) 129 1346 1472 foldBudget = true :=
  (levelOK_round
    (show levelOK qE foldBudget (10, 1, 6, 1478, [(313, 3331, 1472), (129, 1346, 1472),
      (81, 843, 1474), (60, 591, 1475), (47, 469, 1476), (38, 397, 1477)]) = true by
      decide +kernel) 1 (by decide)).2

/-! ## Axioms -/

/-- info: 'ReedSolomon.six_mul_sum_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms six_mul_sum_eq

/-- info: 'ReedSolomon.admissible_of_fast' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms admissible_of_fast

/-- info: 'ReedSolomon.foldRoundOK_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms foldRoundOK_sound

/-- info: 'ReedSolomon.levelOK_round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms levelOK_round

end RoundCheckTest
