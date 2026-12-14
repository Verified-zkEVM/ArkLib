/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans
Modified for ArkLib: the field size is a positive parameter `q`, stated over ArkLib's integer
affine parameters and counts, with the level check and the fold budget in one module
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerDeployed.lean
formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerDeployedTable.lean
-/
module

public import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.IntegerParams

/-!
# Checking a fold round

This file checks the interpolation parameters of one fold round in natural numbers, and shows
that a passing check implies the numerical inequality behind the round's escape bound. The
escape bound itself, `ReedSolomon.card_badRelativeAffineFoldChallenges_le_integerAffineCount`,
also needs the violation hypothesis: every pair of the list at threshold `A - 1` that satisfies
the predicate `Bp` must violate the original claim. A passing check does not supply that
hypothesis. Given it, the round has at most `budget ⋅ q` escapes `(α, β)`. For `(α, β)` sampled
uniformly from `F²` with `|F| = q`, this is a probability at most `budget / q`.

Round `j` (`1 ≤ j ≤ k`) of a level with `κ` message variables, rate exponent `R`, `k` fold
rounds and final threshold `Aend` has block length `n = 2^(κ + R)` points and degree bound
`d = 2^κ - 1 + k` (`ReedSolomon.roundBlockLength`, `ReedSolomon.roundDegreeBound`). Its
agreement threshold is `A = Aend - (k - j)` (`ReedSolomon.roundAgreementThreshold`). Let `q` be
the field size. The check
`ReedSolomon.checkAffineFoldRound q κ R k Aend j m D B budget` tests, in natural numbers:

* `ReedSolomon.IntegerAffineParams n d A m D B` and `n d < (A - 1)²`;
* `n (n - 1) / 2 ≤ q`, so `max(q, C(n, 2)) = q`;
* `J(n, d + 1, B) + 2 J(n, d, A - 1) ≤ budget`, where `J` is
  `Code.pairwiseJohnsonListBound`;
* `D² (A - B)² + 4 d² M² D³ n² ≤
  (budget - J(n, d + 1, B) - 2 J(n, d, A - 1)) q (A - B)²`.

The last test is the nonpersistent part of the count, with its fractions cleared. The check
subtracts in `ℕ` only after the budget test, and clears fractions only because `A - B > 0`
follows from admissibility. The admissibility test `ReedSolomon.checkIntegerAffineParams`
evaluates the two interpolation sums in closed form (`ReedSolomon.sixTimesBilinearSum`), so it
runs on parameters of size `2^20`.

A level is a tuple `(κ, R, k, Aend, rounds)` with one witness `(m, D, B)` for each round. It
passes `ReedSolomon.checkAffineFoldLevel` when it has exactly `k` witnesses and each passes the
round check at index `i + 1`. Both checks take the field size `q` and the budget as arguments, so
they apply to any deployment. The generated witnesses are untrusted data. This file proves
nothing about how they were found.

## Main definitions

* `ReedSolomon.roundBlockLength`, `ReedSolomon.roundDegreeBound` and
  `ReedSolomon.roundAgreementThreshold`: the length, degree bound and threshold of round `j`.
* `ReedSolomon.sixTimesBilinearSum` and `ReedSolomon.checkIntegerAffineParams`: the closed-form
  integer sum and the Boolean admissibility test.
* `ReedSolomon.checkAffineFoldRound`: the check of one round at field size `q`.
* `ReedSolomon.checkAffineFoldLevel`: the check of every round of a level.

## Main statements

* `ReedSolomon.six_mul_bilinearSum_eq`: `sixTimesBilinearSum` is six times the interpolation sum.
* `ReedSolomon.integerAffineParams_of_check`: `checkIntegerAffineParams` implies
  `IntegerAffineParams`.
* `ReedSolomon.checkAffineFoldRound_sound`: a passing round has admissible parameters, the gap
  `n d < (A - 1)²`, and `q ⋅ integerAffineCount + 2 J q² ≤ budget q²`.
* `ReedSolomon.checkAffineFoldLevel_round`: a passing level has `k` witnesses, and each passes
  its round check.

## References

The parameters are those of Theorem 4.10 of [CWYZ26] with the folding count of Theorem 5.2.

* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26]
-/

@[expose] public section

namespace ReedSolomon

open Finset

/-- The block length `2^(κ + R)` of a level with `κ` message variables and rate exponent `R`. -/
def roundBlockLength (κ R : ℕ) : ℕ := 2 ^ (κ + R)

/-- The degree bound `2^κ - 1 + k` of every round of a level with `k` fold rounds. -/
def roundDegreeBound (κ k : ℕ) : ℕ := 2 ^ κ - 1 + k

/-- The agreement threshold `Aend - (k - j)` of round `j`, where `Aend` is the final
threshold. -/
def roundAgreementThreshold (k Aend j : ℕ) : ℕ := Aend - (k - j)

/-! ## Closed forms of the interpolation sums -/

/-- Six times `∑_{j ≤ N} (c - d j)(e - j)`, in closed form over `ℤ`. -/
def sixTimesBilinearSum (c d e N : ℕ) : ℤ :=
  6 * c * e * (N + 1) + d * N * (N + 1) * (2 * N + 1) - 3 * (c + d * e) * N * (N + 1)

/-- `sixTimesBilinearSum c d e N` is six times `∑_{j ≤ N} (c - d j)(e - j)` when every term is a
product of natural numbers, that is, when `d N ≤ c` and `N ≤ e`. -/
theorem six_mul_bilinearSum_eq (c d e N : ℕ) (hc : d * N ≤ c) (he : N ≤ e) :
    6 * ((∑ j ∈ range (N + 1), (c - d * j) * (e - j) : ℕ) : ℤ) = sixTimesBilinearSum c d e N := by
  induction N with
  | zero => simp [sixTimesBilinearSum]; ring
  | succ N ih =>
    rw [sum_range_succ, Nat.cast_add, mul_add, ih (le_trans (Nat.mul_le_mul_left _
      (Nat.le_succ N)) hc) (by omega), Nat.cast_mul, Nat.cast_sub hc, Nat.cast_sub he]
    simp only [sixTimesBilinearSum]
    push_cast
    ring

/-- The closed form also counts the interpolation terms written with `D - j + 1`. -/
private theorem six_mul_interpolation_sum (c d D N : ℕ) (hc : d * N ≤ c) (hD : N ≤ D) :
    6 * ((∑ j ∈ range (N + 1), (c - d * j) * (D - j + 1) : ℕ) : ℤ) =
      sixTimesBilinearSum c d (D + 1) N := by
  rw [← six_mul_bilinearSum_eq c d (D + 1) N hc (by omega)]
  congr 2
  refine sum_congr rfl fun j hj ↦ ?_
  rw [mem_range] at hj
  rw [show D - j + 1 = D + 1 - j by omega]

/-- The Boolean admissibility test of integer affine parameters, with the interpolation sums in
closed form. -/
def checkIntegerAffineParams (n d A m D B : ℕ) : Bool :=
  let M := integerRootBudget d A m D
  decide (1 ≤ d) && decide (A ≤ n) && decide (1 ≤ m) && decide (1 ≤ M) &&
    decide ((n : ℤ) * sixTimesBilinearSum m 1 (D + 1) (min (m - 1) M) <
      sixTimesBilinearSum (m * A - D) d (D + 1) M) &&
    decide (d + 1 < B) && decide (B < A) && decide (n * (d + 1) < B * B)

/-- A passing `checkIntegerAffineParams` test implies admissible parameters. -/
theorem integerAffineParams_of_check {n d A m D B : ℕ}
    (h : checkIntegerAffineParams n d A m D B = true) :
    IntegerAffineParams n d A m D B := by
  simp only [checkIntegerAffineParams, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd, hAn⟩, hm⟩, hM⟩, hineq⟩, hB₁⟩, hBA⟩, hB₂⟩ := h
  refine ⟨hd, hAn, hm, hM, ?_, hB₁, hBA, hB₂⟩
  set M := integerRootBudget d A m D
  have hMD : M ≤ D := min_le_left _ _
  have hdM : d * M ≤ m * A - D := calc
    _ ≤ d * ((m * A - D - 1) / d) := Nat.mul_le_mul_left d (min_le_right _ _)
    _ ≤ m * A - D - 1 := Nat.mul_div_le _ _
    _ ≤ m * A - D := Nat.sub_le _ _
  have hN : 1 * min (m - 1) M ≤ m := by
    rw [one_mul]
    exact (min_le_left _ _).trans (Nat.sub_le _ _)
  rw [← six_mul_interpolation_sum _ _ _ _ hdM hMD,
    ← six_mul_interpolation_sum _ _ _ _ hN ((min_le_right _ _).trans hMD)] at hineq
  simp only [one_mul, mul_left_comm (n : ℤ) 6, ← Nat.cast_mul] at hineq
  exact_mod_cast (lt_of_mul_lt_mul_left hineq (by norm_num))

/-! ## The check of one round -/

/-- **The check of one fold round** at field size `q` and fold budget `budget`.

With `n`, `d`, `A` the length, degree bound and threshold of round `j` of the level, it tests
admissibility of `(n, d, A, m, D, B)`, the gap `n d < (A - 1)²`, `n (n - 1) / 2 ≤ q`, the budget
`J(n, d + 1, B) + 2 J(n, d, A - 1) ≤ budget` before subtracting from the budget, and the
nonpersistent count with its fractions cleared. -/
def checkAffineFoldRound (q κ R k Aend j m D B budget : ℕ) : Bool :=
  let n := roundBlockLength κ R
  let d := roundDegreeBound κ k
  let A := roundAgreementThreshold k Aend j
  checkIntegerAffineParams n d A m D B && decide (n * d < (A - 1) * (A - 1)) &&
    decide (n * (n - 1) / 2 ≤ q) &&
    decide (Code.pairwiseJohnsonListBound n (d + 1) B +
        2 * Code.pairwiseJohnsonListBound n d (A - 1) ≤ budget) &&
    decide (D ^ 2 * (A - B) ^ 2 + 4 * d ^ 2 * integerRootBudget d A m D ^ 2 * D ^ 3 * n ^ 2 ≤
      (budget - Code.pairwiseJohnsonListBound n (d + 1) B -
          2 * Code.pairwiseJohnsonListBound n d (A - 1)) * q * (A - B) ^ 2)

/-- **Soundness of the round check.** Over a field of `q > 0` elements, a passing round has
admissible parameters, the gap `n d < (A - 1)²`, and the fold row
`q ⋅ integerAffineCount + 2 J(n, d, A - 1) q² ≤ budget q²` in `ℚ`. This is only the numerical
inequality. By `ReedSolomon.card_badRelativeAffineFoldChallenges_le_integerAffineCount`, it bounds
the escapes of a round by `budget ⋅ q` only when every pair of the list at threshold `A - 1` that
satisfies the predicate `Bp` also violates the original claim. Under that hypothesis, a uniform
challenge in `F²` with `|F| = q` escapes with probability at most `budget / q`. -/
theorem checkAffineFoldRound_sound {q κ R k Aend j m D B budget : ℕ} (hq : 0 < q)
    (h : checkAffineFoldRound q κ R k Aend j m D B budget = true) :
    IntegerAffineParams (roundBlockLength κ R) (roundDegreeBound κ k)
        (roundAgreementThreshold k Aend j) m D B ∧
      roundBlockLength κ R * roundDegreeBound κ k <
        (roundAgreementThreshold k Aend j - 1) * (roundAgreementThreshold k Aend j - 1) ∧
      (q : ℚ) * integerAffineCount q (roundBlockLength κ R) (roundDegreeBound κ k)
          (roundAgreementThreshold k Aend j) m D B +
          2 * (Code.pairwiseJohnsonListBound (roundBlockLength κ R) (roundDegreeBound κ k)
            (roundAgreementThreshold k Aend j - 1) : ℚ) *
            (q : ℚ) ^ 2 ≤
        budget * (q : ℚ) ^ 2 := by
  simp only [checkAffineFoldRound, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hfast, hgap⟩, hchoose⟩, hbud⟩, hcomb⟩ := h
  have hadm := integerAffineParams_of_check hfast
  refine ⟨hadm, hgap, ?_⟩
  set n := roundBlockLength κ R
  set d := roundDegreeBound κ k
  set A := roundAgreementThreshold k Aend j
  set lB := Code.pairwiseJohnsonListBound n (d + 1) B
  set lA := Code.pairwiseJohnsonListBound n d (A - 1)
  have hmax : max q (n.choose 2) = q := by
    rw [Nat.choose_two_right]
    exact max_eq_left hchoose
  have hAB : (0 : ℚ) < ((A - B : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt hadm.persistenceThreshold_lt
  have hrest : integerNonpersistentCount n d A m D B ≤
      ((budget - lB - 2 * lA : ℕ) : ℚ) * q := by
    unfold integerNonpersistentCount
    rw [div_pow, ← mul_div_assoc, ← le_sub_iff_add_le', div_le_iff₀ (pow_pos hAB 2),
      sub_mul, le_sub_iff_add_le']
    exact_mod_cast hcomb
  rw [Nat.sub_sub, Nat.cast_sub hbud, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hrest
  unfold integerAffineCount integerPersistentCount
  rw [hmax, Nat.cast_mul]
  have hq' : 0 < (q : ℚ) := by exact_mod_cast hq
  linear_combination (q : ℚ) * hrest

/-! ## The check of one level -/

/-- **The check of one level** `(κ, R, k, Aend, rounds)` at field size `q` and fold budget
`budget`. The level has exactly `k` witnesses `(m, D, B)`, and the witness at index `i` passes
`ReedSolomon.checkAffineFoldRound` for round `i + 1`. -/
def checkAffineFoldLevel (q budget : ℕ) (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) : Bool :=
  lv.2.2.2.2.length == lv.2.2.1 &&
    lv.2.2.2.2.zipIdx.all fun wi ↦
      checkAffineFoldRound q lv.1 lv.2.1 lv.2.2.1 lv.2.2.2.1 (wi.2 + 1) wi.1.1 wi.1.2.1 wi.1.2.2
        budget

/-- A passing level has exactly `k` witnesses, and the witness at index `i` passes the check of
round `i + 1`. -/
theorem checkAffineFoldLevel_round {q budget κ R k Aend : ℕ} {rounds : List (ℕ × ℕ × ℕ)}
    (h : checkAffineFoldLevel q budget (κ, R, k, Aend, rounds) = true) (i : ℕ)
    (hi : i < rounds.length) :
    rounds.length = k ∧ checkAffineFoldRound q κ R k Aend (i + 1) rounds[i].1 rounds[i].2.1
      rounds[i].2.2 budget = true := by
  unfold checkAffineFoldLevel at h
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have hmem : (rounds[i], i) ∈ rounds.zipIdx := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simpa using hi, by simp⟩
  have hround := h.2 (rounds[i], i) hmem
  dsimp only at hround
  exact ⟨h.1, hround⟩

end ReedSolomon
