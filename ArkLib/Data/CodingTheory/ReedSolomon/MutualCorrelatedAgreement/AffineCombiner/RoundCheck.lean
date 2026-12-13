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
escape bound itself, `ReedSolomon.card_foldBadR_le_nAff'`, also needs the violation hypothesis:
every pair of the list at threshold `A - 1` that satisfies the predicate `Bp` must violate the
original claim. A passing check does not supply that hypothesis. Given it, the round has at most
`budget ⋅ q` escapes `(α, β)`. For `(α, β)` sampled uniformly from `F²` with `|F| = q`, this is
a probability at most `budget / q`.

Round `j` (`1 ≤ j ≤ k`) of a level with `κ` message variables, rate exponent `R`, `k` fold
rounds and final threshold `Aend` has block length `n = 2^(κ + R)` points and degree bound
`d = 2^κ - 1 + k` (`ReedSolomon.roundN`, `ReedSolomon.roundD`). Its agreement threshold is
`A = Aend - (k - j)` (`ReedSolomon.roundA`). Let `q` be the field size. The check
`ReedSolomon.foldRoundOK q κ R k Aend j m D B budget` tests, in natural numbers:

* `ReedSolomon.IntegerAffineParams n d A m D B` and `n d < (A - 1)²`;
* `n (n - 1) / 2 ≤ q`, so `max(q, C(n, 2)) = q`;
* `J(n, d + 1, B) + 2 J(n, d, A - 1) ≤ budget`, where `J` is
  `Code.pairwiseJohnsonListBound`;
* `D² (A - B)² + 4 d² M² D³ n² ≤
  (budget - J(n, d + 1, B) - 2 J(n, d, A - 1)) q (A - B)²`.

The last test is the nonpersistent part of the count, with its fractions cleared. The check
subtracts in `ℕ` only after the budget test, and clears fractions only because `A - B > 0`
follows from admissibility. The admissibility test `ReedSolomon.admissibleFast` evaluates the two
interpolation sums in closed form (`ReedSolomon.sixSum`), so it runs on parameters of size `2^20`.

A level is a tuple `(κ, R, k, Aend, rounds)` with one witness `(m, D, B)` for each round. It
passes `ReedSolomon.levelOK` when it has exactly `k` witnesses and each passes the round check at
index `i + 1`. The deployed field has `2^128` elements (`ReedSolomon.qE`) and the deployed
budget is `2^10` (`ReedSolomon.foldBudget`). The generated witnesses are untrusted data. This
file proves nothing about how they were found.

## Main definitions

* `ReedSolomon.qE`, `ReedSolomon.foldBudget`: the deployed field size `2^128` and budget
  `2^10`.
* `ReedSolomon.roundN`, `ReedSolomon.roundD` and `ReedSolomon.roundA`: the length, degree bound
  and threshold of round `j`.
* `ReedSolomon.sixSum` and `ReedSolomon.admissibleFast`: the closed-form integer sum and the
  Boolean admissibility test.
* `ReedSolomon.foldRoundOK`: the check of one round at field size `q`.
* `ReedSolomon.levelOK`: the check of every round of a level.

## Main statements

* `ReedSolomon.six_mul_sum_eq`: `sixSum` is six times the interpolation sum.
* `ReedSolomon.admissible_of_fast`: `admissibleFast` implies `IntegerAffineParams`.
* `ReedSolomon.foldRoundOK_sound`: a passing round has admissible parameters, the gap
  `n d < (A - 1)²`, and `q ⋅ integerAffineCount + 2 J q² ≤ budget q²`.
* `ReedSolomon.levelOK_round`: a passing level has `k` witnesses, and each passes its round check.

## References

The parameters are those of Theorem 4.10 of [CWYZ26] with the folding count of Theorem 5.2.

* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26]
-/

@[expose] public section

namespace ReedSolomon

open Finset

/-- The deployed field size `2^128`. -/
abbrev qE : ℕ := 2 ^ 128

/-- The deployed budget `2^10` of a fold round. -/
abbrev foldBudget : ℕ := 2 ^ 10

/-- The block length `2^(κ + R)` of a level with `κ` message variables and rate exponent `R`. -/
def roundN (κ R : ℕ) : ℕ := 2 ^ (κ + R)

/-- The degree bound `2^κ - 1 + k` of every round of a level with `k` fold rounds. -/
def roundD (κ k : ℕ) : ℕ := 2 ^ κ - 1 + k

/-- The agreement threshold `Aend - (k - j)` of round `j`, where `Aend` is the final
threshold. -/
def roundA (k Aend j : ℕ) : ℕ := Aend - (k - j)

/-! ## Closed forms of the interpolation sums -/

/-- Six times `∑_{j ≤ N} (c - d j)(e - j)`, in closed form over `ℤ`. -/
def sixSum (c d e N : ℕ) : ℤ :=
  6 * c * e * (N + 1) + d * N * (N + 1) * (2 * N + 1) - 3 * (c + d * e) * N * (N + 1)

/-- `sixSum c d e N` is six times `∑_{j ≤ N} (c - d j)(e - j)` when every term is a product of
natural numbers, that is, when `d N ≤ c` and `N ≤ e`. -/
theorem six_mul_sum_eq (c d e N : ℕ) (hc : d * N ≤ c) (he : N ≤ e) :
    6 * ((∑ j ∈ range (N + 1), (c - d * j) * (e - j) : ℕ) : ℤ) = sixSum c d e N := by
  induction N with
  | zero => simp [sixSum]; ring
  | succ N ih =>
    rw [sum_range_succ, Nat.cast_add, mul_add, ih (le_trans (Nat.mul_le_mul_left _
      (Nat.le_succ N)) hc) (by omega), Nat.cast_mul, Nat.cast_sub hc, Nat.cast_sub he]
    simp only [sixSum]
    push_cast
    ring

/-- The closed form also counts the interpolation terms written with `D - j + 1`. -/
private theorem six_mul_interpolation_sum (c d D N : ℕ) (hc : d * N ≤ c) (hD : N ≤ D) :
    6 * ((∑ j ∈ range (N + 1), (c - d * j) * (D - j + 1) : ℕ) : ℤ) =
      sixSum c d (D + 1) N := by
  rw [← six_mul_sum_eq c d (D + 1) N hc (by omega)]
  congr 2
  refine sum_congr rfl fun j hj ↦ ?_
  rw [mem_range] at hj
  rw [show D - j + 1 = D + 1 - j by omega]

/-- The Boolean admissibility test of integer affine parameters, with the interpolation sums in
closed form. -/
def admissibleFast (n d A m D B : ℕ) : Bool :=
  let M := integerRootBudget d A m D
  decide (1 ≤ d) && decide (A ≤ n) && decide (1 ≤ m) && decide (1 ≤ M) &&
    decide ((n : ℤ) * sixSum m 1 (D + 1) (min (m - 1) M) < sixSum (m * A - D) d (D + 1) M) &&
    decide (d + 1 < B) && decide (B < A) && decide (n * (d + 1) < B * B)

/-- A passing `admissibleFast` test implies admissible parameters. -/
theorem admissible_of_fast {n d A m D B : ℕ} (h : admissibleFast n d A m D B = true) :
    IntegerAffineParams n d A m D B := by
  simp only [admissibleFast, Bool.and_eq_true, decide_eq_true_eq] at h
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
def foldRoundOK (q κ R k Aend j m D B budget : ℕ) : Bool :=
  let n := roundN κ R
  let d := roundD κ k
  let A := roundA k Aend j
  admissibleFast n d A m D B && decide (n * d < (A - 1) * (A - 1)) &&
    decide (n * (n - 1) / 2 ≤ q) &&
    decide (Code.pairwiseJohnsonListBound n (d + 1) B +
        2 * Code.pairwiseJohnsonListBound n d (A - 1) ≤ budget) &&
    decide (D ^ 2 * (A - B) ^ 2 + 4 * d ^ 2 * integerRootBudget d A m D ^ 2 * D ^ 3 * n ^ 2 ≤
      (budget - Code.pairwiseJohnsonListBound n (d + 1) B -
          2 * Code.pairwiseJohnsonListBound n d (A - 1)) * q * (A - B) ^ 2)

/-- **Soundness of the round check.** Over a field of `q > 0` elements, a passing round has
admissible parameters, the gap `n d < (A - 1)²`, and the fold row
`q ⋅ integerAffineCount + 2 J(n, d, A - 1) q² ≤ budget q²` in `ℚ`. This is only the numerical
inequality. By `ReedSolomon.card_foldBadR_le_nAff'`, it bounds the escapes of a round by
`budget ⋅ q` only when every pair of the list at threshold `A - 1` that satisfies the predicate
`Bp` also violates the original claim. Under that hypothesis, a uniform challenge in `F²` with
`|F| = q` escapes with probability at most `budget / q`. -/
theorem foldRoundOK_sound {q κ R k Aend j m D B budget : ℕ} (hq : 0 < q)
    (h : foldRoundOK q κ R k Aend j m D B budget = true) :
    IntegerAffineParams (roundN κ R) (roundD κ k) (roundA k Aend j) m D B ∧
      roundN κ R * roundD κ k < (roundA k Aend j - 1) * (roundA k Aend j - 1) ∧
      (q : ℚ) * integerAffineCount q (roundN κ R) (roundD κ k) (roundA k Aend j) m D B +
          2 * (Code.pairwiseJohnsonListBound (roundN κ R) (roundD κ k) (roundA k Aend j - 1) : ℚ) *
            (q : ℚ) ^ 2 ≤
        budget * (q : ℚ) ^ 2 := by
  simp only [foldRoundOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hfast, hgap⟩, hchoose⟩, hbud⟩, hcomb⟩ := h
  have hadm := admissible_of_fast hfast
  refine ⟨hadm, hgap, ?_⟩
  set n := roundN κ R
  set d := roundD κ k
  set A := roundA k Aend j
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
`ReedSolomon.foldRoundOK` for round `i + 1`. -/
def levelOK (q budget : ℕ) (lv : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) : Bool :=
  lv.2.2.2.2.length == lv.2.2.1 &&
    lv.2.2.2.2.zipIdx.all fun wi ↦
      foldRoundOK q lv.1 lv.2.1 lv.2.2.1 lv.2.2.2.1 (wi.2 + 1) wi.1.1 wi.1.2.1 wi.1.2.2 budget

/-- A passing level has exactly `k` witnesses, and the witness at index `i` passes the check of
round `i + 1`. -/
theorem levelOK_round {q budget κ R k Aend : ℕ} {rounds : List (ℕ × ℕ × ℕ)}
    (h : levelOK q budget (κ, R, k, Aend, rounds) = true) (i : ℕ) (hi : i < rounds.length) :
    rounds.length = k ∧ foldRoundOK q κ R k Aend (i + 1) rounds[i].1 rounds[i].2.1 rounds[i].2.2
      budget = true := by
  unfold levelOK at h
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have hmem : (rounds[i], i) ∈ rounds.zipIdx := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simpa using hi, by simp⟩
  have hround := h.2 (rounds[i], i) hmem
  dsimp only at hround
  exact ⟨h.1, hround⟩

end ReedSolomon
