/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Data.Polynomial.UniversalHenselNumerator.Bounds
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the universal Hensel numerator bounds

This file tests the results of `ArkLib.Data.Polynomial.UniversalHenselNumerator.Bounds`, ported
from leanVM.

The equation `U² + 2U - (W² + 2W) = 0` has the polynomial root `U = W`, with slope `2`. After the
substitution `W = 4w`, `U = 2ε(w)`, the root is `ε = 2w`. Correctness then gives the first two
numerators `2` and `0`; a direct evaluation of the recurrence confirms the first.

Over `ℚ[Y]`, the equation `U² + Y U - Y² W` meets the degree hypotheses with `h = 2` and slope `Y`.
Its first numerator is `Y²`, of total degree `2 = 1 + (2 · 1 - 1)(2 - 1)`, so the degree bound is
attained.

## References

* `Polynomial.UniversalHenselNumerator.eq_numerators_of_root` gives the numerators `2` and `0`.
* `Polynomial.UniversalHenselNumerator.totalDegree_numerators_le` gives the degree bound.
* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26], Lemma 3.11.
-/

open Polynomial Polynomial.UniversalHenselNumerator

/-- The coefficients of a power of a constant. -/
private theorem coeff_C_pow {R : Type*} [CommSemiring R] (a : R) (n k : ℕ) :
    (C a ^ n).coeff k = if k = 0 then a ^ n else 0 := by
  rw [← C_pow, coeff_C]

/-- The coefficients of a power of a constant times `X`. -/
private theorem coeff_C_pow_mul_X {R : Type*} [CommSemiring R] (a : R) (n k : ℕ) :
    (C a ^ n * X).coeff k = if k = 1 then a ^ n else 0 := by
  rw [← C_pow, coeff_C_mul_X]

/-- The shifted equation `U² + 2U - (W² + 2W)`, with `U` outer. -/
private noncomputable def quadShift : ℚ[X][X] :=
  X ^ 2 + C 2 * X - C (X ^ 2 + C 2 * X)

private theorem quadShift_coeff_one_zero : (quadShift.coeff 1).coeff 0 = 2 := by
  simp [quadShift, coeff_C_pow, coeff_C]

private theorem natDegree_quadShift_le : quadShift.natDegree ≤ 2 := by
  unfold quadShift
  compute_degree

/-- The root `ε = 2w` solves the scaled equation `(2ε)² + 2(2ε) - (16w² + 8w) = 0`. -/
private theorem quadShift_root :
    (quadShift.map (compRingHom (C ((2 : ℚ) ^ 2) * X))).eval (C 2 * (C 2 * X)) = 0 := by
  simp [quadShift, map_ofNat]
  ring

-- Correctness gives the first numerator `ε₁ = 2`.
example : numerators quadShift 2 2 1 = 2 := by
  have h := eq_numerators_of_root quadShift 2 two_ne_zero quadShift_coeff_one_zero
    natDegree_quadShift_le (C 2 * X) (by simp) quadShift_root 1 le_rfl
  rw [← h]
  simp

-- Correctness gives the second numerator `ε₂ = 0`.
example : numerators quadShift 2 2 2 = 0 := by
  have h := eq_numerators_of_root quadShift 2 two_ne_zero quadShift_coeff_one_zero
    natDegree_quadShift_le (C 2 * X) (by simp) quadShift_root 2 (by norm_num)
  rw [← h]
  simp

-- The recurrence evaluated directly agrees with the first coefficient of the root.
example : numerators quadShift 2 2 1 = 2 := by
  norm_num [numerators_succ, numeratorStep, residualTerm, positivePrefix, quadShift,
    Finset.sum_range_succ, coeff_C_pow, coeff_C, coeff_one]

/-- The variable `Y` of `ℚ[Y]`. -/
private noncomputable abbrev Y : MvPolynomial (Fin 1) ℚ := MvPolynomial.X 0

/-- The shifted equation `U² + Y U - Y² W` over `ℚ[Y]`, with `U` outer. -/
private noncomputable def slopeShift : (MvPolynomial (Fin 1) ℚ)[X][X] :=
  X ^ 2 + C (C Y) * X - C (C (Y ^ 2) * X)

/-- The coefficient of `W ^ a U ^ b` has total degree at most `2 - b`. -/
private theorem slopeShift_degrees (a b : ℕ) (hb : b ≤ 2) :
    ((slopeShift.coeff b).coeff a).totalDegree + b ≤ 2 := by
  interval_cases b <;>
    simp [slopeShift, coeff_C_pow, coeff_C, coeff_one, coeff_C_pow_mul_X] <;>
    split_ifs <;> simp [Y, MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X_pow]

-- With `h = 2` and `n = 3`, the bound is `1 + (2 · 3 - 1)(2 - 1) = 6`.
example : (numerators slopeShift Y 2 3).totalDegree ≤ 6 :=
  totalDegree_numerators_le slopeShift Y slopeShift_degrees
    (by simp [Y, MvPolynomial.totalDegree_X]) 3 (by norm_num)

/-- The first numerator is `Y²`. -/
private theorem numerators_slopeShift_one : numerators slopeShift Y 2 1 = Y ^ 2 := by
  norm_num [numerators_succ, numeratorStep, residualTerm, positivePrefix, slopeShift,
    Finset.sum_range_succ, coeff_C_pow, coeff_C, coeff_one]

-- The first numerator attains the bound `1 + (2 · 1 - 1)(2 - 1) = 2`.
example : (numerators slopeShift Y 2 1).totalDegree = 1 + (2 * 1 - 1) * (2 - 1) := by
  rw [numerators_slopeShift_one, MvPolynomial.totalDegree_X_pow]
