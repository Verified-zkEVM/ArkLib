/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Plonk.Accumulator.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! # Degrees of the Plonk accumulator residuals

For wire and permutation polynomials of degree less than `n ≥ 2`, the Plonk numerator and
denominator have degree at most `3 (n - 1)`. The generic bound
`CyclicAccumulator.natDegree_recurrenceResidual_le` then gives the recurrence residual degree at
most `4 (n - 1)`.
-/

@[expose] public section

namespace Plonk

open Polynomial CyclicAccumulator
open scoped BigOperators

variable {F : Type} [Field F] {n : ℕ}

private theorem natDegree_degreeLT_le (p : degreeLT F n) : p.val.natDegree ≤ n - 1 := by
  by_cases hp : p.val = 0
  · simp [hp]
  · have hlt := (natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp p.property)
    omega

/-- For `n ≥ 2`, the numerator product has degree at most `3(n - 1)`. -/
theorem degree_accumulatorNumerator_le (hn : 2 ≤ n) (a : Fin 3 → degreeLT F n)
    (k : Fin 3 → F) (β γ : F) :
    (accumulatorNumerator a k β γ).degree ≤ (3 * (n - 1) : ℕ) := by
  have hf (c : Fin 3) : ((a c).val + C (β * k c) * X + C γ).natDegree ≤ n - 1 := by
    rw [natDegree_add_C]
    apply natDegree_add_le_of_degree_le (natDegree_degreeLT_le (a c))
    exact (natDegree_C_mul_le _ X).trans (by simp; omega)
  apply degree_le_of_natDegree_le
  unfold accumulatorNumerator
  refine (natDegree_prod_le _ _).trans ?_
  calc
    (∑ c : Fin 3, ((a c).val + C (β * k c) * X + C γ).natDegree) ≤
        (∑ _c : Fin 3, (n - 1)) := by
          apply Finset.sum_le_sum
          intro c _
          exact hf c
    _ = 3 * (n - 1) := by simp

/-- The denominator product has degree at most `3(n - 1)`. -/
theorem degree_accumulatorDenominator_le (a s : Fin 3 → degreeLT F n) (β γ : F) :
    (accumulatorDenominator a s β γ).degree ≤ (3 * (n - 1) : ℕ) := by
  have hf (c : Fin 3) : ((a c).val + C β * (s c).val + C γ).natDegree ≤ n - 1 := by
    rw [natDegree_add_C]
    exact natDegree_add_le_of_degree_le (natDegree_degreeLT_le (a c))
      ((natDegree_C_mul_le _ _).trans (natDegree_degreeLT_le (s c)))
  apply degree_le_of_natDegree_le
  unfold accumulatorDenominator
  refine (natDegree_prod_le _ _).trans ?_
  calc
    (∑ c : Fin 3, ((a c).val + C β * (s c).val + C γ).natDegree) ≤
        (∑ _c : Fin 3, (n - 1)) := by
          apply Finset.sum_le_sum
          intro c _
          exact hf c
    _ = 3 * (n - 1) := by simp

/-- Three degree-bounded wire columns and an accumulator give recurrence degree at most
`4(n - 1)` when `n ≥ 2`. -/
theorem degree_accumulatorRecurrenceResidual_le (hn : 2 ≤ n)
    (a s : Fin 3 → degreeLT F n) (k : Fin 3 → F) (β γ ω : F) (Z : degreeLT F n) :
    (recurrenceResidual ω (accumulatorNumerator a k β γ)
      (accumulatorDenominator a s β γ) Z.val).degree ≤ (4 * (n - 1) : ℕ) := by
  have hN := natDegree_le_of_degree_le (degree_accumulatorNumerator_le hn a k β γ)
  have hQ := natDegree_le_of_degree_le (degree_accumulatorDenominator_le a s β γ)
  apply degree_le_of_natDegree_le
  refine (natDegree_recurrenceResidual_le ω hN hQ Z.property).trans ?_
  rw [max_self]
  omega

end Plonk
