/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Data.Fintype.Prod

/-!
# The fraction of large fibers

If at most an `ε` fraction of the pairs `(x, y) : X × Y` satisfy a predicate `P`, then at most an
`ε / δ` fraction of the first coordinates `x` have more than a `δ` fraction of `y` with `P (x, y)`.
This is Markov's inequality for the fiber fraction of a uniform `x`.

## Main statements

* `Finset.card_filter_fiber_gt_div_le`: the fraction of first coordinates whose fiber fraction
  exceeds `δ` is at most `ε / δ`.
-/

@[expose] public section

namespace Finset

open scoped ENNReal

open Classical in
/-- **Markov's inequality for fibers.** If the fraction of pairs that satisfy `P` is at most `ε`,
then the fraction of first coordinates `x` whose fiber `{y | P (x, y)}` has fraction more than `δ`
is at most `ε / δ`. -/
theorem card_filter_fiber_gt_div_le {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (P : X × Y → Prop) {δ ε : ℝ≥0∞} (hδ : 0 < δ)
    (h : ((univ.filter P).card : ℝ≥0∞) / Fintype.card (X × Y) ≤ ε) :
    ((univ.filter fun x : X => δ <
      ((univ.filter fun y : Y => P (x, y)).card : ℝ≥0∞) / Fintype.card Y).card : ℝ≥0∞) /
        Fintype.card X ≤ ε / δ := by
  by_cases ht : δ = ⊤
  · simp [ht]
  let s := univ.filter fun x : X => δ <
    ((univ.filter fun y : Y => P (x, y)).card : ℝ≥0∞) / Fintype.card Y
  have hc : (univ.filter P).card =
      ∑ x : X, (univ.filter fun y : Y => P (x, y)).card := by
    simp only [card_filter, Fintype.sum_prod_type]
  rw [ENNReal.le_div_iff_mul_le (.inl hδ.ne') (.inl ht), ← ENNReal.mul_div_right_comm]
  refine le_trans ?_ h
  rw [hc, Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv _ (_ * _),
    ENNReal.mul_inv (by simp) (by simp), mul_comm (Fintype.card X : ℝ≥0∞)⁻¹,
    ← mul_assoc, ← div_eq_mul_inv, ← div_eq_mul_inv]
  refine ENNReal.div_le_div_right ?_ _
  rw [Nat.cast_sum, ENNReal.sum_div]
  calc
    (s.card : ℝ≥0∞) * δ = ∑ _ ∈ s, δ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ s) (by intros; exact zero_le)
      |>.trans' (sum_le_sum fun x hx => (mem_filter.mp hx).2.le)

end Finset
