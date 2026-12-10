/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Data.MvPolynomial.Multilinear
public import CompPoly.Multivariate.Eval
public import CompPoly.Multivariate.PartialEval

/-!
# The computable equality polynomial

This file defines `CPoly.CMvPolynomial.eqPolynomial τ`, the equality polynomial `eq(τ, ·)` in `k`
variables as a computable CompPoly polynomial, and relates it to ArkLib's Mathlib polynomial
`MvPolynomial.eqPolynomial τ`. Its value at `y` is `∏ i, (τ i * y i + (1 - τ i) * (1 - y i))`.

The definition is the direct product of the affine factors `(1 - τ i) + (2 τ i - 1) X i`, and
`#eval` expands its monomials. Building it as the image of `MvPolynomial.eqPolynomial τ` under
`CPoly.toCMvPolynomial` would make it noncomputable.

The file also defines `CPoly.CMvPolynomial.MLE v`, the multilinear extension of a table `v` on
the Boolean cube, as the sum of `v y` times `eq(y, ·)` over the points `y` of the cube. It is
computable for the same reason.

## Main definitions

* `CPoly.CMvPolynomial.eqPolynomial`: the computable equality polynomial `eq(τ, ·)`.
* `CPoly.CMvPolynomial.MLE`: the computable multilinear extension of a table on the Boolean cube,
  the sum of the table's values times `eq(y, ·)` over the points `y` of the cube.

## Main results

* `CPoly.CMvPolynomial.fromCMvPolynomial_eqPolynomial`: the move to Mathlib polynomials sends
  `eqPolynomial τ` to `MvPolynomial.eqPolynomial τ`.
* `CPoly.CMvPolynomial.eval_eqPolynomial`: the value of `eq(τ, ·)` at a point.
* `CPoly.CMvPolynomial.degreeOf_eqPolynomial_le`: `eq(τ, ·)` has degree at most `1` in each
  variable.
* `CPoly.CMvPolynomial.partialEvalFirst_eqPolynomial`: fixing the first variable of `eq(τ, ·)` to
  `r` leaves the scalar `τ 0 * r + (1 - τ 0) * (1 - r)` times `eq(Fin.tail τ, ·)`.
* `CPoly.CMvPolynomial.fromCMvPolynomial_MLE`, `CPoly.CMvPolynomial.eval_MLE_boolean`,
  `CPoly.CMvPolynomial.degreeOf_MLE_le`: the computable multilinear extension is ArkLib's
  `MvPolynomial.MLE`, takes the table's values on the cube and has degree at most `1` in each
  variable.
* `CPoly.CMvPolynomial.partialEvalFirst_MLE`: fixing the first variable of the multilinear
  extension of a table to `r` gives the multilinear extension of the table folded at `r`.
-/

@[expose] public section

namespace CPoly.CMvPolynomial

variable {R : Type*} [CommRing R] [BEq R] [LawfulBEq R] {k : ℕ}

/-- **The equality polynomial** `eq(τ, ·)` in `k` variables, the product over `i` of the affine
polynomials `(1 - τ i) + (2 τ i - 1) X i`. Its value at `y` is
`∏ i, (τ i * y i + (1 - τ i) * (1 - y i))` (`eval_eqPolynomial`), and it is ArkLib's
`MvPolynomial.eqPolynomial τ` (`fromCMvPolynomial_eqPolynomial`). On the Boolean cube it is the
indicator of `τ` when `τ` is Boolean, and in general `∑ y ∈ {0, 1}^k, eq(τ, y) G(y)` is the
multilinear extension of `G` on the cube, evaluated at `τ`. It is computable: `#eval` expands its
monomials. -/
def eqPolynomial (τ : Fin k → R) : CMvPolynomial k R :=
  ∏ i, (C (1 - τ i) + C (2 * τ i - 1) * X i)

/-- **The computable equality polynomial is ArkLib's equality polynomial.** The move to Mathlib
polynomials sends `eqPolynomial τ` to `MvPolynomial.eqPolynomial τ`, the product of the factors
`(1 - C (τ i)) * (1 - X i) + C (τ i) * X i`. -/
theorem fromCMvPolynomial_eqPolynomial (τ : Fin k → R) :
    fromCMvPolynomial (eqPolynomial τ) = MvPolynomial.eqPolynomial τ := by
  rw [eqPolynomial, fromCMvPolynomial_prod, MvPolynomial.eqPolynomial_expanded]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [CPoly.map_add, CPoly.map_mul, fromCMvPolynomial_C, fromCMvPolynomial_X]
  rw [MvPolynomial.C_sub, MvPolynomial.C_sub, MvPolynomial.C_mul, MvPolynomial.C_1,
    show (MvPolynomial.C 2 : MvPolynomial (Fin k) R) = 2 from map_ofNat _ 2]
  ring

/-- The value of `eq(τ, ·)` at `y` is `∏ i, (τ i * y i + (1 - τ i) * (1 - y i))`. -/
theorem eval_eqPolynomial (τ y : Fin k → R) :
    (eqPolynomial τ).eval y = ∏ i, (τ i * y i + (1 - τ i) * (1 - y i)) := by
  rw [eqPolynomial, eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

/-- `eq(τ, ·)` has degree at most `1` in each variable. -/
theorem degreeOf_eqPolynomial_le (τ : Fin k → R) (i : Fin k) :
    (eqPolynomial τ).degreeOf i ≤ 1 := by
  rw [congrFun (degreeOf_equiv (S := R) (p := eqPolynomial τ)) i,
    fromCMvPolynomial_eqPolynomial]
  exact MvPolynomial.eqPolynomial_degreeOf τ i

/-- **Fixing the first variable of `eq(τ, ·)`.** Setting the first variable to `r` turns
`eq(τ, ·)` into the scalar `τ 0 * r + (1 - τ 0) * (1 - r)` times `eq(Fin.tail τ, ·)`. -/
theorem partialEvalFirst_eqPolynomial (r : R) (τ : Fin (k + 1) → R) :
    partialEvalFirst r (eqPolynomial τ) =
      C (τ 0 * r + (1 - τ 0) * (1 - r)) * eqPolynomial (Fin.tail τ) := by
  rw [eqPolynomial, Fin.prod_univ_succ, ← partialEvalFirstHom_apply, _root_.map_mul, map_prod]
  simp only [partialEvalFirstHom_apply, partialEvalFirst_add, partialEvalFirst_mul,
    partialEvalFirst_C, partialEvalFirst_X_zero, partialEvalFirst_X_succ]
  congr 1
  change CHom _ + CHom _ * CHom _ = CHom _
  rw [← _root_.map_mul, ← _root_.map_add]
  congr 1
  ring

/-! ### Multilinear extensions of Boolean tables -/

/-- **The multilinear extension of a table on the Boolean cube**, as a computable polynomial: the
sum over `y : Fin k → Fin 2` of `v y` times `eq(y, ·)`. It is the unique polynomial with degree at
most `1` in each variable that takes the value `v y` at each point `y` of `{0, 1}^k`
(`eval_MLE_boolean`, `degreeOf_MLE_le`), and the move to Mathlib polynomials sends it to ArkLib's
`MvPolynomial.MLE v` (`fromCMvPolynomial_MLE`). It is computable: `#eval` expands its monomials. -/
def MLE (v : (Fin k → Fin 2) → R) : CMvPolynomial k R :=
  ∑ y : Fin k → Fin 2, C (v y) * eqPolynomial (fun i => ((y i : ℕ) : R))

/-- **The computable multilinear extension is ArkLib's multilinear extension.** The move to
Mathlib polynomials sends `MLE v` to `MvPolynomial.MLE v`. -/
theorem fromCMvPolynomial_MLE (v : (Fin k → Fin 2) → R) :
    fromCMvPolynomial (MLE v) = MvPolynomial.MLE v := by
  rw [MLE, fromCMvPolynomial_sum, MvPolynomial.MLE]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [CPoly.map_mul, fromCMvPolynomial_C, fromCMvPolynomial_eqPolynomial, mul_comm]

/-- The multilinear extension of `v` takes the value `v y` at each point `y` of the cube. -/
theorem eval_MLE_boolean (v : (Fin k → Fin 2) → R) (y : Fin k → Fin 2) :
    (MLE v).eval (fun i => ((y i : ℕ) : R)) = v y := by
  rw [eval_equiv, fromCMvPolynomial_MLE]
  exact MvPolynomial.MLE_eval_zeroOne y v

/-- The multilinear extension of a table has degree at most `1` in each variable. -/
theorem degreeOf_MLE_le (v : (Fin k → Fin 2) → R) (i : Fin k) : (MLE v).degreeOf i ≤ 1 := by
  rw [congrFun (degreeOf_equiv (S := R) (p := MLE v)) i, fromCMvPolynomial_MLE]
  exact MvPolynomial.MLE_degreeOf v i

/-- **Fixing the first variable of a multilinear extension folds the table.** Setting the first
variable of `MLE v` to `r` gives the multilinear extension of the folded table
`b ↦ (1 - r) · v(0, b) + r · v(1, b)` on the remaining `k` variables. Each term
`v y · eq(y, ·)` of `MLE v` becomes `v y` times the factor `(1 - r)` or `r` of `eq` at the first
coordinate `y 0` and `eq(Fin.tail y, ·)` (`partialEvalFirst_eqPolynomial`), and the two terms
with the same tail combine. -/
theorem partialEvalFirst_MLE (r : R) (v : (Fin (k + 1) → Fin 2) → R) :
    partialEvalFirst r (MLE v) =
      MLE fun b => (1 - r) * v (Fin.cons 0 b) + r * v (Fin.cons 1 b) := by
  have hmul (a c : R) : (C (a * c) : CMvPolynomial k R) = C a * C c :=
    _root_.map_mul CHom a c
  have hadd (a c : R) : (C (a + c) : CMvPolynomial k R) = C a + C c :=
    _root_.map_add CHom a c
  rw [MLE, ← partialEvalFirstHom_apply, map_sum,
    ← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
    ← Finset.sum_add_distrib, MLE]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Fin.consEquiv_apply, _root_.map_mul, partialEvalFirstHom_apply, partialEvalFirst_C,
    partialEvalFirst_eqPolynomial, Fin.cons_zero, Fin.tail_def, Fin.cons_succ, Fin.val_zero,
    Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, sub_zero, sub_self, add_zero,
    zero_add, hadd, hmul]
  ring

end CPoly.CMvPolynomial
