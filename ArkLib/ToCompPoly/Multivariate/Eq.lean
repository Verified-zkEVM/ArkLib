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

## Main definitions

* `CPoly.CMvPolynomial.eqPolynomial`: the computable equality polynomial `eq(τ, ·)`.

## Main results

* `CPoly.CMvPolynomial.fromCMvPolynomial_eqPolynomial`: the move to Mathlib polynomials sends
  `eqPolynomial τ` to `MvPolynomial.eqPolynomial τ`.
* `CPoly.CMvPolynomial.eval_eqPolynomial`: the value of `eq(τ, ·)` at a point.
* `CPoly.CMvPolynomial.degreeOf_eqPolynomial_le`: `eq(τ, ·)` has degree at most `1` in each
  variable.
* `CPoly.CMvPolynomial.partialEvalFirst_eqPolynomial`: fixing the first variable of `eq(τ, ·)` to
  `r` leaves the scalar `τ 0 * r + (1 - τ 0) * (1 - r)` times `eq(Fin.tail τ, ·)`.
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

end CPoly.CMvPolynomial
