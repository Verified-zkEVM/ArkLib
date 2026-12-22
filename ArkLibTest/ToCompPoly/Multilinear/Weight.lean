/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.ToCompPoly.Multilinear.Weight
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.FinCases

/-!
# Tests for the equality weight across a ring homomorphism

This file tests `ArkLib.ToCompPoly.Multilinear.Weight`.

* Over `ZMod 7` it computes the extension of the equality weight `lagrangeBasis p` at a point and
  compares it with the product kernel.
* It pairs the equality weight over the Gaussian integers `ℤ[i]` with a table over `ℤ` read through
  `ℤ → ℤ[i]`. The table `(1, 2, 3, 4)` has extension `1 + x₀ + 2 x₁`, so at `p = (i, 2)` both sides
  are `5 + i`. The point has a coordinate outside the image of `ℤ`, so the pairing is a genuine
  cross-ring evaluation.
* It instantiates the integer-indexed pairing identity for a table over `ZMod 2` and a point over
  the extension field `GaloisField 2 2`, and maps a table over `ℤ` to `ZMod 2`.
-/

open Finset CompPoly CMlPolynomialEval

/-! ### The extension of the equality weight -/

/-- A point in two variables over `ZMod 7`. -/
private def p7 : Vector (ZMod 7) 2 := #v[2, 3]

/-- A second point in two variables over `ZMod 7`. -/
private def r7 : Vector (ZMod 7) 2 := #v[5, 4]

-- `(2 · 5 + (1 - 2)(1 - 5)) (3 · 4 + (1 - 3)(1 - 4)) = 14 · 18 = 0` in `ZMod 7`.
/-- info: 0 -/
#guard_msgs in
#eval evalMle (lagrangeBasis p7) r7

-- At `r = (5, 1)` the kernel is `(10 + 4)(3 + 0) = 42 = 0`, and at `r = (1, 1)` it is `2 · 3 = 6`.
/-- info: 6 -/
#guard_msgs in
#eval evalMle (lagrangeBasis p7) #v[1, 1]

example : evalMle (lagrangeBasis p7) #v[1, 1] = 6 := by
  rw [evalMle_lagrangeBasis]
  decide

/-! ### Pairing across `ℤ → ℤ[i]` -/

/-- The table of `1 + x₀ + 2 x₁` over `ℤ`, little-endian. -/
private def tableZ : CMlPolynomialEval ℤ 2 := #v[1, 2, 3, 4]

/-- The point `(i, 2)` over the Gaussian integers. -/
private def pointI : Vector GaussianInt 2 := #v[⟨0, 1⟩, ⟨2, 0⟩]

/-- The inner product of the equality weight at `pointI` with `tableZ`. -/
private def pairI : GaussianInt :=
  ∑ i : Fin (2 ^ 2), (lagrangeBasis pointI)[i] * Int.castRingHom GaussianInt tableZ[i]

/-- info: (5, 1) -/
#guard_msgs in
#eval (pairI.re, pairI.im)

/-- info: (5, 1) -/
#guard_msgs in
#eval ((eval₂Mle tableZ (Int.castRingHom GaussianInt) pointI).re,
  (eval₂Mle tableZ (Int.castRingHom GaussianInt) pointI).im)

example : pairI = eval₂Mle tableZ (Int.castRingHom GaussianInt) pointI :=
  sum_lagrangeBasis_mul_map_eq_eval₂Mle _ _ _

/-! ### Integer-indexed tables and an extension field -/

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

example (p : Fin 2 → GaloisField 2 2) (v : Fin (2 ^ 2) → ZMod 2) :
    ∑ j : Fin (2 ^ 2),
        MvPolynomial.eqTilde (finFunctionFinEquiv.symm j : Fin 2 → GaloisField 2 2) p *
          algebraMap (ZMod 2) (GaloisField 2 2) (v j) =
      MvPolynomial.eval₂ (algebraMap (ZMod 2) (GaloisField 2 2)) p (MvPolynomial.MLE' v) :=
  MvPolynomial.sum_eqTilde_mul_map_eq_eval₂_MLE' _ v p

-- Reducing the table `(1, 2, 3, 4)` modulo `2` gives the table `(1, 0, 1, 0)`.
example : MvPolynomial.map (Int.castRingHom (ZMod 2)) (MvPolynomial.MLE' ![(1 : ℤ), 2, 3, 4]) =
    MvPolynomial.MLE' (n := 2) ![1, 0, 1, 0] := by
  rw [MvPolynomial.map_MLE']
  congr 1
  funext i
  fin_cases i <;> rfl
