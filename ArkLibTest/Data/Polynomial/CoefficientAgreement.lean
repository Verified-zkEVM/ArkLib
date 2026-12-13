/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Data.Polynomial.CoefficientAgreement
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for agreement counts of coefficient vectors

This file tests `ArkLib.Data.Polynomial.CoefficientAgreement` over `ZMod 5`. Each count is
computed and meets its bound with equality: a discrepancy `(1, 0, 4)` batches to zero at the two
challenges `±1`, the lines `x` and `0` agree at one point, and the quadratics `x ^ 2 - 1` and `0`
agree at two points. A zero discrepancy batches to zero at every challenge, which shows that the
batching count needs a nonzero entry.
-/

open Finset Polynomial

private instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-! ### Evaluation of `Polynomial.ofFn` -/

example : (ofFn 3 ![(1 : ℤ), 2, 3]).eval 2 = 17 := by
  rw [eval_ofFn]
  simp [Fin.sum_univ_three]

/-! ### Batching -/

-- `1 + 4 λ ^ 2 = 0` in `ZMod 5` exactly at `λ = 1` and `λ = 4`: two challenges, `J - 1` for
-- `J = 3`.
/-- info: 2 -/
#guard_msgs in
#eval (univ.filter fun l : ZMod 5 ↦
  ∑ t : Fin 3, ![(1 : ZMod 5), 0, 4] t * l ^ (t : ℕ) = 0).card

example : (univ.filter fun l : ZMod 5 ↦
    ∑ t : Fin 3, ![(1 : ZMod 5), 0, 4] t * l ^ (t : ℕ) = 0).card ≤ 2 :=
  card_powerBatch_eq_zero_le ![1, 0, 4] ⟨0, by decide⟩

-- A zero discrepancy batches to zero at all `5` challenges, more than `J - 1 = 2`.
/-- info: 5 -/
#guard_msgs in
#eval (univ.filter fun l : ZMod 5 ↦
  ∑ t : Fin 3, (0 : Fin 3 → ZMod 5) t * l ^ (t : ℕ) = 0).card

-- The specific vector `![3]` gives a nonzero constant, which never batches to zero.
example : (univ.filter fun l : ZMod 5 ↦
    ∑ t : Fin 1, ![(3 : ZMod 5)] t * l ^ (t : ℕ) = 0).card = 0 :=
  Nat.le_zero.mp (card_powerBatch_eq_zero_le ![3] ⟨0, by decide⟩)

/-! ### Low-degree agreement -/

-- The lines `x` and `0` (`d = 1`) agree only at `x = 0`.
/-- info: 1 -/
#guard_msgs in
#eval (univ.filter fun x : ZMod 5 ↦ ∑ i : Fin 2, ![(0 : ZMod 5), 1] i * x ^ (i : ℕ) =
  ∑ i : Fin 2, ![(0 : ZMod 5), 0] i * x ^ (i : ℕ)).card

example : (univ.filter fun x : ZMod 5 ↦ ∑ i : Fin 2, ![(0 : ZMod 5), 1] i * x ^ (i : ℕ) =
    ∑ i : Fin 2, ![(0 : ZMod 5), 0] i * x ^ (i : ℕ)).card ≤ 1 :=
  card_polyEval_eq_le _ _ (by decide)

-- Distinct constants (`d = 0`) agree nowhere.
example : (univ.filter fun x : ZMod 5 ↦ ∑ i : Fin 1, ![(1 : ZMod 5)] i * x ^ (i : ℕ) =
    ∑ i : Fin 1, ![(2 : ZMod 5)] i * x ^ (i : ℕ)).card = 0 :=
  Nat.le_zero.mp (card_polyEval_eq_le _ _ (by decide))

/-! ### Quadratics in Horner form -/

/-- The coefficients of `x ^ 2 - 1` in Horner order. -/
private def quad : Fin 3 → ZMod 5 := ![4, 0, 1]

-- `4 + x (0 + x · 1) = x ^ 2 - 1` and `0` agree at `x = 1` and `x = 4`.
/-- info: 2 -/
#guard_msgs in
#eval (univ.filter fun x : ZMod 5 ↦
  quad 0 + x * (quad 1 + x * quad 2) = (0 : Fin 3 → ZMod 5) 0 + x * (0 + x * 0)).card

example : (univ.filter fun x : ZMod 5 ↦
    quad 0 + x * (quad 1 + x * quad 2) =
      (0 : Fin 3 → ZMod 5) 0 + x * ((0 : Fin 3 → ZMod 5) 1 + x * (0 : Fin 3 → ZMod 5) 2)).card ≤
    2 :=
  card_quadratic_eq_le quad 0 (by decide)
