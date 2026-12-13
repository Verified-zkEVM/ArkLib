/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Data.MvPolynomial.MultilinearCollision
import ArkLib.ToCompPoly.Multilinear.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for collisions of multilinear extensions

This file tests `ArkLib.Data.MvPolynomial.MultilinearCollision` over `ZMod 5`. ArkLib's `MLE'` is
not computable, so the counts are computed after rewriting each extension into CompPoly's
evaluation with `CompPoly.CMlPolynomialEval.eval_ofFn_eq_MvPolynomial_MLE'`.

* With `κ = 0` two distinct tables never collide, and the bound is `0`.
* With `κ = 1` the lines `x`, `0` and `1 - x` collide pairwise at the three points `0`, `1` and
  `3`. The set count meets `choose 3 2 * 1 = 3` with equality.
* A decoder that is injective on the list but not everywhere gives the same bound.

The pair and finite-set counts are computed by `#eval` on CompPoly's evaluation, and a proved
identity rewrites the count of the extensions into that computable form. The decoded example
applies the bound directly.
-/

open Finset MvPolynomial

private instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-! ### Computable mirrors of the counts -/

/-- The number of points `z : Fin κ → ZMod 5` at which CompPoly's evaluations of the tables `v`
and `v'` agree. -/
private def agreeCount {κ : ℕ} (v v' : Fin (2 ^ κ) → ZMod 5) : ℕ :=
  (univ.filter fun z : Fin κ → ZMod 5 ↦
    CompPoly.CMlPolynomialEval.eval (Vector.ofFn v) (Vector.ofFn z) =
      CompPoly.CMlPolynomialEval.eval (Vector.ofFn v') (Vector.ofFn z)).card

/-- The agreement count of the multilinear extensions is the computable `agreeCount`. -/
private theorem card_eq_agreeCount {κ : ℕ} (v v' : Fin (2 ^ κ) → ZMod 5) :
    (univ.filter fun z : Fin κ → ZMod 5 ↦ eval z (MLE' v) = eval z (MLE' v')).card =
      agreeCount v v' := by
  simp only [agreeCount, CompPoly.CMlPolynomialEval.eval_ofFn_eq_MvPolynomial_MLE']

/-- The number of points `z : Fin κ → ZMod 5` at which CompPoly's evaluations of two distinct
members of `L` agree. -/
private def collisionCount {κ : ℕ} (L : Finset (Fin (2 ^ κ) → ZMod 5)) : ℕ :=
  (univ.filter fun z : Fin κ → ZMod 5 ↦ ∃ v ∈ L, ∃ v' ∈ L, v ≠ v' ∧
    CompPoly.CMlPolynomialEval.eval (Vector.ofFn v) (Vector.ofFn z) =
      CompPoly.CMlPolynomialEval.eval (Vector.ofFn v') (Vector.ofFn z)).card

/-- The collision count of the multilinear extensions is the computable `collisionCount`. -/
private theorem card_eq_collisionCount {κ : ℕ} (L : Finset (Fin (2 ^ κ) → ZMod 5)) :
    (univ.filter fun z : Fin κ → ZMod 5 ↦
      ∃ v ∈ L, ∃ v' ∈ L, v ≠ v' ∧ eval z (MLE' v) = eval z (MLE' v')).card =
      collisionCount L := by
  simp only [collisionCount, CompPoly.CMlPolynomialEval.eval_ofFn_eq_MvPolynomial_MLE']

/-! ### Tables -/

/-- The constant table `1` in zero variables. -/
private def constOne : Fin (2 ^ 0) → ZMod 5 := fun _ ↦ 1

/-- The constant table `2` in zero variables. -/
private def constTwo : Fin (2 ^ 0) → ZMod 5 := fun _ ↦ 2

/-- The table of the line `x`. -/
private def lineX : Fin (2 ^ 1) → ZMod 5 := fun j ↦ (j : ℕ)

/-- The zero table in one variable. -/
private def lineZero : Fin (2 ^ 1) → ZMod 5 := fun _ ↦ 0

/-- The table of the line `1 - x`. -/
private def lineOneSubX : Fin (2 ^ 1) → ZMod 5 := fun j ↦ 1 - (j : ℕ)

/-- The table of `x₀ x₁`: `1` at index `3` and `0` elsewhere. -/
private def prodTable : Fin (2 ^ 2) → ZMod 5 := fun j ↦ if (j : ℕ) = 3 then 1 else 0

/-! ### Degree and injectivity -/

example : (MLE' prodTable).totalDegree ≤ 2 :=
  (totalDegree_MLE_le _).trans_eq (Fintype.card_fin 2)

example : MLE' lineX ≠ MLE' lineZero :=
  MLE'_injective.ne (by decide)

/-! ### Two tables -/

-- `κ = 0`: distinct one-entry tables have distinct constant extensions.
/-- info: 0 -/
#guard_msgs in
#eval agreeCount constOne constTwo

example : agreeCount constOne constTwo = 0 := by
  rw [← card_eq_agreeCount]
  exact Nat.le_zero.mp ((card_eval_MLE'_eq_le (by decide)).trans_eq (zero_mul _))

-- `κ = 1`: the lines `x` and `0` agree only at `0`, meeting the bound `1 * 5 ^ 0 = 1`.
/-- info: 1 -/
#guard_msgs in
#eval agreeCount lineX lineZero

example : agreeCount lineX lineZero ≤ 1 * 5 ^ 0 := by
  rw [← card_eq_agreeCount]
  exact (card_eval_MLE'_eq_le (by decide)).trans_eq (by rw [ZMod.card])

-- `κ = 2`: `x₀ x₁` vanishes at the `9` points with a zero coordinate, below `2 * 5 ^ 1 = 10`.
/-- info: 9 -/
#guard_msgs in
#eval agreeCount prodTable 0

example : agreeCount prodTable 0 ≤ 2 * 5 ^ 1 := by
  rw [← card_eq_agreeCount]
  exact (card_eval_MLE'_eq_le (by decide)).trans_eq (by rw [ZMod.card])

-- The cube-indexed form: the line `x` and `0` on `Fin 1 → Fin 2` give the same bound.
example : (univ.filter fun z : Fin 1 → ZMod 5 ↦
    eval z (MLE (fun b : Fin 1 → Fin 2 ↦ ((b 0 : ℕ) : ZMod 5))) = eval z (MLE 0)).card ≤
    1 * 5 ^ 0 :=
  (card_eval_MLE_eq_le (fun h ↦ by simpa using congrFun h fun _ ↦ 1)).trans_eq
    (by rw [ZMod.card, Fintype.card_fin])

/-! ### Finite sets and decoded lists -/

/-- The three lines `x`, `0` and `1 - x`. -/
private def lines : Finset (Fin (2 ^ 1) → ZMod 5) := {lineX, lineZero, lineOneSubX}

-- Each unordered pair collides at one point: `x = 0` at `0`, `0 = 1 - x` at `1` and `x = 1 - x`
-- at `3`. The count meets `choose 3 2 * 1 = 3` with equality.
/-- info: 3 -/
#guard_msgs in
#eval collisionCount lines

example : collisionCount lines ≤ Nat.choose 3 2 * (1 * 5 ^ 0) := by
  rw [← card_eq_collisionCount]
  exact (card_eval_MLE'_collision_le lines).trans_eq
    (by rw [ZMod.card, show lines.card = 3 by decide])

/-- A decoder from `Fin 4` that is injective on `{0, 1, 2}` but sends `3` to the table of `x`. -/
private def decode : Fin 4 → Fin (2 ^ 1) → ZMod 5 := ![lineX, lineZero, lineOneSubX, lineX]

example : (univ.filter fun z : Fin 1 → ZMod 5 ↦
    ∃ U ∈ ({0, 1, 2} : Finset (Fin 4)), ∃ U' ∈ ({0, 1, 2} : Finset (Fin 4)),
      U ≠ U' ∧ eval z (MLE' (decode U)) = eval z (MLE' (decode U'))).card ≤
    Nat.choose 3 2 * (1 * 5 ^ 0) :=
  (card_eval_MLE'_collision_image_le _ decode (by decide)).trans_eq (by rw [ZMod.card]; rfl)
