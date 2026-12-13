/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.ToCompPoly.Multilinear.Collision
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for collisions of CompPoly multilinear tables

This file tests `ArkLib.ToCompPoly.Multilinear.Collision` over `ZMod 5`. It computes collision
counts with `evalMle` and compares them with the bounds.

* With `κ = 0` two distinct tables never collide, and the bound is `0`.
* With `κ = 1` the lines `x`, `0` and `1 - x` collide pairwise at the three points `0`, `1` and
  `3`, one point per unordered pair. The set count meets `choose 3 2 * 1 = 3` with equality.
* A decoder that is injective on the list but not everywhere gives the same count. A decoder that
  sends two list members to one table makes every point collide, so the bound needs injectivity on
  the list.
* With `κ = 2` the table of `x₀ x₁` and the zero table agree at the `9` points where `x₀ = 0` or
  `x₁ = 0`, below the bound `2 * 5 = 10`.
-/

open Finset CompPoly CMlPolynomialEval

private instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private instance (κ : ℕ) : DecidableEq (CMlPolynomialEval (ZMod 5) κ) :=
  inferInstanceAs (DecidableEq (Vector (ZMod 5) (2 ^ κ)))

/-! ### The number of points -/

example : Fintype.card (Vector (ZMod 5) 2) = 25 := by
  rw [Fintype.card_arrayVector, ZMod.card]
  norm_num

/-! ### Two tables -/

/-- The table of the line `x` in one variable. -/
private def lineX : CMlPolynomialEval (ZMod 5) 1 := #v[0, 1]

/-- The zero table in one variable. -/
private def lineZero : CMlPolynomialEval (ZMod 5) 1 := #v[0, 0]

/-- The table of the line `1 - x` in one variable. -/
private def lineOneSubX : CMlPolynomialEval (ZMod 5) 1 := #v[1, 0]

/-- The constant table `1` in zero variables. -/
private def constOne : CMlPolynomialEval (ZMod 5) 0 := #v[1]

/-- The constant table `2` in zero variables. -/
private def constTwo : CMlPolynomialEval (ZMod 5) 0 := #v[2]

-- `κ = 0`: distinct one-entry tables have distinct constant extensions.
/-- info: 0 -/
#guard_msgs in
#eval (univ.filter fun z : Vector (ZMod 5) 0 ↦ evalMle constOne z = evalMle constTwo z).card

example :
    (univ.filter fun z : Vector (ZMod 5) 0 ↦ evalMle constOne z = evalMle constTwo z).card = 0 :=
  Nat.le_zero.mp ((card_evalMle_eq_le (g := constOne) (g' := constTwo) (by decide)).trans_eq
    (zero_mul _))

-- `κ = 1`: the lines `x` and `0` agree only at `0`, meeting the bound `1 * 5 ^ 0 = 1`.
/-- info: 1 -/
#guard_msgs in
#eval (univ.filter fun z : Vector (ZMod 5) 1 ↦ evalMle lineX z = evalMle lineZero z).card

example : (univ.filter fun z : Vector (ZMod 5) 1 ↦ evalMle lineX z = evalMle lineZero z).card ≤
    1 * 5 ^ 0 :=
  (card_evalMle_eq_le (g := lineX) (g' := lineZero) (by decide)).trans_eq (by rw [ZMod.card])

/-- The table of `x₀ x₁` in two variables. -/
private def prodTable : CMlPolynomialEval (ZMod 5) 2 := #v[0, 0, 0, 1]

-- `κ = 2`: `x₀ x₁` vanishes at the `5 + 5 - 1 = 9` points with a zero coordinate.
/-- info: 9 -/
#guard_msgs in
#eval (univ.filter fun z : Vector (ZMod 5) 2 ↦
  evalMle prodTable z = evalMle (#v[0, 0, 0, 0] : CMlPolynomialEval (ZMod 5) 2) z).card

example : (univ.filter fun z : Vector (ZMod 5) 2 ↦
    evalMle prodTable z = evalMle (#v[0, 0, 0, 0] : CMlPolynomialEval (ZMod 5) 2) z).card ≤
    2 * 5 ^ 1 :=
  (card_evalMle_eq_le (g := prodTable) (g' := #v[0, 0, 0, 0]) (by decide)).trans_eq
    (by rw [ZMod.card])

/-! ### Finite sets of tables -/

/-- The three lines `x`, `0` and `1 - x`. -/
private def lines : Finset (CMlPolynomialEval (ZMod 5) 1) := {lineX, lineZero, lineOneSubX}

-- Each unordered pair collides at one point: `x = 0` at `0`, `0 = 1 - x` at `1` and `x = 1 - x`
-- at `3`. Summing over ordered pairs would give a bound of 6 instead of 3.
/-- info: 3 -/
#guard_msgs in
#eval (univ.filter fun z : Vector (ZMod 5) 1 ↦
  ∃ g ∈ lines, ∃ g' ∈ lines, g ≠ g' ∧ evalMle g z = evalMle g' z).card

/-- info: 3 -/
#guard_msgs in
#eval lines.card

example : (univ.filter fun z : Vector (ZMod 5) 1 ↦
    ∃ g ∈ lines, ∃ g' ∈ lines, g ≠ g' ∧ evalMle g z = evalMle g' z).card ≤
    Nat.choose 3 2 * (1 * 5 ^ 0) :=
  (card_ood_collision_le lines).trans_eq (by rw [ZMod.card, show lines.card = 3 by decide])

/-! ### Decoded lists -/

/-- A decoder from `Fin 4` that is injective on `{0, 1, 2}` but sends `3` to the table of `x`. -/
private def decode : Fin 4 → CMlPolynomialEval (ZMod 5) 1 := ![lineX, lineZero, lineOneSubX, lineX]

/-- info: 3 -/
#guard_msgs in
#eval (univ.filter fun z : Vector (ZMod 5) 1 ↦
  ∃ U ∈ ({0, 1, 2} : Finset (Fin 4)), ∃ U' ∈ ({0, 1, 2} : Finset (Fin 4)),
    U ≠ U' ∧ evalMle (decode U) z = evalMle (decode U') z).card

example : (univ.filter fun z : Vector (ZMod 5) 1 ↦
    ∃ U ∈ ({0, 1, 2} : Finset (Fin 4)), ∃ U' ∈ ({0, 1, 2} : Finset (Fin 4)),
      U ≠ U' ∧ evalMle (decode U) z = evalMle (decode U') z).card ≤
    Nat.choose 3 2 * (1 * 5 ^ 0) :=
  (card_ood_collision_image_le ({0, 1, 2} : Finset (Fin 4)) decode (by decide)).trans_eq
    (by rw [ZMod.card]; rfl)

-- On `{0, 3}` the decoder is not injective: both members decode to `x`, which collides with
-- itself at all `5` points, more than the bound `choose 2 2 * 1 = 1`.
/-- info: 5 -/
#guard_msgs in
#eval (univ.filter fun z : Vector (ZMod 5) 1 ↦
  ∃ U ∈ ({0, 3} : Finset (Fin 4)), ∃ U' ∈ ({0, 3} : Finset (Fin 4)),
    U ≠ U' ∧ evalMle (decode U) z = evalMle (decode U') z).card
