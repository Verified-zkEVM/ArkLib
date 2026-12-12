/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Data.Polynomial.FrobeniusMap
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-stage Frobenius map acceptance tests

Check the Frobenius expansion at several shifts, including the degenerate shift `0` and a shift
larger than `m`. Specialize the soundness count to the shift `s = m` and derive the error `2 / q`.
Compute bad-challenge counts over `ZMod 2`, including a zero family, where every challenge pair is
bad. Over `ZMod 2` the error `2 / q` is `1`, so these counts check the computation, not the bound.
-/

open Finset FrobeniusMap

/-! ### The expansion at an arbitrary shift -/

section Expansion

variable {R : Type*} [CommRing R] [CharP R 2]

-- Shift `3` with `n = m = 2`: the exponents are `0, 1, 3, 4`.
example (f g : Fin 2 → R) (a : R) :
    frobPhi 3 f g a =
      f 0 * g 0 * a + f 0 * g 1 * a ^ 2 + (f 1 * g 0 ^ 8 * a ^ 8 + f 1 * g 1 ^ 8 * a ^ 16) := by
  rw [frobPhi_eq_sum]
  simp [Fin.sum_univ_two]

-- Shift `0`: every outer term repeats the inner stage.
example (f : Fin 3 → R) (g : Fin 2 → R) (a : R) :
    frobPhi 0 f g a = ∑ p : Fin 3, ∑ b : Fin 2, f p * g b * a ^ 2 ^ (b : ℕ) := by
  rw [frobPhi_eq_sum]
  simp

-- The expansion through a family, at shift `m = 2`.
example (f g : Fin 2 → R) (w δ : Fin 3 → R) :
    ∑ i, w i * frobPhi 2 f g (δ i) =
      f 0 * (g 0 * frobPair univ w δ 0 + g 1 * frobPair univ w δ 1) +
        f 1 * (g 0 ^ 4 * frobPair univ w δ 2 + g 1 ^ 4 * frobPair univ w δ 3) := by
  rw [sum_frobPhi]
  simp [Fin.sum_univ_two]

-- Additivity through the bundled homomorphism.
example (s : ℕ) (f g : Fin 2 → R) (a b : R) :
    frobPhiHom s f g (a - b) = frobPhi s f g a - frobPhi s f g b := by
  rw [map_sub, frobPhiHom_apply, frobPhiHom_apply]

end Expansion

/-! ### Shift `m` and the error `2 / q` -/

section Error

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

-- With shift `m`, a nonzero pairing below `n * m` gives the error `2 / q` among `q ^ (n + m)`
-- challenge pairs.
example {ι : Type*} (S : Finset ι) (w δ : ι → F) {n m k : ℕ} (hk : k < n * m)
    (h : frobPair S w δ k ≠ 0) :
    (#{fg : (Fin n → F) × (Fin m → F) | ∑ i ∈ S, w i * frobPhi m fg.1 fg.2 (δ i) = 0} : ℚ) /
        (Fintype.card F : ℚ) ^ (n + m) ≤ 2 / Fintype.card F := by
  have hc := card_frobPhi_zero_le_of_lt S w δ hk h
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun hn ↦ by simp [hn] at hk
  have hc' : (#{fg : (Fin n → F) × (Fin m → F) |
      ∑ i ∈ S, w i * frobPhi m fg.1 fg.2 (δ i) = 0} : ℚ) ≤
        2 * (Fintype.card F : ℚ) ^ (n + m - 1) := by
    exact_mod_cast hc
  have hq : (0 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ (by positivity) hq, show n + m = (n + m - 1) + 1 by omega, pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right hc' hq.le]

-- The general count at shift `m` covers the exponent `m * p + b` for `p = 1` and `b = 2`.
example {ι : Type*} (S : Finset ι) (w δ : ι → F) (h : frobPair S w δ 5 ≠ 0) :
    #{fg : (Fin 2 → F) × (Fin 3 → F) | ∑ i ∈ S, w i * frobPhi 3 fg.1 fg.2 (δ i) = 0} ≤
      2 * Fintype.card F ^ 4 :=
  card_frobPhi_zero_le S w δ 3 ⟨1, 2, by simpa using h⟩

end Error

/-! ### Counts over `ZMod 2` -/

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

-- `n = m = 1` and `δ = 1`: the sum is `f * g`, which vanishes at 3 of the 4 pairs.
/-- info: 3 -/
#guard_msgs in
#eval #{fg : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2) |
  ∑ i : Fin 1, (1 : ZMod 2) * frobPhi 1 fg.1 fg.2 ((fun _ ↦ 1 : Fin 1 → ZMod 2) i) = 0}

-- `n = 1`, `m = 2` and `δ = 1`: the sum is `f₀ (g₀ + g₁)`, which vanishes at 6 of the 8 pairs,
-- within the bound `2 * 2 ^ 2`.
/-- info: 6 -/
#guard_msgs in
#eval #{fg : (Fin 1 → ZMod 2) × (Fin 2 → ZMod 2) |
  ∑ i : Fin 1, (1 : ZMod 2) * frobPhi 2 fg.1 fg.2 ((fun _ ↦ 1 : Fin 1 → ZMod 2) i) = 0}

example : #{fg : (Fin 1 → ZMod 2) × (Fin 2 → ZMod 2) |
    ∑ i : Fin 1, (1 : ZMod 2) * frobPhi 2 fg.1 fg.2 ((fun _ ↦ 1 : Fin 1 → ZMod 2) i) = 0} ≤
      2 * Fintype.card (ZMod 2) ^ (1 + 2 - 1) :=
  card_frobPhi_zero_le_of_lt univ (fun _ ↦ 1) (fun _ ↦ 1) (k := 1) (by norm_num)
    (by simp [frobPair])

-- The zero family has every pairing zero, and all 16 pairs are bad. Over `ZMod 2` the bound
-- `2 * 2 ^ (n + m - 1)` equals the number of pairs, so these counts only check the computation.
/-- info: 16 -/
#guard_msgs in
#eval #{fg : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) |
  ∑ i : Fin 1, (1 : ZMod 2) * frobPhi 2 fg.1 fg.2 ((fun _ ↦ 0 : Fin 1 → ZMod 2) i) = 0}
