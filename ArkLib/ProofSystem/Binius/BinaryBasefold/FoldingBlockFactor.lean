/-
Copyright (c) 2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao
-/
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Basic.NNReal.Basic

/-!
# The folding coefficient of Binary Basefold

Binary Basefold folds `ϑ` rounds per block, and the folding error of block `b` is `ϑ` times the
size `2 ^ (ℓ + R - ϑ(b + 1))` of the domain at the end of the block, over `|L|`. Over the blocks
these sizes form a geometric series with ratio `2^ϑ`, and the folding error sums to at most
`ϑ / (2^ϑ - 1) · 2 ^ (ℓ + R) / |L|`. This is the geometric series in the proof of [DP24],
Proposition 4.23, and the coefficient in [DP24], section 5.2, equation (42).

## Main definitions

* `foldingBlockFactor ϑ`: the coefficient `ϑ / (2^ϑ - 1)`.

## Main statements

* `foldingBlockFactor_one`: folding one round per block gives coefficient `1`.
* `foldingBlockFactor_le_one`: the coefficient is at most `1` for every block size.
* `sum_two_pow_sub_le`: the sizes of the `B` block-end domains sum to at most
  `2 ^ (Bϑ + R) / (2^ϑ - 1)`.

## References

* [Diamond, B. E. and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary Towers*][DP24]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Binius.BinaryBasefold

open Finset
open scoped NNReal

/-- **The folding coefficient** `ϑ / (2^ϑ - 1)` of the folding error of Binary Basefold with `ϑ`
rounds per block: the folding errors of the blocks sum to at most this coefficient times
`2 ^ (ℓ + R) / |L|`. -/
noncomputable def foldingBlockFactor (ϑ : ℕ) : ℝ≥0 :=
  (ϑ : ℝ≥0) / ((2 : ℝ≥0) ^ ϑ - 1)

/-- Folding one round per block gives coefficient one. -/
@[simp] theorem foldingBlockFactor_one : foldingBlockFactor 1 = 1 := by
  norm_num [foldingBlockFactor]
  rw [← one_add_one_eq_two, add_tsub_cancel_right]

/-- The folding coefficient is at most one, so replacing it by one gives a bound that does not
depend on the block size. -/
theorem foldingBlockFactor_le_one (ϑ : ℕ) : foldingBlockFactor ϑ ≤ 1 := by
  have h : (ϑ : ℝ≥0) + 1 ≤ 2 ^ ϑ := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := ϑ))
  exact div_le_one_of_le₀ (le_tsub_of_add_le_right h) zero_le

/-- **The sizes of the block-end domains.** With `B` blocks of `ϑ ≥ 1` rounds and rate `R`, the
domain at the end of block `b < B` has size `2 ^ (Bϑ + R - (bϑ + ϑ))`. These sizes form a
geometric series with ratio `2^ϑ` in reverse order, and their sum is at most
`2 ^ (Bϑ + R) / (2^ϑ - 1)`. -/
theorem sum_two_pow_sub_le (B ϑ R : ℕ) [NeZero ϑ] :
    (∑ b ∈ range B, (2 : ℝ≥0) ^ (B * ϑ + R - (b * ϑ + ϑ))) ≤
      (2 : ℝ≥0) ^ (B * ϑ + R) / ((2 : ℝ≥0) ^ ϑ - 1) := by
  have hterm (b : ℕ) (hb : b ∈ range B) :
      (2 : ℝ≥0) ^ (B * ϑ + R - (b * ϑ + ϑ)) = 2 ^ R * (2 ^ ϑ) ^ (B - 1 - b) := by
    rw [mem_range] at hb
    rw [← pow_mul, ← pow_add]
    congr 1
    have h2 : (B - 1 - b) * ϑ + (b * ϑ + ϑ) = B * ϑ := by
      rw [← Nat.succ_mul, ← Nat.add_mul]
      congr 1
      omega
    rw [mul_comm ϑ]
    omega
  rw [sum_congr rfl hterm, ← mul_sum, sum_range_reflect (fun u => (2 ^ ϑ) ^ u) B]
  have hbase : (1 : ℝ≥0) < 2 ^ ϑ := one_lt_pow₀ (by norm_num) (NeZero.ne ϑ)
  have hgeom := geom_sum_mul_add ((2 : ℝ≥0) ^ ϑ - 1) B
  rw [tsub_add_cancel_of_le hbase.le, ← pow_mul, mul_comm ϑ B] at hgeom
  rw [le_div_iff₀ (tsub_pos_of_lt hbase), mul_assoc, add_comm (B * ϑ) R, pow_add]
  gcongr
  rw [← hgeom]
  exact le_self_add

end Binius.BinaryBasefold
