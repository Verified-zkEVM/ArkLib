/-
Copyright (c) 2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao
-/
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Basic.NNReal.Basic

/-!
# The closed-form knowledge error of Binary Basefold

[DP24], §5.2, equation (42), bounds the knowledge error of Construction 5.1, which includes
the batching loss `κ/|L|` of ring switching. Without that term, and with `ℓ′` renamed to `ℓ`, it
bounds the knowledge error of Binary Basefold by
`2ℓ/|L| + (ϑ/(2^ϑ - 1)) · 2^(ℓ+𝓡)/|L| + (1/2 + 1/(2·2^𝓡))^γ`. The folding coefficient
`ϑ/(2^ϑ - 1)` comes from the geometric sum over the block-end domains in the proof of
Proposition 4.23.

## Main definitions

* `Binius.BinaryBasefold.CoreInteraction.foldingBlockFactor`: the folding coefficient
  `ϑ/(2^ϑ - 1)`.
* `Binius.BinaryBasefold.FullBinaryBasefold.concreteBinaryBasefoldKnowledgeError`: the closed-form
  bound above.

## Main statements

* `Binius.BinaryBasefold.CoreInteraction.foldingBlockFactor_le_one`: the folding coefficient is at
  most one.
* `Binius.BinaryBasefold.CoreInteraction.sum_two_pow_sub_le`: the sizes of the block-end domains
  sum to at most `2^(Bϑ+R)/(2^ϑ - 1)`.

## References

* [Diamond, B. E. and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Proposition 4.23 and §5.2, equation (42).
-/

@[expose] public section

open Finset
open scoped NNReal

namespace Binius.BinaryBasefold.CoreInteraction

noncomputable section

/-- The geometric-series coefficient `ϑ / (2^ϑ - 1)` in the aggregate folding bound. -/
def foldingBlockFactor (ϑ : ℕ) : ℝ≥0 :=
  (ϑ : ℝ≥0) / ((2 : ℝ≥0) ^ ϑ - 1)

/-- Folding one round at a time gives coefficient one. -/
@[simp] theorem foldingBlockFactor_one : foldingBlockFactor 1 = 1 := by
  norm_num [foldingBlockFactor]
  rw [← one_add_one_eq_two, add_tsub_cancel_right]

/-- Replacing the folding coefficient by one gives a bound independent of the block size. -/
theorem foldingBlockFactor_le_one (ϑ : ℕ) : foldingBlockFactor ϑ ≤ 1 := by
  have h : (ϑ : ℝ≥0) + 1 ≤ 2 ^ ϑ := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := ϑ))
  exact div_le_one_of_le₀ (le_tsub_of_add_le_right h) zero_le

/-- The sizes of the block-end domains form a geometric series with ratio `2^ϑ` in reverse order. -/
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

end

end Binius.BinaryBasefold.CoreInteraction

namespace Binius.BinaryBasefold.FullBinaryBasefold

open Binius.BinaryBasefold.CoreInteraction

/-- Bound on the core-and-query challenge-error sum, excluding ring-switching batching. -/
noncomputable def concreteBinaryBasefoldKnowledgeError
    (L : Type) [Fintype L] (ℓ 𝓡 ϑ γ_rep : ℕ) : ℝ≥0 :=
  2 * (ℓ : ℝ≥0) / (Fintype.card L : ℝ≥0)
    + foldingBlockFactor ϑ * ((2 ^ (ℓ + 𝓡) : ℝ≥0) / (Fintype.card L : ℝ≥0))
    + ((1 / 2 : ℝ≥0) + 1 / (2 * 2 ^ 𝓡)) ^ γ_rep

end Binius.BinaryBasefold.FullBinaryBasefold
