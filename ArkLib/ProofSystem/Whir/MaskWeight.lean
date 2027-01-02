/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adwaiya Srivastav
-/
module

public import ArkLib.ProofSystem.Whir.EntryWeight

/-!
# Weights of the mask polynomial

Over a field, with masking degree 3, the mask polynomial of [CFW26, Definition 6.1] is
`ŝ₀ + ŝ₁ · (X₁ + ⋯ + X_k)`. The sum of its values on the cube is the inner product of the mask
table with `ones` on coordinate 0 and with `bitSum` on coordinate 1, so the masked claim is a
linear claim. This file defines the two weights: the all-ones weight, whose multilinear extension
is the constant `1`, and the bit-sum weight, whose multilinear extension is `∑ i, r i`.

The two factors are multilinear, so the product of the multilinear extensions is the mask
polynomial at every point, not only on the cube. For a higher masking degree the factors
`X₁ ^ e + ⋯ + X_k ^ e` take the values of `bitSum` on the cube, because `x ^ e = x` for a Boolean
`x` and `e ≥ 1`, and they differ from its multilinear extension off the cube.

The weights apply to every mask table. An honest prover computes the table from the coefficients
`σ` of [CFW26, Definition 6.1]. This file does not define that map.

The [paper page](../../../docs/kb/papers/CFW26.md) records the correspondence with [CFW26] and the
gaps.

## Main definitions

* `Whir.EvaluableWeight.ones F n`: the weight that is `1` on every point of the cube.
* `Whir.EvaluableWeight.bitSum F n`: the weight whose value at `j` is the number of one bits
  of `j`.
* `Whir.maskWeight F k j₀ j₁`: the weight of the mask claim of a level with `k` row bits, which is
  `ones` at entry `j₀` and `bitSum` at entry `j₁` of every row.

## Main statements

* `Whir.tableEval_one`: the multilinear extension of the constant-one table is `1`.
* `Whir.tableEval_bitSum`: the multilinear extension of the bit-count table is `∑ i, r i`.
* `Whir.EvaluableWeight.inner_ones`, `inner_bitSum`: the inner products with these weights.
* `Whir.inner_maskWeight`: the inner product with `maskWeight F k j₀ j₁`.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained Interleaved
    Codes*][CFW26]

Parts of this file were produced with Claude Code (Anthropic).
-/

@[expose] public section

namespace Whir

open scoped BigOperators

variable {F : Type*} [CommRing F] {n : ℕ}

/-- `tableEval` of the constant-one table is `1`. -/
@[simp]
theorem tableEval_one (r : Fin n → F) : tableEval (1 : Fin (2 ^ n) → F) r = 1 := by
  induction n with
  | zero => simp [tableEval, eqKernel]
  | succ n ih =>
    rw [← Fin.cons_self_tail r, ← tableEval_partialEvalLow]
    have : partialEvalLow (r 0) (1 : Fin (2 ^ (n + 1)) → F) = 1 := by
      funext j
      simp [partialEvalLow]
    rw [this, ih]

/-- Appending a bit `b` below the index `j` adds `b` to the bit count. -/
private theorem sum_bitsOf_double (j : Fin (2 ^ n)) (b : Fin 2) :
    ∑ i, bitsOf (F := F) (⟨2 * j.val + b.val, by
      have := j.isLt
      rw [pow_succ]
      omega⟩ : Fin (2 ^ (n + 1))) i = (b.val : F) + ∑ i, bitsOf (F := F) j i := by
  obtain ⟨x, rfl⟩ := finFunctionFinEquiv.surjective j
  have hidx : (⟨2 * (finFunctionFinEquiv x).val + b.val, by
      have := (finFunctionFinEquiv x).isLt
      rw [pow_succ]
      omega⟩ : Fin (2 ^ (n + 1))) =
      finFunctionFinEquiv (Fin.cons b x : Fin (n + 1) → Fin 2) := (index_cons b x).symm
  rw [hidx, Fin.sum_univ_succ]
  simp [bitsOf]

/-- `tableEval` of the bit-count table is the sum of the coordinates. -/
theorem tableEval_bitSum (r : Fin n → F) :
    tableEval (fun j : Fin (2 ^ n) => ∑ i, bitsOf (F := F) j i) r = ∑ i, r i := by
  induction n with
  | zero => simp [tableEval, eqKernel]
  | succ n ih =>
    rw [← Fin.cons_self_tail r, ← tableEval_partialEvalLow]
    have : partialEvalLow (r 0) (fun j : Fin (2 ^ (n + 1)) => ∑ i, bitsOf (F := F) j i) =
        (fun j : Fin (2 ^ n) => ∑ i, bitsOf (F := F) j i) + (r 0) • (1 : Fin (2 ^ n) → F) := by
      funext j
      have h0 := sum_bitsOf_double (F := F) j 0
      have h1 := sum_bitsOf_double (F := F) j 1
      simp only [partialEvalLow, Fin.val_zero, add_zero, Fin.val_one, Nat.cast_zero,
        Nat.cast_one, zero_add] at h0 h1 ⊢
      rw [h0, h1]
      simp
      ring
    rw [this, tableEval_add, tableEval_smul, ih, tableEval_one, Fin.sum_univ_succ]
    simp [add_comm]

namespace EvaluableWeight

/-- The weight that is `1` on every point of the cube. Its multilinear extension is the constant
`1`. -/
def ones (F : Type*) [CommRing F] (n : ℕ) : EvaluableWeight F n where
  table := fun _ => 1
  eval := fun _ => 1
  eval_eq := fun r => (tableEval_one r).symm

/-- The weight whose value at `j` is the number of one bits of `j`. Its multilinear extension is
`∑ i, r i`. -/
def bitSum (F : Type*) [CommRing F] (n : ℕ) : EvaluableWeight F n where
  table := fun j => ∑ i, bitsOf j i
  eval := fun r => ∑ i, r i
  eval_eq := fun r => (tableEval_bitSum r).symm

/-- The inner product with the all-ones weight is the sum of the message. -/
@[simp] theorem inner_ones (m : Fin (2 ^ n) → F) : (ones F n).inner m = ∑ j, m j := by
  simp [inner, ones]

/-- The inner product with the bit-sum weight weighs each entry by its bit count. -/
@[simp] theorem inner_bitSum (m : Fin (2 ^ n) → F) :
    (bitSum F n).inner m = ∑ j, (∑ i, bitsOf j i) * m j := rfl

end EvaluableWeight

/-- The weight of the mask claim of a level with `k` row bits: `1` on entry `j₀` of every row and
the bit count of the row index on entry `j₁`. -/
def maskWeight (F : Type*) [CommRing F] (k : ℕ) {c : ℕ} (j₀ j₁ : Fin (2 ^ c)) :
    EvaluableWeight F (k + c) :=
  (EvaluableWeight.ones F k).atEntry j₀ + (EvaluableWeight.bitSum F k).atEntry j₁

/-- The inner product with the mask weight reads entry `j₀` of every row plus the bit count of the
row index times entry `j₁`. -/
theorem inner_maskWeight {F : Type*} [CommRing F] {k c : ℕ} (j₀ j₁ : Fin (2 ^ c))
    (m : Fin (2 ^ (k + c)) → F) :
    (maskWeight F k j₀ j₁).inner m =
      ∑ u, (rows k m u j₀ + (∑ i, bitsOf (F := F) u i) * rows k m u j₁) := by
  unfold maskWeight
  rw [EvaluableWeight.inner_add, EvaluableWeight.inner_atEntry, EvaluableWeight.inner_atEntry,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [EvaluableWeight.ones, EvaluableWeight.bitSum]

end Whir
