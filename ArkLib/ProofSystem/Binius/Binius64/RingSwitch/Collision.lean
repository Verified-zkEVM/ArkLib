/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Domain
public import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Table
public import ArkLib.ProofSystem.RingSwitching.PrefixHead.Soundness

/-!
# Collisions in Binius64 row batching

Instantiates the generic row-batching collision bound from
`ArkLib.ProofSystem.RingSwitching.PrefixHead.Soundness` at `ghashBasis`. Distinct column tables
transpose to distinct row tables and collide at a uniform row tuple with probability at most
`7 / 2^128`.

## Main definitions

* `Binius.Binius64.RingSwitch.transposeColumns`: `RingSwitching.PrefixHead.transposeColumns`
  at `ghashBasis`.

## Main statements

* `Binius.Binius64.RingSwitch.batchColumns_eq_sum_transpose`: row batching equals the
  equality-kernel sum of the transposed row table.
* `Binius.Binius64.RingSwitch.transposeColumns_injective`: transposing columns is injective.
* `Binius.Binius64.RingSwitch.prob_batchColumns_collision_le`: distinct columns collide with
  probability at most `7 / 2^128`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.RingSwitch

open OracleComp Probability
open RingSwitching.Packing.TensorPrefix.Computable (Cube)
open scoped BigOperators Binius.Binius64 NNReal ENNReal

/-- The rows of the binary coordinate matrix whose columns are the transmitted field elements. -/
abbrev transposeColumns (columns : BasisIndex → F) (row : Cube 7) : F :=
  RingSwitching.PrefixHead.transposeColumns ghashBasis columns row

/-- Row batching is the equality-weighted sum of the transposed row table. -/
theorem batchColumns_eq_sum_transpose (columns : BasisIndex → F) (point : Fin 7 → F) :
    batchColumns columns point =
      ∑ row : Cube 7,
        MvPolynomial.eqTilde (row : Fin 7 → F) point * transposeColumns columns row :=
  RingSwitching.PrefixHead.batchColumns_eq_sum_transpose ghashBasis columns point

/-- The transposed row table still determines all columns. -/
theorem transposeColumns_injective : Function.Injective transposeColumns :=
  RingSwitching.PrefixHead.transposeColumns_injective ghashBasis

/-- Distinct columns collide under the uniform row challenge with probability
at most seven divided by the field cardinality. -/
theorem prob_batchColumns_collision_le {columns other : RingSwitch.BasisIndex → Ghash}
    (h : columns ≠ other) :
    Pr{let row ← $ᵗ (Fin 7 → Ghash)}[
      RingSwitch.batchColumns columns row = RingSwitch.batchColumns other row] ≤
      ((7 : ℝ≥0) / (2 ^ 128 : ℝ≥0) : ℝ≥0) := by
  have hSep := RingSwitching.PrefixHead.prob_batchColumns_eq_le ghashBasis h
  rw [card_ghash] at hSep
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hSep

end Binius.Binius64.RingSwitch
