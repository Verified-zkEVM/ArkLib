/-
Copyright (c) 2027 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.TranscriptTree.Layout
import ArkLib.Security.CoordinateWise.LayoutBlockFinder
import Mathlib.Algebra.Field.ZMod

/-!
# Acceptance tests for the errors of coordinate-wise node shapes

1. `NodeShape.star_error_le` bounds the error of the star over `ZMod 5` with thresholds `2` and
   `3` on two coordinates by `1/5 + 2/5 = 3/5`, and `NodeShape.star_const_error_le` bounds the
   star with threshold `2` on three coordinates by `3/5`.
2. `NodeShape.nest_error_le` bounds the error of the threshold shape `2` over `ZMod 5` nested with
   the threshold shape `3` over `ZMod 7` by `1/5 + 2/7`, under the uniform draw of pairs.
3. `Block.nodeShape_error_le` bounds the error of a block over `ZMod 5` with thresholds `2` and
   `3` by `3/5`, and `Layout.nodeShape_error_le` bounds the error of the layout with one block per
   coordinate by the same number.
4. The set `{(0, 0), (1, 0), (0, 1)}` in `(ZMod 5)²` is a star with threshold `2` at both
   coordinates, so it is qualified for the star shape, and the same set is qualified for the
   shape of the matching block. The star shape with thresholds `2` and `3` has
   `1 + (1 + 2) = 4` children.

Parts of this file were produced with Claude (Anthropic).
-/

open Interactive OracleComp CoordinateWise
open scoped ENNReal NNReal

namespace Interactive.SpecialSoundnessCoordinateWiseTests

/-! ### The star -/

/-- Under the uniform draw from `(ZMod 5)²`, the star with thresholds `2` and `3` has error at
most `1/5 + 2/5 = 3/5`. -/
example : (NodeShape.star (fun _ : Fin 2 => ZMod 5) ![2, 3]).error ($ᵗ (Fin 2 → ZMod 5)) ≤
    3 / 5 := by
  refine (NodeShape.star_error_le (A := fun _ : Fin 2 => ZMod 5) ![2, 3]).trans (le_of_eq ?_)
  rw [Fin.sum_univ_two, ENNReal.div_add_div_same]
  norm_num [ZMod.card]

/-- Under the uniform draw from `(ZMod 5)³`, the star with threshold `2` at each coordinate has
error at most `3 (2 - 1) / 5 = 3/5`. -/
example : (NodeShape.star (fun _ : Fin 3 => ZMod 5) fun _ => 2).error ($ᵗ (Fin 3 → ZMod 5)) ≤
    3 / 5 := by
  simpa [ZMod.card] using NodeShape.star_const_error_le (C := ZMod 5) (ℓ := 3) 2

/-! ### Nesting -/

/-- Under the uniform draw of pairs, the threshold shape `2` over `ZMod 5` nested with the
threshold shape `3` over `ZMod 7` has error at most `1/5 + 2/7`. -/
example : (NodeShape.nest (NodeShape.threshold (ZMod 5) 2) (NodeShape.threshold (ZMod 7) 3)).error
    ($ᵗ (ZMod 5 × ZMod 7)) ≤ 1 / 5 + 2 / 7 := by
  rw [SampleableType.uniformSample_prod_eq_bind]
  refine (NodeShape.nest_error_le _ _ _ _).trans (add_le_add ?_ ?_)
  · simpa [ZMod.card] using NodeShape.threshold_error_le (C := ZMod 5) 2
  · simpa [ZMod.card] using NodeShape.threshold_error_le (C := ZMod 7) 3

/-! ### Blocks and layouts -/

/-- A block of two coordinates over `ZMod 5`, with thresholds `2` and `3`. -/
abbrev testBlock : Block := ⟨2, fun _ => ZMod 5, ![2, 3]⟩

/-- The shape of `testBlock` has error at most `Block.error = 1/5 + 2/5 = 3/5` under the uniform
draw. -/
example : testBlock.nodeShape.error ($ᵗ testBlock.Point) ≤ 3 / 5 := by
  refine testBlock.nodeShape_error_le.trans (le_of_eq ?_)
  rw [testBlock.coe_error fun _ => inferInstance, Fin.sum_univ_two, ENNReal.div_add_div_same,
    show Fintype.card (testBlock.Alphabet 0) = 5 from ZMod.card 5]
  norm_num

/-- The layout with one block per coordinate of `testBlock`. -/
abbrev testLayout : Layout := Layout.nested 2 (fun _ => ZMod 5) ![2, 3]

/-- The shape of `testLayout` has error at most `Layout.error = 1/5 + 2/5 = 3/5` under the uniform
draw. -/
example : testLayout.nodeShape.error ($ᵗ testLayout.Point) ≤ 3 / 5 := by
  refine testLayout.nodeShape_error_le.trans (le_of_eq ?_)
  rw [Layout.error, NNRat.cast_sum, ENNReal.ofNNReal_finsetSum, Fin.sum_univ_two,
    (testLayout.block 0).coe_error fun _ => inferInstance,
    (testLayout.block 1).coe_error fun _ => inferInstance]
  change ∑ _u : Fin 1, ((2 - 1 : ℕ) : ℝ≥0∞) / (Fintype.card (ZMod 5) : ℝ≥0∞) +
    ∑ _u : Fin 1, ((3 - 1 : ℕ) : ℝ≥0∞) / (Fintype.card (ZMod 5) : ℝ≥0∞) = 3 / 5
  simp only [Finset.univ_unique, Finset.sum_singleton, ZMod.card]
  rw [ENNReal.div_add_div_same]
  norm_num

/-! ### A qualified set -/

/-- The star shape with threshold `2` at both coordinates of `(ZMod 5)²`. -/
abbrev starTwo : NodeShape (Fin 2 → ZMod 5) := NodeShape.star (fun _ : Fin 2 => ZMod 5) fun _ => 2

/-- The star family with centre `(0, 0)` and neighbours `(1, 0)` and `(0, 1)`. -/
def starFamily : starTwo.Index → Fin 2 → ZMod 5
  | none => ![0, 0]
  | some ⟨0, _⟩ => ![1, 0]
  | some ⟨1, _⟩ => ![0, 1]

/-- The star family is a good family of the star shape. -/
theorem starFamily_good : starTwo.good starFamily :=
  NodeShape.star_good_iff.mpr (by decide)

/-- The set `{(0, 0), (1, 0), (0, 1)}` is qualified for the star shape. -/
example : starTwo.Qualified {![0, 0], ![1, 0], ![0, 1]} := by
  refine ⟨starFamily, starFamily_good, ?_⟩
  rintro (_ | ⟨u, j⟩)
  · simp [starFamily]
  · fin_cases u <;> simp [starFamily]

/-- The same set is qualified for the shape of the block of two coordinates over `ZMod 5` with
threshold `2`, through its star of `1 + 1 + 1 = 3` points. -/
example : (⟨2, fun _ => ZMod 5, fun _ => 2⟩ : Block).nodeShape.Qualified
    {![0, 0], ![1, 0], ![0, 1]} := by
  refine (Block.nodeShape_qualified_iff _ _).mpr ⟨![![0, 0], ![1, 0], ![0, 1]], ?_, ?_⟩
  · change IsBlockSpecialSoundFamily (N := 3) (S := fun _ : Fin 2 => ZMod 5) (fun _ => 2)
      ![![0, 0], ![1, 0], ![0, 1]]
    decide
  · intro i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- The star shape with thresholds `2` and `3` on two coordinates has `1 + (1 + 2) = 4`
children. -/
example : FinEnum.card (NodeShape.star (fun _ : Fin 2 => ZMod 5) ![2, 3]).Index = 4 := by
  decide

end Interactive.SpecialSoundnessCoordinateWiseTests
