/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nam Ngo
-/

import ArkLib.Data.CodingTheory.ProximityGap.CurveDecoding
import Mathlib.Algebra.Field.ZMod

/-! # Acceptance cases for curve-decoding MCA bounds -/

namespace CurveDecodingTest

open CodingTheory CoreDefinitions ProximityGap
open scoped NNReal

/-- Degree-one curve decoding gives the line-decoding MCA bound with `⌊δ n⌋ + 2` aligned
challenges, `IsLineDecodable.mcaError_le_of_floor_add_two`. -/
example {ι F A : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] [Field F] [Fintype F]
    [SampleableType F] [DecidableEq F] [Fintype A] [DecidableEq A] [AddCommGroup A]
    [Module F A] (C : ModuleCode ι F A) (δ : ℝ≥0) (a b : ℕ) (hδ : δ < 1)
    (hbe : Nat.floor (δ * Fintype.card ι) + 2 ≤ b) (hnq : Fintype.card ι < Fintype.card F)
    (h : IsLineDecodable (F := F) (C : Set (ι → A)) δ a b) :
    mcaError (AffineLineGenerator F) C (δ : ℝ) ≤ (a : ENNReal) / (Fintype.card F : ENNReal) := by
  rw [← univariatePowersGenerator_one_eq_affineLineGenerator]
  exact IsCurveDecodable.mcaError_le_of_mul_floor_add_one C δ 1 le_rfl a b hδ (by omega) hnq
    ((isCurveDecodable_one_iff _ δ a b).mpr h)

private def u : Fin 3 → Fin 1 → ZMod 3 := ![fun _ => 0, fun _ => -1, fun _ => 1]

private def c : Fin 3 → Fin 1 → ZMod 3 := fun _ _ => 0

private def E : Finset (ZMod 3) := {0, 1}

private def G (_γ : ZMod 3) : Finset (Fin 1) := Finset.univ

/-- The root-set count `card_le_mul_add_one_of_curve_mismatch` is sharp for `ℓ = 2`: over
`ZMod 3` with one coordinate and `e = 0`, the curve `γ ^ 2 - γ` vanishes at both challenges of
`E = {0, 1}`, so `|E| = ℓ (e + 1)`. -/
example : E.card = 2 * (0 + 1) ∧ E.card ≤ 2 * (0 + 1) :=
  ⟨by decide, card_le_mul_add_one_of_curve_mismatch 2 E u c 0 G
    (by decide) (by decide) (by decide)⟩

/-- The zero code is `(ℓ, δ, a, a)`-curve-decodable: every codeword family along a curve is zero,
and the zero curve of codewords agrees with it on every challenge. This shows that the hypothesis
of `IsCurveDecodable.mcaError_le` can hold. -/
private theorem isCurveDecodable_bot {ι F A : Type} [Fintype ι] [Field F] [Fintype F]
    [SampleableType F] [DecidableEq A] [AddCommGroup A] [Module F A] (ℓ : ℕ) (δ : ℝ≥0)
    (a : ℕ) :
    IsCurveDecodable (F := F) ℓ (((⊥ : ModuleCode ι F A)) : Set (ι → A)) δ a a := by
  intro f U hU hprob
  have hU0 : ∀ γ, U γ = 0 := fun γ ↦ (Submodule.mem_bot F).mp (hU γ)
  refine ⟨fun _ ↦ 0, fun _ ↦ by simp, ?_⟩
  simpa [hU0] using hprob

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Over `ZMod 5` with one coordinate, the zero code satisfies the hypotheses of
`IsCurveDecodable.mcaError_le` for curves of degree `ℓ = 2` at `δ = 0`, with `ℓ n + 1 = 3`
aligned challenges. The resulting bound `3 / 5` is below one. -/
example : mcaError (univariatePowersGenerator (ZMod 5) 2)
      (⊥ : ModuleCode (Fin 1) (ZMod 5) (ZMod 5)) ((0 : ℝ≥0) : ℝ) ≤ 3 / 5 ∧
    (3 / 5 : ENNReal) < 1 := by
  refine ⟨?_, ?_⟩
  · have h := IsCurveDecodable.mcaError_le (⊥ : ModuleCode (Fin 1) (ZMod 5) (ZMod 5)) 0 2
      (by norm_num) (2 * Fintype.card (Fin 1) + 1) (by norm_num) (isCurveDecodable_bot 2 0 _)
    refine h.trans_eq ?_
    norm_num [ZMod.card]
  · rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
    norm_num

/-- The same degree-two instance satisfies the hypotheses of
`IsCurveDecodable.mcaError_le_of_mul_floor_add_one` with `b = ℓ (⌊δ n⌋ + 1) + 1 = 3` and
`n = 1 < 5 = |F|`. -/
example : mcaError (univariatePowersGenerator (ZMod 5) 2)
      (⊥ : ModuleCode (Fin 1) (ZMod 5) (ZMod 5)) ((0 : ℝ≥0) : ℝ) ≤ 3 / 5 := by
  have h := IsCurveDecodable.mcaError_le_of_mul_floor_add_one
    (⊥ : ModuleCode (Fin 1) (ZMod 5) (ZMod 5)) 0 2 (by norm_num) 3 3 (by norm_num)
    (by simp) (by simp [ZMod.card]) (isCurveDecodable_bot 2 0 3)
  refine h.trans_eq ?_
  norm_num [ZMod.card]

end CurveDecodingTest
