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
    [SampleableType F] [DecidableEq F] [DecidableEq A] [AddCommGroup A] [Module F A]
    (C : ModuleCode ι F A) (δ : ℝ≥0) (a b : ℕ) (hδ : δ < 1)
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

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Over `ZMod 7` with three coordinates, `ℓ = 2` and `δ = 1 / 3`, the zero code satisfies the
hypotheses of `IsCurveDecodable.mcaError_le_of_mul_floor_add_one` with
`b = ℓ (⌊δ n⌋ + 1) + 1 = 5`, below the threshold `ℓ n + 1 = 7` of `IsCurveDecodable.mcaError_le`.
The resulting bound is `5 / 7`. -/
example : mcaError (univariatePowersGenerator (ZMod 7) 2)
      (⊥ : ModuleCode (Fin 3) (ZMod 7) (ZMod 7)) ((1 / 3 : ℝ≥0) : ℝ) ≤ 5 / 7 := by
  have hδ : (1 / 3 : ℝ≥0) * (Fintype.card (Fin 3) : ℝ≥0) = 1 := by
    rw [Fintype.card_fin, Nat.cast_ofNat]
    exact one_div_mul_cancel (by norm_num)
  have h := IsCurveDecodable.mcaError_le_of_mul_floor_add_one
    (⊥ : ModuleCode (Fin 3) (ZMod 7) (ZMod 7)) (1 / 3) 2 (by norm_num) 5 5
    ((div_lt_one (by norm_num)).mpr (by norm_num)) (by rw [hδ]; simp) (by simp [ZMod.card])
    (isCurveDecodable_bot 2 (1 / 3) 5)
  refine h.trans_eq ?_
  norm_num [ZMod.card]

/-- The curve `γ ↦ γ ^ 2 - γ` of constant words of length one over `ZMod 5`. -/
private def negCurve : Fin (2 + 1) → Fin 1 → ZMod 5 := ![0, -1, 1]

/-- At `δ = 0` the curve `γ ^ 2 - γ` is close to the zero word exactly at `γ = 0` and `γ = 1`. -/
private theorem negCurve_close_iff (γ : ZMod 5) :
    δᵣ(∑ j : Fin (2 + 1), γ ^ (j : ℕ) • negCurve j, (0 : Fin 1 → ZMod 5)) ≤ (0 : ℝ≥0) ↔
      γ = 0 ∨ γ = 1 := by
  rw [Code.pairRelDist_le_iff_pairDist_le, zero_mul, Nat.floor_zero]
  revert γ
  decide

/-- `IsCurveDecodable` rejects parameters that the zero code does not meet. Over `ZMod 5` with
one coordinate, `ℓ = 2` and `δ = 0`, the curve `γ ^ 2 - γ` and the constant zero codeword family
are close at `2` challenges and aligned (with the only curve of codewords, zero) at all `5`. The
definition counts only challenges that are both close and aligned, so `a = 2` does not give
`b = 3`. -/
example : ¬ IsCurveDecodable (F := ZMod 5) 2
    (((⊥ : ModuleCode (Fin 1) (ZMod 5) (ZMod 5))) : Set (Fin 1 → ZMod 5)) 0 2 3 := by
  classical
  intro h
  have hpair : ∀ s : Finset (ZMod 5), (∀ γ ∈ s, γ = 0 ∨ γ = 1) → s.card ≤ 2 := by
    intro s hs
    calc s.card ≤ ({0, 1} : Finset (ZMod 5)).card :=
          Finset.card_le_card fun γ hγ ↦ by simpa using hs γ hγ
      _ = 2 := by decide
  have h01 : 2 ≤ ({0, 1} : Finset (ZMod 5)).card := by decide
  obtain ⟨c, -, hout⟩ := h negCurve (fun _ ↦ 0) (fun _ ↦ by simp) (by
    rw [SampleableType.prEvent_uniformSample]
    apply ENNReal.div_le_div_right
    exact_mod_cast (h01.trans (Finset.card_le_card fun γ hγ ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (negCurve_close_iff γ).mpr (by simpa using hγ)⟩)))
  have hlt : ∀ (p : ZMod 5 → Prop) {_ : DecidablePred p}, (∀ γ, p γ → γ = 0 ∨ γ = 1) →
      ((Finset.univ.filter p).card : ENNReal) < ((3 : ℕ) : ENNReal) := by
    intro p _ hp
    have h2 := hpair (Finset.univ.filter p) fun γ hγ ↦ hp γ (Finset.mem_filter.mp hγ).2
    exact_mod_cast Nat.lt_of_le_of_lt h2 (by norm_num)
  rw [SampleableType.prEvent_uniformSample] at hout
  refine absurd hout (not_le.mpr ?_)
  refine ENNReal.div_lt_div_right (by simp) (by simp) ?_
  refine hlt _ ?_
  intro γ hγ
  exact (negCurve_close_iff γ).mp hγ.1

end CurveDecodingTest
