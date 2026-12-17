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
challenges, `IsLineDecodable.mcaError_le_of_floor_add_two`, without its hypothesis
`n < |F|`. -/
example {ι F A : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] [Field F] [Fintype F]
    [SampleableType F] [DecidableEq F] [DecidableEq A] [AddCommGroup A] [Module F A]
    (C : ModuleCode ι F A) (δ : ℝ≥0) (a b : ℕ) (hδ : δ < 1)
    (hbe : Nat.floor (δ * Fintype.card ι) + 2 ≤ b)
    (h : IsLineDecodable (F := F) (C : Set (ι → A)) δ a b) :
    mcaError (AffineLineGenerator F) C (δ : ℝ) ≤ (a : ENNReal) / (Fintype.card F : ENNReal) := by
  rw [← univariatePowersGenerator_one_eq_affineLineGenerator]
  exact IsCurveDecodable.mcaError_le_of_mul_floor_add_one C δ 1 le_rfl a b hδ (by omega)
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
    ((div_lt_one (by norm_num)).mpr (by norm_num)) (by rw [hδ]; simp)
    (isCurveDecodable_bot 2 (1 / 3) 5)
  refine h.trans_eq ?_
  norm_num [ZMod.card]

/-- With `n = |F| = 7`, `ℓ = 2` and `δ = 1 / 7`, the zero code satisfies the hypotheses of
`IsCurveDecodable.mcaError_le_of_mul_floor_add_one` with `b = ℓ (⌊δ n⌋ + 1) + 1 = 5`. The
theorem needs no hypothesis `n < |F|`; the resulting bound is `5 / 7`. -/
example : mcaError (univariatePowersGenerator (ZMod 7) 2)
      (⊥ : ModuleCode (Fin 7) (ZMod 7) (ZMod 7)) ((1 / 7 : ℝ≥0) : ℝ) ≤ 5 / 7 := by
  have hδ : (1 / 7 : ℝ≥0) * (Fintype.card (Fin 7) : ℝ≥0) = 1 := by
    rw [Fintype.card_fin, Nat.cast_ofNat]
    exact one_div_mul_cancel (by norm_num)
  have h := IsCurveDecodable.mcaError_le_of_mul_floor_add_one
    (⊥ : ModuleCode (Fin 7) (ZMod 7) (ZMod 7)) (1 / 7) 2 (by norm_num) 5 5
    ((div_lt_one (by norm_num)).mpr (by norm_num)) (by rw [hδ]; simp)
    (isCurveDecodable_bot 2 (1 / 7) 5)
  refine h.trans_eq ?_
  norm_num [ZMod.card]

/-- The whole space is `(ℓ, 0, a, a)`-curve-decodable: at radius `0` a close challenge has
`U γ` equal to the received curve, so the received curve itself is the curve of codewords. -/
private theorem isCurveDecodable_top_zero {ι F A : Type} [Fintype ι] [Nonempty ι] [Field F]
    [Fintype F] [SampleableType F] [DecidableEq A] [AddCommGroup A] [Module F A] (ℓ a : ℕ) :
    IsCurveDecodable (F := F) ℓ (((⊤ : ModuleCode ι F A)) : Set (ι → A)) 0 a a := by
  intro f U _ hprob
  refine ⟨f, fun _ ↦ by simp, ?_⟩
  have hev : ∀ γ : F, (δᵣ(∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • f j, U γ) ≤ (0 : ℝ≥0) ∧
      U γ = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • f j) ↔
        δᵣ(∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • f j, U γ) ≤ (0 : ℝ≥0) := by
    intro γ
    refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
    rw [Code.pairRelDist_le_iff_pairDist_le, zero_mul, Nat.floor_zero, Nat.le_zero,
      hammingDist_eq_zero] at h
    exact h.symm
  simpa only [hev] using hprob

/-- With `n = |F| = 7`, `ℓ = 2` and `δ = 0`, the whole space, a nonzero code, satisfies the
hypotheses of `IsCurveDecodable.mcaError_le_of_mul_floor_add_one` with `b = ℓ + 1 = 3`: the
hypotheses can hold for a nonzero code with `n = |F|`. -/
example : mcaError (univariatePowersGenerator (ZMod 7) 2)
      (⊤ : ModuleCode (Fin 7) (ZMod 7) (ZMod 7)) ((0 : ℝ≥0) : ℝ) ≤ 3 / 7 := by
  have h := IsCurveDecodable.mcaError_le_of_mul_floor_add_one
    (⊤ : ModuleCode (Fin 7) (ZMod 7) (ZMod 7)) 0 2 (by norm_num) 3 3 (by norm_num) (by simp)
    (isCurveDecodable_top_zero 2 3)
  refine h.trans_eq ?_
  norm_num [ZMod.card]

/-- The repetition code of length seven over `ZMod 7`: the constant words. -/
private def repCode : ModuleCode (Fin 7) (ZMod 7) (ZMod 7) where
  carrier := {v | ∀ i j, v i = v j}
  add_mem' := by
    intro v w hv hw
    simp only [Set.mem_ofPred_eq] at hv hw ⊢
    intro i j
    simp only [Pi.add_apply, hv i j, hw i j]
  zero_mem' := by simp
  smul_mem' := by
    intro t v hv
    simp only [Set.mem_ofPred_eq] at hv ⊢
    intro i j
    simp only [Pi.smul_apply, hv i j]

private theorem mem_repCode {v : Fin 7 → ZMod 7} : v ∈ repCode ↔ ∀ i j, v i = v j := Iff.rfl

/-- The repetition code is `(2, 1 / 7, 5, 5)`-curve-decodable over `ZMod 7`. Five close challenges
each miss the received curve in at most one coordinate, so some coordinate `i` of the seven agrees
at all five; repeating the curve's values at `i` gives a curve of codewords aligned at all five. -/
private theorem isCurveDecodable_repCode :
    IsCurveDecodable (F := ZMod 7) 2 ((repCode : Set (Fin 7 → ZMod 7))) (1 / 7) 5 5 := by
  intro f U hU hprob
  have hδ : (1 / 7 : ℝ≥0) * (Fintype.card (Fin 7) : ℝ≥0) = 1 := by
    rw [Fintype.card_fin, Nat.cast_ofNat]
    exact one_div_mul_cancel (by norm_num)
  let y : ZMod 7 → Fin 7 → ZMod 7 := fun γ ↦ ∑ j : Fin (2 + 1), γ ^ (j : ℕ) • f j
  let S := Finset.univ.filter fun γ : ZMod 7 =>
    δᵣ(∑ j : Fin (2 + 1), γ ^ (j : ℕ) • f j, U γ) ≤ (1 / 7 : ℝ≥0)
  have hS : 5 ≤ S.card := by
    rw [SampleableType.prEvent_uniformSample] at hprob
    by_contra hlt
    have hltCast : (S.card : ENNReal) < ((5 : ℕ) : ENNReal) := by
      exact_mod_cast Nat.lt_of_not_ge hlt
    exact not_lt_of_ge hprob (ENNReal.div_lt_div_right (by simp) (by simp) hltCast)
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
  have hclose : ∀ γ ∈ T, δᵣ(y γ, U γ) ≤ (1 / 7 : ℝ≥0) :=
    fun γ hγ ↦ (Finset.mem_filter.mp (hTS hγ)).2
  let M : Finset (Fin 7) := T.biUnion fun γ ↦ Finset.univ.filter fun i ↦ y γ i ≠ U γ i
  have hM : M.card ≤ 5 := by
    have h := Finset.card_biUnion_le_card_mul T
      (fun γ ↦ Finset.univ.filter fun i ↦ y γ i ≠ U γ i) 1 (fun γ hγ ↦ by
        have h1 := hclose γ hγ
        rw [Code.pairRelDist_le_iff_pairDist_le, hδ, Nat.floor_one] at h1
        exact h1)
    simp only [hTcard, mul_one] at h
    exact h
  obtain ⟨i, -, hiM⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := M)
    (t := (Finset.univ : Finset (Fin 7))) (by
      simp only [Finset.card_univ, Fintype.card_fin]
      omega)
  have hagree : ∀ γ ∈ T, y γ i = U γ i := by
    intro γ hγ
    by_contra hne
    exact hiM (Finset.mem_biUnion.mpr ⟨γ, hγ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩)
  have halign : ∀ γ ∈ T,
      U γ = ∑ j : Fin (2 + 1), γ ^ (j : ℕ) • (fun _ : Fin 7 ↦ f j i) := by
    intro γ hγ
    funext k
    have hUk : U γ k = U γ i := mem_repCode.mp (hU γ) k i
    rw [hUk, ← hagree γ hγ]
    simp only [y, Finset.sum_apply, Pi.smul_apply]
  refine ⟨fun j _ ↦ f j i, fun j ↦ ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_repCode]
    intro _ _
    rfl
  · have hsub : T ⊆ Finset.univ.filter fun γ : ZMod 7 =>
        δᵣ(∑ j : Fin (2 + 1), γ ^ (j : ℕ) • f j, U γ) ≤ (1 / 7 : ℝ≥0) ∧
          U γ = ∑ j : Fin (2 + 1), γ ^ (j : ℕ) • (fun _ : Fin 7 ↦ f j i) :=
      fun γ hγ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclose γ hγ, halign γ hγ⟩
    rw [SampleableType.prEvent_uniformSample]
    apply ENNReal.div_le_div_right
    exact_mod_cast hTcard.symm.le.trans (Finset.card_le_card hsub)

/-- With `n = |F| = 7`, `ℓ = 2` and `δ = 1 / 7`, the repetition code, a nonzero code with
`⌊δ n⌋ = 1`, satisfies the hypotheses of `IsCurveDecodable.mcaError_le_of_mul_floor_add_one`
with `a = b = 5`. The resulting bound is `5 / 7`. -/
example : mcaError (univariatePowersGenerator (ZMod 7) 2) repCode ((1 / 7 : ℝ≥0) : ℝ) ≤ 5 / 7 := by
  have hδ : (1 / 7 : ℝ≥0) * (Fintype.card (Fin 7) : ℝ≥0) = 1 := by
    rw [Fintype.card_fin, Nat.cast_ofNat]
    exact one_div_mul_cancel (by norm_num)
  have h := IsCurveDecodable.mcaError_le_of_mul_floor_add_one repCode (1 / 7) 2 (by norm_num)
    5 5 ((div_lt_one (by norm_num)).mpr (by norm_num)) (by rw [hδ]; simp) isCurveDecodable_repCode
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
