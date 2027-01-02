/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tonerio
-/
import ArkLib.Data.CodingTheory.ProximityGap.CapacityBounds.UniformDomain
import ArkLib.Data.CodingTheory.ProximityGap.CapacityBounds.DomainGuards
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete random-domain checks

We use positive dimension, nontrivial sampling, and a converted radius of eight coordinates.
The second example uses the characteristic guard and a different theorem to reach forty.

Parts of this file were produced with ChatGPT (OpenAI).
-/

namespace ArkLibTest.RandomDomain

open CodingTheory CoreDefinitions ProximityGap Probability
open scoped NNReal ENNReal ProbabilityTheory

local instance prime257 : Fact (Nat.Prime 257) := ⟨by norm_num⟩

open Classical in
/-- At `n=64`, `k=8`, `ℓ=2`, `η=1/2`, `ξ=1/64`, the list radius is `1/4` and the
converted MCA radius is `1/8`. The confidence is `1-2⁻¹²⁸`. -/
theorem converted_example {F : Type} [Field F] [Fintype F] [SampleableType F]
    (hq : 2 ^ 135 ≤ Fintype.card F) [Nonempty {S : Finset F // S.card = 64}] :
    ENNReal.ofReal (1 - 1 / (2 : ℝ) ^ 128) ≤
      Pr{let S ← $ᵗ {S : Finset F // S.card = 64}}[
        mcaError (AffineLineGenerator F)
          (ReedSolomon.code (Function.Embedding.subtype (fun x : F => x ∈ (S : Finset F))) 8)
          (1 / 8) ≤ ENNReal.ofReal (1 / (2 : ℝ) ^ 128)] := by
  have hq' : (2 : ℝ) ^ 135 ≤ Fintype.card F := by exact_mod_cast hq
  have hf : (64 : ℝ) + 8 * 2 ^ ((10 * 2 : ℝ) / (1 / 2)) ≤ Fintype.card F := by
    refine le_trans ?_ hq'
    norm_num [Real.rpow_ofNat]
  have hδ : randomRsListRadius 2 8 64 (1 / 2) = 1 / 4 := by norm_num [randomRsListRadius]
  have h := rs_random_domain_mcaError_le (F := F) 2 le_rfl (1 / 2) (by norm_num) 8 64
    (by simpa only [Nat.cast_ofNat] using hf) (1 / 64) (by norm_num) (by rw [hδ]; norm_num)
  have hrad : 1 - (1 - (1 : ℝ) / 4 + 1 / 64) ^ ((1 : ℝ) / 2) = 1 / 8 := by
    have hs : Real.sqrt (1 - (1 : ℝ) / 4 + 1 / 64) = 7 / 8 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
      norm_num
    rw [← Real.sqrt_eq_rpow, hs]
    norm_num
  have hprob : (2 : ℝ) ^ (-((2 : ℕ) * (64 : ℕ) : ℝ)) = 1 / (2 : ℝ) ^ 128 := by
    rw [Real.rpow_neg (by norm_num)]
    norm_num [Real.rpow_ofNat]
  dsimp only at h
  rw [hδ, hrad, hprob] at h
  refine h.trans (prEvent_mono _ _ _ ?_)
  intro S hS
  refine hS.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num at hq' ⊢
  exact hq'

open Classical in
/-- The same dimensions, with `η = 1/4` in the gap-only deterministic theorem. -/
theorem capacity_example {F : Type} [Field F] [Fintype F] [SampleableType F]
    (hq : 2 ^ 161 ≤ Fintype.card F) (hc : ringChar F = 257)
    [Nonempty {S : Finset F // S.card = 64}] :
    Pr{let S ← $ᵗ {S : Finset F // S.card = 64}}[
      mcaError (AffineLineGenerator F)
        (ReedSolomon.code (Function.Embedding.subtype (fun x : F => x ∈ (S : Finset F))) 8)
        (5 / 8) ≤ ENNReal.ofReal (1 / (2 : ℝ) ^ 128)] = 1 := by
  have h := rs_random_domain_mcaError_le_capacity (F := F) (η := 1 / 4) (k := 8) (n := 64)
    (by norm_num) (by norm_num [ReedSolomon.capacityLineLength]) (by decide)
    (Or.inr (by rw [hc]; decide))
  rw [SampleableType.prEvent_uniformSample_eq_one_iff] at h ⊢
  intro S
  have hS := h S
  rw [show 1 - ((8 : ℕ) : ℝ) / (64 : ℕ) - 1 / 4 = 5 / 8 by norm_num] at hS
  refine hS.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hq' : (2 : ℝ) ^ 161 ≤ Fintype.card F := by exact_mod_cast hq
  rw [one_mul]
  refine le_trans ?_ hq'
  norm_num [ReedSolomon.capacityLineConstant, ReedSolomon.capacityLineDerivativeOrder]

/-- Supply the field, sampler, subset population, numerical field bound and characteristic
simultaneously. In particular the field hypotheses in both examples are satisfiable. -/
theorem sampling_nonvacuous :
    let F := GaloisField 257 21
    let _ : Fintype F := Fintype.ofFinite F
    let _ : SampleableType F := SampleableType.ofFintype F
    2 ^ 161 ≤ Fintype.card F ∧ ringChar F = 257 ∧
      Nonempty {S : Finset F // S.card = 64} ∧ 64 < Fintype.card F := by
  intro F ft samp
  have hq : Fintype.card F = 257 ^ 21 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 257 21 (by norm_num)
  have hn : 64 < Fintype.card F := by rw [hq]; norm_num
  exact ⟨by rw [hq]; norm_num, ringChar.eq F 257, nonempty_rs_domains hn.le, hn⟩

open Classical in
/-- Both inequalities hold on a specified finite field, without any input assumptions. -/
theorem both_random_bounds :
    let F := GaloisField 257 21
    let _ : Fintype F := Fintype.ofFinite F
    let _ : SampleableType F := SampleableType.ofFintype F
    let _ : Nonempty {S : Finset F // S.card = 64} := sampling_nonvacuous.2.2.1
    let success := fun δ : ℝ => Pr{let S ← $ᵗ {S : Finset F // S.card = 64}}[
      mcaError (AffineLineGenerator F)
        (ReedSolomon.code (Function.Embedding.subtype (fun x : F => x ∈ (S : Finset F))) 8) δ ≤
        ENNReal.ofReal (1 / (2 : ℝ) ^ 128)]
    ENNReal.ofReal (1 - 1 / (2 : ℝ) ^ 128) ≤ success (1 / 8) ∧ success (5 / 8) = 1 := by
  intro F ft samp pop success
  have hq : 2 ^ 161 ≤ Fintype.card F := sampling_nonvacuous.1
  exact ⟨converted_example (F := F) (le_trans (by norm_num) hq),
    capacity_example (F := F) hq sampling_nonvacuous.2.1⟩

/-- The endpoint counterexample has a genuine evaluation embedding. -/
theorem rs_line_endpoint_nonvacuous : ∃ domain : Fin 2 ↪ ZMod 3,
    IsLineDecodable (F := ZMod 3) (ReedSolomon.code domain 0 : Set (Fin 2 → ZMod 3)) 1 1 3 ∧
      ¬ mcaError (AffineLineGenerator (ZMod 3)) (ReedSolomon.code domain 0) 1 ≤
        (1 : ENNReal) / 3 := by
  obtain ⟨d⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin 2) (β := ZMod 3) (by norm_num [ZMod.card])
  exact ⟨d, by simpa [ZMod.card] using rs_line_endpoint_counterexample d⟩

end ArkLibTest.RandomDomain
