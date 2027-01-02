/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tonerio
-/
import ArkLib.Data.CodingTheory.ProximityGap.GrandChallenges.GridExistence
import ArkLib.Data.CodingTheory.HammingBallVolume
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.NormNum.Prime

/-!
# Non-vacuity of the four prize instantiations

Use a subgroup of order 256 in the multiplicative group of the field of order `257^16`.
The threshold buys strictly more than one word but fewer than two. Thus these are genuine
crossings, not examples that were already unsafe at zero.

Parts of this file were produced with ChatGPT (OpenAI).
-/

namespace ArkLibTest.ProximityPrizes

open ProximityGap ProximityGap.GrandChallenges
open scoped NNReal ENNReal

/-- A power-of-two subgroup, reindexed by `Fin`, supplies a smooth domain. -/
theorem exists_smooth_fin {F : Type} [Field F] [Fintype F] [DecidableEq F] (a : ℕ)
    (hd : 2 ^ a ∣ Fintype.card F - 1) :
    ∃ domain : Fin (2 ^ a) ↪ F, Nonempty (ReedSolomon.Smooth domain) := by
  classical
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := Fˣ) 2 (n := a)
    (by rwa [Nat.card_units, Nat.card_eq_fintype_card])
  let : Fintype H := Fintype.ofFinite H
  let e := (Fintype.equivFinOfCardEq ((Nat.card_eq_fintype_card (α := H)).symm.trans hH)).symm
  let domain : Fin (2 ^ a) ↪ F :=
    ⟨fun i => ((e i : Fˣ) : F), fun _ _ h => e.injective (Subtype.ext (Units.ext h))⟩
  refine ⟨domain, ⟨⟨H, 1, ?_, a, Fintype.card_fin _⟩⟩⟩
  ext z
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
    Set.mem_image, SetLike.mem_coe, Units.val_one, one_mul]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨e i, (e i).property, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨i, hi⟩ := e.surjective ⟨u, hu⟩
    exact ⟨i, congrArg (fun v : H => ((v : Fˣ) : F)) hi⟩

local instance prime257 : Fact (Nat.Prime 257) := ⟨by norm_num⟩

/-- The full example, including the two independent capacity-grid constructors, at every
index and every nonzero width. There are no parameter hypotheses. -/
theorem four_rates_nonvacuous :
    let F := GaloisField 257 16
    let _ : Fintype F := Fintype.ofFinite F
    let _ : DecidableEq F := Classical.typeDecidableEq F
    let _ : SampleableType F := SampleableType.ofFintype F
    ∃ domain : Fin 256 ↪ F, mcaPrize domain ∧ (∀ m : ℕ, 0 < m → listDecodingPrize domain m) ∧
      ∀ j : Fin 4, let k := prizeDimension (ι := Fin 256) j
                   let C := ReedSolomon.code domain k
                   LinearCode.rate C = prizeRate j ∧
                   (∃ w : McaUpperWitness C (prizeThreshold : ℝ≥0),
                     w.δ = gridPt (ι := Fin 256) (256 - k)) ∧
                   ∀ m : ℕ, 0 < m → ∃ w : ListUpperWitness (C : Set (Fin 256 → F)) m
                      (prizeThreshold : ℝ≥0), w.δ = gridPt (ι := Fin 256) (256 - k) := by
  intro F ft dec samp
  have hq : Fintype.card F = 257 ^ 16 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 257 16 (by norm_num)
  have hlo : 2 ^ 128 ≤ Fintype.card F := by rw [hq]; norm_num
  have hhi : Fintype.card F < 2 ^ 129 := by rw [hq]; norm_num
  obtain ⟨domain, ⟨smooth⟩⟩ := exists_smooth_fin (F := F) 8 (by rw [hq]; norm_num)
  have hn : 16 ≤ Fintype.card (Fin 256) := by norm_num
  have h := PrizeDomainAdmissible.of_smooth domain hn
  refine ⟨domain, (prizes_of_single_word_budget domain hn (m := 1) (by decide) hlo hhi).1,
    fun m hm => (prizes_of_single_word_budget domain hn hm hlo hhi).2, ?_⟩
  intro j
  let k := prizeDimension (ι := Fin 256) j
  obtain ⟨hp, hb⟩ := prizeDimension_bounds h j
  change k + 1 < Fintype.card (Fin 256) at hb
  have hchoose : 2 ≤ (Fintype.card (Fin 256)).choose k := by
    have hk : k + 1 ≤ Fintype.card (Fin 256) := hb.le
    refine le_trans ?_ (Nat.choose_le_choose k hk)
    rw [Nat.choose_succ_self_right]
    exact Nat.succ_le_succ hp
  have htwo : Fintype.card F < 2 ^ 128 * 2 := by rwa [← pow_succ]
  have hinfo : Fintype.card F < 2 ^ 128 * (Fintype.card (Fin 256) - k) :=
    htwo.trans_le (Nat.mul_le_mul_left _ (by omega))
  have hlist := htwo.trans_le (Nat.mul_le_mul_left _ hchoose)
  refine ⟨prizeCode_rate_eq domain h j, ⟨McaUpperWitness.ofPrizeInformationSet domain h j hinfo,
    ?_⟩, fun m hm => ⟨ListUpperWitness.ofPrizeChoose domain h j hm hlist, ?_⟩⟩
  all_goals
    change gridPt (ι := Fin 256) (Fintype.card (Fin 256) - k) = _
    rw [Fintype.card_fin]

/-- `Fin 4` has precisely these four concrete instantiations at length 256. -/
theorem dimensions_256 :
    prizeDimension (ι := Fin 256) 0 = 128 ∧ prizeDimension (ι := Fin 256) 1 = 64 ∧
    prizeDimension (ι := Fin 256) 2 = 32 ∧ prizeDimension (ι := Fin 256) 3 = 16 := by
  norm_num [prizeDimension, prizeDenominator]

example : prizeRate 0 = 1 / 2 ∧ prizeRate 1 = 1 / 4 ∧
    prizeRate 2 = 1 / 8 ∧ prizeRate 3 = 1 / 16 := prizeRate_values

/-- A nonempty two-coordinate, dimension-one code over `F₃`. Its scalar ball volume is
five; the mean list size `5/3` beats the `3/2` budget even after passing to width two. -/
theorem elias_example :
    ∃ domain : Fin 2 ↪ ZMod 3,
      Nonempty (ListUpperWitness (ReedSolomon.code domain 1 : Set (Fin 2 → ZMod 3)) 2 (1 / 2)) := by
  obtain ⟨domain⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin 2) (β := ZMod 3) (by norm_num [ZMod.card])
  refine ⟨domain, ⟨ListUpperWitness.ofEliasVolume _ (by decide) (k := 1) ?_ (1 / 2)
    (by norm_num) (by norm_num) ?_⟩⟩
  · rw [CodingTheory.submodule_ncard_eq_pow_finrank]
    have hd : Module.finrank (ZMod 3) (ReedSolomon.code domain 1) = 1 :=
      ReedSolomon.dim_eq_deg_of_le (by norm_num)
    rw [hd]
  · norm_num [ZMod.card, CodingTheory.hammingBallVolume, Finset.sum_range_succ]

/-- The odd antipodal smooth-domain constructor certifies a list upper witness strictly below the
capacity grid point `(n - k) / n` (here `208 / 256 < 224 / 256` at rate `1 / 8`). -/
theorem antipodal_subcapacity_example :
    let F := GaloisField 257 16
    let _ : Fintype F := Fintype.ofFinite F
    let _ : DecidableEq F := Classical.typeDecidableEq F
    ∃ domain : Fin 256 ↪ F, ∀ m : ℕ, 0 < m →
      ∃ w : ListUpperWitness (ReedSolomon.code domain (prizeDimension (ι := Fin 256) 2) :
          Set (Fin 256 → F)) m (prizeThreshold : ℝ≥0),
        w.δ < gridPt (ι := Fin 256) (256 - prizeDimension (ι := Fin 256) 2) := by
  intro F ft dec
  have hq : Fintype.card F = 257 ^ 16 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 257 16 (by norm_num)
  obtain ⟨domain, ⟨smooth⟩⟩ : ∃ domain : Fin 256 ↪ F, Nonempty (ReedSolomon.Smooth domain) :=
    exists_smooth_fin (F := F) 8 (by rw [hq]; norm_num)
  refine ⟨domain, fun m hm => ?_⟩
  have hnum : ((prizeThreshold : ℝ≥0) : ENNReal) * Fintype.card F <
      (((16 / 2 - 1 : ℕ).choose ((3 - 1) / 2) : ℕ) : ENNReal) :=
    (prizeBudget_ennreal_lt_iff _ _).mpr (by rw [hq]; norm_num)
  refine ⟨ListUpperWitness.ofSmoothAntipodalOdd domain (d := 16) (h := 16) (khat := 3)
    (by norm_num) ⟨8, rfl⟩ (by norm_num) ⟨1, rfl⟩
    (by norm_num [prizeDimension, prizeDenominator])
    (by norm_num [prizeDimension, prizeDenominator]) hm hnum, ?_⟩
  change gridPt (ι := Fin 256) (Fintype.card (Fin 256) - 3 * 16) < _
  rw [Fintype.card_fin, ← NNReal.coe_lt_coe]
  norm_num [gridPt, prizeDimension, prizeDenominator]

end ArkLibTest.ProximityPrizes
