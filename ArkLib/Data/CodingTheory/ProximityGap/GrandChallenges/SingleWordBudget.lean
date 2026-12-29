/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tonerio
-/
module

public import ArkLib.Data.CodingTheory.ProximityGap.GrandChallenges.UpperWitnesses
public import ArkLib.Data.CodingTheory.ProximityGap.GrandChallenges.ListDecoding
public import ArkLib.Data.CodingTheory.ProximityGap.CapacityBounds.Frs.LineDecoding

/-!
# Exact boundaries when the budget admits one word

Suppose `1 ≤ ε q < 2`. For any code of positive distance `d` and any nonempty interleaving,
the last safe index is `⌊(d-1)/2⌋`. Splitting the disagreements of a closest pair puts both
words in the next ball. For Reed–Solomon codes of codimension at least two and positive
dimension, the last safe affine-line MCA index is zero.
Witness and resolution constructors are marked `noncomputable` because `gridPt` uses
division in `ℝ≥0`.


## References

* [Arnon, G., Boneh, D., and Fenzi, G., *Open Problems in List Decoding and Correlated
    Agreement*][ABF26]

Parts of this file were produced with ChatGPT (OpenAI).
-/

@[expose] public section

namespace ProximityGap.GrandChallenges

open Code CoreDefinitions
open scoped NNReal ENNReal

variable {ι F : Type} [Fintype ι] [Nonempty ι] {m k : ℕ} {ε : ℝ≥0}

omit [Nonempty ι] in
/-- Split the disagreement coordinates between two words. -/
theorem exists_hamming_midpoint [DecidableEq F] (x y : ι → F) {r : ℕ}
    (h : hammingDist x y ≤ 2 * r) :
    ∃ z : ι → F, hammingDist z x ≤ r ∧ hammingDist z y ≤ r := by
  classical
  let D := Finset.univ.filter (fun i => x i ≠ y i)
  change D.card ≤ 2 * r at h
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq (s := D) (min_le_left D.card r)
  let z := fun i => if i ∈ T then y i else x i
  refine ⟨z, ?_, ?_⟩
  · refine (Finset.card_le_card (t := T) ?_).trans (by omega)
    intro i hi
    by_contra hn
    exact (Finset.mem_filter.mp hi).2 (ite_eq_right hn)
  · refine (Finset.card_le_card (t := D \ T) ?_).trans ?_
    · intro i hi
      have hne : z i ≠ y i := (Finset.mem_filter.mp hi).2
      have hn : i ∉ T := fun hiT => hne (ite_eq_left hiT)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa only [z, ite_eq_right hn] using hne⟩, hn⟩
    · rw [Finset.card_sdiff_of_subset hT]
      omega

/-- The ball just past the unique-decoding index contains two distinct codewords. -/
theorem two_le_lambda_succ_udr [DecidableEq F] (C : Set (ι → F)) (hd : 0 < Code.dist C) :
    2 ≤ Lambda C (gridPt (ι := ι) (uniqueDecodingRadius C + 1) : ℝ) := by
  have hS : {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ hammingDist x y = d}.Nonempty := by
    by_contra hs
    rw [dist_eq_minDist, minDist, Set.not_nonempty_iff_eq_empty.mp hs] at hd
    simp at hd
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ :
      ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ hammingDist x y = minDist C := Nat.sInf_mem hS
  let r := uniqueDecodingRadius C + 1
  have hle : hammingDist x y ≤ 2 * r := by
    rw [hdist, ← dist_eq_minDist]
    unfold r uniqueDecodingRadius
    omega
  obtain ⟨z, hzx, hzy⟩ := exists_hamming_midpoint x y hle
  have hmem (w : ι → F) (hw : w ∈ C) (hwz : hammingDist z w ≤ r) :
      w ∈ closeCodewordsRel C z (gridPt (ι := ι) r : ℝ) := by
    refine mem_closeCodewordsRel_iff.mpr ⟨hw, ?_⟩
    have hnn : (δᵣ(z, w) : ℝ≥0) ≤ gridPt (ι := ι) r := by
      rw [pairRelDist_le_iff_pairDist_le, gridPt_mul_card, Nat.floor_natCast]
      exact hwz
    exact_mod_cast hnn
  rw [← Set.encard_pair hxy]
  exact encard_le_Lambda_of_subset_closeCodewordsRel (f := z)
    (Set.insert_subset (hmem x hx hzx) (Set.singleton_subset_iff.mpr (hmem y hy hzy)))

variable [Fintype F] [DecidableEq F]

/-- A positive-distance code has a sharp list boundary for any budget in `[1,2)`. -/
noncomputable def GrandListResolution.ofSingleWordBudget (C : Set (ι → F))
    (hd : 0 < Code.dist C) (hm : 0 < m)
    (hlo : 1 ≤ (ε : ENNReal) * Fintype.card F) (hhi : (ε : ENNReal) * Fintype.card F < 2) :
    GrandListResolution C m ε where
  kStar := uniqueDecodingRadius C
  lt_card := by
    have := Code.dist_le_card C
    unfold uniqueDecodingRadius
    omega
  below := by
    have h : gridPt (ι := ι) (uniqueDecodingRadius C) ≤ relativeUniqueDecodingRadius C := by
      unfold gridPt relativeUniqueDecodingRadius
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [uniqueDecodingRadius_eq_floor_div_2]
      exact Nat.floor_le (by positivity)
    exact le_trans (by exact_mod_cast
      InterleavedCode.lambda_interleaved_le_one_of_le_relUDR C (m := m) h) hlo
  above := by
    have h := (two_le_lambda_succ_udr C hd).trans (lambda_le_interleaved C hm _)
    exact hhi.trans_le (by exact_mod_cast h)

/-- The upper witness at the first two-word ball does not require that one word be safe. -/
noncomputable def ListUpperWitness.ofClosestPair (C : Set (ι → F))
    (hd : 0 < Code.dist C) (hm : 0 < m) (hhi : (ε : ENNReal) * Fintype.card F < 2) :
    ListUpperWitness C m ε :=
  .ofGt (δ := gridPt (ι := ι) (uniqueDecodingRadius C + 1)) (gridPt_le_one (by
    have := Code.dist_le_card C
    unfold uniqueDecodingRadius
    omega)) (by
      have h := (two_le_lambda_succ_udr C hd).trans (lambda_le_interleaved C hm _)
      exact hhi.trans_le (by exact_mod_cast h))

variable [Field F] [SampleableType F]

/-- One challenge is affordable and two are not. The bound at zero and the lower bound
at the very next grid point give the exact MCA boundary. -/
noncomputable def GrandMcaResolution.ofSingleWordBudget (domain : ι ↪ F)
    (hk : 0 < k) (hkn : k + 1 < Fintype.card ι)
    (hlo : 1 ≤ (ε : ℝ) * Fintype.card F) (hhi : (ε : ℝ) * Fintype.card F < 2) :
    GrandMcaResolution (ReedSolomon.code domain k) ε where
  kStar := 0
  lt_card := Fintype.card_pos
  below := by
    simp only [gridPt, Nat.cast_zero, zero_div, NNReal.coe_zero]
    refine (CodingTheory.FrsInternal.mcaError_affineLine_zero_le_inv_card _).trans ?_
    rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
    exact (div_le_iff₀ (by positivity)).mpr hlo
  above := by
    refine lt_of_lt_of_le ?_ (rs_grid_mca_lower domain hk hkn)
    rw [ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top, ENNReal.coe_toReal,
      lt_div_iff₀ (by positivity)]
    norm_num
    exact hhi

end ProximityGap.GrandChallenges
