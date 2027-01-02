/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tonerio
-/
module

public import ArkLib.Data.CodingTheory.ProximityGap.GrandChallenges.PrizeRates

/-!
# Existence on the finite grid versus identifying the crossing

For a monotone grid of errors, existence of a crossing *or* an all-good endpoint is equivalent
to safety at zero. At the four prize rates this gives an exact field-size guard for the logical
propositions. This argument does not compute the boundary for larger budgets. For explicit
indices in the single-word range see `prizeMcaBoundary_index` and `prizeListBoundary_index`.


## References

* [Arnon, G., Boneh, D., and Fenzi, G., *Open Problems in List Decoding and Correlated
    Agreement*][ABF26]

Parts of this file were produced with ChatGPT (OpenAI).
-/

@[expose] public section

namespace ProximityGap.GrandChallenges

open CoreDefinitions Code
open scoped NNReal ENNReal

/-- Starting at a safe point, either every point through `n` is safe or some safe point
immediately precedes a failure. Monotonicity is needed only for the converse. -/
theorem grid_crossing_iff_zero {f : ℕ → ENNReal} (hf : Monotone f) (n : ℕ) (b : ENNReal) :
    ((∃ k, k < n ∧ f k ≤ b ∧ f (k + 1) > b) ∨ ∀ k, k ≤ n → f k ≤ b) ↔ f 0 ≤ b := by
  constructor
  · rintro (⟨k, -, hk, -⟩ | h)
    · exact (hf (Nat.zero_le k)).trans hk
    · exact h 0 (Nat.zero_le _)
  intro h0
  induction n with
  | zero => exact Or.inr fun k hk => by simpa [Nat.eq_zero_of_le_zero hk] using h0
  | succ n ih =>
    rcases ih with ⟨k, hk, h₁, h₂⟩ | h
    · exact Or.inl ⟨k, by omega, h₁, h₂⟩
    rcases le_or_gt (f (n + 1)) b with hnext | hnext
    · exact Or.inr fun k hk => (hf hk).trans hnext
    · exact Or.inl ⟨n, Nat.lt_succ_self _, h n le_rfl, hnext⟩

variable {ι F : Type} [Fintype ι] [Fintype F]

/-- List safety at index zero asks exactly for a budget of one word when the code is nonempty. -/
theorem grandListDecodingChallenge_iff_budget (C : Set (ι → F)) (hC : C.Nonempty)
    (m : ℕ) (ε : ℝ≥0) : grandListDecodingChallenge C m ε ↔ 1 ≤ (ε : ENNReal) * Fintype.card F := by
  classical
  let f := fun k => (Lambda (C ^⋈ (Fin m)) (gridPt (ι := ι) k : ℝ) : ENNReal)
  have hf : Monotone f := fun _ _ h => lambda_mono_nnreal (gridPt_mono h)
  have hzero : f 0 = 1 := by
    simp only [f, gridPt, Nat.cast_zero, zero_div, NNReal.coe_zero]
    apply le_antisymm
    · exact_mod_cast Lambda_le_one_of_mul_card_lt_one (C := C ^⋈ (Fin m)) (by simp)
    obtain ⟨w, hw⟩ := hC
    let z : ι → Fin m → F := fun i _ => w i
    let D : Set (ι → Fin m → F) := C ^⋈ (Fin m)
    have hz : z ∈ closeCodewordsRel D z 0 := by
      rw [mem_closeCodewordsRel_iff]
      exact ⟨fun _ => hw, by simp [Code.relHammingDist]⟩
    have h := encard_le_Lambda_of_subset_closeCodewordsRel (Set.singleton_subset_iff.mpr hz)
    rw [Set.encard_singleton] at h
    exact_mod_cast h
  exact (grid_crossing_iff_zero hf (Fintype.card ι) _).trans (by rw [hzero])

variable [Field F] [DecidableEq F]

/-- On a smooth admissible domain of any size, a nonempty width has a logical list prize
answer exactly when `q ≥ 2^128`. -/
theorem listDecodingPrize_iff_card (domain : ι ↪ F) [ReedSolomon.Smooth domain]
    (h : PrizeDomainAdmissible ι) {m : ℕ} (hm : 0 < m) :
    listDecodingPrize domain m ↔ 2 ^ 128 ≤ Fintype.card F := by
  have hj (j : Fin 4) : grandListDecodingChallengeRs domain (prizeDimension (ι := ι) j) m
      (prizeThreshold : ℝ≥0) ↔ 2 ^ 128 ≤ Fintype.card F := by
    unfold grandListDecodingChallengeRs
    rw [grandListDecodingChallenge_iff_budget _ ⟨0, Submodule.zero_mem _⟩]
    simpa only [Nat.cast_one, mul_one, not_lt] using
      (prizeBudget_ennreal_lt_iff (Fintype.card F) 1).not
  exact ⟨fun hp => (hj 0).mp (hp.2.2.2 0),
    fun hq => ⟨hm, ⟨inferInstance⟩, h, fun j => (hj j).mpr hq⟩⟩

variable [SampleableType F]

omit [DecidableEq F] in
/-- At zero the affine-line error of a nonzero proper Reed–Solomon code is exactly `1/q`. -/
theorem rs_mcaError_zero_eq (domain : ι ↪ F) {k : ℕ} (hk : 0 < k) (hkn : k < Fintype.card ι) :
    mcaError (AffineLineGenerator F) (ReedSolomon.code domain k) 0 =
      ENNReal.ofReal (1 / (Fintype.card F : ℝ)) := by
  refine le_antisymm (CodingTheory.FrsInternal.mcaError_affineLine_zero_le_inv_card _) ?_
  simpa [gridPt] using rs_grid_mca_lower domain hk (r := 0) (by omega)

/-- The logical MCA prize has the same lower field-size guard as the list prize. Below that
guard not even index zero is safe. -/
theorem mcaPrize_iff_card (domain : ι ↪ F) [ReedSolomon.Smooth domain]
    (h : PrizeDomainAdmissible ι) : mcaPrize domain ↔ 2 ^ 128 ≤ Fintype.card F := by
  have hj (j : Fin 4) : grandMcaChallengeRs domain (prizeDimension (ι := ι) j)
      (prizeThreshold : ℝ≥0) ↔ 2 ^ 128 ≤ Fintype.card F := by
    let C := ReedSolomon.code domain (prizeDimension (ι := ι) j)
    let f := fun k => mcaError (AffineLineGenerator F) C (gridPt (ι := ι) k : ℝ)
    have hf : Monotone f := fun _ _ hle => mcaError_gridPt_mono C hle
    refine (grid_crossing_iff_zero hf (Fintype.card ι) _).trans ?_
    obtain ⟨hp, hn⟩ := prizeDimension_bounds h j
    simp only [f, C, gridPt, Nat.cast_zero, zero_div, NNReal.coe_zero]
    rw [rs_mcaError_zero_eq domain hp (by omega),
      ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal,
      div_le_iff₀ (by positivity)]
    have hb := (prizeBudget_lt_iff (Fintype.card F) 1).not
    simp only [Nat.cast_one, mul_one, not_lt] at hb
    exact_mod_cast hb
  exact ⟨fun hp => (hj 0).mp (hp.2.2 0),
    fun hq => ⟨⟨inferInstance⟩, h, fun j => (hj j).mpr hq⟩⟩

end ProximityGap.GrandChallenges
