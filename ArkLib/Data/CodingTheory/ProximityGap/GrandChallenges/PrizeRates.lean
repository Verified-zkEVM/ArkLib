/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tonerio
-/
module

public import ArkLib.Data.CodingTheory.ProximityGap.GrandChallenges.SingleWordBudget

/-!
# Reed–Solomon witnesses at the four prize rates

For any admissible domain we specialize the numerical thresholds to `2⁻¹²⁸`. The smooth
binomial-list and information-set witnesses use radius `(n-k)/n`. In the special alphabet
range `2^128 ≤ q < 2^129` we can give the actual two adjacent grid points, rather than only
one-sided witnesses. This range is not a bound for arbitrary prize alphabets.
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

variable {ι F : Type} [Fintype ι]

/-- The four advertised rates, including their order. -/
theorem prizeRate_values :
    prizeRate 0 = 1 / 2 ∧ prizeRate 1 = 1 / 4 ∧ prizeRate 2 = 1 / 8 ∧ prizeRate 3 = 1 / 16 := by
  norm_num [prizeRate]

/-- Every prize code has positive dimension and codimension at least two. -/
theorem prizeDimension_bounds (h : PrizeDomainAdmissible ι) (j : Fin 4) :
    0 < prizeDimension (ι := ι) j ∧ prizeDimension (ι := ι) j + 1 < Fintype.card ι := by
  have hn := h.card_ge
  fin_cases j <;> norm_num [prizeDimension, prizeDenominator] <;> omega

/-- A natural-number check for a strict prize budget. -/
theorem prizeBudget_lt_iff (q b : ℕ) :
    (prizeThreshold : ℝ≥0) * q < (b : ℝ≥0) ↔ q < 2 ^ 128 * b := by
  rw [prizeThreshold, NNRat.cast_div, NNRat.cast_one, NNRat.cast_pow, NNRat.cast_ofNat,
    one_div, inv_mul_lt_iff₀ (by positivity)]
  norm_cast

/-- The same check in the extended nonnegative reals used by list witnesses. -/
theorem prizeBudget_ennreal_lt_iff (q b : ℕ) :
    ((prizeThreshold : ℝ≥0) : ENNReal) * q < (b : ENNReal) ↔ q < 2 ^ 128 * b := by
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_natCast,
    ENNReal.coe_lt_coe, prizeBudget_lt_iff]

/-- The interval in which the threshold buys exactly one challenge or codeword. -/
theorem prizeBudget_single (q : ℕ) (hlo : 2 ^ 128 ≤ q) (hhi : q < 2 ^ 129) :
    1 ≤ (prizeThreshold : ℝ≥0) * q ∧ (prizeThreshold : ℝ≥0) * q < 2 := by
  constructor
  · have h := mt (prizeBudget_lt_iff q 1).mp (by simpa using not_lt.mpr hlo)
    simpa using le_of_not_gt h
  · have h := (prizeBudget_lt_iff q 2).mpr (by norm_num at hhi ⊢; exact hhi)
    simpa using h

variable [Field F] [Fintype F] [DecidableEq F] [Nonempty ι]

/-- The smooth binomial lists at all four exact prize dimensions. -/
noncomputable def ListUpperWitness.ofPrizeChoose (domain : ι ↪ F) [ReedSolomon.Smooth domain]
    (h : PrizeDomainAdmissible ι) (j : Fin 4) {m : ℕ} (hm : 0 < m)
    (hq : Fintype.card F < 2 ^ 128 * (Fintype.card ι).choose (prizeDimension (ι := ι) j)) :
    ListUpperWitness (ReedSolomon.code domain (prizeDimension (ι := ι) j) : Set (ι → F))
      m (prizeThreshold : ℝ≥0) :=
  .ofSmoothChoose domain (prizeDimension_bounds h j).1
    (by have := (prizeDimension_bounds h j).2; omega) hm ((prizeBudget_ennreal_lt_iff _ _).mpr hq)

/-- For any nonempty width the exact last safe list index is `⌊(n-k)/2⌋` in this field range. -/
noncomputable def prizeListBoundary (domain : ι ↪ F) (h : PrizeDomainAdmissible ι) (j : Fin 4)
    {m : ℕ} (hm : 0 < m) (hlo : 2 ^ 128 ≤ Fintype.card F) (hhi : Fintype.card F < 2 ^ 129) :
    GrandListResolution (ReedSolomon.code domain (prizeDimension (ι := ι) j) : Set (ι → F))
      m (prizeThreshold : ℝ≥0) :=
  .ofSingleWordBudget _ (by
    obtain ⟨hp, hb⟩ := prizeDimension_bounds h j
    let : NeZero (prizeDimension (ι := ι) j) := ⟨hp.ne'⟩
    rw [ReedSolomon.dist_eq_of_le (by omega)]
    omega) hm (by exact_mod_cast (prizeBudget_single _ hlo hhi).1)
      (by exact_mod_cast (prizeBudget_single _ hlo hhi).2)

/-- Closed formula for the boundary returned by `prizeListBoundary`. -/
theorem prizeListBoundary_index (domain : ι ↪ F) (h : PrizeDomainAdmissible ι) (j : Fin 4)
    {m : ℕ} (hm : 0 < m) (hlo : 2 ^ 128 ≤ Fintype.card F) (hhi : Fintype.card F < 2 ^ 129) :
    (prizeListBoundary domain h j hm hlo hhi).kStar =
      (Fintype.card ι - prizeDimension (ι := ι) j) / 2 := by
  let : NeZero (prizeDimension (ι := ι) j) := ⟨(prizeDimension_bounds h j).1.ne'⟩
  exact ReedSolomon.uniqueDecodingRadius_RS_eq (α := domain) (n := prizeDimension (ι := ι) j)

/-- Four explicit adjacent list boundaries, not a search for the first unsafe point. -/
noncomputable def ListPrizeResolution.ofSingleWordBudget (domain : ι ↪ F)
    [ReedSolomon.Smooth domain] (h : PrizeDomainAdmissible ι) {m : ℕ} (hm : 0 < m)
    (hlo : 2 ^ 128 ≤ Fintype.card F) (hhi : Fintype.card F < 2 ^ 129) :
    ListPrizeResolution domain m where
  m_pos := hm
  admissible := h
  answer j := .boundary (prizeListBoundary domain h j hm hlo hhi)

variable [SampleableType F]

/-- The information-set threshold at the four prize dimensions. -/
noncomputable def McaUpperWitness.ofPrizeInformationSet (domain : ι ↪ F)
    (h : PrizeDomainAdmissible ι) (j : Fin 4)
    (hq : Fintype.card F < 2 ^ 128 * (Fintype.card ι - prizeDimension (ι := ι) j)) :
    McaUpperWitness (ReedSolomon.code domain (prizeDimension (ι := ι) j))
      (prizeThreshold : ℝ≥0) :=
  .ofRsInformationSet domain (prizeDimension_bounds h j).1
    (by have := (prizeDimension_bounds h j).2; omega) (by norm_num [prizeThreshold])
    ((prizeBudget_lt_iff _ _).mpr hq)

/-- At every prize dimension the first unsafe MCA grid index is one in this field range. -/
noncomputable def prizeMcaBoundary (domain : ι ↪ F) (h : PrizeDomainAdmissible ι) (j : Fin 4)
    (hlo : 2 ^ 128 ≤ Fintype.card F) (hhi : Fintype.card F < 2 ^ 129) :
    GrandMcaResolution (ReedSolomon.code domain (prizeDimension (ι := ι) j))
      (prizeThreshold : ℝ≥0) :=
  .ofSingleWordBudget domain (prizeDimension_bounds h j).1 (prizeDimension_bounds h j).2
    (by exact_mod_cast (prizeBudget_single _ hlo hhi).1)
    (by exact_mod_cast (prizeBudget_single _ hlo hhi).2)

omit [DecidableEq F] in
/-- Closed formula for the boundary returned by `prizeMcaBoundary`. -/
theorem prizeMcaBoundary_index (domain : ι ↪ F) (h : PrizeDomainAdmissible ι) (j : Fin 4)
    (hlo : 2 ^ 128 ≤ Fintype.card F) (hhi : Fintype.card F < 2 ^ 129) :
    (prizeMcaBoundary domain h j hlo hhi).kStar = 0 := rfl

/-- Four explicit adjacent affine-line MCA boundaries. -/
noncomputable def McaPrizeResolution.ofSingleWordBudget (domain : ι ↪ F)
    [ReedSolomon.Smooth domain] (h : PrizeDomainAdmissible ι)
    (hlo : 2 ^ 128 ≤ Fintype.card F) (hhi : Fintype.card F < 2 ^ 129) :
    McaPrizeResolution domain where
  admissible := h
  answer j := .boundary (prizeMcaBoundary domain h j hlo hhi)

/-- Both prize propositions in the single-word range, for every positive interleaving width. -/
theorem prizes_of_single_word_budget (domain : ι ↪ F) [ReedSolomon.Smooth domain]
    (hn : 16 ≤ Fintype.card ι) {m : ℕ} (hm : 0 < m)
    (hlo : 2 ^ 128 ≤ Fintype.card F) (hhi : Fintype.card F < 2 ^ 129) :
    mcaPrize domain ∧ listDecodingPrize domain m := by
  have h := PrizeDomainAdmissible.of_smooth domain hn
  exact ⟨(McaPrizeResolution.ofSingleWordBudget domain h hlo hhi).to_prize,
    (ListPrizeResolution.ofSingleWordBudget domain h hm hlo hhi).to_prize⟩

end ProximityGap.GrandChallenges
