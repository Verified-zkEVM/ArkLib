/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tonerio
-/
module

public import ArkLib.Data.CodingTheory.ProximityGap.GrandChallenges
public import ArkLib.Data.CodingTheory.ProximityGap.InformationSetLowerBound
public import ArkLib.Data.CodingTheory.ProximityGap.CapacityBounds.Entropy
public import ArkLib.Data.CodingTheory.ProximityGap.CapacityBounds.Subfield
public import ArkLib.Data.CodingTheory.ListDecodability.Bounds.KKH26
public import ArkLib.Data.CodingTheory.ListDecodability.Bounds.Linear
public import ArkLib.Data.CodingTheory.ListDecodability.SymbolMap
public import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Probability

/-!
# Upper witnesses from lower bounds on error and list size

The input comparisons are numerical. None asks for an error or a list-size hypothesis.
For Reed–Solomon codes the information-set and binomial-list arguments both apply at `(n - k)/n`.
The odd antipodal smooth-domain list bound applies strictly below capacity at `(n - k̂ * d)/n`.
Strictly before `(n - k)/n` the affine-combiner bound also gains one challenge.
Witness constructors are marked `noncomputable` because `gridPt` uses division in `ℝ≥0`.


## References

* [Arnon, G., Boneh, D., and Fenzi, G., *Open Problems in List Decoding and Correlated
    Agreement*][ABF26]
* [Krachun, D., Kazanin, M., and Haböck, U., *Failure of Proximity Gaps Close to
    Capacity*][KKH26]

Parts of this file were produced with ChatGPT (OpenAI).
-/

@[expose] public section

namespace ProximityGap.GrandChallenges

open CodingTheory CodingTheory.AdditiveSetListDecoding Code CoreDefinitions
open scoped NNReal ENNReal

variable {ι F : Type} [Fintype ι] {ε : ℝ≥0} {m k r : ℕ}

/-- Replicate each symbol in every row. A single row recovers the original symbol. -/
theorem lambda_le_interleaved (C : Set (ι → F)) (hm : 0 < m) (δ : ℝ) :
    Lambda C δ ≤ Lambda (C ^⋈ (Fin m)) δ :=
  Lambda_le_of_injective_comp (e := fun (x : F) (_ : Fin m) => x)
    (fun _ _ h => congrFun h ⟨0, hm⟩) (fun _ hc _ => hc) δ

/-- Elias averaging on the scalar alphabet, followed by replication. -/
noncomputable def ListUpperWitness.ofEliasVolume [Fintype F] [Nonempty F] (C : Set (ι → F))
    (hm : 0 < m) (hcard : C.ncard = Fintype.card F ^ k) (δ : ℝ≥0) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hvol : (ε : ℝ) * Fintype.card F <
      (hammingBallVolume (Fintype.card F) δ (Fintype.card ι) : ℝ) /
        (Fintype.card F : ℝ) ^ ((Fintype.card ι : ℝ) - k)) :
    ListUpperWitness C m ε :=
  .ofGt hδ1 (by
    have h := lambda_ge_elias_volume C k hcard δ (by exact_mod_cast hδ)
    refine lt_of_lt_of_le ?_ (h.trans (ENat.toENNReal_mono (lambda_le_interleaved C hm _)))
    rw [ENNReal.lt_ofReal_iff_toReal_lt (by finiteness), ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.toReal_natCast]
    exact hvol)

variable [Field F] [DecidableEq F] [Nonempty ι]

/-- The smooth-domain list theorem with `d = 1`, normalized to the exact capacity grid point. -/
theorem choose_le_lambda_interleaved_rs [Finite F] (domain : ι ↪ F) [ReedSolomon.Smooth domain]
    (hk : 0 < k) (hkn : k ≤ Fintype.card ι) (hm : 0 < m) :
    ((Fintype.card ι).choose k : ℕ∞) ≤
      Lambda ((ReedSolomon.code domain k : Set (ι → F)) ^⋈ (Fin m))
        (gridPt (ι := ι) (Fintype.card ι - k) : ℝ) := by
  have hn : Fintype.card ι = 1 * Fintype.card ι := (one_mul _).symm
  have hk2 : k ≤ k * 1 := by simp
  have h := choose_le_Lambda_rs_vanilla_of_smooth domain (khat := k) hn
    (by rw [mul_one]; omega) hk2
  rw [minRelDist_sub_eq domain hn hk hkn hk2] at h
  have hgrid : (gridPt (ι := ι) (Fintype.card ι - k) : ℝ) = 1 - (k : ℝ) / Fintype.card ι := by
    rw [gridPt, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, Nat.cast_sub hkn,
      sub_div, div_self (by positivity)]
  rw [hgrid]
  exact h.trans (lambda_le_interleaved _ hm _)

/-- The odd antipodal smooth-domain list theorem on `n = d * h`, normalized to the grid point
`(n - k̂ * d) / n` (strictly below `(n - k) / n` whenever `k < k̂ * d`). -/
theorem choose_le_lambda_interleaved_rs_antipodal_odd [Finite F] (domain : ι ↪ F)
    [ReedSolomon.Smooth domain] {d h khat : ℕ} (hn : Fintype.card ι = d * h) (hheven : Even h)
    (hkh : khat < h) (hkodd : Odd khat) (hk1 : (khat - 2) * d < k) (hk2 : k ≤ khat * d)
    (hm : 0 < m) :
    ((h / 2 - 1).choose ((khat - 1) / 2) : ℕ∞) ≤
      Lambda ((ReedSolomon.code domain k : Set (ι → F)) ^⋈ (Fin m))
        (gridPt (ι := ι) (Fintype.card ι - khat * d) : ℝ) := by
  have hnpos : 0 < Fintype.card ι := Fintype.card_pos
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun hd => by rw [hd, zero_mul] at hn; omega
  have hh0 : 0 < h := Nat.pos_of_ne_zero fun hh => by rw [hh, mul_zero] at hn; omega
  have hk0 : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hk1
  have hkd_le : khat * d ≤ Fintype.card ι := by
    rw [hn, mul_comm]
    exact Nat.mul_le_mul_left d hkh.le
  have hlist := choose_le_Lambda_rs_antipodal_odd_of_smooth domain hn hheven hkh hkodd hk1 hk2
  rw [minRelDist_sub_eq domain hn hk0 hkh.le hk2] at hlist
  have hgrid :
      (gridPt (ι := ι) (Fintype.card ι - khat * d) : ℝ) = 1 - (khat : ℝ) / h := by
    have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
    have hh' : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh0.ne'
    rw [gridPt, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast,
      Nat.cast_sub hkd_le, hn]
    push_cast
    field_simp
  rw [hgrid]
  exact hlist.trans (lambda_le_interleaved _ hm _)

variable [Fintype F]

/-- A binomial list on a smooth domain exceeds the budget for every nonzero width. -/
noncomputable def ListUpperWitness.ofSmoothChoose (domain : ι ↪ F) [ReedSolomon.Smooth domain]
    (hk : 0 < k) (hkn : k ≤ Fintype.card ι) (hm : 0 < m)
    (hnum : (ε : ENNReal) * Fintype.card F < ((Fintype.card ι).choose k : ENNReal)) :
    ListUpperWitness (ReedSolomon.code domain k : Set (ι → F)) m ε :=
  .ofGt (gridPt_le_one (ι := ι) (Nat.sub_le (Fintype.card ι) k)) (by
    rw [← ENat.toENNReal_coe] at hnum
    exact hnum.trans_le (ENat.toENNReal_mono (choose_le_lambda_interleaved_rs domain hk hkn hm)))

/-- An odd antipodal list on a smooth domain `n = d * h` gives an upper witness at grid index
`n - k̂ * d`, strictly below `(n - k) / n` whenever `(k̂ - 2) * d < k < k̂ * d`. -/
noncomputable def ListUpperWitness.ofSmoothAntipodalOdd (domain : ι ↪ F)
    [ReedSolomon.Smooth domain] {d h khat : ℕ} (hn : Fintype.card ι = d * h) (hheven : Even h)
    (hkh : khat < h) (hkodd : Odd khat) (hk1 : (khat - 2) * d < k) (hk2 : k ≤ khat * d)
    (hm : 0 < m)
    (hnum : (ε : ENNReal) * Fintype.card F <
      (((h / 2 - 1).choose ((khat - 1) / 2) : ℕ) : ENNReal)) :
    ListUpperWitness (ReedSolomon.code domain k : Set (ι → F)) m ε :=
  .ofGt (gridPt_le_one (ι := ι) (Nat.sub_le (Fintype.card ι) (khat * d))) (by
    rw [← ENat.toENNReal_coe] at hnum
    exact hnum.trans_le (ENat.toENNReal_mono
      (choose_le_lambda_interleaved_rs_antipodal_odd domain hn hheven hkh hkodd hk1 hk2 hm)))

variable [SampleableType F]

/-- Grid version of the information-set lower bound. The strict distance hypothesis also
implies that the grid point is at most one. -/
noncomputable def McaUpperWitness.ofInformationSet (C : LinearCode ι F)
    (hr : r < Code.dist (C : Set (ι → F))) (hε : ε < 1)
    (hnum : ε * (Fintype.card F : ℝ≥0) < r) : McaUpperWitness C ε :=
  .ofGt (gridPt_le_one (hr.le.trans (Code.dist_le_card _))) (by
    have h := linear_mcaError_ge_information_set C (gridPt (ι := ι) r)
      (by rw [gridPt_coe_mul_card]; exact_mod_cast hr)
    rw [gridPt_mul_card, Nat.floor_natCast] at h
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (lt_min
      ((lt_div_iff₀ (by positivity)).mpr hnum) hε)) h)

/-- For RS the last grid point below the minimum distance is `(n - k)/n`. -/
noncomputable def McaUpperWitness.ofRsInformationSet (domain : ι ↪ F)
    (hk : 0 < k) (hkn : k ≤ Fintype.card ι) (hε : ε < 1)
    (hnum : ε * (Fintype.card F : ℝ≥0) < ((Fintype.card ι - k : ℕ) : ℝ≥0)) :
    McaUpperWitness (ReedSolomon.code domain k) ε :=
  .ofInformationSet _ (by
    let : NeZero k := ⟨hk.ne'⟩
    rw [ReedSolomon.dist_eq_of_le hkn]
    exact Nat.lt_succ_self _) hε hnum

omit [DecidableEq F] [Nonempty ι] in
/-- At `r/n` below capacity the affine-combiner lower bound counts `r + 1` challenges,
including one at radius zero. -/
theorem rs_grid_mca_lower (domain : ι ↪ F) (hk : 0 < k) (hr : k + r < Fintype.card ι) :
    ENNReal.ofReal (((r : ℝ) + 1) / Fintype.card F) ≤
      mcaError (AffineLineGenerator F) (ReedSolomon.code domain k) (gridPt (ι := ι) r : ℝ) := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hceil : ⌈(Fintype.card ι : ℝ) * (1 - (gridPt (ι := ι) r : ℝ))⌉₊ = Fintype.card ι - r := by
    rw [mul_sub, mul_one, mul_comm _ (gridPt (ι := ι) r : ℝ), gridPt_coe_mul_card,
      ← Nat.cast_sub (show r ≤ Fintype.card ι by omega), Nat.ceil_natCast]
  have h := ReedSolomon.le_mcaError_affineLine_of_ceil_eq domain (d := d) _
    (by omega : d + 1 < Fintype.card ι - r) (Nat.sub_le _ _) hceil
  rwa [show 1 + (Fintype.card ι - (Fintype.card ι - r)) = r + 1 by omega,
    Nat.cast_add, Nat.cast_one] at h

/-- The affine-combiner bound gives a witness even when `r ≤ ε q < r + 1`. -/
noncomputable def McaUpperWitness.ofRsGrid (domain : ι ↪ F) (hk : 0 < k)
    (hr : k + r < Fintype.card ι) (hnum : (ε : ℝ) * Fintype.card F < (r : ℝ) + 1) :
    McaUpperWitness (ReedSolomon.code domain k) ε :=
  .ofGt (gridPt_le_one (show r ≤ Fintype.card ι by omega)) (by
    refine lt_of_lt_of_le ?_ (rs_grid_mca_lower domain hk hr)
    rw [ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top, ENNReal.coe_toReal]
    exact (lt_div_iff₀ (by positivity)).mpr hnum)

/-- The entropy band forces error one. The upper rate bound implies `f ≤ n`. -/
noncomputable def McaUpperWitness.ofEntropyRate (domain : ι ↪ F) (k f : ℕ)
    (hε : ε < 1) (hq : 10 ≤ Fintype.card F)
    (hlo : 1 - qEntropy (Fintype.card F) ((f : ℝ) / Fintype.card ι)
        + 2 / (Fintype.card ι : ℝ)
        + ((qEntropy (Fintype.card F) ((f : ℝ) / Fintype.card ι) - (f : ℝ) / Fintype.card ι)
            / (Fintype.card ι : ℝ)) ^ ((1 : ℝ) / 2) ≤ (k : ℝ) / Fintype.card ι)
    (hhi : (k : ℝ) / Fintype.card ι ≤ 1 - (f : ℝ) / Fintype.card ι - 2 / (Fintype.card ι : ℝ)) :
    McaUpperWitness (ReedSolomon.code domain k) ε :=
  .ofEpsCaGt (δ := gridPt (ι := ι) f) (by
    apply gridPt_le_one
    have hf : (f : ℝ) / Fintype.card ι ≤ 1 := by
      linarith [show 0 ≤ (k : ℝ) / Fintype.card ι by positivity,
        show 0 ≤ 2 / (Fintype.card ι : ℝ) by positivity]
    exact_mod_cast (div_le_one (by positivity)).mp hf) (by
    have h := rs_epsCa_eq_one_of_entropy_rate domain k f hq hlo hhi
    exact lt_of_lt_of_eq (by exact_mod_cast hε) h.symm)

/-- The subfield bound on the integer grid. There is no separate integrality premise. -/
noncomputable def McaUpperWitness.ofSubfieldGrid (domain : ι ↪ F) (k f : ℕ) (B : Subfield F)
    (hB : B < ⊤) (hdom : ∀ i, domain i ∈ B) (hf : 0 < f)
    (hδ : (gridPt (ι := ι) f : ℝ) < 1 - (k : ℝ) / Fintype.card ι)
    (hnum : let n : ℝ := Fintype.card ι
            let δ : ℝ := gridPt (ι := ι) f
            (ε : ℝ) < 1 - Fintype.card F * (Nat.card B : ℝ) ^ (n * (1 - k / n - δ)) *
              subfieldCaFactor (δ * (1 - δ) * n ^ 2 / Nat.card B) / (Fintype.card ι).choose f) :
    McaUpperWitness (ReedSolomon.code domain k) ε :=
  .ofEpsCaGt (δ := gridPt (ι := ι) f) (by
    rw [← NNReal.coe_le_coe, NNReal.coe_one]
    exact hδ.le.trans (sub_le_self _ (by positivity))) (by
    have h := subfield_epsCa_lower_bound domain k (gridPt (ι := ι) f) B hB hdom
      (by rw [gridPt_coe_mul_card, Nat.floor_natCast]) (by unfold gridPt; positivity) hδ
    dsimp only at h
    rw [gridPt_coe_mul_card, Nat.floor_natCast] at h
    exact lt_of_lt_of_le ((ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).mpr hnum) h)

end ProximityGap.GrandChallenges
