/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Probability
public import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Agreement
public import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.LineToAffine

/-!
# Johnson mutual correlated agreement error over finite fields

Over a finite field, the Johnson exceptional-set bound at the threshold `⌈a n⌉₊`, with
`a = √(D / n) + η`, bounds the mutual correlated agreement error of the affine line generator at
radius `1 - a` by `min 1 (E₀ / |F|)`, where `E₀ = johnsonExceptionCount n D ⌈a n⌉₊ η`. No
characteristic hypothesis is needed. A weighted Johnson certificate bounds the same error at
every radius whose agreement threshold is at least `A` by
`min 1 (johnsonWeightedRefinedExceptionCount n D A B H / |F|)`.

## Main statements

* `ReedSolomon.mcaError_affineLine_johnson_le`: the affine-line MCA error bound.
* `ReedSolomon.mcaError_affineLine_johnson_le_of_agreement` and
  `ReedSolomon.mcaError_affineLine_johnson_le_of_sq` bound the error at an integer threshold
  with a prescribed slack or the largest slack that the threshold permits.
* `ReedSolomon.mcaError_affineLine_weightedJohnson_le`: the affine-line MCA error bound from a
  weighted Johnson certificate.

## References

* [DKT26]
-/

@[expose] public section

namespace ReedSolomon

open Polynomial HiddenDerivative CoreDefinitions LinearCode

/-- **Johnson affine-line MCA error.** For a Reed–Solomon code of dimension `D + 1` over a finite
field and `a = √(D / n) + η`, the affine-line MCA error at radius `1 - a` is at most
`min 1 (johnsonExceptionCount n D ⌈a n⌉₊ η / |F|)`. -/
theorem mcaError_affineLine_johnson_le
    {F : Type} [Field F] [Fintype F] [SampleableType F] {n D : ℕ} {eta : ℝ}
    (domain : Fin n ↪ F) (hD : 1 ≤ D) (hDn : D ≤ n - 2) (heta : 0 < eta) :
    mcaError (AffineLineGenerator F) (code domain (D + 1)) (1 - johnsonAgreement n D eta) ≤
      min 1 (ENNReal.ofReal
        (johnsonExceptionCount n D ⌈johnsonAgreement n D eta * n⌉₊ eta /
          (Fintype.card F : ℝ))) := by
  classical
  have hline : LineExactAgreementBound domain (D + 1) ⌈johnsonAgreement n D eta * n⌉₊
      (johnsonExceptionCount n D ⌈johnsonAgreement n D eta * n⌉₊ eta) := by
    intro f g
    obtain ⟨ex, hcard, hgood⟩ :=
      exists_johnson_line_exactCorrelatedPair_ceil domain f g hD hDn heta
    refine ⟨ex, hcard, fun z hz P hP hagree ↦ ?_⟩
    obtain ⟨pair, hp0, hp1, heq, hset⟩ := hgood z hz P hP (by convert hagree)
    refine ⟨pair.1, pair.2, hp0, hp1, ?_, ?_⟩
    · simpa [correlatedPairSpecialization] using heq
    · rw [← hset]
      ext i
      simp only [polynomialAgreementSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
  apply mcaError_affineLine_le_min_one_of_exactAgreement domain _ hline
  rw [Fintype.card_fin, show (n : ℝ) * (1 - (1 - johnsonAgreement n D eta)) =
    johnsonAgreement n D eta * n by ring]

section AgreementThreshold

variable {F ι : Type} [Field F] [Fintype F] [SampleableType F] [Fintype ι]

/-- On any evaluation domain of size `n`, a threshold `A ≥ (√(D / n) + η) n` gives the
Johnson affine-line MCA bound at radius `1 - A / n`. The exception count uses the rounded
threshold `⌈(√(D / n) + η) n⌉₊`. -/
theorem mcaError_affineLine_johnson_le_of_agreement (domain : ι ↪ F) {D A : ℕ} {η : ℝ}
    (hη : 0 < η) (hD : 1 ≤ D) (hDn : D ≤ Fintype.card ι - 2)
    (hA : johnsonAgreement (Fintype.card ι) D η * Fintype.card ι ≤ A) :
    mcaError (AffineLineGenerator F) (code domain (D + 1)) (1 - (A : ℝ) / Fintype.card ι) ≤
      min 1 (ENNReal.ofReal (johnsonExceptionCount (Fintype.card ι) D
        ⌈johnsonAgreement (Fintype.card ι) D η * Fintype.card ι⌉₊ η / Fintype.card F)) := by
  let e := (Fintype.equivFin ι).symm
  let domain' := e.toEmbedding.trans domain
  refine (mcaError_affineLine_le_of_agreement domain (D + 1) (A := A)
    (δ := 1 - johnsonAgreement (Fintype.card ι) D η) (by omega)
    (by rwa [sub_sub_cancel])).trans ?_
  rw [← mcaError_comp_equiv (AffineLineGenerator F) (code domain (D + 1))
    (code domain' (D + 1)) e (mem_code_comp_equiv e domain (D + 1))]
  exact mcaError_affineLine_johnson_le domain' hD hDn hη

/-- If `D n < A²`, then `η = A / n - √(D / n)` is positive. At this largest admissible
slack the Johnson threshold is exactly `A`, and the affine-line MCA error at radius
`1 - A / n` is at most `min 1 (johnsonExceptionCount n D A η / |F|)`. -/
theorem mcaError_affineLine_johnson_le_of_sq (domain : ι ↪ F) {D A : ℕ}
    (hD : 1 ≤ D) (hDn : D + 2 ≤ Fintype.card ι) (hsq : D * Fintype.card ι < A ^ 2) :
    mcaError (AffineLineGenerator F) (code domain (D + 1)) (1 - (A : ℝ) / Fintype.card ι) ≤
      min 1 (ENNReal.ofReal (johnsonExceptionCount (Fintype.card ι) D A
        ((A : ℝ) / Fintype.card ι - √(johnsonRhoMinus (Fintype.card ι) D)) / Fintype.card F)) := by
  let n := Fintype.card ι
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hA : 0 < A := Nat.pos_of_ne_zero fun h => by simp [h] at hsq
  have hAn : (0 : ℝ) < (A : ℝ) / n := div_pos (by exact_mod_cast hA) hn
  have hη : 0 < (A : ℝ) / n - √(johnsonRhoMinus n D) := by
    rw [sub_pos, Real.sqrt_lt' hAn, johnsonRhoMinus, div_pow,
      div_lt_div_iff₀ hn (by positivity)]
    have h : (D : ℝ) * n < (A : ℝ) ^ 2 := by exact_mod_cast hsq
    nlinarith
  have heq : johnsonAgreement n D ((A : ℝ) / n - √(johnsonRhoMinus n D)) * n = A := by
    rw [johnsonAgreement, add_sub_cancel, div_mul_cancel₀ _ hn.ne']
  have h := mcaError_affineLine_johnson_le_of_agreement domain hη hD (by omega) heq.le
  dsimp only [n] at heq
  rwa [heq, Nat.ceil_natCast] at h

end AgreementThreshold

/-- **Weighted Johnson affine-line MCA error.** For a weighted Johnson certificate
`IsJohnsonWeightedCertificate n D A m B H` with `1 ≤ D`, `D + 1 ≤ A` and `B ≤ 2 D + 1`, the
affine-line MCA error of the Reed–Solomon code of dimension `D + 1` over a finite field, at any
radius whose agreement threshold is at least `A`, is at most
`min 1 (johnsonWeightedRefinedExceptionCount n D A B H / |F|)`. -/
theorem mcaError_affineLine_weightedJohnson_le
    {F : Type} [Field F] [Fintype F] [SampleableType F] {n D A m B H : ℕ}
    (domain : Fin n ↪ F) (hcert : IsJohnsonWeightedCertificate n D A m B H)
    (hD : 1 ≤ D) (hDA : D + 1 ≤ A) (hB : B ≤ 2 * D + 1)
    (radius : ℝ) (hthreshold : A ≤ ⌈(n : ℝ) * (1 - radius)⌉₊) :
    mcaError (AffineLineGenerator F) (code domain (D + 1)) radius ≤
      min 1 (ENNReal.ofReal
        ((johnsonWeightedRefinedExceptionCount n D A B H : ℝ) / (Fintype.card F : ℝ))) := by
  classical
  have hline : LineExactAgreementBound domain (D + 1) A
      (johnsonWeightedRefinedExceptionCount n D A B H : ℝ) := by
    intro f g
    obtain ⟨ex, hcard, hgood⟩ :=
      exists_weightedJohnson_line_exactCorrelatedPair domain f g hcert hD hDA hB
    refine ⟨ex, by exact_mod_cast hcard, fun z hz P hP hagree ↦ ?_⟩
    obtain ⟨pair, hp0, hp1, heq, hset⟩ := hgood z hz P hP (by convert hagree)
    refine ⟨pair.1, pair.2, hp0, hp1, ?_, ?_⟩
    · simpa [correlatedPairSpecialization] using heq
    · rw [← hset]
      ext i
      simp only [polynomialAgreementSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
  exact mcaError_affineLine_le_min_one_of_exactAgreement domain _ hline radius
    (by rwa [Fintype.card_fin])

end ReedSolomon
