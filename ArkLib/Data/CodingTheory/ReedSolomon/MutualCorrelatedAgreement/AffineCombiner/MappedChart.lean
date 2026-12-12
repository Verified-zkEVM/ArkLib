/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: restated the one-factor count through `exists_chartExcluded_finset_card_le`.
Source: https://github.com/leanEthereum/leanVM at commit
273ee9794677b73d2051d8882ae478e30afbd937, file
formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerLemma43.lean
-/
module

public import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.ChartIncidence
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Nonpersistent challenges of one factor over an arbitrary field

`ReedSolomon.exists_affineNonpersistent_finset_card_le` counts the nonpersistent challenges of
one factor `R` when the words, the challenges and the candidates all live in one finite field
`F`, and the factor lives in an algebraically closed field `E` reached through `F →+* E`. This
file removes both restrictions. The words, the candidates and the factor live in an arbitrary
field `L`, which may be infinite and need not be perfect. The challenges form any finite type
`Γ`, sent injectively to coefficient pairs in `L × L`.

Let `p` be the exponential characteristic of `L` and `s = p ^ r`. A challenge `γ` with pair
`(α, β)` is counted when some `P` of degree at most `d` agrees with `f + (α + β x) g` on at
least `A` positions, is not persistent at threshold `B`, and `expand s P` is a simple root of
`R(X, α' + β' X, Z)` for `s`-th roots `α'` and `β'` of `α` and `β` in `L`. If `d ≤ B < A ≤ n`
and `h` bounds the `(Y, Z)`-degree of `R`, at most `h · (n · 2 s d h / (A - B)) ^ 2` challenges
are counted.

The proof passes to the algebraic closure of `L`, where the `s`-th roots are the Frobenius
preimages, applies `ReedSolomon.exists_chartExcluded_finset_card_le` to the affine family
`(1, X)` with evaluation cuts, and concludes with
`ReedSolomon.isAffinePersistent_of_mem_chartExcluded` over `L`.

## Main definitions

* `ReedSolomon.affineFactorPairs`: the counted challenges in `F × F` for words over an extension
  `L` of a finite field `F`.

## Main statements

* `ReedSolomon.exists_mappedAffineNonpersistent_finset_card_le`: outside few challenges of a
  finite type, a regular root over `L` with `A` agreements is persistent.
* `ReedSolomon.card_affineFactorPairs_le`: the count of the counted challenges in `F × F`.

## References

* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26], Claims 4.8 and 4.9.
-/

@[expose] public section

namespace ReedSolomon

open MvPolynomial
open scoped Finset

variable {L : Type*} [Field L] [DecidableEq L] {ι : Type*} [Fintype ι]

/-- Outside few challenges, a regular root over `L` with `A` agreements is persistent.

The challenges form a finite type `Γ` with injective coefficient pairs `ch γ ∈ L × L`.
Let `p` be the exponential characteristic of `L`, `s = p ^ r`, and let `h` bound the
`(Y, Z)`-degree of `R`. Assume `1 ≤ d ≤ B < A ≤ n`, where `n` is the number of positions.
At most `h · (n · 2 s d h / (A - B)) ^ 2` challenges are left out, with natural-number
subtraction. For any other challenge `γ`, let `P` have degree at most `d` and `A` agreements
with `f + ((ch γ).1 + (ch γ).2 x) g`. If `expand s P` is a simple root of `R` along
`α' + β' X`, where `α' ^ s = (ch γ).1` and `β' ^ s = (ch γ).2`, then `P` is persistent. -/
theorem exists_mappedAffineNonpersistent_finset_card_le {Γ : Type*} [Finite Γ]
    (domain : ι ↪ L) (f g : ι → L) (ch : Γ → L × L) (hch : ch.Injective) (p r : ℕ)
    [ExpChar L p] (R : MvPolynomial AffineVar L) {d h A B : ℕ} (hd : 1 ≤ d) (hdB : d ≤ B)
    (hBA : B < A) (hAn : A ≤ Fintype.card ι)
    (hR : R.weightedTotalDegree affineYZWeight ≤ h) :
    ∃ ex : Finset Γ,
      (#ex : ℚ) ≤ h * (((Fintype.card ι * (2 * p ^ r * d * h) : ℕ) : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 ∧
      ∀ γ ∉ ex, ∀ (P : Polynomial L) (α' β' : L), P.degree ≤ d →
        α' ^ p ^ r = (ch γ).1 → β' ^ p ^ r = (ch γ).2 →
        multiplierEval (affineMultiplier α' β') (Polynomial.expand L (p ^ r) P) R = 0 →
        multiplierEval (affineMultiplier α' β') (Polynomial.expand L (p ^ r) P)
          (pderiv none R) ≠ 0 →
        A ≤ #(polynomialAgreementSet domain
          (combinedWord domain f g (affineMultiplier (ch γ).1 (ch γ).2)) P) →
        IsAffinePersistent domain f g d B (ch γ).1 (ch γ).2 P := by
  classical
  let E := AlgebraicClosure L
  let φ := algebraMap L E
  have : ExpChar E p := expChar_of_injective_ringHom φ.injective p
  let fr := (iterateFrobeniusEquiv E p r).symm
  have hR' : (map φ R).weightedTotalDegree affineYZWeight ≤ h :=
    (Finset.sup_mono (support_map_subset φ R)).trans hR
  obtain ⟨ex, hex, hgood⟩ := exists_chartExcluded_finset_card_le (κ := Fin 2) (ι := ι)
    affineFamily (map φ R) p r (d := d) (B := B) (e := 1) hd (by omega) hBA hAn
    hR' [] (fun i ↦ Polynomial.leval (φ (domain i))) (affineChartTarget domain f g φ (p ^ r))
    (fun i ↦ totalDegree_affineChartTarget_le domain f g φ _ i)
    (separatesDegree_leval (φ.injective.comp domain.injective) (by omega))
    _ ((injective_frobeniusPair φ p r).comp hch)
  refine ⟨ex, ?_, fun γ hγ P α' β' hP hα hβ hroot hsep hA ↦ ?_⟩
  · have hAB : A - B - 1 + 1 = A - B := by omega
    simpa [hAB] using hex
  · have hfr (x y : L) (hxy : x ^ p ^ r = y) : fr (φ y) = φ x := by
      rw [← hxy, map_pow, ← iterateFrobeniusEquiv_def]
      exact RingEquiv.symm_apply_apply _ _
    let a := ![fr (φ (ch γ).1), fr (φ (ch γ).2)]
    -- Mapping the chosen roots gives the unique Frobenius preimages in the closure.
    have hmap (Q : MvPolynomial AffineVar L) :
        multiplierEval (familyMultiplier affineFamily a) (Polynomial.expand E (p ^ r) (P.map φ))
          (map φ Q) = (multiplierEval (affineMultiplier α' β')
            (Polynomial.expand L (p ^ r) P) Q).map φ := by
      rw [map_multiplierEval, map_affineMultiplier, Polynomial.map_expand]
      simp only [a, familyMultiplier_affineFamily, hfr _ _ hα, hfr _ _ hβ]
    have hroot' : multiplierEval (familyMultiplier affineFamily a)
        (Polynomial.expand E (p ^ r) (P.map φ)) (map φ R) = 0 := by
      rw [hmap, hroot, Polynomial.map_zero]
    have hsep' : multiplierEval (familyMultiplier affineFamily a)
        (Polynomial.expand E (p ^ r) (P.map φ)) (pderiv none (map φ R)) ≠ 0 := by
      rwa [pderiv_map, hmap, Polynomial.map_ne_zero_iff φ.injective]
    have hA' : A ≤ {i | Polynomial.leval (φ (domain i)) (P.map φ) =
        aeval a (affineChartTarget domain f g φ (p ^ r) i)}.ncard := by
      refine hA.trans_eq ?_
      rw [← Set.ncard_coe_finset]
      congr 1
      ext i
      exact (eval_map_eq_aeval_affineChartTarget_iff domain f g φ p r
        (ch γ).1 (ch γ).2 P i).symm
    obtain ⟨c, hc, hexc⟩ := hgood γ hγ (P.map φ) (Polynomial.degree_map_le.trans hP)
      hroot' hsep' (by simp) hA'
    simp only [Function.comp_apply, a, fr, familyMultiplier_affineFamily] at hroot' hc
    exact isAffinePersistent_of_mem_chartExcluded domain f g φ c (map φ R) p r hP hroot' hc hexc

variable {F : Type*} [Field F]

open Classical in
/-- The counted challenges of one factor `R` over `L`, for words indexed by a domain in `F`.

A challenge `(α, β) ∈ F × F` is counted when some `P ∈ L[X]` of degree at most `d` has at
least `A` agreements with `f + (φ α + φ β x) g`, is not persistent at threshold `B`, and
`expand s P` is a simple root of `R` along `α' + β' X`, where `α' ^ s = φ α` and
`β' ^ s = φ β`. -/
noncomputable def affineFactorPairs [Fintype F] (domain : ι ↪ F) (φ : F →+* L) (f g : ι → L)
    (R : MvPolynomial AffineVar L) (s d A B : ℕ) : Finset (F × F) :=
  {c | ∃ (P : Polynomial L) (α' β' : L), P.degree ≤ d ∧
    A ≤ #(polynomialAgreementSet (domain.trans ⟨φ, φ.injective⟩)
      (combinedWord (domain.trans ⟨φ, φ.injective⟩) f g (affineMultiplier (φ c.1) (φ c.2))) P) ∧
    ¬ IsAffinePersistent (domain.trans ⟨φ, φ.injective⟩) f g d B (φ c.1) (φ c.2) P ∧
    α' ^ s = φ c.1 ∧ β' ^ s = φ c.2 ∧
    multiplierEval (affineMultiplier α' β') (Polynomial.expand L s P) R = 0 ∧
    multiplierEval (affineMultiplier α' β') (Polynomial.expand L s P) (pderiv none R) ≠ 0}

/-- At most `h · (n · 2 s d h / (A - B)) ^ 2` challenges of `F × F` are counted for one factor.

Here `F` is finite, `p` is the exponential characteristic of `L`, `s = p ^ r`, `h` bounds the
`(Y, Z)`-degree of `R`, and `1 ≤ d ≤ B < A ≤ n`, with natural-number subtraction. -/
theorem card_affineFactorPairs_le [Fintype F] (domain : ι ↪ F) (φ : F →+* L) (f g : ι → L)
    (R : MvPolynomial AffineVar L) (p r : ℕ) [ExpChar L p] {d h A B : ℕ} (hd : 1 ≤ d)
    (hdB : d ≤ B) (hBA : B < A) (hAn : A ≤ Fintype.card ι)
    (hR : R.weightedTotalDegree affineYZWeight ≤ h) :
    (#(affineFactorPairs domain φ f g R (p ^ r) d A B) : ℚ) ≤
      h * (((Fintype.card ι * (2 * p ^ r * d * h) : ℕ) : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 := by
  classical
  have hinj : Function.Injective fun c : F × F ↦ (φ c.1, φ c.2) := by
    intro x y hxy
    exact Prod.ext (φ.injective (congrArg Prod.fst hxy)) (φ.injective (congrArg Prod.snd hxy))
  obtain ⟨ex, hex, hgood⟩ := exists_mappedAffineNonpersistent_finset_card_le
    (domain.trans ⟨φ, φ.injective⟩) f g _ hinj p r R hd hdB hBA hAn hR
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hex
  intro c hc
  obtain ⟨P, α', β', hP, hA, hnp, hα, hβ, hroot, hsep⟩ := (Finset.mem_filter.mp hc).2
  by_contra hce
  exact hnp (hgood c hce P α' β' hP hα hβ hroot hsep hA)

end ReedSolomon
