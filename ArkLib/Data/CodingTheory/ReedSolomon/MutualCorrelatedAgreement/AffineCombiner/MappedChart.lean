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
  sorry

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
  sorry

end ReedSolomon
