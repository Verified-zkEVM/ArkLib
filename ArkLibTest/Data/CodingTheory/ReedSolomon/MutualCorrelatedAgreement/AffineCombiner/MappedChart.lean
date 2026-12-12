/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.MappedChart
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Acceptance cases for the one-factor count over an arbitrary field

The words, candidates and factor live in `𝔽₃(T)`, which is infinite and not perfect: `T` has no
cube root. The challenges are pairs over `𝔽₃`, or any finite type sent injectively into
`𝔽₃(T)²`.

* Three positions of `𝔽₃`, the Frobenius power `s = 3`, `d = B = 1`, `A = 2` and `h = 1` give
  `1 · (3 · 2 · 3 · 1 · 1 / 1)² = 324` counted challenges at most.
* Two challenges `(0, 0)` and `(T, 1)` of `𝔽₃(T)²` with `s = 1` give
  `1 · (3 · 2 · 1 · 1 · 1 / 1)² = 36` at most.
* The agreement cut of the family `(1, X)`, the evaluation at a position and the Reed–Solomon
  target has degree at most `2 s d h`. At the chart point of a root it vanishes exactly at the
  agreement positions. These specialize the general chart cut to the affine factor count.

## References

* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26]
-/

open ReedSolomon Polynomial
open scoped Finset

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The rational function field `𝔽₃(T)`, infinite and not perfect. -/
private abbrev L := RatFunc (ZMod 3)

private noncomputable instance : DecidableEq L := Classical.decEq L

/-- The three positions of `𝔽₃`. -/
private def domain3 : Fin 3 ↪ ZMod 3 :=
  ⟨fun i ↦ (i.val : ZMod 3), fun i j h ↦ by
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ 3).mp h
    rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h'
    exact Fin.ext h'⟩

-- Pairs over `𝔽₃` for words over `𝔽₃(T)`, with the Frobenius power `s = 3`.
example (f g : Fin 3 → L) (R : MvPolynomial AffineVar L)
    (hR : R.weightedTotalDegree affineYZWeight ≤ 1) :
    (#(affineFactorPairs domain3 (algebraMap (ZMod 3) L) f g R (3 ^ 1) 1 2 1) : ℚ) ≤ 324 := by
  have h := card_affineFactorPairs_le domain3 (algebraMap (ZMod 3) L) f g R 3 1 (d := 1) (h := 1)
    (A := 2) (B := 1) le_rfl le_rfl (by norm_num) (by simp) hR
  exact h.trans (by norm_num)

/-- Two challenges of `𝔽₃(T)²`: `(0, 0)` and `(T, 1)`. -/
private noncomputable def twoChallenges : Fin 2 → L × L := ![(0, 0), (RatFunc.X, 1)]

private theorem twoChallenges_injective : twoChallenges.Injective := by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd (congrArg Prod.snd h) (by simp [twoChallenges])
  · exact absurd (congrArg Prod.snd h) (by simp [twoChallenges])
  · rfl

/-- The three positions `0, 1, 2` of `𝔽₃(T)`. -/
private noncomputable def domainL : Fin 3 ↪ L :=
  domain3.trans ⟨algebraMap (ZMod 3) L, (algebraMap (ZMod 3) L).injective⟩

-- A finite challenge type `Fin 2` in `𝔽₃(T)²`, without Frobenius power.
example (f g : Fin 3 → L) (R : MvPolynomial AffineVar L)
    (hR : R.weightedTotalDegree affineYZWeight ≤ 1) :
    ∃ ex : Finset (Fin 2), (#ex : ℚ) ≤ 36 ∧
      ∀ γ ∉ ex, ∀ P : L[X], P.degree ≤ 1 →
        multiplierEval (affineMultiplier (twoChallenges γ).1 (twoChallenges γ).2) P R = 0 →
        multiplierEval (affineMultiplier (twoChallenges γ).1 (twoChallenges γ).2) P
          (MvPolynomial.pderiv none R) ≠ 0 →
        2 ≤ #(polynomialAgreementSet domainL (combinedWord domainL f g
          (affineMultiplier (twoChallenges γ).1 (twoChallenges γ).2)) P) →
        IsAffinePersistent domainL f g 1 1 (twoChallenges γ).1 (twoChallenges γ).2 P := by
  obtain ⟨ex, hex, hgood⟩ := exists_mappedAffineNonpersistent_finset_card_le domainL f g
    twoChallenges twoChallenges_injective 3 0 R (d := 1) (h := 1) (A := 2) (B := 1) le_rfl
    le_rfl (by norm_num) (by simp) hR
  refine ⟨ex, ?_, fun γ hγ P hP hroot hsep hA ↦
    hgood γ hγ P (twoChallenges γ).1 (twoChallenges γ).2 hP (by simp) (by simp)
      (by simpa using hroot) (by simpa using hsep) hA⟩
  norm_num at hex
  exact_mod_cast hex

/-! ### The agreement cut of one factor -/

section Cut

variable {E : Type*} [Field E] [DecidableEq E] {ι : Type*} [Fintype ι]

-- The agreement cut of `(1, X)` at a position, with the Reed–Solomon target, has degree at most
-- `2 s d h`.
example (domain : ι ↪ E) (f g : ι → E) (c : E) (R : MvPolynomial AffineVar E) {s d h : ℕ}
    (hR : R.weightedTotalDegree affineYZWeight ≤ h) (hd : 1 ≤ d) (hs : 1 ≤ s) (i : ι) :
    (chartAgreementCut c affineFamily R s d (2 * s * d - 1) (leval (domain i))
      (MvPolynomial.rename Sum.inr (affineChartTarget domain f g (RingHom.id E) s i))).totalDegree
        ≤ 2 * s * d * h :=
  totalDegree_chartAgreementCut_le c affineFamily hR hd hs _
    ((MvPolynomial.totalDegree_rename_le _ _).trans
      (totalDegree_affineChartTarget_le domain f g (RingHom.id E) s i))

-- At the chart point of a simple root `expand s P` along `α' + β' X`, the agreement cut at a
-- position vanishes exactly when `P` agrees with `f + (α' ^ s + β' ^ s x) g` there.
example (domain : ι ↪ E) (f g : ι → E) (c : E) (R : MvPolynomial AffineVar E) {p r d : ℕ}
    [ExpChar E p] {α' β' : E} {P : E[X]} (hP : P.degree ≤ d)
    (hroot : multiplierEval (affineMultiplier α' β') (expand E (p ^ r) P) R = 0)
    (hsep : (multiplierEval (affineMultiplier α' β') (expand E (p ^ r) P)
      (MvPolynomial.pderiv none R)).eval c ≠ 0) (i : ι) :
    MvPolynomial.aeval (chartPoint c (p ^ r) ![α', β'] P)
        (chartAgreementCut c affineFamily R (p ^ r) d (2 * p ^ r * d - 1) (leval (domain i))
          (MvPolynomial.rename Sum.inr
            (affineChartTarget domain f g (RingHom.id E) (p ^ r) i))) = 0 ↔
      i ∈ polynomialAgreementSet domain
        (combinedWord domain f g (affineMultiplier (α' ^ p ^ r) (β' ^ p ^ r))) P := by
  have hroot' : multiplierEval (familyMultiplier affineFamily ![α', β']) (expand E (p ^ r) P)
      R = 0 := by
    rwa [familyMultiplier_affineFamily]
  have hsep' : (multiplierEval (familyMultiplier affineFamily ![α', β']) (expand E (p ^ r) P)
      (MvPolynomial.pderiv none R)).eval c ≠ 0 := by
    rwa [familyMultiplier_affineFamily]
  rw [chartAgreementCut_eq_zero_iff c affineFamily R le_rfl _ _ _
      (by rwa [aeval_chartSeparant_point]),
    chartPolynomial_point c affineFamily R rfl hP hroot' hsep']
  simp [affineChartTarget, chartPoint, polynomialAgreementSet,
    combinedWord_affineMultiplier, mul_comm]

end Cut
