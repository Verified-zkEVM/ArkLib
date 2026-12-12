/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.MappedChart
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Tests for the one-factor count over an arbitrary field

This file tests the results of
`ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.MappedChart`,
ported from leanVM.

The words, candidates and factor live in `𝔽₃(T)`, which is infinite and not perfect: `T` has no
cube root. The challenges are pairs over `𝔽₃`, or any finite type sent injectively into
`𝔽₃(T)²`.

* Three positions of `𝔽₃`, the Frobenius power `s = 3`, `d = B = 1`, `A = 2` and `h = 1` give
  `1 · (3 · 2 · 3 · 1 · 1 / 1)² = 324` counted challenges at most.
* Two challenges `(0, 0)` and `(T, 1)` of `𝔽₃(T)²` with `s = 1` give
  `1 · (3 · 2 · 1 · 1 · 1 / 1)² = 36` at most.
* Over `𝔽₇` with all seven positions, `f = 0`, `g = x²`, `R = Z`, `s = 1`, `d = h = 1`, `B = 4`
  and `A = 7`, the challenge `(0, 0)` is counted: the candidate `0` agrees everywhere, but
  `L x² - H` is nonzero of degree at most 3 for every admissible `H / L`, so it has at most three
  roots. The count gives at most `(7 · 2 / 3)² = 196 / 9` of the `49` challenges.
* Over `𝔽₇(T)` with the seven positions of `𝔽₇`, `f(x) = T x - (1 + x) x²`, `g = x²`,
  `R = Z - T X⁷`, `s = 7`, `d = h = 1`, `B = 4` and `A = 7`, the challenge `(1, 1)` is counted.
  The candidate `T X` agrees everywhere, and its expansion `T X⁷` is a root of `R` with
  `∂R/∂Z = 1`. The cubic argument above rules out persistence. Without the expansion `T X` would
  not be a root, so this case needs the Frobenius power.
* The agreement cut of the family `(1, X)`, the evaluation at a position and the Reed–Solomon
  target has degree at most `2 s d h`. At the chart point of a root, at a center where the
  separant is nonzero, it vanishes exactly at the agreement positions. These specialize the
  general chart cut to the affine factor count.

## References

* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26], Claims 4.8 and 4.9.
-/

open ReedSolomon Polynomial
open scoped Finset

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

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

/-! ### A counted challenge over `𝔽₇` -/

section Seven

local instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- The seven positions of `𝔽₇`. -/
private def domain7 : ZMod 7 ↪ ZMod 7 := Function.Embedding.refl _

/-- The second word `g(x) = x²`. -/
private def square7 : ZMod 7 → ZMod 7 := fun x ↦ x ^ 2

/-- The factor `R = Z`. -/
private noncomputable abbrev zFactor : MvPolynomial AffineVar (ZMod 7) := MvPolynomial.X none

private theorem weightedTotalDegree_zFactor : zFactor.weightedTotalDegree affineYZWeight ≤ 1 := by
  classical
  rw [show zFactor = MvPolynomial.monomial (Finsupp.single none 1) 1 from rfl,
    MvPolynomial.weightedTotalDegree_monomial _ _ _ one_ne_zero, Finsupp.weight_single]
  simp

/-- At the challenge `(0, 0)`, the candidate `0` is not persistent at threshold `4`. -/
private theorem not_isAffinePersistent_zero :
    ¬ IsAffinePersistent domain7 0 square7 1 4 0 0 0 := by
  rintro ⟨H, L, hL, hLdeg, hHdeg, hcard⟩
  have hL1 : L.natDegree ≤ 1 := natDegree_le_of_degree_le hLdeg
  have hH1 : H.natDegree ≤ 1 := natDegree_le_of_degree_le hHdeg
  -- `L x² - H` is nonzero of degree at most 3 and vanishes on the persistence set.
  have hQ : L * X ^ 2 - H ≠ 0 := by
    intro h0
    rw [← (sub_eq_zero.mp h0), natDegree_mul_X_pow 2 hL] at hH1
    omega
  have hdeg : (L * X ^ 2 - H).natDegree ≤ 3 := by
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_mul_le).trans ?_) (by omega))
    rw [natDegree_X_pow]
    omega
  have hsub : (affinePersistenceSet domain7 0 square7 0 0 0 H L).val ⊆
      (L * X ^ 2 - H).roots := by
    intro x hx
    have hx' := (mem_affinePersistenceSet domain7 0 square7 0 0 0 H L x).mp hx
    rw [mem_roots hQ, IsRoot, eval_sub, eval_mul, eval_pow, eval_X]
    simp only [domain7, square7, Function.Embedding.refl_apply] at hx'
    rw [hx'.2.2, sub_self]
  have := card_le_degree_of_subset_roots hsub
  omega

/-- The counted challenges for `f = 0`, `g = x²`, `R = Z`, `s = 1`, `d = 1`, `A = 7`, `B = 4`. -/
private noncomputable abbrev pairs7 : Finset (ZMod 7 × ZMod 7) :=
  affineFactorPairs domain7 (RingHom.id (ZMod 7)) 0 square7 zFactor (7 ^ 0) 1 7 4

/-- The challenge `(0, 0)` is counted. -/
private theorem zero_mem_pairs7 : ((0, 0) : ZMod 7 × ZMod 7) ∈ pairs7 := by
  classical
  have hdom : domain7.trans ⟨RingHom.id (ZMod 7), (RingHom.id (ZMod 7)).injective⟩ = domain7 :=
    rfl
  have hagree : polynomialAgreementSet domain7
      (combinedWord domain7 0 square7 (affineMultiplier 0 0)) 0 = Finset.univ := by
    ext i
    simp [combinedWord, affineMultiplier]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, 0, 0, by simp, ?_, ?_, by simp, by simp,
    by simp, by simp⟩
  · simp only [hdom, RingHom.id_apply, hagree, Finset.card_univ, ZMod.card, le_refl]
  · simpa only [hdom, RingHom.id_apply] using not_isAffinePersistent_zero

-- The count is positive and at most `196 / 9`, below the `49` challenges.
example : 1 ≤ #pairs7 ∧ (#pairs7 : ℚ) ≤ 196 / 9 := by
  refine ⟨Finset.card_pos.mpr ⟨_, zero_mem_pairs7⟩, ?_⟩
  have h := card_affineFactorPairs_le domain7 (RingHom.id (ZMod 7)) 0 square7 zFactor 7 0
    (d := 1) (h := 1) (A := 7) (B := 4) le_rfl (by norm_num) (by norm_num) (by simp)
    weightedTotalDegree_zFactor
  norm_num at h
  exact h

/-! ### A counted challenge over `𝔽₇(T)` that needs the expansion -/

/-- The rational function field `𝔽₇(T)`. -/
private abbrev L7 := RatFunc (ZMod 7)

private noncomputable instance : DecidableEq L7 := Classical.decEq L7

/-- The positions of `𝔽₇` inside `𝔽₇(T)`. -/
private noncomputable def domain7T : ZMod 7 ↪ L7 :=
  domain7.trans ⟨algebraMap (ZMod 7) L7, (algebraMap (ZMod 7) L7).injective⟩

/-- The second word `g(x) = x²` over `𝔽₇(T)`. -/
private noncomputable def squareT : ZMod 7 → L7 := fun x ↦ domain7T x ^ 2

/-- The first word `f(x) = T x - (1 + x) x²`. -/
private noncomputable def wordT : ZMod 7 → L7 :=
  fun x ↦ RatFunc.X * domain7T x - (1 + domain7T x) * domain7T x ^ 2

/-- The factor `R = Z - T X⁷`. -/
private noncomputable abbrev expFactor : MvPolynomial AffineVar L7 :=
  MvPolynomial.X none - MvPolynomial.C RatFunc.X * MvPolynomial.X (some 0) ^ 7

private theorem weightedTotalDegree_expFactor :
    expFactor.weightedTotalDegree affineYZWeight ≤ 1 := by
  classical
  refine Finset.sup_le fun m hm ↦ ?_
  rw [expFactor, MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.X] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_sub _ _ _ hm) with hm | hm <;>
    obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm) <;>
    rw [Finsupp.weight_single] <;> simp

/-- At the challenge `(1, 1)`, the candidate `T X` is not persistent at threshold `4`. -/
private theorem not_isAffinePersistent_T :
    ¬ IsAffinePersistent domain7T wordT squareT 1 4 1 1 (C RatFunc.X * X) := by
  rintro ⟨H, L, hL, hLdeg, hHdeg, hcard⟩
  have hL1 : L.natDegree ≤ 1 := natDegree_le_of_degree_le hLdeg
  have hH1 : H.natDegree ≤ 1 := natDegree_le_of_degree_le hHdeg
  -- `L x² - H` is nonzero of degree at most 3 and vanishes on the persistence set.
  have hQ : L * X ^ 2 - H ≠ 0 := by
    intro h0
    rw [← (sub_eq_zero.mp h0), natDegree_mul_X_pow 2 hL] at hH1
    omega
  have hdeg : (L * X ^ 2 - H).natDegree ≤ 3 := by
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_mul_le).trans ?_) (by omega))
    rw [natDegree_X_pow]
    omega
  have hsub : ((affinePersistenceSet domain7T wordT squareT 1 1 (C RatFunc.X * X) H L).map
      domain7T).val ⊆ (L * X ^ 2 - H).roots := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (Finset.mem_val.mp hy)
    have hx' := (mem_affinePersistenceSet domain7T wordT squareT 1 1 _ H L x).mp hx
    rw [mem_roots hQ, IsRoot, eval_sub, eval_mul, eval_pow, eval_X, hx'.2.2, squareT, sub_self]
  have := card_le_degree_of_subset_roots hsub
  rw [Finset.card_map] at this
  omega

/-- The challenge `(1, 1)` is counted with the Frobenius power `s = 7`. -/
example : ((1, 1) : ZMod 7 × ZMod 7) ∈
    affineFactorPairs domain7 (algebraMap (ZMod 7) L7) wordT squareT expFactor (7 ^ 1) 1 7 4 := by
  classical
  have hdom : domain7.trans ⟨algebraMap (ZMod 7) L7, (algebraMap (ZMod 7) L7).injective⟩ =
      domain7T := rfl
  have hagree : polynomialAgreementSet domain7T
      (combinedWord domain7T wordT squareT (affineMultiplier 1 1)) (C RatFunc.X * X) =
        Finset.univ := by
    ext i
    simp [polynomialAgreementSet, combinedWord, affineMultiplier, wordT, squareT]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, C RatFunc.X * X, 1, 1, ?_, ?_, ?_, by simp,
    by simp, ?_, ?_⟩
  · simpa using degree_C_mul_X_le (RatFunc.X : L7)
  · simp only [hdom, map_one, hagree, Finset.card_univ, ZMod.card, le_refl]
  · simpa only [hdom, map_one] using not_isAffinePersistent_T
  · simp [multiplierEval, affineMultiplier, expFactor]
  · simp [multiplierEval, affineMultiplier, expFactor]

end Seven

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

-- At the chart point of a simple root `expand s P` along `α' + β' X`, at a center where the
-- separant is nonzero, the agreement cut at a position vanishes exactly when `P` agrees with
-- `f + (α' ^ s + β' ^ s x) g` there.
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
