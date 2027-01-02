/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pablo Martín Vinuelas
-/
module

public import ArkLib.Commitments.Functional.Hachi.RingSwitch.LiftRelations
public import ArkLib.ToMathlib.Polynomial.DivByXPowAddOne

/-!
# Centered coefficient bounds for the honest lift quotient

The honest witness of the HMZ25 lift (Hachi Figure 4) is `(z, ρ)`, where
`ρᵢ = (rowSumᵢ − rep yᵢ) /ₘ φ` (`Presentation.quotient`). This file proves the auxiliary
raw-coefficient bound `RhoShort ρBound ρ` on those quotients, without developing any general
theory of coefficient growth under polynomial division.

`liftShort` instead bounds the committed quotient's base-`b` digit decomposition (`rhoDigits`),
whose coefficients are `⌊b/2⌋`-bounded outright. The results below bound the *undecomposed*
quotient; digit encoding gives the chain a small coefficient bound independently of these raw
estimates.

**The mechanism.** For the power-of-two cyclotomic modulus `φ = X ^ d + 1`, dividing a polynomial of
degree `< 2d` by `φ` *selects* coefficients rather than combining them:
`(p /ₘ φ).coeff k = p.coeff (d + k)` (`Polynomial.coeff_divByMonic_X_pow_add_one`). The dividend
`rowSumᵢ − rep yᵢ` has degree `≤ 2d − 2`, so the quotient's coefficients are literally coefficients
of the row sum, and the bound reduces to a coefficient bound on `∑ⱼ rep(Mᵢⱼ)·rep(zⱼ)`.

**No wraparound condition is needed anywhere.** All bounds go through `valMinAbs_natAbs_le`: the
centered representative is minimal among integer representatives, so exhibiting *any* integer
representative bounds it. `valMinAbs_natAbs_mul_le` and `valMinAbs_natAbs_sum_le_card_mul`
(`NormBounds/Basic`) package that. Consequently no hypothesis of the form `… ≤ q/2` appears below.

## Main results

* `valMinAbs_natAbs_coeff_rep_le`: an `ℓ∞` bound on a ring element bounds every coefficient of its
  presentation representative (including the ones past `deg φ`, which vanish).
* `valMinAbs_natAbs_coeff_rowSum_le`: coefficient bound for the structured row sum,
  `μ · (m+1) · βM · βz` at index `m`.
* `valMinAbs_natAbs_coeff_quotient_le`: the quotient bound `μ · 2d · βM · βz` (assembled into
  `RhoShort` for the honest lifted witness by `rhoShort_honestLiftWitness` in
  `RingSwitch/Completeness`, where the honest witness is named).
* `Rq.lInftyNorm_le_half`, `rhoShort_half`: the *unconditional* fallback.
  Every element of `Rq Φ` has centered `ℓ∞` norm `≤ q/2`, so `RhoShort (q/2)` holds for **any**
  quotient family with no hypotheses at all. These are auxiliary raw-coefficient bounds.
  The honest lift's quotient-digit conjunct of `liftShort` is instead discharged by
  `rhoDigitsShort_of_half_le`, packaged as `rhoDigitsShort_of_digitBaseOk` for the Hachi chain.

## References

* [Huang, M.-Y. M., Mao, X., and Zhang, J., *Sublinear Proofs over Polynomial Rings*][HMZ25]
* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
    Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

open CompPoly ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus
open RingSwitching RingSwitching.Lift

namespace ArkLib.Lattices.Ajtai.InnerOuter

variable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
  (Φ : CyclotomicModulus (ZMod q)) [IsCyclotomic Φ]

/-! ## The universal bound: every ring element is `q/2`-short -/

omit [NeZero q] [IsCyclotomic Φ] in
/-- Every element of `Rq Φ` has centered `ℓ∞` norm at most `q/2`: each coefficient's centered
representative lies in `(−q/2, q/2]` (`ZMod.natAbs_valMinAbs_le`). Trivial, but it is the honest
`βM` for a matrix built from a uniformly random Ajtai key. -/
theorem Rq.lInftyNorm_le_half (a : Rq Φ) : Rq.lInftyNorm Φ a ≤ q / 2 :=
  Finset.sup_le fun _ _ => ZMod.natAbs_valMinAbs_le _

/-! ## Coefficient bounds for the structured row sum -/

omit [NeZero q] in
/-- An `ℓ∞` bound on a ring element bounds **every** coefficient of its presentation representative:
below `deg φ` by the definition of `Rq.lInftyNorm`, at or above it because representatives are
degree-reduced (`Rq.coeff_eq_zero_of_natDegree_le`). -/
theorem valMinAbs_natAbs_coeff_rep_le {β : ℕ} {a : Rq Φ}
    (h : Rq.lInftyNorm Φ a ≤ β) (k : ℕ) :
    ((((cyclotomicPresentation Φ).rep a).toPoly).coeff k).valMinAbs.natAbs ≤ β := by
  by_cases hk : k < Φ.φ.natDegree
  · have hcoeff : ((cyclotomicPresentation Φ).rep a).toPoly.coeff k = a.val.coeff k :=
      (CPolynomial.coeff_toPoly a.val k).symm
    rw [hcoeff]
    exact Rq.valMinAbs_natAbs_coeff_le_of_lInftyNorm_le Φ h hk
  · have hzero : ((cyclotomicPresentation Φ).rep a).toPoly.coeff k = 0 := by
      rw [← CPolynomial.coeff_toPoly]
      exact Rq.coeff_eq_zero_of_natDegree_le Φ a (by omega)
    rw [hzero, ZMod.valMinAbs_zero, Int.natAbs_zero]
    exact Nat.zero_le _

omit [NeZero q] in
/-- **Coefficient bound for the lifted row sum.** At index `m`, the centered representative of
`(∑ⱼ rep(Mᵢⱼ)·rep(zⱼ)).coeff m` is bounded by `μ · (m+1) · (βM · βz)`: the sum over `μ` columns of a
convolution of `m+1` products, each product bounded by `βM · βz`
(`valMinAbs_natAbs_mul_le`), each sum bounded by its cardinality times the term bound
(`valMinAbs_natAbs_sum_le_card_mul`). No wraparound hypothesis. -/
theorem valMinAbs_natAbs_coeff_rowSum_le {n μ βM βz : ℕ}
    (M : PolyMatrix (Rq Φ) n μ) (z : PolyVec (Rq Φ) μ)
    (hM : ∀ i j, Rq.lInftyNorm Φ (M i j) ≤ βM) (hz : ∀ j, Rq.lInftyNorm Φ (z j) ≤ βz)
    (i : Fin n) (m : ℕ) :
    (((cyclotomicPresentation Φ).rowSum M z i).coeff m).valMinAbs.natAbs
      ≤ μ * ((m + 1) * (βM * βz)) := by
  have hterm : ∀ j : Fin μ,
      (((((cyclotomicPresentation Φ).rep (M i j)).toPoly *
          ((cyclotomicPresentation Φ).rep (z j)).toPoly).coeff m)).valMinAbs.natAbs
        ≤ (m + 1) * (βM * βz) := by
    intro j
    rw [Polynomial.coeff_mul]
    refine le_trans (valMinAbs_natAbs_sum_le_card_mul _ _ (β := βM * βz) (fun x _ => ?_)) ?_
    · exact le_trans (valMinAbs_natAbs_mul_le _ _)
        (Nat.mul_le_mul (valMinAbs_natAbs_coeff_rep_le Φ (hM i j) x.1)
          (valMinAbs_natAbs_coeff_rep_le Φ (hz j) x.2))
    · rw [Finset.Nat.card_antidiagonal]
  calc (((cyclotomicPresentation Φ).rowSum M z i).coeff m).valMinAbs.natAbs
      = ((∑ j : Fin μ, (((cyclotomicPresentation Φ).rep (M i j)).toPoly *
            ((cyclotomicPresentation Φ).rep (z j)).toPoly).coeff m)).valMinAbs.natAbs := by
        rw [Presentation.rowSum, Polynomial.finsetSum_coeff]
    _ ≤ (Finset.univ : Finset (Fin μ)).card * ((m + 1) * (βM * βz)) :=
        valMinAbs_natAbs_sum_le_card_mul _ _ (fun j _ => hterm j)
    _ = μ * ((m + 1) * (βM * βz)) := by rw [Finset.card_univ, Fintype.card_fin]

/-! ## The quotient bound -/

omit [NeZero q] in
/-- **Centered coefficient bound for the honest lift quotient**, at the concrete power-of-two
modulus `φ = X ^ d + 1`.

Every quotient coefficient *is* a row-sum coefficient of index `≥ d`
(`Polynomial.coeff_divByMonic_X_pow_add_one`, valid because the dividend has degree `≤ 2d − 2`), and
`rep yᵢ` does not reach those indices. So the bound is the row-sum bound at index `< 2d`, i.e.
`μ · 2d · βM · βz` — division contributes **no growth at all**.

Hypotheses: the modulus shape `hφ` and the two explicit coefficient bounds `hM`
(the `R^lin` matrix) and `hz` (the witness). No anti-wraparound condition. -/
theorem valMinAbs_natAbs_coeff_quotient_le {d : ℕ} (hφ : Φ.φ.toPoly = Polynomial.X ^ d + 1)
    {n μ βM βz : ℕ}
    (M : PolyMatrix (Rq Φ) n μ) (z : PolyVec (Rq Φ) μ) (y : PolyVec (Rq Φ) n)
    (hM : ∀ i j, Rq.lInftyNorm Φ (M i j) ≤ βM) (hz : ∀ j, Rq.lInftyNorm Φ (z j) ≤ βz)
    (i : Fin n) (k : ℕ) :
    (((cyclotomicPresentation Φ).quotient M z y i).coeff k).valMinAbs.natAbs
      ≤ μ * (2 * d * (βM * βz)) := by
  have hd : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    have hm := IsCyclotomic.monic (Φ := Φ)
    rw [hφ, hd0, pow_zero, ← Polynomial.C_1, ← map_add] at hm
    have hone : (1 : ZMod q) + 1 = 1 := by
      simpa only [Polynomial.Monic, Polynomial.leadingCoeff_C] using hm
    exact one_ne_zero (add_left_cancel (hone.trans (add_zero (1 : ZMod q)).symm))
  have hdegΦ : Φ.φ.natDegree = d := by
    rw [CPolynomial.natDegree_toPoly, hφ, ← Polynomial.C_1, Polynomial.natDegree_X_pow_add_C]
  have : Lift.IsPresentation (cyclotomicPresentation Φ) :=
    isPresentation_cyclotomic Φ (by omega)
  have hmod : (cyclotomicPresentation Φ).modulus.toPoly = Polynomial.X ^ d + 1 := hφ
  -- The dividend and its degree.
  set p : Polynomial (ZMod q) :=
    (cyclotomicPresentation Φ).rowSum M z i
      - ((cyclotomicPresentation Φ).rep (y i)).toPoly with hp
  have hmd : (cyclotomicPresentation Φ).modulus.toPoly.natDegree = d := by
    rw [hmod, ← Polynomial.C_1, Polynomial.natDegree_X_pow_add_C]
  have hrepdeg : ((cyclotomicPresentation Φ).rep (y i)).toPoly.natDegree < d := by
    have h2 := Lift.IsPresentation.natDegree_rep_lt (P := cyclotomicPresentation Φ) (y i)
    rw [hmd] at h2
    exact h2
  have hpdeg : p.natDegree < 2 * d := by
    have h1 := (cyclotomicPresentation Φ).natDegree_rowSum_le M z i
    rw [hmd] at h1
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt (by omega) (by omega))
  -- Division selects the coefficient at `d + k`.
  have hquot : ((cyclotomicPresentation Φ).quotient M z y i).coeff k = p.coeff (d + k) := by
    rw [Presentation.quotient, ← hp, hmod]
    exact Polynomial.coeff_divByMonic_X_pow_add_one hd hpdeg k
  rw [hquot]
  by_cases hk : k < d
  · -- Inside the quotient's degree range: the row-sum bound, since `rep yᵢ` vanishes there.
    have hy : ((cyclotomicPresentation Φ).rep (y i)).toPoly.coeff (d + k) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hpk : p.coeff (d + k) = ((cyclotomicPresentation Φ).rowSum M z i).coeff (d + k) := by
      rw [hp, Polynomial.coeff_sub, hy, sub_zero]
    rw [hpk]
    refine le_trans (valMinAbs_natAbs_coeff_rowSum_le Φ M z hM hz i (d + k)) ?_
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  · -- Past it: the coefficient vanishes.
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), ZMod.valMinAbs_zero, Int.natAbs_zero]
    exact Nat.zero_le _

omit [BEq (ZMod q)] [LawfulBEq (ZMod q)] in
/-- **The unconditional fallback: `RhoShort (q/2)` holds for every quotient family.** Centered
representatives live in `(−q/2, q/2]`, so this needs no hypotheses whatsoever.

This is an auxiliary raw-coefficient bound. The Hachi chain's quotient-digit conjunct of
`liftShort` instead follows from `rhoDigitsShort_of_half_le`.

`rlinStmt` assembles its matrix from the Ajtai key blocks `D`, `B`, `A` and the gadget powers
`bᵉ`. Taking the universal bound `βM = q/2` in `rhoShort_honestLiftWitness` gives the growth
estimate `μ · 2d · (q/2) · βz`. When this exceeds `q/2`, the estimate supplies no sharper uniform
raw bound; it does not establish that an individual honest quotient is large.

**Why the quotient is encoded as digits.** Certifying raw rows from the unconditional `q/2`
bound with a range table at base `b` would require `b − 1 ≥ q/2`, degenerating the parameters.
`ZeroCheck/Constraints` instead range-checks the quotient's base-`b` **digits**, which are
`⌊b/2⌋`-bounded outright (`rhoDigits_valMinAbs_natAbs_le`). -/
theorem rhoShort_half {n : ℕ} (ρ : Fin n → CPolynomial (ZMod q)) : RhoShort (q / 2) ρ :=
  fun _ _ => ZMod.natAbs_valMinAbs_le _

end ArkLib.Lattices.Ajtai.InnerOuter
