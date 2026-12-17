/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import ArkLib.Data.Polynomial.ResultantSpecialization
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# KKH26 sum-set lower bound

This module proves the number-theoretic sum-set estimate underlying [KKH26]'s Reed--Solomon
list-size lower bound: over a prime field, the sum-set of all `k̂`-subsets of a power-of-two-order
multiplicative subgroup is large.

## Main result

- `two_pow_mul_choose_le_card_sumSet` — over a prime field `𝔽_q` with `q > h^{h/2}`, the family of
  all `k̂`-subsets of a power-of-two-order subgroup `H` of size `h` has `|Λ_𝒮| ≥ 2^k̂ · C(h/2, k̂)`.

## References

- [KKH26] Krachun, Kazanin, Haböck. *Failure of proximity gaps close to capacity*. ePrint 2026/782,
  Lemma 1.

Parts of this file were produced with Aleph (Logical Intelligence).
-/

@[expose] public section

open Polynomial

namespace CodingTheory.AdditiveSetListDecoding

/-- The sum set `Λ_𝒮 := {∑_{α ∈ S} α : S ∈ 𝒮}` of a family of finite sets. -/
def sumSet {F : Type*} [CommRing F] [DecidableEq F] (𝒮 : Finset (Finset F)) : Finset F :=
  𝒮.image fun S => ∑ α ∈ S, α

private def KKHSignedChoice (n k : ℕ) :=
  Σ I : {I : Finset (Fin n) // I.card = k}, I.val → Bool

private theorem kkh_card_signedChoice (n k : ℕ) :
    Nat.card (KKHSignedChoice n k) = 2 ^ k * n.choose k := by
  classical
  rw [KKHSignedChoice, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hsum : (∑ I : {I : Finset (Fin n) // I.card = k}, 2 ^ I.val.card)
      = ∑ _I : {I : Finset (Fin n) // I.card = k}, 2 ^ k := by
    apply Finset.sum_congr rfl
    intro I _
    rw [I.property]
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_finset_len,
    Fintype.card_fin]
  simp only [nsmul_eq_mul]
  ac_rfl

private theorem kkh_exists_generator {q h : ℕ} [Fact q.Prime] (H : Subgroup (ZMod q)ˣ)
    (hHcard : Nat.card H = h) : ∃ g : H, orderOf g = h := by
  let : IsCyclic H := isCyclic_subgroup_units H
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  exact ⟨g, hg.trans hHcard⟩

private theorem kkh_generator_half_pow {q h : ℕ} [Fact q.Prime] (g : (ZMod q)ˣ)
    (hg : orderOf g = h) (hh : 2 ≤ h) (heven : Even h) :
    g ^ (h / 2) = -1 := by
  have hsq : (g ^ (h / 2)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel heven.two_dvd]
    rw [← hg]
    exact pow_orderOf_eq_one g
  have hne : g ^ (h / 2) ≠ 1 := by
    intro heq
    have hdvd := orderOf_dvd_of_pow_eq_one heq
    rw [hg] at hdvd
    have hhalfpos : 0 < h / 2 := by omega
    have hhalflt : h / 2 < h := by omega
    exact (Nat.not_dvd_of_pos_of_lt hhalfpos hhalflt) hdvd
  have hsqval : (((g ^ (h / 2) : (ZMod q)ˣ) : ZMod q) ^ 2) = 1 := by
    exact congrArg Units.val hsq
  rcases (sq_eq_one_iff.mp hsqval) with hone | hneg
  · exact absurd (Units.ext hone) hne
  · exact Units.ext hneg

private theorem kkh_pow_two_arithmetic {h khat : ℕ} (hpow2 : ∃ m : ℕ, h = 2 ^ m)
    (hk1 : 1 ≤ khat) (hk2 : khat ≤ h / 2) :
    2 ≤ h ∧ Even h ∧ 2 * (h / 2) = h ∧ Nat.totient h = h / 2 := by
  obtain ⟨m, rfl⟩ := hpow2
  cases m with
  | zero =>
      norm_num at hk2
      omega
  | succ r =>
      have hhalf : 2 ^ (Nat.succ r) / 2 = 2 ^ r := by
        rw [pow_succ]
        omega
      refine ⟨by omega, ?_, ?_, ?_⟩
      · exact ⟨2 ^ r, by rw [pow_succ]; omega⟩
      · rw [hhalf]
        rw [pow_succ]
        omega
      · rw [Nat.totient_prime_pow_succ Nat.prime_two r, hhalf]
        norm_num

/-- The signed sum `∑_{i ∈ I} ±gⁱ` over a `k`-subset `I` of `{0, …, h/2 - 1}` is the sum of a
`k`-subset of `H`, for `g ∈ H` of even order `h`: the summand `-gⁱ` is the element `g^(i + h/2)`. -/
private theorem signedSum_mem_sumSet {q h k : ℕ} [Fact q.Prime] {H : Subgroup (ZMod q)ˣ}
    {g : (ZMod q)ˣ} (hgH : g ∈ H) (hg : orderOf g = h) (hh : 2 ≤ h) (heven : Even h)
    (x : KKHSignedChoice (h / 2) k) :
    (∑ i ∈ x.1.val.attach,
        if x.2 i then -((g : ZMod q) ^ i.val.val) else (g : ZMod q) ^ i.val.val) ∈
      sumSet ((Set.toFinite
        ((fun u : (ZMod q)ˣ => (u : ZMod q)) '' (H : Set (ZMod q)ˣ))).toFinset.powersetCard k) := by
  classical
  have hdouble : h / 2 * 2 = h := Nat.div_mul_cancel heven.two_dvd
  let pick : x.1.val → ZMod q := fun i =>
    ((g ^ (i.val.val + if x.2 i then h / 2 else 0) : (ZMod q)ˣ) : ZMod q)
  have hpick (i : x.1.val) : pick i =
      if x.2 i then -((g : ZMod q) ^ i.val.val) else (g : ZMod q) ^ i.val.val := by
    cases hb : x.2 i with
    | false => simp [pick, hb]
    | true =>
        simp [pick, hb, pow_add, ← Units.val_pow_eq_pow_val, kkh_generator_half_pow g hg hh heven]
  have hpickinj : Set.InjOn pick x.1.val.attach := by
    intro i hi j hj hij
    have hpows : g ^ (i.val.val + if x.2 i then h / 2 else 0) =
        g ^ (j.val.val + if x.2 j then h / 2 else 0) := Units.ext hij
    have hi' := i.val.isLt
    have hj' := j.val.isLt
    have hei : i.val.val + (if x.2 i then h / 2 else 0) < orderOf g := by
      rw [hg]
      split <;> omega
    have hej : j.val.val + (if x.2 j then h / 2 else 0) < orderOf g := by
      rw [hg]
      split <;> omega
    have heq := pow_injOn_Iio_orderOf hei hej hpows
    apply Subtype.ext
    apply Fin.ext
    by_cases bi : x.2 i <;> by_cases bj : x.2 j <;>
      simp only [bi, bj, Bool.false_eq_true, ↓reduceIte] at heq <;> omega
  rw [sumSet, Finset.mem_image]
  refine ⟨x.1.val.attach.image pick, ?_, ?_⟩
  · rw [Finset.mem_powersetCard]
    constructor
    · intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      simp only [Set.Finite.mem_toFinset, Set.mem_image]
      exact ⟨_, H.pow_mem hgH _, rfl⟩
    · rw [Finset.card_image_of_injOn hpickinj, Finset.card_attach, x.1.property]
  · rw [Finset.sum_image hpickinj]
    exact Finset.sum_congr rfl fun i _ => hpick i

/-- The integer polynomial `∑_{i ∈ I} ±Xⁱ` whose support and signs are given by a signed choice. -/
private noncomputable def signedPoly {n k : ℕ} (x : KKHSignedChoice n k) : ℤ[X] :=
  ∑ i ∈ x.1.val.attach, C (if x.2 i then (-1 : ℤ) else 1) * X ^ i.val.val

/-- The value of `∑_{i ∈ I} ±Xⁱ` at a point `z` of any commutative ring. -/
private theorem eval_map_signedPoly {n k : ℕ} {R : Type*} [CommRing R]
    (x : KKHSignedChoice n k) (z : R) :
    ((signedPoly x).map (Int.castRingHom R)).eval z =
      ∑ i ∈ x.1.val.attach, if x.2 i then -(z ^ i.val.val) else z ^ i.val.val := by
  rw [signedPoly, Polynomial.map_sum, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  split <;> simp

/-- The exponents of `∑_{i ∈ I} ±Xⁱ` are below `n`, so its degree is too. -/
private theorem natDegree_signedPoly_lt {n k : ℕ} (hn : 0 < n) (x : KKHSignedChoice n k) :
    (signedPoly x).natDegree < n := by
  have hle : (signedPoly x).natDegree ≤ n - 1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    have hi' := i.val.isLt
    cases hb : x.2 i <;> simp <;> omega
  omega

/-- The coefficient of `∑_{i ∈ I} ±Xⁱ` at an index of `I` is its sign. -/
private theorem coeff_signedPoly_of_mem {n k : ℕ} (x : KKHSignedChoice n k) {a : Fin n}
    (ha : a ∈ x.1.val) :
    (signedPoly x).coeff a.val = if x.2 ⟨a, ha⟩ then -1 else 1 := by
  rw [signedPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single ⟨a, ha⟩]
  · rw [Polynomial.coeff_C_mul_X_pow]
    simp
  · intro b hb hba
    rw [Polynomial.coeff_C_mul_X_pow]
    have hne : a.val ≠ b.val.val := by
      intro hab
      apply hba
      apply Subtype.ext
      apply Fin.ext
      exact hab.symm
    simp [hne]
  · simp

/-- The coefficient of `∑_{i ∈ I} ±Xⁱ` at an index outside `I` is zero. -/
private theorem coeff_signedPoly_of_notMem {n k : ℕ} (x : KKHSignedChoice n k) {a : Fin n}
    (ha : a ∉ x.1.val) : (signedPoly x).coeff a.val = 0 := by
  rw [signedPoly, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro b hb
  rw [Polynomial.coeff_C_mul_X_pow]
  have hne : a.val ≠ b.val.val := by
    intro hab
    apply ha
    have heq : a = b.val := Fin.ext hab
    exact heq ▸ b.property
  simp [hne]

/-- The coefficients of `∑_{i ∈ I} ±Xⁱ` determine the subset `I` and the signs. -/
private theorem signedPoly_injective (n k : ℕ) :
    Function.Injective (signedPoly : KKHSignedChoice n k → ℤ[X]) := by
  intro x y hxy
  have hsub {x y : KKHSignedChoice n k} (hxy : signedPoly x = signedPoly y) :
      x.1.val ⊆ y.1.val := by
    intro a hax
    by_contra hay
    have hc := congrArg (fun p : ℤ[X] => p.coeff a.val) hxy
    simp only [coeff_signedPoly_of_mem x hax, coeff_signedPoly_of_notMem y hay] at hc
    cases hb : x.2 ⟨a, hax⟩ <;> simp [hb] at hc
  have hIJ : x.1 = y.1 := Subtype.ext ((hsub hxy).antisymm (hsub hxy.symm))
  obtain ⟨I, eps⟩ := x
  obtain ⟨J, eta⟩ := y
  obtain rfl : I = J := hIJ
  congr 1
  funext i
  have hc := congrArg (fun p : ℤ[X] => p.coeff i.val.val) hxy
  simp only [coeff_signedPoly_of_mem (⟨I, eps⟩ : KKHSignedChoice n k) i.property,
    coeff_signedPoly_of_mem (⟨I, eta⟩ : KKHSignedChoice n k) i.property] at hc
  cases he : eps i <;> cases hf : eta i <;> simp [he, hf] at hc ⊢

/-- On the complex unit circle, `∑_{i ∈ I} ±Xⁱ` has absolute value at most `|I| = k`. -/
private theorem norm_eval_signedPoly_le {n k : ℕ} (x : KKHSignedChoice n k) {z : ℂ}
    (hz : ‖z‖ = 1) : ‖((signedPoly x).map (Int.castRingHom ℂ)).eval z‖ ≤ (k : ℝ) := by
  rw [eval_map_signedPoly x z]
  calc
    ‖∑ i ∈ x.1.val.attach, if x.2 i then -(z ^ i.val.val) else z ^ i.val.val‖
        ≤ ∑ i ∈ x.1.val.attach,
            ‖if x.2 i then -(z ^ i.val.val) else z ^ i.val.val‖ := norm_sum_le _ _
    _ = ∑ _i ∈ x.1.val.attach, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      split <;> simp [norm_pow, hz]
    _ = (k : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_attach, x.1.property]
      norm_num

/-- The resultant of the cyclotomic polynomial `Φ_h` and `R`, taken at declared degrees `φ(h)` and
`m ≥ deg R`, is the product of the values of `R` at the primitive `h`-th roots of unity. -/
private theorem resultant_cyclotomic_eq_prod_eval {h m : ℕ} (hh : 0 < h) {R : ℤ[X]}
    (hR : R.natDegree ≤ m) :
    (((cyclotomic h ℤ).resultant R h.totient m : ℤ) : ℂ) =
      ∏ z ∈ primitiveRoots h ℂ, (R.map (Int.castRingHom ℂ)).eval z := by
  have : NeZero h := ⟨hh.ne'⟩
  have hsplits : (cyclotomic h ℂ).Splits := by
    rw [← map_cyclotomic_int h ℂ, (int_cyclotomic_spec h).1]
    exact Polynomial.cyclotomic'_splits h
  have hprod := Polynomial.resultant_eq_prod_eval (cyclotomic h ℂ) (R.map (Int.castRingHom ℂ)) m
    (Polynomial.natDegree_map_le.trans hR) hsplits
  rw [natDegree_cyclotomic, (cyclotomic.monic h ℂ).leadingCoeff, one_pow, one_mul,
    cyclotomic.roots_eq_primitiveRoots_val, ← map_cyclotomic_int h ℂ, resultant_map_map] at hprod
  exact hprod

/-- Let `R` be an integer polynomial of degree less than `φ(h)` with `|R(z)| ≤ M` on the complex
unit circle. If `Φ_h` and `R` have a common root modulo `q > M^φ(h)`, then `R = 0`. -/
private theorem eq_zero_of_common_root_cyclotomic {q h M : ℕ} (hh : 0 < h)
    (hq : M ^ h.totient < q) {R : ℤ[X]} (hdeg : R.natDegree < h.totient)
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖(R.map (Int.castRingHom ℂ)).eval z‖ ≤ (M : ℝ)) {u : ZMod q}
    (hu : ((cyclotomic h ℤ).map (Int.castRingHom (ZMod q))).eval u = 0)
    (hRu : (R.map (Int.castRingHom (ZMod q))).eval u = 0) : R = 0 := by
  -- The resultant of `Φ_h` and `R` is divisible by `q` and is at most `M^φ(h)` in absolute value.
  let r : ℤ := (cyclotomic h ℤ).resultant R h.totient h.totient
  have hprod : (r : ℂ) = ∏ z ∈ primitiveRoots h ℂ, (R.map (Int.castRingHom ℂ)).eval z :=
    resultant_cyclotomic_eq_prod_eval hh hdeg.le
  have hdvd : (q : ℤ) ∣ r :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (map_resultant_eq_zero_of_common_root (Int.castRingHom (ZMod q)) (cyclotomic h ℤ) R
        (natDegree_cyclotomic h ℤ).le hdeg.le (Or.inl (by omega)) u hu hRu)
  have hnorm : ‖(r : ℂ)‖ ≤ (M : ℝ) ^ h.totient := by
    rw [hprod, norm_prod, ← (Complex.isPrimitiveRoot_exp h hh.ne').card_primitiveRoots,
      ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun z _ => norm_nonneg _) fun z hz =>
      hM z ((isPrimitiveRoot_of_mem_primitiveRoots hz).norm'_eq_one hh.ne')
  have hrzero : r = 0 := by
    have hnatabs : r.natAbs ≤ M ^ h.totient := by
      rw [Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs] at hnorm
      exact_mod_cast hnorm
    by_contra hr0
    have hqle : q ≤ r.natAbs := by
      simpa using Int.natAbs_le_of_dvd_ne_zero hdvd hr0
    omega
  -- So it vanishes, and `R` has a primitive `h`-th root of unity as a root.
  rw [hrzero, Int.cast_zero, eq_comm, Finset.prod_eq_zero_iff] at hprod
  obtain ⟨z, hz, hRz⟩ := hprod
  have hzprim := isPrimitiveRoot_of_mem_primitiveRoots hz
  have hcyclo_dvd : cyclotomic h ℤ ∣ R := by
    rw [cyclotomic_eq_minpoly hzprim hh]
    refine minpoly.isIntegrallyClosed_dvd (hzprim.isIntegral hh) ?_
    rwa [← Polynomial.eval_map_algebraMap]
  by_contra hne
  have hle := Polynomial.natDegree_le_of_dvd hcyclo_dvd hne
  rw [natDegree_cyclotomic] at hle
  omega

/-- Let `H` be a multiplicative subgroup of a prime field `𝔽_q` with `|H| = h` a power of two.
If `q > h^{h/2}`, then for any `k̂ ≤ h/2`, the family of all `k̂`-subsets of `H` satisfies
`|Λ_𝒮| ≥ 2^k̂ · C(h/2, k̂)` [KKH26, Lemma 1].

The proof embeds the `2^k̂ · C(h/2, k̂)` signed subset-sums of a generator's powers into `Λ_𝒮`;
injectivity follows from a resultant/root-of-unity argument bounding the coefficients of the
associated `±1`-valued polynomials against the cyclotomic polynomial `Φ_h`. -/
theorem two_pow_mul_choose_le_card_sumSet {q : ℕ} [Fact q.Prime] {h khat : ℕ}
    (H : Subgroup (ZMod q)ˣ) (hHcard : Nat.card H = h)
    (hpow2 : ∃ m : ℕ, h = 2 ^ m) (hq : h ^ (h / 2) < q)
    (hk2 : khat ≤ h / 2) :
    2 ^ khat * (h / 2).choose khat ≤
      (sumSet ((Set.toFinite
        ((fun u : (ZMod q)ˣ => (u : ZMod q)) '' (H : Set (ZMod q)ˣ))).toFinset.powersetCard
          khat)).card := by
  classical
  by_cases hk : khat = 0
  · subst khat
    simp [sumSet]
  obtain ⟨h2, heven, hdouble, htot⟩ :=
    kkh_pow_two_arithmetic hpow2 (Nat.pos_of_ne_zero hk) hk2
  have hhpos : 0 < h / 2 := by omega
  have hhpos' : 0 < h := by omega
  obtain ⟨g, hg⟩ := kkh_exists_generator H hHcard
  have hg' : orderOf (g : (ZMod q)ˣ) = h := (Subgroup.orderOf_coe g).trans hg
  let gv : ZMod q := ((g : (ZMod q)ˣ) : ZMod q)
  have hroot : ((cyclotomic h ℤ).map (Int.castRingHom (ZMod q))).eval gv = 0 := by
    rw [map_cyclotomic_int]
    exact (IsPrimitiveRoot.coe_units_iff.mpr (hg' ▸ IsPrimitiveRoot.orderOf _)).isRoot_cyclotomic
      hhpos'
  let base : Finset (ZMod q) := (Set.toFinite
    ((fun u : (ZMod q)ˣ => (u : ZMod q)) '' (H : Set (ZMod q)ˣ))).toFinset
  let sigma : KKHSignedChoice (h / 2) khat → ZMod q := fun x =>
    ((signedPoly x).map (Int.castRingHom (ZMod q))).eval gv
  have hsigmamem (x : KKHSignedChoice (h / 2) khat) :
      sigma x ∈ sumSet (base.powersetCard khat) := by
    simp only [sigma, eval_map_signedPoly]
    exact signedSum_mem_sumSet g.property hg' h2 heven x
  have hsigmainj : Function.Injective sigma := by
    intro x y hxy
    apply signedPoly_injective
    apply sub_eq_zero.mp
    refine eq_zero_of_common_root_cyclotomic (M := h) hhpos' (by rwa [htot]) ?_ ?_ hroot ?_
    · rw [htot]
      exact (Polynomial.natDegree_sub_le _ _).trans_lt
        (max_lt (natDegree_signedPoly_lt hhpos x) (natDegree_signedPoly_lt hhpos y))
    · intro z hz
      rw [Polynomial.map_sub, Polynomial.eval_sub]
      calc
        ‖((signedPoly x).map (Int.castRingHom ℂ)).eval z -
            ((signedPoly y).map (Int.castRingHom ℂ)).eval z‖
            ≤ ‖((signedPoly x).map (Int.castRingHom ℂ)).eval z‖ +
              ‖((signedPoly y).map (Int.castRingHom ℂ)).eval z‖ := norm_sub_le _ _
        _ ≤ (khat : ℝ) + khat :=
          add_le_add (norm_eval_signedPoly_le x hz) (norm_eval_signedPoly_le y hz)
        _ ≤ (h : ℝ) := by exact_mod_cast (show khat + khat ≤ h by omega)
    · rw [Polynomial.map_sub, Polynomial.eval_sub]
      exact sub_eq_zero.mpr hxy
  let : Fintype (KKHSignedChoice (h / 2) khat) := by
    unfold KKHSignedChoice
    infer_instance
  have hcardim : Fintype.card (KKHSignedChoice (h / 2) khat) ≤
      (sumSet (base.powersetCard khat)).card := by
    let e : KKHSignedChoice (h / 2) khat ↪ ZMod q := ⟨sigma, hsigmainj⟩
    have hsub : Finset.univ.image e ⊆ sumSet (base.powersetCard khat) := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨x, -, rfl⟩ := hy
      exact hsigmamem x
    calc
      Fintype.card (KKHSignedChoice (h / 2) khat) = Finset.univ.card := Finset.card_univ.symm
      _ = (Finset.univ.image e).card :=
        (Finset.card_image_of_injective _ e.injective).symm
      _ ≤ (sumSet (base.powersetCard khat)).card := Finset.card_le_card hsub
  calc
    2 ^ khat * (h / 2).choose khat = Nat.card (KKHSignedChoice (h / 2) khat) :=
      (kkh_card_signedChoice (h / 2) khat).symm
    _ = Fintype.card (KKHSignedChoice (h / 2) khat) := Nat.card_eq_fintype_card
    _ ≤ (sumSet (base.powersetCard khat)).card := hcardim
    _ = (sumSet ((Set.toFinite
        ((fun u : (ZMod q)ˣ => (u : ZMod q)) '' (H : Set (ZMod q)ˣ))).toFinset.powersetCard
          khat)).card := by rfl

end CodingTheory.AdditiveSetListDecoding
