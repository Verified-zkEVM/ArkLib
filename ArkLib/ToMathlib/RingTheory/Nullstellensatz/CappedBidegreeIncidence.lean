/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertCappedBidegree
public import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertComap
public import ArkLib.ToMathlib.RingTheory.MvPolynomial.MonomialMap
public import ArkLib.ToMathlib.RingTheory.Nullstellensatz.DimensionSensitiveIncidence

/-!
# Hybrid incidence on capped bidegree hypersurfaces

For a nonzero polynomial with capped bidegree bounds, the monomial presentation turns its
hypersurface into a family of affine primes of dimension at most two. A hybrid incidence budget on
these primes bounds the number of points satisfying the agreement cuts by the capped mixed volume
times two incidence factors.

## Main statements

* `MvPolynomial.cappedBidegreeHypersurface_incidence_off_excluded_hybrid_two`: a hybrid incidence
  bound using the capped mixed volume, valid for every positive cap.

## References
- [DKT26]
-/

@[expose] public section

noncomputable section

open MvPolynomial
open scoped BigOperators

namespace MvPolynomial

variable {F : Type*} [Field F]

private theorem aeval_monomialLift_iff
    (E : Set ((Option (Fin 2)) →₀ ℕ)) (x : Option (Fin 2) → F)
    (p : MvPolynomial (Option (Fin 2)) F) (hp : p ∈ restrictSupport F E) :
    aeval (monomialPoint E x) (monomialLift p hp) = 0 ↔ aeval x p = 0 := by
  rw [aeval_monomialPoint, monomialMap_monomialLift]

/-- The image of a presentation component contains `g` and the high cuts, avoids `s`, keeps the
affine Hilbert dimension, and contains the agreement cuts whose lifts lie in the component. -/
private theorem map_monomialMap_component_data
    {E : Set ((Option (Fin 2)) →₀ ℕ)} [Finite E] {n : ℕ}
    (hE : ∀ i : Option (Fin 2), Finsupp.single i 1 ∈ E)
    {g s : MvPolynomial (Option (Fin 2)) F} (hg : g ∈ restrictSupport F E)
    (hs : s ∈ restrictSupport F E)
    (highCuts : List (MvPolynomial (Option (Fin 2)) F))
    (hhigh : ∀ f ∈ highCuts, f ∈ restrictSupport F E)
    (cuts : Fin n → MvPolynomial (Option (Fin 2)) F)
    (hcuts : ∀ i, cuts i ∈ restrictSupport F E)
    {Q : Ideal (MvPolynomial E F)} (hQ : Q.IsPrime)
    (hJQ : (Ideal.span {g}).comap (RingHomClass.toRingHom (monomialMap F E)) ≤ Q)
    (hsQ : monomialLift s hs ∉ Q)
    (hhighQ : ∀ f (hf : f ∈ highCuts), monomialLift f (hhigh f hf) ∈ Q) :
    (Q.map (RingHomClass.toRingHom (monomialMap F E))).IsPrime ∧
      s ∉ Q.map (RingHomClass.toRingHom (monomialMap F E)) ∧
        g ∈ Q.map (RingHomClass.toRingHom (monomialMap F E)) ∧
          (∀ f ∈ highCuts, f ∈ Q.map (RingHomClass.toRingHom (monomialMap F E))) ∧
            (affineHilbertPolynomial
                (Q.map (RingHomClass.toRingHom (monomialMap F E)))).natDegree =
              (affineHilbertPolynomial Q).natDegree ∧
              {i | cuts i ∈ Q.map (RingHomClass.toRingHom (monomialMap F E))}.ncard =
                {i | monomialLift (cuts i) (hcuts i) ∈ Q}.ncard := by
  obtain ⟨hK, hcomap, hsK, hgK, hhighK⟩ := map_monomialMap_prime_principalOpenData hE hg hs
    highCuts hhigh hQ hJQ hsQ hhighQ
  refine ⟨hK, hsK, hgK, hhighK, ?_, ?_⟩
  · conv_rhs => rw [← hcomap]
    exact (natDegree_affineHilbertPolynomial_comap_of_surjective (monomialMap F E)
      (monomialMap_surjective hE) _).symm
  · congr 1
    ext i
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hi
      have hlift : monomialLift (cuts i) (hcuts i) ∈
          (Q.map (RingHomClass.toRingHom (monomialMap F E))).comap
            (RingHomClass.toRingHom (monomialMap F E)) := by
        rw [Ideal.mem_comap]
        change monomialMap F E (monomialLift (cuts i) (hcuts i)) ∈ _
        rwa [monomialMap_monomialLift]
      rwa [hcomap] at hlift
    · intro hi
      rw [← monomialMap_monomialLift (cuts i) (hcuts i)]
      exact Ideal.mem_map_of_mem _ hi

/-- The monomial point of a counted zero of `g` lies on a retained component of the pullback, off
the lift of `s`, on the lifted high cuts and off the presented excluded locus. -/
private theorem monomialPoint_mem_retained_of_mem_zeroLocus
    {E : Set ((Option (Fin 2)) →₀ ℕ)} [Finite E]
    (hE : ∀ i : Option (Fin 2), Finsupp.single i 1 ∈ E)
    {g s : MvPolynomial (Option (Fin 2)) F} (hs : s ∈ restrictSupport F E)
    (highCuts : List (MvPolynomial (Option (Fin 2)) F))
    (hhigh : ∀ f ∈ highCuts, f ∈ restrictSupport F E)
    (excluded : Set (Option (Fin 2) → F)) {x : Option (Fin 2) → F}
    (hxg : aeval x g = 0) (hxs : aeval x s ≠ 0)
    (hxhigh : ∀ f ∈ highCuts, aeval x f = 0) (hxexcluded : x ∉ excluded) :
    (∃ P ∈ ((Ideal.span {g}).comap
        (RingHomClass.toRingHom (monomialMap F E))).retainedMinimalPrimes (monomialLift s hs),
      monomialPoint E x ∈ zeroLocus F P) ∧
      aeval (monomialPoint E x) (monomialLift s hs) ≠ 0 ∧
        (∀ f ∈ highCuts.attach.map fun f ↦ monomialLift f.val (hhigh f.val f.property),
            aeval (monomialPoint E x) f = 0) ∧
          monomialPoint E x ∉ monomialPoint E '' excluded := by
  have hxJ : monomialPoint E x ∈ zeroLocus F ((Ideal.span {g}).comap
      (RingHomClass.toRingHom (monomialMap F E))) := by
    rw [monomialPoint_mem_zeroLocus_comap_iff hE (Ideal.span {g}) x]
    simpa [zeroLocus_span] using hxg
  have hxsl : aeval (monomialPoint E x) (monomialLift s hs) ≠ 0 :=
    (not_congr (aeval_monomialLift_iff E x s hs)).mpr hxs
  refine ⟨exists_retainedMinimalPrime_of_mem_zeroLocus _ _ _ hxJ hxsl, hxsl, ?_, ?_⟩
  · intro f hf
    simp only [List.mem_map, List.mem_attach] at hf
    obtain ⟨q, _, rfl⟩ := hf
    exact (aeval_monomialLift_iff E x q.val (hhigh q.val q.property)).2
      (hxhigh q.val q.property)
  · rintro ⟨y, hy, hxy⟩
    exact hxexcluded ((monomialPoint_injective hE hxy) ▸ hy)

/-- Hybrid incidence on a capped bidegree hypersurface. The high cuts and agreement cuts become
linear after the monomial presentation. The high cuts contribute through the retained-family
degree potential. Dimension-one components use the terminal excluded locus at `L`, and
dimension-two components use the coefficient-space budget at `k`. -/
theorem cappedBidegreeHypersurface_incidence_off_excluded_hybrid_two
    {a b c h j r n A L k : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hLA : L ≤ A) (hkA : k ≤ A)
    (g s : MvPolynomial (Option (Fin 2)) F) (hg0 : g ≠ 0)
    (hg : g ∈ restrictCappedBidegree (Fin 2) F 1 h j r)
    (hgAB : g ∈ restrictCappedBidegree (Fin 2) F 1 a b c)
    (hs : s ∈ restrictCappedBidegree (Fin 2) F 1 a b c)
    (highCuts : List (MvPolynomial (Option (Fin 2)) F))
    (hhigh : ∀ f ∈ highCuts, f ∈ restrictCappedBidegree (Fin 2) F 1 a b c)
    (cuts : Fin n → MvPolynomial (Option (Fin 2)) F)
    (hcuts : ∀ i, cuts i ∈ restrictCappedBidegree (Fin 2) F 1 a b c)
    (excluded : Set (Option (Fin 2) → F))
    (hdimension : ∀ J : Ideal (MvPolynomial (Option (Fin 2)) F),
      J.IsPrime → s ∉ J → g ∈ J → (∀ f ∈ highCuts, f ∈ J) →
      0 < (affineHilbertPolynomial J).natDegree →
      (affineHilbertPolynomial J).natDegree ≤ k + 1 ∧
        (1 < (affineHilbertPolynomial J).natDegree →
          ({i | cuts i ∈ J}.ncard) ≤ k + 1 - (affineHilbertPolynomial J).natDegree))
    (hterminal : ∀ J : Ideal (MvPolynomial (Option (Fin 2)) F),
      J.IsPrime → s ∉ J → g ∈ J → (∀ f ∈ highCuts, f ∈ J) →
      0 < (affineHilbertPolynomial J).natDegree →
      L ≤ ({i | cuts i ∈ J}.ncard) →
        {x | x ∈ zeroLocus F J ∧ aeval x s ≠ 0} ⊆ excluded)
    (S : Finset (Option (Fin 2) → F))
    (hS : ∀ x ∈ S, aeval x g = 0 ∧ aeval x s ≠ 0 ∧
      (∀ f ∈ highCuts, aeval x f = 0) ∧ x ∉ excluded)
    (hA : ∀ x ∈ S, A ≤ ({i | aeval x (cuts i) = 0}.ncard)) :
    (S.card : ℚ) ≤ (cappedBidegreeMixedVolume h j r a b c : ℕ) *
      (((n - L + 1 : ℕ) : ℚ) / ((A - L + 1 : ℕ) : ℚ)) *
        (((n - k + 1 : ℕ) : ℚ) / ((A - k + 1 : ℕ) : ℚ)) := by
  classical
  let E := cappedBidegreeExponents (Fin 2) 1 a b c
  let φ := monomialMap F E
  let hφ := monomialMap_cappedBidegreeExponents_surjective (σ := Fin 2) (R := F) (i := 1)
    (a := a) (b := b) (c := c) ha hb hc
  have hE : ∀ v : Option (Fin 2), Finsupp.single v 1 ∈ E := fun v ↦
    single_mem_cappedBidegreeExponents ha hb hc v
  have hgAB' : g ∈ restrictSupport F E := by
    simpa [restrictCappedBidegree, E] using hgAB
  have hs' : s ∈ restrictSupport F E := by
    simpa [restrictCappedBidegree, E] using hs
  have hhigh' : ∀ f ∈ highCuts, f ∈ restrictSupport F E := by
    intro f hf
    simpa [restrictCappedBidegree, E] using hhigh f hf
  have hcuts' : ∀ i, cuts i ∈ restrictSupport F E := by
    intro i
    simpa [restrictCappedBidegree, E] using hcuts i
  let J := (Ideal.span {g}).comap (RingHomClass.toRingHom φ)
  let sl := monomialLift s hs'
  let highCuts' : List (MvPolynomial E F) :=
    highCuts.attach.map fun f ↦ monomialLift f.val (hhigh' f.val f.property)
  let cuts' : Fin n → MvPolynomial E F :=
    fun i ↦ monomialLift (cuts i) (hcuts' i)
  let T₀ := J.retainedMinimalPrimes sl
  let S' := S.image (monomialPoint E)
  let excluded' : Set (E → F) :=
    monomialPoint E '' excluded
  have hT₀prime : ∀ P ∈ T₀, P.IsPrime := by
    intro P hP
    exact ((Ideal.mem_retainedMinimalPrimes).mp hP).1.isPrime
  have hsum : ∑ P ∈ T₀, affineDegree P ≤ affineDegree J := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
      (sum_affineDegree_minimalPrimes_comap_span_singleton_le_of_surjective φ hφ g)
    · intro P hP
      exact Ideal.mem_minimalPrimesFinset.mpr ((Ideal.mem_retainedMinimalPrimes).mp hP).1
    · intro P _ _
      exact affineDegree_nonneg P
  have hdegree := affineDegree_comap_cappedBidegree_span_singleton_le
    ha hb hc hg0 hg
  have hdim : ∀ P ∈ T₀, (affineHilbertPolynomial P).natDegree = 2 := by
    intro P hP
    have hp := natDegree_affineHilbertPolynomial_add_one_of_mem_minimalPrimes_comap_span_singleton
      φ hφ hg0 ((Ideal.mem_retainedMinimalPrimes).mp hP).1
    simp only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at hp
    omega
  have hhighDegree : ∀ f ∈ highCuts', f.totalDegree ≤ 1 := by
    intro f hf
    simp only [highCuts', List.mem_map, List.mem_attach] at hf
    obtain ⟨q, _, rfl⟩ := hf
    exact totalDegree_monomialLift_le_one q.val (hhigh q.val q.property)
  have hprincipalData (P : Ideal (MvPolynomial E F))
      (hPT₀ : P ∈ T₀) (Q : Ideal (MvPolynomial E F))
      (hPQ : P ≤ Q) (hQ : Q.IsPrime) (hsQ : sl ∉ Q)
      (hhighQ : ∀ f ∈ highCuts', f ∈ Q) :
      let K : Ideal (MvPolynomial (Option (Fin 2)) F) :=
        Q.map (RingHomClass.toRingHom φ)
      K.IsPrime ∧ s ∉ K ∧ g ∈ K ∧ (∀ f ∈ highCuts, f ∈ K) ∧
        (affineHilbertPolynomial K).natDegree = (affineHilbertPolynomial Q).natDegree ∧
        {i | cuts i ∈ K}.ncard = {i | cuts' i ∈ Q}.ncard := by
    dsimp only
    exact map_monomialMap_component_data hE hgAB' hs' highCuts hhigh' cuts hcuts' hQ
      ((((Ideal.mem_retainedMinimalPrimes).mp hPT₀).1.le).trans hPQ) hsQ
      (fun f hf ↦ hhighQ _ (by
        simp only [highCuts', List.mem_map, List.mem_attach]
        exact ⟨⟨f, hf⟩, trivial, rfl⟩))
  have hpoint : Function.Injective (monomialPoint (E := F) E) :=
    monomialPoint_injective hE
  have hcardS : S'.card = S.card := Finset.card_image_of_injective _ hpoint
  have hsumPotential :
      ∑ P ∈ T₀, affineDegree P * (1 : ℚ) ^ (affineHilbertPolynomial P).natDegree ≤
        affineDegree J := by
    simpa using hsum
  have hbound := card_le_hybridDimensionSensitiveIncidenceProduct_two_of_iteratedRetainedCutFamily
    hT₀prime (fun P hP ↦ (hdim P hP).le) sl (show 1 ≤ 1 by omega)
    hhighDegree hsumPotential
    cuts' (fun i ↦ totalDegree_monomialLift_le_one _ (hcuts' i))
    (show 0 < 1 by omega) hLA hkA excluded'
    (by
      intro P hPT₀ Q hPQ hQ hsQ hhighQ hdQ
      obtain ⟨hK, hsK, hgK, hhighK, hdeg, hcutsEq⟩ :=
        hprincipalData P hPT₀ Q hPQ hQ hsQ hhighQ
      have hdQ' : 0 < (affineHilbertPolynomial Q).natDegree := by omega
      have hdK : 0 < (affineHilbertPolynomial (Q.map (RingHomClass.toRingHom φ))).natDegree := by
        rwa [hdeg]
      have hprincipal := hdimension _ hK hsK hgK hhighK hdK
      have hdimK : 1 < (affineHilbertPolynomial
          (Q.map (RingHomClass.toRingHom φ))).natDegree := by rwa [hdeg]
      have hcutsK := hprincipal.2 hdimK
      have hcutsQ : {i | cuts' i ∈ Q}.ncard ≤
          k + 1 - (affineHilbertPolynomial Q).natDegree := by
        rw [← hcutsEq, ← hdeg]
        exact hcutsK
      omega)
    (by
      intro P hPT₀ Q hPQ hQ hsQ hhighQ hdQ hcutsQ
      obtain ⟨hK, hsK, hgK, hhighK, hdeg, hcutsEq⟩ :=
        hprincipalData P hPT₀ Q hPQ hQ hsQ hhighQ
      have hdK : 0 < (affineHilbertPolynomial (Q.map (RingHomClass.toRingHom φ))).natDegree := by
        rwa [hdeg]
      have hprincipal := hterminal _ hK hsK hgK hhighK hdK (by rwa [hcutsEq])
      intro z hz
      have hbaseQ : RingHom.ker (RingHomClass.toRingHom φ) ≤ Q := by
        rw [RingHom.ker_eq_comap_bot]
        exact (Ideal.comap_mono bot_le).trans
          ((((Ideal.mem_retainedMinimalPrimes).mp hPT₀).1.le).trans hPQ)
      obtain ⟨x, rfl⟩ := exists_monomialPoint_eq_of_mem_zeroLocus_ker hE
        (zeroLocus_anti_mono hbaseQ hz.1)
      have hxs : aeval x s ≠ 0 := (not_congr (aeval_monomialLift_iff E x s hs')).mp hz.2
      exact ⟨x, hprincipal ⟨mem_zeroLocus_map_monomialMap_of_monomialPoint_mem hE Q hz.1,
        hxs⟩, rfl⟩)
    S'
    (by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      exact monomialPoint_mem_retained_of_mem_zeroLocus hE hs' highCuts hhigh' excluded
        (hS x hx).1 (hS x hx).2.1 (hS x hx).2.2.1 (hS x hx).2.2.2)
    (by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      have heq : {i | aeval (monomialPoint E x) (cuts' i) = 0} =
          {i | aeval x (cuts i) = 0} := by
        ext i
        exact aeval_monomialLift_iff E x (cuts i) (hcuts' i)
      rw [heq]
      exact hA x hx)
  let R : ℚ :=
    (((n - L + 1 : ℕ) : ℚ) / ((A - L + 1 : ℕ) : ℚ)) *
      (((n - k + 1 : ℕ) : ℚ) / ((A - k + 1 : ℕ) : ℚ))
  have hbound' : (S.card : ℚ) ≤ affineDegree J * R := by
    simp only [Fintype.card_fin, mul_one] at hbound
    rw [hcardS] at hbound
    simpa only [R, mul_assoc] using hbound
  calc
    (S.card : ℚ) ≤ affineDegree J * R := hbound'
    _ ≤ (cappedBidegreeMixedVolume h j r a b c : ℕ) * R :=
      mul_le_mul_of_nonneg_right (by simpa only [J] using hdegree) (by positivity)
    _ = _ := by dsimp only [R]; ring

end MvPolynomial
