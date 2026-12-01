/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, scaraven, Tom Wambsgans, XC0R
-/
module

public import ArkLib.Data.MvPolynomial.Fingerprint
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Polynomial.Roots
public import ToMathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
# Grand products of linear fingerprints

The grand product of a multiset `M` of tuples is
`grandProductPoly M = ∏ t ∈ M, (X - fingerprintPoly t)`. It is a polynomial in the `m`
fingerprint weights `A_i` and one more variable `X`, indexed by `none`. A padding leaf is
`padLeafPoly d = 1 - fingerprintPoly d` for a tuple `d`; it does not involve `X`. A padded product
`paddedProductPoly D M` is the product of the padding leaves of `D` and the grand product of `M`.

* Over an integral domain, of any characteristic, the grand product determines the multiset,
  multiplicities included (`grandProductPoly_injective`). As a polynomial in `X` over the weights,
  it is the monic product of the factors `X - fingerprintPoly t`. Its roots are therefore the
  fingerprints, and fingerprints determine their tuples.
* A padded product determines the multiset of its grand product, whatever the padding
  (`paddedProductPoly_eq`). Each padding leaf has constant coefficient `1`, so the product of the
  leaves is a nonzero constant in `X`.
* Each factor has total degree at most one. Two different multisets of at most `cap` leaves each
  therefore differ by a nonzero polynomial of total degree at most `cap`. Over a finite integral
  domain `F`, it vanishes at no more than `cap * |F| ^ m` of the `|F| ^ (m + 1)` points
  (`card_grandProduct_collision_le`, `card_paddedProduct_collision_le`). Both multisets are fixed
  before the point.

The definitions are `noncomputable` because Mathlib's `Polynomial` and `MvPolynomial` are.

## Implementation references

Adapted from `GrandProductPoly.lean`, lines 51–249,
in the leanVM development, released under the Apache-2.0 and MIT licenses:
https://github.com/leanEthereum/leanVM/blob/c5d7cdbbe949ffa795ff31eab884b24ef903a3fe/formal/lean_vm/LeanVM/Protocol/ToArkLib/GrandProductPoly.lean

Elias Judin and scaraven first contributed the grand product, its injectivity and its collision
count, for the multilinear fingerprint, in https://github.com/Verified-zkEVM/leanerVM/pull/78.
Tom Wambsgans added padded products (leanerVM branch `mumbai`, commit `dd219853`). He then
restated the file for the linear fingerprint, with the padding leaves `1 - fingerprintPoly d`, in
https://github.com/leanEthereum/leanVM/pull/751 (commit `cad2da9f`).

Changes: move the declarations from `LeanVM.Protocol` to `MvPolynomial`; rewrite the docstrings;
state the collision counts over a finite integral domain instead of a finite field.
-/

@[expose] public section

namespace MvPolynomial

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The grand product as a polynomial in `X` over the fingerprint weights. -/
noncomputable def grandProductUnivariate (M : Multiset (Vector R m)) :
    Polynomial (MvPolynomial (Fin m) R) :=
  (M.map fun t ↦ Polynomial.X - Polynomial.C (fingerprintPoly t)).prod

/-- The grand product `∏ t ∈ M, (X - fingerprintPoly t)` in the joint variables, `X` at `none`. -/
noncomputable def grandProductPoly (M : Multiset (Vector R m)) :
    MvPolynomial (Option (Fin m)) R :=
  (M.map fingerprintFactorPoly).prod

/-- The padding leaf `1 - fingerprintPoly d` in the joint variables. It does not involve `X`. -/
noncomputable def padLeafPoly (d : Vector R m) : MvPolynomial (Option (Fin m)) R :=
  1 - MvPolynomial.rename some (fingerprintPoly d)

/-- The product of the padding leaves of a multiset of tuples. -/
noncomputable def padProductPoly (D : Multiset (Vector R m)) : MvPolynomial (Option (Fin m)) R :=
  (D.map padLeafPoly).prod

/-- The padding leaves of `D` times the grand product of `M`. -/
noncomputable def paddedProductPoly (D M : Multiset (Vector R m)) :
    MvPolynomial (Option (Fin m)) R :=
  padProductPoly D * grandProductPoly M

/-- Renaming by `some` gives a constant polynomial in the variable `none`. -/
private theorem optionEquivLeft_rename_some {R σ : Type*} [CommSemiring R]
    (p : MvPolynomial σ R) :
    MvPolynomial.optionEquivLeft R σ (MvPolynomial.rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- `optionEquivLeft` sends the joint grand product to the grand product in `X`. -/
theorem optionEquivLeft_grandProductPoly (M : Multiset (Vector R m)) :
    MvPolynomial.optionEquivLeft R (Fin m) (grandProductPoly M) = grandProductUnivariate M := by
  simp [grandProductPoly, grandProductUnivariate, map_multiset_prod, Multiset.map_map,
    Function.comp_def, fingerprintFactorPoly, optionEquivLeft_rename_some]

/-- Evaluation at `X = β` and `A = α` is `∏ t ∈ M, (β - ∑ i, α_i * φ(t_i))`. -/
theorem eval₂_grandProductPoly {S : Type*} [CommRing S] (M : Multiset (Vector R m))
    (φ : R →+* S) (α : Fin m → S) (β : S) :
    MvPolynomial.eval₂ φ (fun i ↦ i.elim β α) (grandProductPoly M) =
      (M.map fun t ↦ β - ∑ i : Fin m, α i * φ t[i]).prod := by
  change MvPolynomial.eval₂Hom φ (fun i ↦ i.elim β α) (grandProductPoly M) = _
  simp only [grandProductPoly, map_multiset_prod, Multiset.map_map, Function.comp_def,
    MvPolynomial.coe_eval₂Hom, eval₂_fingerprintFactorPoly]

/-- Evaluation at `A = α` is `∏ d ∈ D, (1 - ∑ i, α_i * φ(d_i))`. -/
theorem eval₂_padProductPoly {S : Type*} [CommRing S] (D : Multiset (Vector R m))
    (φ : R →+* S) (α : Fin m → S) (β : S) :
    MvPolynomial.eval₂ φ (fun i ↦ i.elim β α) (padProductPoly D) =
      (D.map fun d ↦ (1 : S) - ∑ i : Fin m, α i * φ d[i]).prod := by
  change MvPolynomial.eval₂Hom φ (fun i ↦ i.elim β α) (padProductPoly D) = _
  simp only [padProductPoly, padLeafPoly, map_multiset_prod, Multiset.map_map, Function.comp_def,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_one,
    MvPolynomial.eval₂_rename]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun d _ ↦ by
    rw [show (fun x : Fin m ↦ (some x).elim β α) = α from rfl, eval₂_fingerprintPoly])

/-- Mapping the coefficients by any ring homomorphism, injective or not, maps the multiset. -/
theorem map_grandProductPoly {S : Type*} [CommRing S] (φ : R →+* S) (M : Multiset (Vector R m)) :
    MvPolynomial.map φ (grandProductPoly M) = grandProductPoly (M.map (Vector.map φ)) := by
  simp [grandProductPoly, map_multiset_prod, Multiset.map_map, Function.comp_def,
    fingerprintFactorPoly, MvPolynomial.map_rename, map_fingerprintPoly]

/-- Mapping the coefficients maps the multiset of padding tuples. -/
theorem map_padProductPoly {S : Type*} [CommRing S] (φ : R →+* S) (D : Multiset (Vector R m)) :
    MvPolynomial.map φ (padProductPoly D) = padProductPoly (D.map (Vector.map φ)) := by
  simp [padProductPoly, padLeafPoly, map_multiset_prod, Multiset.map_map, Function.comp_def,
    MvPolynomial.map_rename, map_fingerprintPoly]

/-- An injective ring homomorphism is injective on multisets of tuples. -/
theorem map_tupleMultiset_injective {S : Type*} [CommRing S] (φ : R →+* S)
    (hφ : Function.Injective φ) :
    Function.Injective (Multiset.map (Vector.map (n := m) φ)) :=
  Multiset.map_injective fun _ _ h ↦ (Vector.map_inj_right fun _ _ h ↦ hφ h).mp h

/-- The grand product of `M` has total degree at most the size of `M`. -/
theorem totalDegree_grandProductPoly (M : Multiset (Vector R m)) :
    (grandProductPoly M).totalDegree ≤ M.card := by
  refine (MvPolynomial.totalDegree_multiset_prod _).trans ?_
  simpa using Multiset.sum_le_card_nsmul (M.map fun t ↦ (fingerprintFactorPoly t).totalDegree) 1
    (by simpa using fun t (_ : t ∈ M) ↦ totalDegree_fingerprintFactorPoly t)

/-- The product of the padding leaves of `D` has total degree at most the size of `D`. -/
theorem totalDegree_padProductPoly (D : Multiset (Vector R m)) :
    (padProductPoly D).totalDegree ≤ D.card := by
  refine (MvPolynomial.totalDegree_multiset_prod _).trans ?_
  have hleaf : ∀ d : Vector R m, (padLeafPoly d).totalDegree ≤ 1 := fun d ↦
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
      ((MvPolynomial.totalDegree_rename_le _ _).trans (totalDegree_fingerprintPoly d)))
  simpa using Multiset.sum_le_card_nsmul (D.map fun d ↦ (padLeafPoly d).totalDegree) 1
    (by simpa using fun d (_ : d ∈ D) ↦ hleaf d)

/-- A padded product has total degree at most its number of leaves, padding included. -/
theorem totalDegree_paddedProductPoly (D M : Multiset (Vector R m)) :
    (paddedProductPoly D M).totalDegree ≤ D.card + M.card :=
  (MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add (totalDegree_padProductPoly D) (totalDegree_grandProductPoly M))

section Domain

variable [IsDomain R]

/-- The roots of the grand product in `X` are the fingerprints, with multiplicities. -/
theorem roots_grandProductUnivariate (M : Multiset (Vector R m)) :
    (grandProductUnivariate M).roots = M.map fingerprintPoly := by
  have h := Polynomial.roots_multiset_prod_X_sub_C (M.map fingerprintPoly)
  simpa only [Multiset.map_map, Function.comp_def, grandProductUnivariate] using h

/-- Over an integral domain of any characteristic, the grand product determines the multiset of
tuples, multiplicities included. -/
theorem grandProductPoly_injective :
    Function.Injective (grandProductPoly (R := R) (m := m)) := by
  intro M N h
  have hu := congrArg (MvPolynomial.optionEquivLeft R (Fin m)) h
  rw [optionEquivLeft_grandProductPoly, optionEquivLeft_grandProductPoly] at hu
  have hr := congrArg Polynomial.roots hu
  rw [roots_grandProductUnivariate, roots_grandProductUnivariate] at hr
  exact Multiset.map_injective fingerprintPoly_injective hr

/-- Distinct multisets have grand products with nonzero difference, whatever their sizes. -/
theorem grandProduct_difference_ne_zero {M N : Multiset (Vector R m)} (h : M ≠ N) :
    grandProductPoly M - grandProductPoly N ≠ 0 :=
  fun hz ↦ h (grandProductPoly_injective (sub_eq_zero.mp hz))

/-- The product of the padding leaves is a nonzero constant in `X`: each leaf has constant
coefficient `1`. -/
private theorem optionEquivLeft_padProductPoly (D : Multiset (Vector R m)) :
    MvPolynomial.optionEquivLeft R (Fin m) (padProductPoly D) =
        Polynomial.C (D.map fun d ↦ 1 - fingerprintPoly d).prod ∧
      (D.map fun d ↦ 1 - fingerprintPoly d).prod ≠ 0 := by
  refine ⟨?_, Multiset.prod_ne_zero fun h0 ↦ ?_⟩
  · simp [padProductPoly, padLeafPoly, map_multiset_prod, Multiset.map_map, Function.comp_def,
      optionEquivLeft_rename_some]
  · obtain ⟨d, -, h0⟩ := Multiset.mem_map.mp h0
    have := congrArg MvPolynomial.constantCoeff h0
    rw [map_sub, map_one, constantCoeff_fingerprintPoly, sub_zero, map_zero] at this
    exact one_ne_zero this

/-- Equal padded products have equal multisets of tuples, whatever the padding. As a polynomial
in `X`, a padded product is a nonzero constant times the grand product, so it has the same
roots. -/
theorem paddedProductPoly_eq {D D' M N : Multiset (Vector R m)}
    (h : paddedProductPoly D M = paddedProductPoly D' N) : M = N := by
  have hu := congrArg (MvPolynomial.optionEquivLeft R (Fin m)) h
  simp only [paddedProductPoly, map_mul, (optionEquivLeft_padProductPoly D).1,
    (optionEquivLeft_padProductPoly D').1, optionEquivLeft_grandProductPoly] at hu
  have hr := congrArg Polynomial.roots hu
  rw [Polynomial.roots_C_mul _ (optionEquivLeft_padProductPoly D).2,
    Polynomial.roots_C_mul _ (optionEquivLeft_padProductPoly D').2,
    roots_grandProductUnivariate, roots_grandProductUnivariate] at hr
  exact Multiset.map_injective fingerprintPoly_injective hr

end Domain

/-- If both multisets have at most `cap` tuples, the difference of their grand products has total
degree at most `cap`. The sizes may differ. -/
theorem totalDegree_grandProduct_difference_le (M N : Multiset (Vector R m)) {cap : ℕ}
    (hM : M.card ≤ cap) (hN : N.card ≤ cap) :
    (grandProductPoly M - grandProductPoly N).totalDegree ≤ cap :=
  (MvPolynomial.totalDegree_sub _ _).trans (max_le ((totalDegree_grandProductPoly M).trans hM)
    ((totalDegree_grandProductPoly N).trans hN))

section Finite

variable {F : Type*} [CommRing F] [IsDomain F] [Fintype F] [DecidableEq F]

/-- Two different multisets of at most `cap` tuples have grand products that agree at no more
than `cap * |F| ^ m` of the `|F| ^ (m + 1)` points. -/
theorem card_grandProduct_collision_le (M N : Multiset (Vector F m)) (hne : M ≠ N) {cap : ℕ}
    (hM : M.card ≤ cap) (hN : N.card ≤ cap) :
    (Finset.univ.filter fun x : Option (Fin m) → F ↦
      MvPolynomial.eval x (grandProductPoly M) = MvPolynomial.eval x (grandProductPoly N)).card ≤
      cap * Fintype.card F ^ m := by
  have h := MvPolynomial.card_zeros_le_of_totalDegree_le
    (grandProductPoly M - grandProductPoly N) (grandProduct_difference_ne_zero hne)
    (totalDegree_grandProduct_difference_le M N hM hN)
  simpa only [MvPolynomial.eval_sub, sub_eq_zero, Fintype.card_option, Fintype.card_fin,
    Nat.add_sub_cancel] using h

/-- Let two padded products have at most `cap` leaves each, padding included. If their grand
products have different multisets, they agree at no more than `cap * |F| ^ m` of the
`|F| ^ (m + 1)` points, whatever the padding. -/
theorem card_paddedProduct_collision_le {D D' M N : Multiset (Vector F m)} (hne : M ≠ N)
    {cap : ℕ} (hM : D.card + M.card ≤ cap) (hN : D'.card + N.card ≤ cap) :
    (Finset.univ.filter fun x : Option (Fin m) → F ↦
      MvPolynomial.eval x (paddedProductPoly D M) =
        MvPolynomial.eval x (paddedProductPoly D' N)).card ≤ cap * Fintype.card F ^ m := by
  have hd : paddedProductPoly D M - paddedProductPoly D' N ≠ 0 :=
    fun hz ↦ hne (paddedProductPoly_eq (sub_eq_zero.mp hz))
  have hdeg : (paddedProductPoly D M - paddedProductPoly D' N).totalDegree ≤ cap :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((totalDegree_paddedProductPoly D M).trans hM)
      ((totalDegree_paddedProductPoly D' N).trans hN))
  have h := MvPolynomial.card_zeros_le_of_totalDegree_le _ hd hdeg
  simpa only [MvPolynomial.eval_sub, sub_eq_zero, Fintype.card_option, Fintype.card_fin,
    Nat.add_sub_cancel, one_mul] using h

end Finite

end MvPolynomial
