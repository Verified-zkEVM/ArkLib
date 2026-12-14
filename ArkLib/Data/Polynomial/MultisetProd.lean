/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Merlin Conrad
-/
module

public import Mathlib.Algebra.Polynomial.Roots

/-!
# Multiset product polynomial

The univariate multiset product polynomial `∏ a ∈ s, (X - C a)` over a commutative ring.
Over an integral domain its roots recover the multiset `s` with exact natural multiplicities,
in every characteristic; hence the map `s ↦ ∏ a ∈ s, (X - C a)` is injective. This is the
univariate building block behind the multilinear fingerprint step of the multiset-product
injectivity and collision-bound program (see issue #901).
-/

@[expose] public section

namespace Polynomial.MultisetProd

open Polynomial

section

variable {R : Type*} [CommRing R]

/-- The univariate multiset product polynomial `∏ a ∈ s, (X - C a)` over a commutative ring. -/
noncomputable def multisetProdPoly (s : Multiset R) : R[X] :=
  (s.map fun a => X - C a).prod

/-- Empty multiset gives the constant polynomial `1`. -/
@[simp]
theorem multisetProdPoly_zero :
    multisetProdPoly (0 : Multiset R) = 1 := by
  simp [multisetProdPoly]

/-- Inserting `a` into `s` multiplies `multisetProdPoly s` by `(X - C a)`. -/
@[simp]
theorem multisetProdPoly_cons (a : R) (s : Multiset R) :
    multisetProdPoly (a ::ₘ s) = (X - C a) * multisetProdPoly s := by
  simp [multisetProdPoly]

/-- Over an integral domain, `multisetProdPoly s` is always nonzero. -/
theorem multisetProdPoly_ne_zero [IsDomain R] (s : Multiset R) :
    multisetProdPoly s ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [multisetProdPoly_zero]
    exact one_ne_zero
  | cons a s ih =>
    rw [multisetProdPoly_cons]
    exact mul_ne_zero (X_sub_C_ne_zero a) ih

/-- The multiset of roots of `multisetProdPoly s` recovers `s` with exact `ℕ` multiplicities
in every characteristic. -/
@[simp]
theorem roots_multisetProdPoly [IsDomain R] (s : Multiset R) :
    (multisetProdPoly s).roots = s := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [multisetProdPoly_zero, roots_one, Multiset.empty_eq_zero]
  | cons a s ih =>
    rw [multisetProdPoly_cons]
    rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero a) (multisetProdPoly_ne_zero s))]
    rw [roots_X_sub_C, ih, Multiset.singleton_add]

/-- `multisetProdPoly` is injective over any integral domain (preserving multiplicities
in every characteristic). -/
theorem multisetProdPoly_injective [IsDomain R] :
    Function.Injective (multisetProdPoly (R := R)) := by
  intro s t h
  rw [← roots_multisetProdPoly s, ← roots_multisetProdPoly t, h]

end

end Polynomial.MultisetProd
