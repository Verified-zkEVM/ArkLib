/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca, Tom Wambsgans, XC0R

Derived-source notice:
Copyright 2026 Succinct Labs, Benedikt Bunz, and William Wang
Licensed under the Apache License, Version 2.0.
Copyright (c) 2026 leanEthereum
Copyright (c) 2026 leanerVM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca, Tom Wambsgans
Copyright (c) 2026 Leanth Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca, Aristotle (Harmonic)
Modified for ArkLib: namespace `MvPolynomial`, rewritten docstrings, `CommSemiring` where possible.
Source:
https://github.com/leanEthereum/leanVM/blob/c5d7cdbbe949ffa795ff31eab884b24ef903a3fe/formal/lean_vm/LeanVM/Protocol/ToCompPoly/Fingerprint.lean
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Linear fingerprints of tuples

A tuple $t$ with $m$ slots has the fingerprint `fingerprintPoly t`, the linear form
$\sum_i A_i t_i$ in $m$ variables $A_i$. For a ring homomorphism $\varphi$ on the coefficients,
its evaluation at $\alpha$ is $\sum_i \alpha_i \varphi(t_i)$ (`eval₂_fingerprintPoly`). Its
coefficient at $A_i$ is $t_i$, so distinct tuples have distinct fingerprints over every
commutative semiring (`fingerprintPoly_injective`). Its total degree is at most one
(`totalDegree_fingerprintPoly`).

Over a commutative ring, the factor `fingerprintFactorPoly t`, equal to $X - \sum_i A_i t_i$, adds
one variable $X$, indexed by `none`, and puts the weights $A_i$ at `some i`. It also has total
degree at most one (`totalDegree_fingerprintFactorPoly`).

The definitions are `noncomputable` because Mathlib's `MvPolynomial` is.

## Main statements

* `fingerprintPoly_injective`: over a commutative semiring, distinct tuples have distinct
  fingerprints.
* `eval₂_fingerprintPoly`: the evaluation of a fingerprint.
* `totalDegree_fingerprintPoly` and `totalDegree_fingerprintFactorPoly`: the fingerprint and its
  factor have total degree at most one.
-/

@[expose] public section

namespace MvPolynomial

/-! ### Fingerprints over a commutative semiring -/

section CommSemiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S] {m : ℕ}

/-- The linear fingerprint of a tuple: $\sum_i A_i t_i$. -/
noncomputable def fingerprintPoly (t : Vector R m) : MvPolynomial (Fin m) R :=
  ∑ i : Fin m, MvPolynomial.X i * MvPolynomial.C t[i]

/-- Evaluation at $\alpha$ is $\sum_i \alpha_i \varphi(t_i)$. -/
theorem eval₂_fingerprintPoly (t : Vector R m) (φ : R →+* S) (α : Fin m → S) :
    MvPolynomial.eval₂ φ α (fingerprintPoly t) = ∑ i : Fin m, α i * φ t[i] := by
  simp [fingerprintPoly, MvPolynomial.eval₂_sum]

/-- The coefficient of $A_i$ is the slot $t_i$. -/
theorem coeff_fingerprintPoly (t : Vector R m) (i : Fin m) :
    (fingerprintPoly t).coeff (Finsupp.single i 1) = t[i] := by
  simp only [fingerprintPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_X_mul',
    MvPolynomial.coeff_C]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp only [Finsupp.mem_support_iff, Finsupp.single_apply]
    simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    intro h
    exact absurd h.symm hj
  · simp

/-- The constant coefficient is zero. -/
theorem constantCoeff_fingerprintPoly (t : Vector R m) :
    MvPolynomial.constantCoeff (fingerprintPoly t) = 0 := by
  simp [fingerprintPoly]

/-- Distinct tuples have distinct fingerprints, over every commutative semiring. -/
theorem fingerprintPoly_injective :
    Function.Injective (fingerprintPoly (R := R) (m := m)) := by
  intro t u h
  apply Vector.ext
  intro i hi
  have := congrArg (fun P ↦ P.coeff (Finsupp.single (⟨i, hi⟩ : Fin m) 1)) h
  simpa only [coeff_fingerprintPoly, Fin.getElem_fin] using this

private theorem totalDegree_X_le_one {σ : Type*} (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial R with h | h
  · rw [Subsingleton.elim (MvPolynomial.X i : MvPolynomial σ R) 0, MvPolynomial.totalDegree_zero]
    exact zero_le_one
  · exact (MvPolynomial.totalDegree_X i).le

/-- A fingerprint has total degree at most one. -/
theorem totalDegree_fingerprintPoly (t : Vector R m) : (fingerprintPoly t).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  exact totalDegree_X_le_one i

/-- Mapping the coefficients by any ring homomorphism, injective or not, maps the tuple. -/
theorem map_fingerprintPoly (t : Vector R m) (φ : R →+* S) :
    MvPolynomial.map φ (fingerprintPoly t) = fingerprintPoly (t.map φ) := by
  simp [fingerprintPoly]

end CommSemiring

/-! ### The fingerprint factor over a commutative ring -/

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}

/-- The factor $X - \sum_i A_i t_i$, with $X$ at `none` and the weights $A_i$ at `some i`. -/
noncomputable def fingerprintFactorPoly (t : Vector R m) : MvPolynomial (Option (Fin m)) R :=
  MvPolynomial.X none - MvPolynomial.rename some (fingerprintPoly t)

/-- Evaluation at $X = \beta$ and $A = \alpha$ is $\beta - \sum_i \alpha_i \varphi(t_i)$. -/
theorem eval₂_fingerprintFactorPoly (t : Vector R m) (φ : R →+* S) (α : Fin m → S) (β : S) :
    MvPolynomial.eval₂ φ (fun i ↦ i.elim β α) (fingerprintFactorPoly t) =
      β - ∑ i : Fin m, α i * φ t[i] := by
  rw [fingerprintFactorPoly, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X,
    MvPolynomial.eval₂_rename]
  exact congrArg (β - ·) (eval₂_fingerprintPoly t φ α)

/-- The factor $X - \sum_i A_i t_i$ has total degree at most one. -/
theorem totalDegree_fingerprintFactorPoly (t : Vector R m) :
    (fingerprintFactorPoly t).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact totalDegree_X_le_one _
  · exact (MvPolynomial.totalDegree_rename_le some _).trans (totalDegree_fingerprintPoly t)

end CommRing

end MvPolynomial
