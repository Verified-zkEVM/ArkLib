/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Weight

/-!
# Linear claims on a message

A linear claim on a message `m : Fin (2 ^ n) → F` asserts `⟪W, m⟫ = σ` for an evaluable weight
`W` and a value `σ`. In WHIR, reads of the committed word and out-of-domain answers become such
claims on the next message, and the verifier batches them with random coefficients into one
claim. The error of a claim, `⟪W, m⟫ - σ`, is linear in the claim, so the error of a random
combination is the same combination of the errors.

## Main definitions

* `Whir.AllHold` means that every claim in a list holds on the same message.

* `Whir.LinearClaim F n`: a weight and a claimed value.
* `Whir.LinearClaim.Holds cl m`: the claim holds on `m`.
* `Whir.LinearClaim.error cl m`: the error `cl.weight.inner m - cl.value`.
* `Whir.LinearClaim.combine γ cls`: the combination of the claims `cls` with coefficients `γ`.

## Main statements

* `Whir.LinearClaim.holds_iff_error_eq_zero`: a claim holds exactly when its error is zero.
* `Whir.LinearClaim.error_combine`: the error of a combination is the combination of the errors.
* `Whir.LinearClaim.holds_combine`: a combination of claims that hold also holds.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open scoped BigOperators

variable {F : Type*} [CommRing F] {n t : ℕ}

/-- A linear claim on messages of length `2 ^ n`: the inner product of `weight` with the message
is `value`. -/
structure LinearClaim (F : Type*) [CommRing F] (n : ℕ) where
  /-- The weight of the claim. -/
  weight : EvaluableWeight F n
  /-- The claimed value of the inner product. -/
  value : F

namespace LinearClaim

/-- The claim `cl` holds on `m`: `cl.weight.inner m = cl.value`. -/
def Holds (cl : LinearClaim F n) (m : Fin (2 ^ n) → F) : Prop :=
  cl.weight.inner m = cl.value

/-- Whether a claim holds is decidable when equality in `F` is. -/
instance [DecidableEq F] (cl : LinearClaim F n) (m : Fin (2 ^ n) → F) :
    Decidable (cl.Holds m) :=
  inferInstanceAs (Decidable (cl.weight.inner m = cl.value))

/-- The error `cl.weight.inner m - cl.value` of the claim `cl` on `m`. -/
def error (cl : LinearClaim F n) (m : Fin (2 ^ n) → F) : F :=
  cl.weight.inner m - cl.value

/-- The combination of the claims `cls` with coefficients `γ`: the weight is
`∑ i, γ i • (cls i).weight` and the value is `∑ i, γ i * (cls i).value`. -/
def combine (γ : Fin t → F) (cls : Fin t → LinearClaim F n) : LinearClaim F n where
  weight := EvaluableWeight.sum fun i => γ i • (cls i).weight
  value := ∑ i, γ i * (cls i).value

/-- A claim holds exactly when its error is zero. -/
theorem holds_iff_error_eq_zero (cl : LinearClaim F n) (m : Fin (2 ^ n) → F) :
    cl.Holds m ↔ cl.error m = 0 := by
  exact sub_eq_zero.symm

/-- The error of a combination of claims is the combination of their errors. -/
theorem error_combine (γ : Fin t → F) (cls : Fin t → LinearClaim F n) (m : Fin (2 ^ n) → F) :
    (combine γ cls).error m = ∑ i, γ i * (cls i).error m := by
  simp only [error, combine, EvaluableWeight.inner_sum, EvaluableWeight.inner_smul,
    mul_sub, Finset.sum_sub_distrib]

/-- A combination of claims that all hold also holds. -/
theorem holds_combine (γ : Fin t → F) (cls : Fin t → LinearClaim F n) (m : Fin (2 ^ n) → F)
    (h : ∀ i, (cls i).Holds m) : (combine γ cls).Holds m := by
  rw [holds_iff_error_eq_zero, error_combine]
  exact Finset.sum_eq_zero fun i _ => by rw [(holds_iff_error_eq_zero _ _).mp (h i), mul_zero]

end LinearClaim

/-- Every claim of the list holds on the message `m`. -/
def AllHold (cls : List (LinearClaim F n)) (m : Fin (2 ^ n) → F) : Prop :=
  ∀ cl ∈ cls, cl.Holds m

/-- A list of claims that all hold is decidable when equality in `F` is. -/
instance [DecidableEq F] (cls : List (LinearClaim F n)) (m : Fin (2 ^ n) → F) :
    Decidable (AllHold cls m) :=
  inferInstanceAs (Decidable (∀ cl ∈ cls, cl.Holds m))

end Whir
