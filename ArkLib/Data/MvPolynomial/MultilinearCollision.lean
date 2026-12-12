/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: stated for ArkLib's `MvPolynomial.MLE` and `MLE'` instead of CompPoly tables
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Ood.lean
-/
module

public import ArkLib.Data.MvPolynomial.Multilinear
public import Mathlib.Data.Nat.Choose.Basic
import ToMathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
# Collisions of multilinear extensions

Let `F` be a finite integral domain with `q` elements. A table `v` of values on the Boolean cube
in `κ` variables has a multilinear extension `MvPolynomial.MLE' v`, a polynomial of total degree
at most `κ`. Two distinct tables have distinct extensions, because an extension takes the table's
values on the cube. Their difference is then a nonzero polynomial of total degree at most `κ`, and
the Schwartz–Zippel lemma (`MvPolynomial.card_zeros_le_of_totalDegree_le`) bounds its zeros. So two
distinct tables have equal extensions at no more than `κ q ^ (κ - 1)` of the `q ^ κ` points.

WHIR's out-of-domain step samples a point `z` and asks the prover for the value of the extension
of each candidate table at `z`. The step fails when two distinct candidates in a finite list `L`
have equal values at `z`. A union over the `choose |L| 2` unordered pairs bounds the failing
points by `choose |L| 2 * (κ q ^ (κ - 1))`. In the protocol the candidates are codewords that a
decoder maps to tables, and the decoder need only be injective on `L`.

All `κ` coordinates of the point vary independently here. The collision count for a power curve
`z = (ζ, ζ ^ 2, …)` is `BitZ.card_collisionSet_le` in
`ArkLib.Commitments.Functional.BitZ.OutOfDomain`. Tables computed by CompPoly are counted in
`ArkLib.ToCompPoly.Multilinear.Collision`.

## Main statements

* `MvPolynomial.totalDegree_MLE_le`: a multilinear extension has total degree at most the number
  of variables.
* `MvPolynomial.MLE_injective`, `MvPolynomial.MLE'_injective`: distinct tables have distinct
  multilinear extensions.
* `MvPolynomial.card_eval_MLE_eq_le`, `MvPolynomial.card_eval_MLE'_eq_le`: two distinct tables in
  `κ` variables have equal extensions at no more than `κ q ^ (κ - 1)` points.
* `MvPolynomial.card_eval_MLE'_collision_le`: at no more than `choose |L| 2 * (κ q ^ (κ - 1))`
  points do two distinct members of a finite set `L` of tables have equal extensions.
* `MvPolynomial.card_eval_MLE'_collision_image_le`: the same for a list `L` of candidates with a
  decoder into tables that is injective on `L`.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* leanVM, `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Ood.lean` at commit `273ee9794`, the
  source of these counts, stated there for CompPoly tables.
-/

@[expose] public section

namespace MvPolynomial

open Finset

/-! ## Degree and injectivity of the multilinear extension -/

section CommRing

variable {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

/-- A multilinear extension of a table on the cube `σ → Fin 2` has total degree at most `|σ|`:
each variable occurs with degree at most one. -/
theorem totalDegree_MLE_le (evals : (σ → Fin 2) → R) :
    (MLE evals).totalDegree ≤ Fintype.card σ := by
  sorry

/-- Distinct tables on the cube `σ → Fin 2` have distinct multilinear extensions. -/
theorem MLE_injective : Function.Injective (MLE : ((σ → Fin 2) → R) → MvPolynomial σ R) := by
  sorry

/-- Distinct tables indexed by `Fin (2 ^ n)` have distinct multilinear extensions. -/
theorem MLE'_injective {n : ℕ} :
    Function.Injective (MLE' : (Fin (2 ^ n) → R) → MvPolynomial (Fin n) R) := by
  sorry

end CommRing

/-! ## Collision counts over a finite domain -/

section Domain

variable {F : Type*} [CommRing F] [IsDomain F] [Fintype F]

/-- **Schwartz–Zippel for multilinear extensions.** Two distinct tables `v ≠ v'` on the cube
`σ → Fin 2` have equal multilinear extensions at no more than `|σ| q ^ (|σ| - 1)` points of
`σ → F`, where `q = |F|`. -/
theorem card_eval_MLE_eq_le [DecidableEq F] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {v v' : (σ → Fin 2) → F} (hne : v ≠ v') :
    (univ.filter fun z : σ → F ↦ eval z (MLE v) = eval z (MLE v')).card ≤
      Fintype.card σ * Fintype.card F ^ (Fintype.card σ - 1) := by
  sorry

/-- **Schwartz–Zippel for multilinear extensions, integer-indexed tables.** Two distinct tables
`v ≠ v'` of length `2 ^ κ` have equal multilinear extensions at no more than `κ q ^ (κ - 1)`
points of `Fin κ → F`, where `q = |F|`. For `κ = 0` the bound is `0`: distinct one-entry tables
have distinct constant extensions. -/
theorem card_eval_MLE'_eq_le [DecidableEq F] {κ : ℕ} {v v' : Fin (2 ^ κ) → F}
    (hne : v ≠ v') :
    (univ.filter fun z : Fin κ → F ↦ eval z (MLE' v) = eval z (MLE' v')).card ≤
      κ * Fintype.card F ^ (κ - 1) := by
  sorry

/-- **Out-of-domain collisions in a finite set.** For a finite set `L` of tables of length
`2 ^ κ`, at no more than `choose |L| 2 * (κ q ^ (κ - 1))` points `z : Fin κ → F` do two distinct
members of `L` have equal multilinear extensions, where `q = |F|`. -/
theorem card_eval_MLE'_collision_le {κ : ℕ} (L : Finset (Fin (2 ^ κ) → F))
    [DecidablePred fun z : Fin κ → F ↦
      ∃ v ∈ L, ∃ v' ∈ L, v ≠ v' ∧ eval z (MLE' v) = eval z (MLE' v')] :
    (univ.filter fun z : Fin κ → F ↦
        ∃ v ∈ L, ∃ v' ∈ L, v ≠ v' ∧ eval z (MLE' v) = eval z (MLE' v')).card ≤
      L.card.choose 2 * (κ * Fintype.card F ^ (κ - 1)) := by
  sorry

/-- **Out-of-domain collisions in a decoded list.** Let `dec` map each candidate of a finite list
`L` to a table of length `2 ^ κ`, injectively on `L`. Then at no more than
`choose |L| 2 * (κ q ^ (κ - 1))` points `z : Fin κ → F` do two distinct candidates in `L` decode to
tables with equal multilinear extensions, where `q = |F|`. -/
theorem card_eval_MLE'_collision_image_le {X : Type*} {κ : ℕ} (L : Finset X)
    (dec : X → Fin (2 ^ κ) → F) (hinj : Set.InjOn dec L)
    [DecidablePred fun z : Fin κ → F ↦
      ∃ U ∈ L, ∃ U' ∈ L, U ≠ U' ∧ eval z (MLE' (dec U)) = eval z (MLE' (dec U'))] :
    (univ.filter fun z : Fin κ → F ↦
        ∃ U ∈ L, ∃ U' ∈ L, U ≠ U' ∧ eval z (MLE' (dec U)) = eval z (MLE' (dec U'))).card ≤
      L.card.choose 2 * (κ * Fintype.card F ^ (κ - 1)) := by
  sorry

end Domain

end MvPolynomial
