/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: namespace `CompPoly.CMlPolynomialEval`, counts through ArkLib's `MLE'`
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Ood.lean
-/
module

public import ArkLib.ToCompPoly.Multilinear.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import VCVio.OracleComp.Constructions.SampleableType.Basic
import ArkLib.Data.MvPolynomial.MultilinearCollision

/-!
# Collisions of CompPoly multilinear tables

This file states the collision counts of `ArkLib.Data.MvPolynomial.MultilinearCollision` for
CompPoly's hypercube tables `CMlPolynomialEval F κ`, evaluated by `evalMle` at points
`z : Vector F κ`. Here `F` is a finite integral domain with `q` elements. Points range over the
finite type `Vector F κ` of VCVio (`instFintypeVector`), which has `q ^ κ` elements
(`Fintype.card_arrayVector`).

Two distinct tables have equal extensions at no more than `κ q ^ (κ - 1)` points. For a finite set
`L` of tables, at no more than `choose |L| 2 * (κ q ^ (κ - 1))` points do two distinct members
have equal extensions. The same bound holds for a list of candidates with a decoder into tables
that is injective on the list, which is the form WHIR's out-of-domain step uses: distinct
interleaved codewords decode to distinct tables.

## Main statements

* `CompPoly.CMlPolynomialEval.card_evalMle_eq_le`: two distinct tables on `κ` variables have equal
  extensions at no more than `κ q ^ (κ - 1)` points.
* `CompPoly.CMlPolynomialEval.card_ood_collision_le`: two distinct members of a finite set `L` of
  tables have equal extensions at no more than `choose |L| 2 * (κ q ^ (κ - 1))` points.
* `CompPoly.CMlPolynomialEval.card_ood_collision_image_le`: the same for a list decoded into
  tables injectively on the list.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* leanVM, `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Ood.lean` at commit `273ee9794`, the
  source of these counts.
-/

@[expose] public section

namespace CompPoly.CMlPolynomialEval

open Finset

variable {F : Type*} [CommRing F] [IsDomain F] [Fintype F]

/-- **Schwartz–Zippel for CompPoly tables.** Two distinct tables `g ≠ g'` on `κ` variables have
equal multilinear extensions at no more than `κ q ^ (κ - 1)` points `z : Vector F κ`, where
`q = |F|`. -/
theorem card_evalMle_eq_le [DecidableEq F] {κ : ℕ} {g g' : CMlPolynomialEval F κ}
    (hne : g ≠ g') :
    (univ.filter fun z : Vector F κ ↦ evalMle g z = evalMle g' z).card ≤
      κ * Fintype.card F ^ (κ - 1) := by
  sorry

/-- **Out-of-domain collisions in a finite set of tables.** For a finite set `L` of tables on `κ`
variables, at no more than `choose |L| 2 * (κ q ^ (κ - 1))` points `z : Vector F κ` do two
distinct members of `L` have equal multilinear extensions, where `q = |F|`. -/
theorem card_ood_collision_le {κ : ℕ} (L : Finset (CMlPolynomialEval F κ))
    [DecidablePred fun z : Vector F κ ↦ ∃ g ∈ L, ∃ g' ∈ L, g ≠ g' ∧ evalMle g z = evalMle g' z] :
    (univ.filter fun z : Vector F κ ↦
        ∃ g ∈ L, ∃ g' ∈ L, g ≠ g' ∧ evalMle g z = evalMle g' z).card ≤
      L.card.choose 2 * (κ * Fintype.card F ^ (κ - 1)) := by
  sorry

/-- **Out-of-domain collisions in a decoded list.** Let `dec` map each candidate of a finite list
`L` to a table on `κ` variables, injectively on `L`. Then at no more than
`choose |L| 2 * (κ q ^ (κ - 1))` points `z : Vector F κ` do two distinct candidates in `L` decode
to tables with equal multilinear extensions, where `q = |F|`. -/
theorem card_ood_collision_image_le {X : Type*} {κ : ℕ} (L : Finset X)
    (dec : X → CMlPolynomialEval F κ) (hinj : Set.InjOn dec L)
    [DecidablePred fun z : Vector F κ ↦
      ∃ U ∈ L, ∃ U' ∈ L, U ≠ U' ∧ evalMle (dec U) z = evalMle (dec U') z] :
    (univ.filter fun z : Vector F κ ↦
        ∃ U ∈ L, ∃ U' ∈ L, U ≠ U' ∧ evalMle (dec U) z = evalMle (dec U') z).card ≤
      L.card.choose 2 * (κ * Fintype.card F ^ (κ - 1)) := by
  sorry

end CompPoly.CMlPolynomialEval
