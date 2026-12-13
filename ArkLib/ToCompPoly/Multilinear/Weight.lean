/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans
Modified for ArkLib: identities on tables instead of a weight structure; `MvPolynomial` form added
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/ToArkLib/InnerProduct.lean
-/
module

public import ArkLib.ToCompPoly.Multilinear.Basic
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The equality weight across a ring homomorphism

A weight on the Boolean cube in `n` variables is a table of `2 ^ n` values over a ring `S`. Its
inner product with a table `t` over a ring `R`, read in `S` through a ring homomorphism
`φ : R →+* S`, is `∑ x, W(x) * φ (t x)`. Taking `S` to be an extension field of `R` lets a
verifier pair a weight with extension-field coefficients against a base-field table. The equality
weight at a point `p` has the values of the equality kernel at `p`. Pairing it with `t` evaluates
the multilinear extension of `t` at `p` through `φ`, so an inner-product query with this weight is
an evaluation query.

The weight type itself lives with its protocol: WHIR's `Whir.EvaluableWeight` pairs a table with
an executable evaluator of its multilinear extension. This file states the identities on tables,
so that such a weight type can specialize them without a second weight type in `Data`.

* For CompPoly tables, the equality weight at `p : Vector S n` is `lagrangeBasis p`. Its
  multilinear extension is the product kernel
  `r ↦ ∏ k, (p[k] * r[k] + (1 - p[k]) * (1 - r[k]))`, which a verifier evaluates in `O(n)`
  operations. Its inner product with `t` is `eval₂Mle t φ p`.
* For integer-indexed tables `v : Fin (2 ^ n) → R` with little-endian indexing, the equality weight
  at `p : Fin n → S` has entry `eqTilde (bits j) p` at `j`. Its inner product with `v` through `φ`
  is `MvPolynomial.eval₂ φ p (MLE' v)`, the evaluation of the extension of `v` mapped along `φ`.

## Main statements

* `CompPoly.CMlPolynomialEval.evalMle_lagrangeBasis`: the extension of the equality weight at `p`
  is the product kernel at `p`.
* `CompPoly.CMlPolynomialEval.sum_lagrangeBasis_mul_map_eq_eval₂Mle`: pairing the equality weight
  at `p` with a table through `φ` evaluates the table's extension at `p` through `φ`.
* `MvPolynomial.map_MLE`, `MvPolynomial.map_MLE'`: mapping the coefficients of a multilinear
  extension along `φ` gives the extension of the mapped table.
* `MvPolynomial.sum_eqTilde_mul_map_eq_eval₂_MLE'`: the same pairing identity for integer-indexed
  tables and ArkLib's `MLE'`.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* leanVM, `formal/lean_vm/LeanVM/Protocol/ToArkLib/InnerProduct.lean` at commit `273ee9794`, the
  source of the CompPoly identities.
-/

@[expose] public section

variable {R S : Type*} [CommRing R] [CommRing S]

namespace CompPoly.CMlPolynomialEval

variable {n : ℕ}

/-- The multilinear extension of the equality weight `lagrangeBasis p` is the product kernel: at
`r` it is `∏ k, (p[k] * r[k] + (1 - p[k]) * (1 - r[k]))`. -/
theorem evalMle_lagrangeBasis (p r : Vector S n) :
    evalMle (lagrangeBasis p) r = ∏ k : Fin n, (p[k] * r[k] + (1 - p[k]) * (1 - r[k])) := by
  rw [eval_mle_eq_eval]
  exact eqTilde_eq_prod p r

/-- **Pairing with the equality weight.** The inner product `∑ i, (lagrangeBasis p)[i] * φ t[i]`
of the equality weight at `p : Vector S n` with a table `t` over `R`, read through `φ : R →+* S`,
is the multilinear extension of `t` evaluated at `p` through `φ`. -/
theorem sum_lagrangeBasis_mul_map_eq_eval₂Mle (φ : R →+* S) (p : Vector S n)
    (t : CMlPolynomialEval R n) :
    ∑ i : Fin (2 ^ n), (lagrangeBasis p)[i] * φ t[i] = eval₂Mle t φ p := by
  rw [eval₂Mle, eval_mle_eq_eval, eval, Vector.dotProduct_eq_root_dotProduct]
  simp only [dotProduct, CMlPolynomialEval.map, Fin.getElem_fin, Vector.getElem_map,
    Vector.get_eq_getElem]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end CompPoly.CMlPolynomialEval

namespace MvPolynomial

/-- Mapping the coefficients of the multilinear extension of a table along `φ` gives the
multilinear extension of the table mapped along `φ`. -/
theorem map_MLE {σ : Type*} [Fintype σ] [DecidableEq σ] (φ : R →+* S)
    (evals : (σ → Fin 2) → R) : map φ (MLE evals) = MLE (φ ∘ evals) := by
  simp [MLE_expanded, map_sum, map_prod]

/-- Mapping the coefficients of the multilinear extension of an integer-indexed table along `φ`
gives the multilinear extension of the table mapped along `φ`. -/
theorem map_MLE' {n : ℕ} (φ : R →+* S) (v : Fin (2 ^ n) → R) :
    map φ (MLE' v) = MLE' (φ ∘ v) := by
  exact map_MLE φ (v ∘ finFunctionFinEquiv)

/-- **Pairing with the equality weight, integer-indexed tables.** The equality weight at
`p : Fin n → S` has entry `eqTilde (bits j) p` at `j`, where `bits j` lists the bits of `j` lowest
first. Its inner product with a table `v` over `R`, read through `φ : R →+* S`, is the multilinear
extension of `v` evaluated at `p` through `φ`. -/
theorem sum_eqTilde_mul_map_eq_eval₂_MLE' {n : ℕ} (φ : R →+* S) (v : Fin (2 ^ n) → R)
    (p : Fin n → S) :
    ∑ j : Fin (2 ^ n), eqTilde (finFunctionFinEquiv.symm j : Fin n → S) p * φ (v j) =
      eval₂ φ p (MLE' v) := by
  rw [eval₂_eq_eval_map, map_MLE', MLE'_eval]
  rfl

end MvPolynomial
