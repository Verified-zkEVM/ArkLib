/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Shared.Polynomial
public import CompPoly.Univariate.ToPoly

/-! # ZOOK: coefficient vectors and CompPoly polynomials

A round message of ZOOK [CFW26] is a coefficient vector `UniPoly M d`, with `M` a right module
over a ring `R` that need not be commutative. CompPoly's `CPolynomial` needs a semiring of
coefficients, so it represents these vectors when `M = R`. The right action of `R` on itself is
multiplication on the right, so `UniPoly.eval h x = ∑ᵢ hᵢ * xⁱ`.

* `CompPoly.CPolynomial.eval_ofFn`: the value of the computable polynomial with coefficient vector
  `h` is `∑ᵢ hᵢ * xⁱ`.
* `UniPoly.eval_eq_cpolynomial_eval`: the evaluation of a coefficient vector is the evaluation of
  the computable polynomial built from it.
* `UniPoly.eval_eq_polynomial_eval`: it is the evaluation of the Mathlib polynomial of that
  computable polynomial.

None of the three needs `R` to be commutative: `Polynomial.eval x p` is `∑ᵢ pᵢ * xⁱ` over every
semiring.

## Correspondence with [CFW26]

* `UniPoly.eval_eq_cpolynomial_eval`, `UniPoly.eval_eq_polynomial_eval`: the polynomials
  `M_{<d}[X]` of Section 3.2 for `M = R`, as coefficient vectors.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace CompPoly

namespace CPolynomial

variable {R : Type} [Semiring R] [BEq R] [LawfulBEq R] {d : ℕ}

/-- The value at `x` of the computable polynomial with coefficient vector `h` is `∑ᵢ hᵢ * xⁱ`. -/
theorem eval_ofFn (h : Fin d → R) (x : R) :
    (ofFn h).eval x = ∑ i : Fin d, h i * x ^ (i : ℕ) := by
  have h_sub : (ofFn h).support ⊆ Finset.range d := by
    intro i h_i
    rw [mem_support_iff, coeff_ofFn] at h_i
    by_contra h_lt
    rw [Finset.mem_range] at h_lt
    exact h_i (dite_eq_right h_lt)
  rw [eval_eq_sum_support, Finset.sum_subset h_sub (fun i _ h_i ↦ by
      rw [mem_support_iff, not_not] at h_i
      simp [h_i]),
    ← Fin.sum_univ_eq_sum_range (fun i ↦ (ofFn h).coeff i * x ^ i) d]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [coeff_ofFn, dite_eq_left i.isLt]

end CPolynomial

end CompPoly

namespace Whir

namespace Zook

open CompPoly

variable {R : Type} [Semiring R] [BEq R] [LawfulBEq R] {d : ℕ}

/-- For `M = R`, the evaluation of a coefficient vector of `R_{<d}[X]` is the evaluation of the
computable polynomial with these coefficients. The ring need not be commutative. -/
theorem UniPoly.eval_eq_cpolynomial_eval (h : UniPoly R d) (x : R) :
    UniPoly.eval h x = (CPolynomial.ofFn h).eval x := by
  rw [CPolynomial.eval_ofFn]
  simp [UniPoly.eval]

/-- For `M = R`, the evaluation of a coefficient vector of `R_{<d}[X]` is the evaluation of the
Mathlib polynomial with these coefficients. The ring need not be commutative: `Polynomial.eval x p`
is `∑ᵢ pᵢ * xⁱ`. -/
theorem UniPoly.eval_eq_polynomial_eval (h : UniPoly R d) (x : R) :
    UniPoly.eval h x = Polynomial.eval x (CPolynomial.ofFn h).toPoly := by
  rw [UniPoly.eval_eq_cpolynomial_eval, CPolynomial.eval_toPoly]

end Zook

end Whir

end
