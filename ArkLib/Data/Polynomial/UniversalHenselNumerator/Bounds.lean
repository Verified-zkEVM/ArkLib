/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: kept only the Hensel numerator bounds, over commutative rings and domains.
Source: https://github.com/leanEthereum/leanVM at commit
273ee9794677b73d2051d8882ae478e30afbd937, file
formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerChart.lean
-/
module

public import ArkLib.Data.Polynomial.UniversalHenselNumerator
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Correctness and degree bounds for the universal Hensel numerators

Let `Rshift : A[W][U]` be a polynomial in a root increment `U` (the outer variable) with
coefficients in `A[W]`, where `W` is a parameter increment. Write `A_{a,b}` for the coefficient
of `W ^ a U ^ b` and let `s` be a designated slope, standing for the separant `A_{0,1}`.
The universal numerators `N_n = numerators Rshift s d n` follow the recurrence

`N_n = -∑_{a ≤ n, b ≤ d} A_{a,b} s ^ (2a + b - 2) [w ^ (n - a)] (∑_{1 ≤ i < n} N_i w ^ i) ^ b`.

The substitution `W = s² w`, `U = s ε(w)` clears every denominator of the implicit-function
recurrence. A root `E(W) = ∑ eᵢ Wⁱ` of `Rshift(W, E(W)) = 0` with `E(0) = 0` gives
`ε(w) = E(s² w) / s`, whose coefficients are `εᵢ = eᵢ s ^ (2i - 1)`.

This file proves two facts about the recurrence.

* Correctness: over an integral domain, if `s ≠ 0`, the outer degree of `Rshift` is at most
  `d ≥ 1`, and `ε` has zero constant term and solves `Rshift(s² w, s ε(w)) = 0`, then
  `ε_n = N_n` for every `n ≥ 1`.
* Degrees: with coefficients in `MvPolynomial σ K`, if `deg A_{a,b} + b ≤ h` for `b ≤ d` and
  `deg s ≤ h - 1`, then `deg N_n ≤ 1 + (2n - 1)(h - 1)` for every `n ≥ 1`. The subtractions
  are natural-number subtractions.

The specialized chart estimates for the affine combiner, which work with Taylor coefficients and
power series instead, are in
`ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.TaylorChart`.

## Main statements

* `Polynomial.UniversalHenselNumerator.eq_numerators_of_root`: the coefficients of a root
  without constant term are the numerators.
* `Polynomial.UniversalHenselNumerator.totalDegree_numerators_le`: the numerators have total
  degree at most `1 + (2n - 1)(h - 1)`.

## References

* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26], Lemma 3.11.
-/

@[expose] public section

namespace Polynomial.UniversalHenselNumerator

open Finset

/-! ### Coefficients of the scaled equation -/

section Coefficients

variable {K : Type*} [CommRing K]

/-- Scaling the variable by `c` scales the coefficient of `X ^ a` by `c ^ a`. -/
theorem coeff_comp_C_mul_X (p : K[X]) (c : K) (a : ℕ) :
    (p.comp (C c * X)).coeff a = c ^ a * p.coeff a := by
  sorry

/-- Two polynomials without constant term that agree below `n` have `b`-th powers that agree
below `n + b - 1`, for `b ≥ 1`. -/
theorem coeff_pow_eq_of_agree {ε π : K[X]} (hε : ε.coeff 0 = 0) (hπ : π.coeff 0 = 0) {n : ℕ}
    (hagree : ∀ i < n, ε.coeff i = π.coeff i) {b m : ℕ} (hb : 1 ≤ b) (hm : m + 1 < n + b) :
    (ε ^ b).coeff m = (π ^ b).coeff m := by
  sorry

/-- The coefficient of `w ^ n` in `Rshift(s² w, s ε(w))`, when the outer degree of `Rshift` is
at most `d`. -/
theorem coeff_eval_scaled (Rshift : K[X][X]) (s : K) {d : ℕ}
    (hd : Rshift.natDegree ≤ d) (ε : K[X]) (n : ℕ) :
    ((Rshift.map (compRingHom (C (s ^ 2) * X))).eval (C s * ε)).coeff n =
      ∑ a ∈ range (n + 1), ∑ b ∈ range (d + 1),
        (Rshift.coeff b).coeff a * s ^ (2 * a + b) * (ε ^ b).coeff (n - a) := by
  sorry

end Coefficients

/-! ### Correctness -/

section Correctness

variable {K : Type*} [CommRing K] [IsDomain K]

/-- The coefficients of a root are the numerators.

Let the slope `s` be the nonzero coefficient of `W ^ 0 U ^ 1`, and let the outer degree of
`Rshift` be at most `d ≥ 1`. If `ε` has zero constant term and `Rshift(s² w, s ε(w)) = 0`, then
the coefficient of `w ^ n` in `ε` is `numerators Rshift s d n` for every `n ≥ 1`. -/
theorem eq_numerators_of_root (Rshift : K[X][X]) (s : K) (hs : s ≠ 0)
    (h01 : (Rshift.coeff 1).coeff 0 = s) {d : ℕ} (hd : Rshift.natDegree ≤ d) (hd1 : 1 ≤ d)
    (ε : K[X]) (hε0 : ε.coeff 0 = 0)
    (hroot : (Rshift.map (compRingHom (C (s ^ 2) * X))).eval (C s * ε) = 0)
    (n : ℕ) (hn : 1 ≤ n) :
    ε.coeff n = numerators Rshift s d n := by
  sorry

end Correctness

/-! ### Degrees -/

section Degrees

variable {σ K : Type*} [CommRing K]

/-- Degrees of the coefficients of a power of a prefix without constant term.

Suppose every nonzero coefficient `πᵢ` has `1 ≤ i` and total degree at most
`1 + (2i - 1)(h - 1)`. Then a nonzero coefficient of `w ^ m` in `π ^ b` has `b ≤ m` and total
degree at most `b + (2m - b)(h - 1)`. -/
theorem totalDegree_coeff_pow_le (π : (MvPolynomial σ K)[X]) (h : ℕ)
    (hπ : ∀ i, π.coeff i ≠ 0 → 1 ≤ i ∧ (π.coeff i).totalDegree ≤ 1 + (2 * i - 1) * (h - 1))
    (b m : ℕ) (hm : (π ^ b).coeff m ≠ 0) :
    b ≤ m ∧ ((π ^ b).coeff m).totalDegree ≤ b + (2 * m - b) * (h - 1) := by
  sorry

/-- The numerators have total degree at most `1 + (2n - 1)(h - 1)`.

The hypotheses are `deg A_{a,b} + b ≤ h` for every `b ≤ d` and `deg s ≤ h - 1`, where `A_{a,b}`
is the coefficient of `W ^ a U ^ b` in `Rshift`. -/
theorem totalDegree_numerators_le (Rshift : (MvPolynomial σ K)[X][X])
    (s : MvPolynomial σ K) {d h : ℕ}
    (hA : ∀ a b, b ≤ d → ((Rshift.coeff b).coeff a).totalDegree + b ≤ h)
    (hs : s.totalDegree ≤ h - 1) (n : ℕ) (hn : 1 ≤ n) :
    (numerators Rshift s d n).totalDegree ≤ 1 + (2 * n - 1) * (h - 1) := by
  sorry

end Degrees

end Polynomial.UniversalHenselNumerator
