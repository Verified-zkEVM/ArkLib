/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import CompPoly.Univariate.ToPoly.Impl
public import CompPoly.Univariate.ToPoly.Degree
public import CompPoly.Data.MvPolynomial.Notation

/-!
# Computable Sumcheck round messages

The actual message is a canonical coefficient array with a degree proof. Runtime queries use
Horner evaluation. The runtime can produce both representations: it reconstructs the Mathlib
polynomial from the explicit coefficient support.

A message of degree at most `deg` is determined by its `deg + 1` coefficients
(`Message.ext_coeff`). `Message.ofFn` builds the message with given coefficients, and
`Message.monomial j` is the message `X ^ j`. Both are computable. Evaluation is the sum of the
coefficients against the powers of the point (`evaluate_eq_sum_coeff`).

## Main definitions

* `Sumcheck.Impl.Representation.Message`: a computable univariate polynomial of degree at most
  `deg`.
* `Sumcheck.Impl.Representation.evaluate`: evaluation of a message by Horner's algorithm.
* `Sumcheck.Impl.Representation.toMessage`: the Mathlib polynomial of a message.
* `Sumcheck.Impl.Representation.Message.ofFn`: the message with the coefficients `c 0, …, c deg`.
* `Sumcheck.Impl.Representation.Message.monomial`: the message `X ^ j`, for `j ≤ deg`.

## Main results

* `Sumcheck.Impl.Representation.evaluate_eq`: Horner evaluation agrees with Mathlib's evaluation.
* `Sumcheck.Impl.Representation.Message.ext_coeff`: messages with the same coefficients up to
  `X ^ deg` are equal.
* `Sumcheck.Impl.Representation.evaluate_eq_sum_coeff`: `g(x) = ∑ j, c_j * x ^ j` over `j ≤ deg`.
* `Sumcheck.Impl.Representation.Message.val_ofFn_coeff`: a polynomial of degree at most `deg` is
  the message of its first `deg + 1` coefficients.
-/

@[expose] public section

namespace Sumcheck.Impl.Representation

variable (R : Type) [CommSemiring R] (deg : ℕ)

/-- A bounded computable univariate polynomial, including the zero polynomial. -/
abbrev Message := {p : CompPoly.CPolynomial R // p.degree ≤ (deg : WithBot ℕ)}

/-- Evaluation of the actual coefficient array by Horner's algorithm. -/
def evaluate (q : Message R deg) (x : R) : R := q.val.evalHorner x

variable [BEq R] [LawfulBEq R]

/-- Convert the coefficient array to the degree-bounded mathematical message. -/
def toMessage (q : Message R deg) : Polynomial.degreeLE R deg :=
  let p : Polynomial R := .ofCoeff {
    support := q.val.support
    toFun := q.val.coeff
    mem_support_toFun := CompPoly.CPolynomial.mem_support_iff q.val }
  have hp : p = q.val.toPoly := by
    ext i
    exact CompPoly.CPolynomial.coeff_toPoly q.val i
  ⟨p, by
    rw [hp]
    apply Polynomial.mem_degreeLE.mpr
    rw [← CompPoly.CPolynomial.degree_toPoly]
    exact q.property⟩

/-- Conversion preserves the coefficient-array interpretation. -/
theorem toMessage_val (q : Message R deg) : (toMessage R deg q).val = q.val.toPoly := by
  ext i
  exact CompPoly.CPolynomial.coeff_toPoly q.val i

/-- The runtime answer is exactly the answer of the mathematical interpretation. -/
theorem evaluate_eq (q : Message R deg) (x : R) :
    evaluate R deg q x = (toMessage R deg q).val.eval x := by
  rw [toMessage_val]
  exact (CompPoly.CPolynomial.eval_horner_eq_eval x q.val).trans
    (CompPoly.CPolynomial.eval_toPoly x q.val)

/-! ### Messages from coefficients -/

variable {R deg}

/-- **The message with coefficients `c`**: the polynomial `∑ j, c j * X ^ j` over `j ≤ deg`. It
is `CompPoly.CPolynomial.ofFn c`, which drops trailing zero coefficients, together with its degree
bound. -/
def Message.ofFn (c : Fin (deg + 1) → R) : Message R deg :=
  ⟨CompPoly.CPolynomial.ofFn c, by
    rw [CompPoly.CPolynomial.degree_le_iff_coeff_zero]
    intro k hk
    have : deg < k := by exact_mod_cast hk
    rw [CompPoly.CPolynomial.coeff_ofFn, dite_eq_right (by omega)]⟩

/-- The coefficient of `X ^ i` in `Message.ofFn c` is `c i` for `i ≤ deg`, and `0` above. -/
theorem Message.coeff_ofFn (c : Fin (deg + 1) → R) (i : ℕ) :
    (Message.ofFn c).val.coeff i = if h : i < deg + 1 then c ⟨i, h⟩ else 0 :=
  CompPoly.CPolynomial.coeff_ofFn c i

/-- The coefficient of `X ^ j` in `Message.ofFn c`, for `j ≤ deg`, is `c j`. -/
@[simp]
theorem Message.coeff_ofFn_fin (c : Fin (deg + 1) → R) (j : Fin (deg + 1)) :
    (Message.ofFn c).val.coeff j = c j := by
  rw [Message.coeff_ofFn, dite_eq_left j.isLt]

/-- A message has no coefficient above `X ^ deg`. -/
theorem Message.coeff_eq_zero_of_lt (g : Message R deg) {i : ℕ} (hi : deg < i) :
    g.val.coeff i = 0 :=
  (CompPoly.CPolynomial.degree_le_iff_coeff_zero g.val deg).mp g.property i (by exact_mod_cast hi)

/-- **Two messages are equal when they have the same coefficient of `X ^ j` for every
`j ≤ deg`.** Both have no coefficients above `X ^ deg` (`Message.coeff_eq_zero_of_lt`). -/
theorem Message.ext_coeff {g h : Message R deg}
    (hc : ∀ j : Fin (deg + 1), g.val.coeff j = h.val.coeff j) : g = h := by
  refine Subtype.ext (CompPoly.CPolynomial.eq_iff_coeff.mpr fun i => ?_)
  by_cases hi : i < deg + 1
  · exact hc ⟨i, hi⟩
  · rw [g.coeff_eq_zero_of_lt (by omega), h.coeff_eq_zero_of_lt (by omega)]

/-- **A message is the message of its coefficients.** -/
@[simp]
theorem Message.ofFn_coeff (g : Message R deg) : Message.ofFn (fun j => g.val.coeff j) = g :=
  Message.ext_coeff fun j => Message.coeff_ofFn_fin _ j

/-- **A polynomial of degree at most `deg` is the message of its coefficients** of
`X ^ 0, …, X ^ deg`: `Message.ofFn` drops no coefficient of it. -/
theorem Message.val_ofFn_coeff (p : CompPoly.CPolynomial R) (hp : p.degree ≤ deg) :
    (Message.ofFn fun j : Fin (deg + 1) => p.coeff j).val = p := by
  refine CompPoly.CPolynomial.eq_iff_coeff.mpr fun i => ?_
  rw [Message.coeff_ofFn]
  split_ifs with h
  · rfl
  · exact ((CompPoly.CPolynomial.degree_le_iff_coeff_zero p deg).mp hp i
      (by exact_mod_cast (by omega : deg < i))).symm

/-- **The monomial `X ^ j`**, for `j ≤ deg`, as a message: the message with coefficient `1` at
`X ^ j` and coefficient `0` elsewhere. -/
def Message.monomial (j : Fin (deg + 1)) : Message R deg :=
  Message.ofFn (Pi.single j 1)

/-- The coefficient of `X ^ k` in the monomial `X ^ j` is `1` when `k = j` and `0` otherwise. -/
@[simp]
theorem Message.coeff_monomial (j k : Fin (deg + 1)) :
    (Message.monomial j : Message R deg).val.coeff k = Pi.single (M := fun _ => R) j 1 k :=
  Message.coeff_ofFn_fin _ k

/-- **Evaluation from the coefficients.** A message `g` of degree at most `deg` takes the value
`∑ j, c_j * x ^ j` at `x`, where `c_j` is its coefficient of `X ^ j` and `j` runs over
`0, …, deg`. -/
theorem evaluate_eq_sum_coeff (g : Message R deg) (x : R) :
    evaluate R deg g x = ∑ j : Fin (deg + 1), g.val.coeff j * x ^ (j : ℕ) := by
  have hdeg : (g.val.toPoly).natDegree < deg + 1 := by
    have h : (g.val.toPoly).degree ≤ deg := by
      rw [← CompPoly.CPolynomial.degree_toPoly]
      exact g.property
    exact Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le h)
  rw [evaluate_eq, toMessage_val, Polynomial.eval_eq_sum_range' hdeg,
    ← Fin.sum_univ_eq_sum_range (fun j => (g.val.toPoly).coeff j * x ^ j)]
  simp only [← CompPoly.CPolynomial.coeff_toPoly]

/-- **Evaluation of `Message.ofFn c`** at `x` is `∑ j, c j * x ^ j`. -/
theorem evaluate_ofFn (c : Fin (deg + 1) → R) (x : R) :
    evaluate R deg (Message.ofFn c) x = ∑ j, c j * x ^ (j : ℕ) := by
  simp only [evaluate_eq_sum_coeff, Message.coeff_ofFn_fin]

/-- **The monomial `X ^ j` takes the value `x ^ j` at `x`.** -/
theorem evaluate_monomial (j : Fin (deg + 1)) (x : R) :
    evaluate R deg (Message.monomial j) x = x ^ (j : ℕ) := by
  rw [Message.monomial, evaluate_ofFn]
  simp [Pi.single_apply]

/-- **Evaluation of a message is evaluation of its Mathlib polynomial**: `g(x)` is
`g.val.toPoly.eval x`. -/
theorem evaluate_eq_eval_toPoly (g : Message R deg) (x : R) :
    evaluate R deg g x = g.val.toPoly.eval x := by
  rw [evaluate_eq, toMessage_val]

end Sumcheck.Impl.Representation
