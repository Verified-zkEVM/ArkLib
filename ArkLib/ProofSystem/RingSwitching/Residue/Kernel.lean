/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Data.Lattices.CyclotomicRing.Subfield.Basis
public import ArkLib.ProofSystem.RingSwitching.Transport.Eval

/-!
# Residue kernels for negacyclic products

The transpose-convolution identity [DBKVBGLZT26, §7.3, Lemma 7.3, (117)–(120)] expresses
the evaluation of a reduced product as a weighted sum of witness coefficients. The evaluation
target can be any commutative ring `F` with a coefficient map `φ : R →+* F`. Reducing before
evaluation makes the identity valid at every point of `F`.

`kernel` gives the weight in (117) of each witness coefficient. It uses
`CPolynomial.toPoly`, the noncomputable map to Mathlib polynomials.
In `Residue.Recurrence`, `kernelTable` computes the same weights directly from the
coefficients. The theorem `kernelTable_eq_ofFn` proves agreement.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M., Liu, F.,
  Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial Commitment
  Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

open ArkLib.Lattices.CyclotomicModulus CompPoly

namespace RingSwitching.Residue

variable {R F : Type*} [Field R] [BEq R] [LawfulBEq R] [DecidableEq R] [CommRing F]
  {α : ℕ} (φ : R →+* F) (a : F)

local notation "Φ" => powTwoCyclotomic (R := R) α

/-- The residue kernel gives the weight of the `j`-th witness coefficient. Reduce `A * X^j`
modulo `X^(2^α) + 1`, map the coefficients by `φ`, and evaluate at `a`. -/
noncomputable def kernel (A : Rq Φ) (j : Fin (2 ^ α)) : F :=
  evalAt φ a (A * Xpow Φ j).val.toPoly

private noncomputable def representative : Rq Φ →+ Polynomial R where
  toFun x := x.val.toPoly
  map_zero' := by rw [Rq.zero_val, CPolynomial.toPoly_zero]
  map_add' x y := by rw [Rq.add_val, CPolynomial.toPoly_add]

omit [DecidableEq R] in
private theorem evalAt_const_mul (c : R) (x : Rq Φ) :
    evalAt φ a (Rq.constRq Φ c * x).val.toPoly = φ c * evalAt φ a x.val.toPoly := by
  have hd : 0 < (Φ).φ.natDegree := by rw [powTwoCyclotomic_natDegree]; positivity
  have h : (Rq.constRq Φ c * x).val.toPoly = Polynomial.C c * x.val.toPoly := by
    ext k
    rw [Polynomial.coeff_C_mul, ← CPolynomial.coeff_toPoly, ← CPolynomial.coeff_toPoly,
      Rq.constRq_mul_coeff _ hd]
  rw [h, map_mul]
  simp [evalAt_apply]

/-- Each coefficient of `W` contributes its value times the corresponding residue kernel. -/
theorem evalAt_val_mul_eq_sum_kernel (A W : Rq Φ) :
    evalAt φ a (A * W).val.toPoly = ∑ j : Fin (2 ^ α), φ (W.val.coeff j) * kernel φ a A j := by
  change evalAt φ a (representative (A * W)) = _
  conv_lhs => rw [Rq.eq_sum_constRq_coeff_mul_Xpow W, Finset.mul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm]
  exact evalAt_const_mul φ a _ _

/-- Sum the kernel weights times the witness coefficients over all occurrences, then subtract
the target evaluation. The result is the evaluation of the ring residual. -/
theorem evalAt_sum_mul_sub {ι : Type*} [Fintype ι] (A W : ι → Rq Φ) (Y : Rq Φ) :
    evalAt φ a ((∑ c, A c * W c) - Y).val.toPoly =
      (∑ c, ∑ j : Fin (2 ^ α), kernel φ a (A c) j * φ ((W c).val.coeff j)) -
        evalAt φ a Y.val.toPoly := by
  change evalAt φ a (representative ((∑ c, A c * W c) - Y)) = _
  rw [map_sub, map_sub, map_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  exact (evalAt_val_mul_eq_sum_kernel φ a (A c) (W c)).trans
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

/-- Evaluating a monomial below the modulus degree gives the ordinary power. -/
theorem evalAt_Xpow {i : ℕ} (hi : i < 2 ^ α) :
    evalAt φ a (Xpow Φ i).val.toPoly = a ^ i := by
  have h : (Xpow Φ i).val.toPoly = Polynomial.X ^ i := by
    ext k
    rw [← CPolynomial.coeff_toPoly, Xpow_coeff_of_lt α hi, Polynomial.coeff_X_pow]
  rw [h, evalAt_apply]
  simp

/-- Shifting a basis element past the modulus degree wraps the exponent and negates the
result. The two exponents are small enough that a second wrap is impossible. -/
theorem kernel_Xpow (s j : Fin (2 ^ α)) :
    kernel φ a (Xpow Φ s) j =
      if s.val + j.val < 2 ^ α then a ^ (s.val + j.val)
      else -(a ^ (s.val + j.val - 2 ^ α)) := by
  rw [kernel, ← Xpow_add]
  split
  · exact evalAt_Xpow φ a ‹_›
  · have h : s.val + j.val - 2 ^ α < 2 ^ α := by omega
    have hw : Xpow Φ (s.val + j.val) = -Xpow Φ (s.val + j.val - 2 ^ α) := by
      conv_lhs => rw [← Nat.add_sub_of_le (show 2 ^ α ≤ s.val + j.val by omega)]
      rw [Xpow_add, Xpow_natDegree, neg_one_mul]
    rw [hw, Rq.neg_val, CPolynomial.toPoly_neg, map_neg, evalAt_Xpow φ a h]

/-- The kernel sums the terms below the modulus degree and subtracts the wrapped terms. -/
theorem kernel_eq_sum_sub_sum (A : Rq Φ) (j : Fin (2 ^ α)) :
    kernel φ a A j =
      (∑ s : Fin (2 ^ α) with s.val + j.val < 2 ^ α,
        φ (A.val.coeff s) * a ^ (s.val + j.val)) -
      ∑ s : Fin (2 ^ α) with 2 ^ α ≤ s.val + j.val,
        φ (A.val.coeff s) * a ^ (s.val + j.val - 2 ^ α) := by
  rw [kernel, mul_comm, evalAt_val_mul_eq_sum_kernel, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [show kernel φ a (Xpow Φ j) s = kernel φ a (Xpow Φ s) j by
    unfold kernel
    rw [mul_comm], kernel_Xpow]
  by_cases h : s.val + j.val < 2 ^ α
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.le_of_not_lt h]

end RingSwitching.Residue
