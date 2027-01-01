/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.ProofSystem.RingSwitching.Residue.Kernel

/-!
# Computing residue kernels by recurrence

For $d = 2^α$, `kernelTable` computes the weights of the reduced shifts of a multiplier
modulo $X^d + 1$ in order of increasing shift [DBKVBGLZT26, Appendix C.1, Lemma C.1,
(262) and (263)]. Horner evaluation gives the first weight. Each subsequent shift wraps
one coefficient, starting with the coefficient of $X^{d-1}$. The recurrence uses no
division and applies even when $a^d + 1 = 0$.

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

/-- The unshifted weight evaluates the representative of `A` at `a`. -/
theorem kernel_zero (A : Rq Φ) :
    kernel φ a A 0 = evalAt φ a A.val.toPoly := by
  have h : Xpow Φ 0 = 1 := by simpa using Xpow_mul Φ 1 0
  rw [kernel, Fin.val_zero, h, mul_one]

/-- The next shift wraps exactly the coefficient at index `2 ^ α - 1 - j`. -/
theorem kernel_succ (A : Rq Φ) {j : ℕ} (hj : j + 1 < 2 ^ α) :
    kernel φ a A ⟨j + 1, hj⟩ = a * kernel φ a A ⟨j, by omega⟩ -
      (a ^ (2 ^ α) + 1) * φ (A.val.coeff (2 ^ α - 1 - j)) := by
  symm
  rw [sub_eq_iff_comm, kernel, kernel, mul_comm A, mul_comm A,
    evalAt_val_mul_eq_sum_kernel, evalAt_val_mul_eq_sum_kernel, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  simp only [kernel_Xpow φ a (α := α) ⟨j, by omega⟩,
    kernel_Xpow φ a (α := α) ⟨j + 1, hj⟩, add_right_comm j 1]
  let wrapped : Fin (2 ^ α) := ⟨2 ^ α - 1 - j, by omega⟩
  rw [Finset.sum_eq_single_of_mem wrapped (Finset.mem_univ _)]
  · have hw : j + wrapped.val + 1 = 2 ^ α := by dsimp [wrapped]; omega
    rw [ite_eq_left (by omega), ite_eq_right (by omega), hw, Nat.sub_self, pow_zero,
      mul_left_comm a, ← pow_succ', hw, ← mul_sub, sub_neg_eq_add, mul_comm]
  · intro s _ hne
    have hs : s.val ≠ 2 ^ α - 1 - j := fun h => hne (Fin.ext h)
    rw [mul_left_comm a, sub_eq_zero]
    by_cases h : j + s.val < 2 ^ α
    · rw [ite_eq_left h, ite_eq_left (by omega), pow_succ']
    · rw [ite_eq_right h, ite_eq_right (by omega), mul_neg,
        show j + s.val + 1 - 2 ^ α = j + s.val - 2 ^ α + 1 by omega, pow_succ']

/-- All `2 ^ α` weights in order of increasing shift, starting with the Horner value of `A`. -/
def kernelTable (A : Rq Φ) : List F :=
  let d := 2 ^ α
  let factor := a ^ d + 1
  let coeffs := List.ofFn fun j : Fin (d - 1) => φ (A.val.coeff (d - 1 - j.val))
  coeffs.scanl (fun k c => a * k - factor * c) (A.val.eval₂Horner φ a)

omit [DecidableEq R] in
/-- There is one weight for every coefficient of a reduced witness. -/
@[simp] theorem length_kernelTable (A : Rq Φ) :
    (kernelTable φ a A).length = 2 ^ α := by
  simp [kernelTable, Nat.sub_add_cancel Nat.one_le_two_pow]

/-- At position `j` the table evaluates the reduced product of `A` and `X^j`. -/
theorem getElem_kernelTable (A : Rq Φ) (j : Fin (2 ^ α)) :
    (kernelTable φ a A)[j.val]'(by simp) = kernel φ a A j := by
  obtain ⟨j, h⟩ := j
  simp only [kernelTable, List.getElem_scanl]
  induction j with
  | zero =>
    rw [List.take_zero, List.foldl_nil, CPolynomial.eval₂_horner_eq_eval₂,
      CPolynomial.eval₂_toPoly]
    exact (kernel_zero φ a A).symm
  | succ j ih =>
    rw [List.take_succ_eq_append_getElem (by rw [List.length_ofFn]; omega),
      List.foldl_append, List.foldl_cons, List.foldl_nil, List.getElem_ofFn,
      ih (by omega), kernel_succ φ a A h]

/-- The complete table agrees with the kernel, including the order of the weights. -/
theorem kernelTable_eq_ofFn (A : Rq Φ) :
    kernelTable φ a A = List.ofFn (kernel φ a A) := by
  apply List.ext_getElem (by simp)
  intro j _ h
  rw [List.getElem_ofFn]
  exact getElem_kernelTable φ a A ⟨j, by simpa using h⟩

omit [DecidableEq R] in
/-- The dot product of the witness coefficients and the table evaluates the reduced product. -/
theorem evalAt_mul_eq_sum_zipWith_kernelTable (A W : Rq Φ) :
    evalAt φ a (A * W).val.toPoly =
      (List.zipWith (· * ·) (List.ofFn fun j : Fin (2 ^ α) => φ (W.val.coeff j))
        (kernelTable φ a A)).sum := by
  classical
  rw [evalAt_val_mul_eq_sum_kernel, ← List.sum_ofFn, kernelTable_eq_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro j _ _
  rw [List.getElem_zipWith, List.getElem_ofFn, List.getElem_ofFn, List.getElem_ofFn]

end RingSwitching.Residue
