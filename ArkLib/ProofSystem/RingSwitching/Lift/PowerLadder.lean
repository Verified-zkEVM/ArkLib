/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Data.MvPolynomial.Multilinear

/-!
# One power ladder for multilinear weights of different widths

The multilinear extension of the table $i ↦ α^i$ factors over the bits of $i$, starting
with the least significant bit. A block of width $2^n$ uses the first $n$ entries of
one shared ladder. See [DBKVBGLZT26], equation (25) and Lemma 7.1(3), and
[the paper page](../../../../docs/kb/papers/DBKVBGLZT26.md).

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
  Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial
  Commitment Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

open MvPolynomial

namespace RingSwitching.Lift

variable {R : Type*} [CommRing R] {n N : ℕ}

/-- Squaring the power for one bit gives the power for the next bit. -/
theorem pow_two_pow_succ (α : R) (j : ℕ) :
    α ^ (2 ^ (j + 1) : ℕ) = (α ^ (2 ^ j : ℕ)) ^ 2 := by
  rw [pow_succ, pow_mul]

/-- The first `n` entries of a ladder of binary powers suffice to evaluate the multilinear
extension of the first `2 ^ n` consecutive powers at any point. -/
theorem eval_MLE'_pow_eq_prod (α : R) (ladder : Fin N → R)
    (hladder : ∀ j, ladder j = α ^ (2 ^ j.val : ℕ)) (h : n ≤ N) (y : Fin n → R) :
    eval y (MLE' (fun i : Fin (2 ^ n) ↦ α ^ i.val)) =
      ∏ i : Fin n, (1 + y i * (ladder (Fin.castLE h i) - 1)) := by
  rw [MLE', MLE_eval]
  let factor (i : Fin n) (b : Fin 2) :=
    ((b : R) * y i + (1 - (b : R)) * (1 - y i)) * α ^ (b.val * 2 ^ i.val)
  refine Eq.trans ?_ ((Fintype.prod_sum factor).symm.trans ?_)
  · apply Finset.sum_congr rfl
    intro b _
    rw [Function.comp_apply, finFunctionFinEquiv_apply, eqTilde_eq_prod,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  · apply Finset.prod_congr rfl
    intro i _
    rw [Fin.sum_univ_two, hladder]
    simp [factor]
    ring

end RingSwitching.Lift
