/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Polynomial

/-! # ZOOK: the sumcheck transcript of the mask polynomial, on columns

The algebra behind Lemma 6.2 of [CFW26]. The mask polynomial is
`U = ∑ᵤ mᵤ · ∑ₑ ŝᵤₑ · powₑ` with `ŝᵤₑ = ∑ᵢ σᵢᵤₑ · Xᵢ₊₁ ⋯ Xₖ`. Its sumcheck transcript depends on
the mask `σ` only through the columns `A e i = ∑ᵤ mᵤ · σᵢᵤₑ` in `M`, and this file works with the
columns.

Fixing the first variable of `∑ᵢ aᵢ · Xᵢ₊₁ ⋯ Xₖ` to `x` gives a polynomial of the same form in one
variable fewer, with coefficients `(a₁ + a₀ · x, a₂, …)`. All definitions are recursions on the
number of variables along this step. The number of exponents is `d + 1`, so that `dₛ = d + 2`:
row `0` is the exponent `0`, with `pow₀ = 1`, and row `e + 1` is the exponent `e + 1`. The weights
`g e` are the sums of the `(e + 1)`-th powers of the variables that are already fixed.

## Main statements

* `eval_maskRoundPoly`, `maskTotal_succ`: the round polynomial at `x` is the total after fixing
  the variable to `x`, and its values at `0` and `1` add up to the total.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open scoped RightActions

section Eval

variable {R M : Type} [Semiring R] [AddCommMonoid M] [Module Rᵐᵒᵖ M] {n : ℕ}

theorem UniPoly.eval_cons (a : M) (q : UniPoly M n) (x : R) :
    UniPoly.eval (Fin.cons a q : UniPoly M (n + 1)) x = a + UniPoly.eval q x <• x := by
  simp [UniPoly.eval, Fin.sum_univ_succ, Finset.smul_sum, pow_succ', smul_smul]

theorem UniPoly.eval_snoc_zero (q : UniPoly M n) (x : R) :
    UniPoly.eval (Fin.snoc q 0 : UniPoly M (n + 1)) x = UniPoly.eval q x := by
  simp [UniPoly.eval, Fin.sum_univ_castSucc]

end Eval

variable {R M : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] {d k : ℕ}

/-- The sum over the hypercube of `∑ᵢ aᵢ · Xᵢ₊₁ ⋯ Xₖ`, which is `∑ᵢ 2ⁱ · aᵢ`. -/
def maskSum : (k : ℕ) → (Fin (k + 1) → M) → M
  | 0, a => a 0
  | k + 1, a => 2 • maskSum k (Fin.tail a) + a 0

/-- The sum over the hypercube of `|b| · ∑ᵢ aᵢ · bᵢ₊₁ ⋯ bₖ`, where `|b|` is the weight of `b`. -/
def maskWeightSum : (k : ℕ) → (Fin (k + 1) → M) → M
  | 0, _ => 0
  | k + 1, a => 2 • maskWeightSum k (Fin.tail a) + maskSum k (Fin.tail a) + (k + 1) • a 0

theorem maskSum_add : ∀ (k : ℕ) (a a' : Fin (k + 1) → M),
    maskSum k (a + a') = maskSum k a + maskSum k a'
  | 0, _, _ => rfl
  | k + 1, a, a' => by
    have h : Fin.tail (a + a') = Fin.tail a + Fin.tail a' := rfl
    simp only [maskSum, h, maskSum_add k, Pi.add_apply, smul_add]
    abel

theorem maskWeightSum_add : ∀ (k : ℕ) (a a' : Fin (k + 1) → M),
    maskWeightSum k (a + a') = maskWeightSum k a + maskWeightSum k a'
  | 0, _, _ => (add_zero _).symm
  | k + 1, a, a' => by
    have h : Fin.tail (a + a') = Fin.tail a + Fin.tail a' := rfl
    simp only [maskWeightSum, h, maskWeightSum_add k, maskSum_add, Pi.add_apply, smul_add]
    abel

theorem maskSum_zero : ∀ k : ℕ, maskSum k (0 : Fin (k + 1) → M) = 0
  | 0 => rfl
  | k + 1 => by
    have h : Fin.tail (0 : Fin (k + 2) → M) = 0 := rfl
    simp [maskSum, h, maskSum_zero k]

theorem maskWeightSum_zero : ∀ k : ℕ, maskWeightSum k (0 : Fin (k + 1) → M) = 0
  | 0 => rfl
  | k + 1 => by
    have h : Fin.tail (0 : Fin (k + 2) → M) = 0 := rfl
    simp [maskWeightSum, h, maskWeightSum_zero k, maskSum_zero]

theorem maskSum_single : ∀ (k : ℕ) (c : M), maskSum k (Pi.single 0 c : Fin (k + 1) → M) = c
  | 0, _ => by simp [maskSum]
  | k + 1, c => by
    have h : Fin.tail (Pi.single 0 c : Fin (k + 2) → M) = 0 := by
      funext i
      simp [Fin.tail, Fin.succ_ne_zero]
    simp [maskSum, h, maskSum_zero]

theorem maskWeightSum_single : ∀ (k : ℕ) (c : M),
    maskWeightSum k (Pi.single 0 c : Fin (k + 1) → M) = k • c
  | 0, _ => by simp [maskWeightSum]
  | k + 1, c => by
    have h : Fin.tail (Pi.single 0 c : Fin (k + 2) → M) = 0 := by
      funext i
      simp [Fin.tail, Fin.succ_ne_zero]
    simp [maskWeightSum, h, maskSum_zero, maskWeightSum_zero]

/-- The columns after the first variable is fixed to `x`. -/
def fixCols (A : Fin (d + 1) → Fin (k + 2) → M) (x : R) : Fin (d + 1) → Fin (k + 1) → M :=
  fun e ↦ Fin.tail (A e) + (Pi.single 0 (A e 0 <• x) : Fin (k + 1) → M)

/-- The weights after a variable is fixed to `x`. -/
def nextWeights (g : Fin d → R) (x : R) : Fin d → R :=
  fun e ↦ g e + x ^ (e.val + 1)

/-- The sum of the mask polynomial over the hypercube, from its columns. -/
def maskTotal (k : ℕ) (A : Fin (d + 1) → Fin (k + 1) → M) (g : Fin d → R) : M :=
  maskSum k (A 0) + ∑ e : Fin d, (maskSum k (A e.succ) <• g e + maskWeightSum k (A e.succ))

/-- The first round polynomial of the mask polynomial, from its columns. -/
def maskRoundPoly (k : ℕ) (A : Fin (d + 1) → Fin (k + 2) → M) (g : Fin d → R) :
    UniPoly M (d + 2) :=
  Fin.cons
    (maskSum k (Fin.tail (A 0)) + ∑ e : Fin d,
      (maskSum k (Fin.tail (A e.succ)) <• g e + maskWeightSum k (Fin.tail (A e.succ))))
    (Fin.cons (A 0 0 + ∑ e : Fin d, (A e.succ 0 <• g e + k • A e.succ 0))
        (fun e : Fin d ↦ A e.succ 0) +
      Fin.snoc (fun e : Fin d ↦ maskSum k (Fin.tail (A e.succ))) 0)

/-- The round polynomial at a central `x` is the total after the first variable is fixed to
`x`. -/
theorem eval_maskRoundPoly (A : Fin (d + 1) → Fin (k + 2) → M) (g : Fin d → R) (x : R)
    (h_x : ∀ y, Commute x y) :
    UniPoly.eval (maskRoundPoly k A g) x = maskTotal k (fixCols A x) (nextWeights g x) := by
  have h_comm (c : M) (e : Fin d) : c <• x <• g e = c <• g e <• x := by
    rw [smul_smul, smul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, (h_x (g e)).eq]
  simp only [maskRoundPoly, UniPoly.eval_cons, UniPoly.eval_add, UniPoly.eval_snoc_zero,
    maskTotal, fixCols, maskSum_add, maskWeightSum_add, maskSum_single, maskWeightSum_single,
    nextWeights]
  have h_pow (c : M) (e : ℕ) : c <• x ^ e <• x = c <• x ^ (e + 1) := by
    rw [smul_smul, ← MulOpposite.op_mul, ← pow_succ]
  have h_pow' (c : M) (e : ℕ) : c <• x <• x ^ (e + 1) = c <• x ^ (e + 1 + 1) := by
    rw [smul_smul, ← MulOpposite.op_mul, ← pow_succ']
  have h_nsmul (c : M) : k • (c <• x) = (k • c) <• x := (smul_comm _ _ _).symm
  simp only [UniPoly.eval, smul_add, Finset.smul_sum, MulOpposite.op_add, add_smul,
    Finset.sum_add_distrib, h_comm, h_pow', h_pow, h_nsmul]
  abel

/-- The total is the sum of the totals after the first variable is fixed to `0` and to `1`. -/
theorem maskTotal_succ (A : Fin (d + 1) → Fin (k + 2) → M) (g : Fin d → R) :
    maskTotal (k + 1) A g =
      maskTotal k (fixCols A (0 : R)) (nextWeights g 0) +
        maskTotal k (fixCols A (1 : R)) (nextWeights g 1) := by
  unfold maskTotal
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  congr 1
  · simp only [maskSum, fixCols, maskSum_add, maskSum_single, MulOpposite.op_zero, zero_smul,
      MulOpposite.op_one, one_smul, add_zero]
    abel
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [maskSum, maskWeightSum, fixCols, maskSum_add, maskWeightSum_add, maskSum_single,
      maskWeightSum_single, nextWeights, MulOpposite.op_zero, zero_smul, MulOpposite.op_one,
      one_smul, add_zero, smul_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, one_pow, MulOpposite.op_add, add_smul, smul_add]
    rw [smul_comm (MulOpposite.op (g e)) (2 : ℕ)]
    abel

end Zook




end Whir
