/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Shared.Polynomial

/-! # ZOOK: the sumcheck transcript of the mask polynomial, on columns

The algebra of Lemma 6.2 of [CFW26], item 2. The mask polynomial is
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
* `consistent_maskRounds`: the transcript is consistent.
* `exists_maskRounds_eq`: every consistent transcript is the transcript of some columns.

## Correspondence with [CFW26]

* `Consistent`: the set `T_γ` of Lemma 6.2.
* `consistent_maskRounds`: Lemma 6.2.
* `exists_maskRounds_eq`: Lemma 6.2, item 2, on columns.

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

/-- The round polynomials of the mask polynomial, from its columns. After each round the first
variable is fixed to the challenge. -/
def maskRounds : (k : ℕ) → (Fin (d + 1) → Fin (k + 1) → M) → (Fin d → R) → (Fin k → R) →
    Fin k → UniPoly M (d + 2)
  | 0, _, _, _ => Fin.elim0
  | k + 1, A, g, γ => Fin.cons (maskRoundPoly k A g)
      (maskRounds k (fixCols A (γ 0)) (nextWeights g (γ 0)) (Fin.tail γ))

/-- A consistent sumcheck transcript: the values of each round polynomial at `0` and `1` add up to
the claim before the round, which is `μ` for the first round and the value of the previous round
polynomial at its challenge afterwards. -/
def Consistent {D : ℕ} : (k : ℕ) → (Fin k → R) → M → (Fin k → UniPoly M D) → Prop
  | 0, _, _, _ => True
  | k + 1, γ, μ, h => UniPoly.eval (h 0) (0 : R) + UniPoly.eval (h 0) (1 : R) = μ ∧
      Consistent k (Fin.tail γ) (UniPoly.eval (h 0) (γ 0)) (Fin.tail h)

/-- The sumcheck transcript of the mask polynomial is consistent. -/
theorem consistent_maskRounds : ∀ (k : ℕ) (A : Fin (d + 1) → Fin (k + 1) → M) (g : Fin d → R)
    (γ : Fin k → R), (∀ i y, Commute (γ i) y) →
    Consistent k γ (maskTotal k A g) (maskRounds k A g γ)
  | 0, _, _, _, _ => trivial
  | k + 1, A, g, γ, h_γ => by
    refine ⟨?_, ?_⟩
    · change UniPoly.eval (maskRoundPoly k A g) (0 : R) +
        UniPoly.eval (maskRoundPoly k A g) (1 : R) = _
      rw [eval_maskRoundPoly A g 0 (Commute.zero_left), eval_maskRoundPoly A g 1 (Commute.one_left),
        maskTotal_succ]
    · change Consistent k (Fin.tail γ) (UniPoly.eval (maskRoundPoly k A g) (γ 0))
        (maskRounds k (fixCols A (γ 0)) (nextWeights g (γ 0)) (Fin.tail γ))
      rw [eval_maskRoundPoly A g (γ 0) (h_γ 0)]
      exact consistent_maskRounds k _ _ _ fun i ↦ h_γ i.succ

theorem maskSum_sub (k : ℕ) (a a' : Fin (k + 1) → M) :
    maskSum k (a - a') = maskSum k a - maskSum k a' :=
  eq_sub_of_add_eq (by rw [← maskSum_add, sub_add_cancel])

omit [AddCommGroup M] [Module Rᵐᵒᵖ M] in
theorem snoc_zero_succ [Zero M] {n : ℕ} (v : Fin (n + 1) → M) (j : Fin (n + 1)) :
    (Fin.snoc v 0 : Fin (n + 2) → M) j.succ = (Fin.snoc (Fin.tail v) 0 : Fin (n + 1) → M) j := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
  · rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rfl

/-- The leading coefficients of the columns can be chosen so that the round polynomial has
prescribed coefficients above the linear one: the system is triangular. -/
theorem exists_leading (γ : R) : ∀ (n : ℕ) (t s : Fin n → M), ∃ c : Fin n → M, ∀ e : Fin n,
    c e + ((Fin.snoc s 0 : Fin (n + 1) → M) e.succ -
      (Fin.snoc c 0 : Fin (n + 1) → M) e.succ <• γ) = t e
  | 0, _, _ => ⟨Fin.elim0, fun e ↦ e.elim0⟩
  | n + 1, t, s => by
    obtain ⟨c', h_c'⟩ := exists_leading γ n (Fin.tail t) (Fin.tail s)
    refine ⟨Fin.cons (t 0 - ((Fin.snoc s 0 : Fin (n + 2) → M) 1 -
      (Fin.snoc c' 0 : Fin (n + 1) → M) 0 <• γ)) c', fun e ↦ ?_⟩
    refine Fin.cases ?_ (fun e' ↦ ?_) e
    · rw [← Fin.succ_zero_eq_one]
      simp only [Fin.cons_zero, snoc_zero_succ, Fin.tail_cons]
      abel
    · rw [Fin.cons_succ, snoc_zero_succ, snoc_zero_succ, Fin.tail_cons]
      exact h_c' e'

/-- **Every consistent transcript is the transcript of some columns.** The challenges are central.
The proof is by induction on the number of variables. The columns after the first challenge come
from the induction hypothesis, and the leading coefficients of the columns are chosen so that the
first round polynomial is the prescribed one. -/
theorem exists_maskRounds_eq : ∀ (k : ℕ) (g : Fin d → R) (γ : Fin k → R),
    (∀ i y, Commute (γ i) y) → ∀ (μ : M) (h : Fin k → UniPoly M (d + 2)), Consistent k γ μ h →
    ∃ A : Fin (d + 1) → Fin (k + 1) → M, maskTotal k A g = μ ∧ maskRounds k A g γ = h
  | 0, g, γ, _, μ, h, _ => by
    refine ⟨Fin.cons (fun _ ↦ μ) 0, ?_, funext fun i ↦ i.elim0⟩
    simp [maskTotal, maskSum, maskWeightSum]
  | k + 1, g, γ, h_γ, μ, h, h_cons => by
    obtain ⟨h_sum, h_rest⟩ := h_cons
    obtain ⟨A', h_total, h_rounds⟩ := exists_maskRounds_eq k (nextWeights g (γ 0)) (Fin.tail γ)
      (fun i ↦ h_γ i.succ) _ _ h_rest
    obtain ⟨c, h_c⟩ := exists_leading (γ 0) d (fun e ↦ h 0 e.succ.succ)
      (fun e ↦ maskSum k (A' e.succ))
    let c₀ : M := h 0 1 - ∑ e : Fin d, (c e <• g e + k • c e) -
      (Fin.snoc (fun e : Fin d ↦ maskSum k (A' e.succ) - c e <• γ 0) 0 : Fin (d + 1) → M) 0
    let C : Fin (d + 1) → M := Fin.cons c₀ c
    let A : Fin (d + 1) → Fin (k + 2) → M := fun e ↦
      Fin.cons (C e) (A' e - (Pi.single 0 (C e <• γ 0) : Fin (k + 1) → M))
    have h_fix : fixCols A (γ 0) = A' := by
      funext e
      simp [fixCols, A]
    have h_S (e : Fin d) :
        maskSum k (Fin.tail (A e.succ)) = maskSum k (A' e.succ) - c e <• γ 0 := by
      simp [A, C, maskSum_sub, maskSum_single]
    have h_snoc : (Fin.snoc (fun e : Fin d ↦ maskSum k (A' e.succ) - c e <• γ 0) 0 :
        Fin (d + 1) → M) = fun i ↦ (Fin.snoc (fun e : Fin d ↦ maskSum k (A' e.succ)) 0 :
          Fin (d + 1) → M) i - (Fin.snoc c 0 : Fin (d + 1) → M) i <• γ 0 := by
      funext i
      refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp
    have h_tail : Fin.tail (maskRoundPoly k A g) = Fin.tail (h 0) := by
      funext i
      refine Fin.cases ?_ (fun e ↦ ?_) i
      · simp only [maskRoundPoly, Fin.tail_cons, Pi.add_apply, Fin.cons_zero, h_S]
        simp only [A, C, c₀, Fin.cons_zero, Fin.cons_succ, Fin.tail, Fin.succ_zero_eq_one]
        abel
      · simp only [maskRoundPoly, Fin.tail_cons, Pi.add_apply, Fin.cons_succ, h_S, h_snoc]
        simpa [A, C, Fin.tail] using h_c e
    have h_eval : UniPoly.eval (maskRoundPoly k A g) (γ 0) = UniPoly.eval (h 0) (γ 0) := by
      rw [eval_maskRoundPoly A g (γ 0) (h_γ 0), h_fix, h_total]
    have h_poly : maskRoundPoly k A g = h 0 := by
      rw [← Fin.cons_self_tail (maskRoundPoly k A g), ← Fin.cons_self_tail (h 0),
        UniPoly.eval_cons, UniPoly.eval_cons, h_tail] at h_eval
      rw [← Fin.cons_self_tail (maskRoundPoly k A g), ← Fin.cons_self_tail (h 0), h_tail,
        add_right_cancel h_eval]
    refine ⟨A, ?_, ?_⟩
    · rw [maskTotal_succ, ← eval_maskRoundPoly A g 0 Commute.zero_left,
        ← eval_maskRoundPoly A g 1 Commute.one_left, h_poly, h_sum]
    · change Fin.cons (maskRoundPoly k A g)
        (maskRounds k (fixCols A (γ 0)) (nextWeights g (γ 0)) (Fin.tail γ)) = h
      rw [h_poly, h_fix, h_rounds, Fin.cons_self_tail]

section Additive

omit [Module Rᵐᵒᵖ M] in
theorem snoc_zero_add {n : ℕ} (a b : Fin n → M) :
    (Fin.snoc (fun e ↦ a e + b e) 0 : Fin (n + 1) → M) = Fin.snoc a 0 + Fin.snoc b 0 := by
  funext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp

omit [Module Rᵐᵒᵖ M] in
theorem cons_add_cons {n : ℕ} {N : Type} [Add N] (a b : N) (v w : Fin n → N) :
    (Fin.cons (a + b) (v + w) : Fin (n + 1) → N) = Fin.cons a v + Fin.cons b w := by
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp

theorem fixCols_add (A A' : Fin (d + 1) → Fin (k + 2) → M) (x : R) :
    fixCols (A + A') x = fixCols A x + fixCols A' x := by
  funext e i
  have h : Fin.tail (A e + A' e) = Fin.tail (A e) + Fin.tail (A' e) := rfl
  simp only [fixCols, Pi.add_apply, h, smul_add, Pi.single_add]
  abel

/-- The total of the mask polynomial is additive in the columns. -/
theorem maskTotal_add (A A' : Fin (d + 1) → Fin (k + 1) → M) (g : Fin d → R) :
    maskTotal k (A + A') g = maskTotal k A g + maskTotal k A' g := by
  simp only [maskTotal, Pi.add_apply, maskSum_add, maskWeightSum_add, smul_add,
    Finset.sum_add_distrib]
  abel

/-- The round polynomial of the mask polynomial is additive in the columns. -/
theorem maskRoundPoly_add (A A' : Fin (d + 1) → Fin (k + 2) → M) (g : Fin d → R) :
    maskRoundPoly k (A + A') g = maskRoundPoly k A g + maskRoundPoly k A' g := by
  have h (a a' : Fin (k + 2) → M) : Fin.tail (a + a') = Fin.tail a + Fin.tail a' := rfl
  funext τ
  induction τ using Fin.cases with
  | zero =>
    simp only [maskRoundPoly, Fin.cons_zero, Pi.add_apply, h, maskSum_add, maskWeightSum_add,
      smul_add, Finset.sum_add_distrib]
    abel
  | succ τ =>
    simp only [maskRoundPoly, Fin.cons_succ, Pi.add_apply, h, maskSum_add, snoc_zero_add]
    induction τ using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, smul_add, Finset.sum_add_distrib]
      abel
    | succ τ =>
      simp only [Fin.cons_succ]
      abel

/-- The round polynomials of the mask polynomial are additive in the columns. -/
theorem maskRounds_add : ∀ (k : ℕ) (A A' : Fin (d + 1) → Fin (k + 1) → M) (g : Fin d → R)
    (γ : Fin k → R), maskRounds k (A + A') g γ = maskRounds k A g γ + maskRounds k A' g γ
  | 0, _, _, _, _ => funext fun i ↦ i.elim0
  | k + 1, A, A', g, γ => by
    simp only [maskRounds, maskRoundPoly_add, fixCols_add, maskRounds_add k, cons_add_cons]

end Additive

end Zook




end Whir
