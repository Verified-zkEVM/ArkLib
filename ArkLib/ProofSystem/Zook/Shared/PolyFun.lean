/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Shared.Polynomial

/-! # ZOOK: functions that are polynomials at central points

Over a ring that need not be commutative, a function such as `x ↦ c · x · s` is a polynomial in
`x` only where `x` commutes with `s`. `PolyFun d F` says that `F` agrees with a polynomial of
degree less than `d` at every central point, which covers the challenges of [CFW26].

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open scoped RightActions

variable {R M : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] {d d' : ℕ}

/-- `F` agrees, at every central point, with a polynomial of degree less than `d`. -/
def PolyFun (d : ℕ) (F : R → M) : Prop :=
  ∃ q : UniPoly M d, ∀ x : R, (∀ y, Commute x y) → F x = q.eval x

namespace PolyFun

variable {F G : R → M}

theorem const (c : M) : PolyFun 1 (fun _ : R ↦ c) :=
  ⟨fun _ ↦ c, fun x _ ↦ by simp [UniPoly.eval]⟩

theorem mono (h : d ≤ d') (h_F : PolyFun d F) : PolyFun d' F := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨q, h_q⟩ := h_F
  refine ⟨Fin.append q 0, fun x h_x ↦ ?_⟩
  rw [h_q x h_x]
  simp [UniPoly.eval, Fin.sum_univ_add]

theorem add (h_F : PolyFun d F) (h_G : PolyFun d G) : PolyFun d (fun x ↦ F x + G x) := by
  obtain ⟨q, h_q⟩ := h_F
  obtain ⟨q', h_q'⟩ := h_G
  exact ⟨q + q', fun x h_x ↦ by rw [UniPoly.eval_add, ← h_q x h_x, ← h_q' x h_x]⟩

theorem sum {α : Type} (s : Finset α) (F : α → R → M) (h : ∀ a ∈ s, PolyFun d (F a)) :
    PolyFun d (fun x ↦ ∑ a ∈ s, F a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun x _ ↦ by simp [UniPoly.eval_zero]⟩
  | insert a s h_a ih =>
    simp only [Finset.sum_insert h_a]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b h_b ↦ h b (Finset.mem_insert_of_mem h_b))

theorem smul_const (r : R) (h_F : PolyFun d F) : PolyFun d (fun x ↦ F x <• r) := by
  obtain ⟨q, h_q⟩ := h_F
  refine ⟨fun i ↦ q i <• r, fun x h_x ↦ ?_⟩
  beta_reduce
  rw [h_q x h_x]
  simp only [UniPoly.eval, Finset.smul_sum, ← mul_smul, ← MulOpposite.op_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [((h_x r).pow_left i.val).eq]

theorem smul_var (h_F : PolyFun d F) : PolyFun (d + 1) (fun x ↦ F x <• x) := by
  obtain ⟨q, h_q⟩ := h_F
  refine ⟨Fin.cons 0 q, fun x h_x ↦ ?_⟩
  beta_reduce
  rw [h_q x h_x]
  simp only [UniPoly.eval, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, smul_zero, zero_add,
    Finset.smul_sum, Fin.val_succ, pow_succ, MulOpposite.op_mul, mul_smul]

theorem smul_one_sub_var (h_F : PolyFun d F) : PolyFun (d + 1) (fun x ↦ F x <• (1 - x)) := by
  have h := (h_F.mono (Nat.le_succ d)).add (h_F.smul_var.smul_const (-1))
  obtain ⟨q, h_q⟩ := h
  exact ⟨q, fun x h_x ↦ by rw [← h_q x h_x]; simp [sub_eq_add_neg, add_smul]⟩

theorem smul_pow (e : ℕ) (h_F : PolyFun d F) : PolyFun (d + e) (fun x ↦ F x <• x ^ e) := by
  induction e with
  | zero => simpa using h_F
  | succ e ih =>
    obtain ⟨q, h_q⟩ := ih.smul_var
    exact ⟨q, fun x h_x ↦ by rw [← h_q x h_x]; simp only [pow_succ, MulOpposite.op_mul, mul_smul]⟩

theorem congr (h : ∀ x, F x = G x) (h_F : PolyFun d F) : PolyFun d G := by
  obtain rfl : F = G := funext h
  exact h_F

/-- Multiplying by `s₀ · (1 - x) + s₁ · x` raises the degree by one. -/
theorem smul_affine (s₀ s₁ : R) (h_F : PolyFun d F) :
    PolyFun (d + 1) (fun x ↦ F x <• (s₀ * (1 - x) + s₁ * x)) :=
  ((h_F.smul_const s₀).smul_one_sub_var.add (h_F.smul_const s₁).smul_var).congr
    fun x ↦ by simp only [MulOpposite.op_add, MulOpposite.op_mul, add_smul, mul_smul]

/-- A product of two affine factors has degree below `3`. -/
theorem quad (s : M) (E a r₀ r₁ : R) :
    PolyFun 3 fun x ↦ s <• (E * (a * x + (1 - a) * (1 - x)) * (r₀ * (1 - x) + r₁ * x)) :=
  ((((const s).smul_const E).smul_affine (1 - a) a).smul_affine r₀ r₁).congr
    fun x ↦ by simp only [MulOpposite.op_mul, mul_smul, add_comm]

/-- The polynomial, with its values at `0` and `1`. -/
theorem exists_eval (h_F : PolyFun d F) :
    ∃ q : UniPoly M d, q.eval (0 : R) + q.eval (1 : R) = F 0 + F 1 ∧
      ∀ x : R, (∀ y, Commute x y) → q.eval x = F x := by
  obtain ⟨q, h_q⟩ := h_F
  exact ⟨q, by rw [h_q 0 Commute.zero_left, h_q 1 Commute.one_left], fun x h_x ↦ (h_q x h_x).symm⟩

end PolyFun

end Zook

end Whir

end
