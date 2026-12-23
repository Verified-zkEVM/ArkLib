/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Shared.Fold

/-! # ZOOK: the round polynomial of the claim on the message

In a sumcheck round of Construction 6.4 of [CFW26] the claim on the message is
`⟨⊙ʲ⁺¹ sl(st, (γ, X)), Fold(f, X)⟩ · ε`. Both factors are affine in `X`, so the claim is a
polynomial of degree at most two. This file gives its coefficients: with `P a a'` the pairing of
the half `a` of the form with the half `a'` of the message, the polynomial is
`P₀₀ · (1 - X)² + (P₀₁ + P₁₀) · X (1 - X) + P₁₁ · X²`.

## Main definitions

* `claimRoundPoly`: the round polynomial of the claim on one block of the message.
* `claimStepPoly`: the round polynomial of the claim on the main and the auxiliary block, times
  the combination randomness `ε`, with the number of coefficients of the round polynomials.

## Main statements

* `eval_claimStepPoly`: at a central challenge, `claimStepPoly` is the claim after the round.
* `claimStepPoly_sum`: its values at `0` and `1` add up to the claim before the round.

Together they give the two properties of the term of the message in the round polynomial of the
proof of Lemma 6.6 of [CFW26]. `claim_step` states the same properties for the whole round
polynomial, which it does not compute.

## Correspondence with [CFW26]

* `claimStepPoly`: Construction 6.4.
* `eval_claimStepPoly`, `claimStepPoly_sum`: the term of the message that item 2 of the error bounds
  in the proof of Lemma 6.6 adds to the polynomial of equation (8).

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open scoped RightActions

section Resize

variable {R M : Type} [Semiring R] [AddCommMonoid M] [Module Rᵐᵒᵖ M] {n n' : ℕ}

/-- The polynomial with its coefficients padded with zeros, or truncated, to `n'` coefficients. -/
def UniPoly.resize (n' : ℕ) (q : UniPoly M n) : UniPoly M n' :=
  fun i ↦ if h : i.val < n then q ⟨i.val, h⟩ else 0

/-- Padding with zeros does not change the values of a polynomial. -/
theorem UniPoly.eval_resize (h : n ≤ n') (q : UniPoly M n) (x : R) :
    UniPoly.eval (UniPoly.resize n' q) x = UniPoly.eval q x := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  simp [UniPoly.eval, UniPoly.resize, Fin.sum_univ_add]

/-- Scaling the coefficients by `c` scales the value at a point that commutes with `c`. -/
theorem UniPoly.eval_smul_of_commute (q : UniPoly M n) (c x : R) (h : Commute x c) :
    UniPoly.eval (fun i ↦ q i <• c : UniPoly M n) x = UniPoly.eval q x <• c := by
  simp only [UniPoly.eval, Finset.smul_sum, smul_smul, ← MulOpposite.op_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [(h.pow_left i.val).eq]

end Resize

variable {R M St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] {j k n N : ℕ}

/-- The pairing of the half `a` of the form `sl`, with its first `j` variables fixed to `γ`, with
the half `a'` of the message `w`. -/
def halfPairing (h₂ : 2 ^ j * (2 ^ (k + 1) * n) = N) (sl : ⟨M{N}|(St)) (st : St) (γ : Fin j → R)
    (w : Fin (2 ^ (k + 1) * n) → R) (a a' : Fin 2) : M :=
  ∑ c : BHypercube k, ∑ t : Fin n, ∑ b : BHypercube j,
    sl st 0 (Fin.cast h₂ (finProdFinEquiv (binaryOrder j b,
      finProdFinEquiv (binaryOrder (k + 1) (Fin.cons a c), t)))) <•
      (eq (b : Fin j → R) γ * rowBlocks R (k + 1) n w (Fin.cons a' c) t)

/-- The round polynomial of the claim on one block of the message:
`P₀₀ · (1 - X)² + (P₀₁ + P₁₀) · X (1 - X) + P₁₁ · X²`, where `P a a'` is `halfPairing`. -/
def claimRoundPoly (h₂ : 2 ^ j * (2 ^ (k + 1) * n) = N) (sl : ⟨M{N}|(St)) (st : St)
    (γ : Fin j → R) (w : Fin (2 ^ (k + 1) * n) → R) : UniPoly M 3 :=
  ![halfPairing h₂ sl st γ w 0 0,
    halfPairing h₂ sl st γ w 0 1 + halfPairing h₂ sl st γ w 1 0 - halfPairing h₂ sl st γ w 0 0 -
      halfPairing h₂ sl st γ w 0 0,
    halfPairing h₂ sl st γ w 0 0 - halfPairing h₂ sl st γ w 0 1 - halfPairing h₂ sl st γ w 1 0 +
      halfPairing h₂ sl st γ w 1 1]

/-- The value of `claimRoundPoly` in terms of the four pairings. -/
theorem eval_claimRoundPoly_eq (h₂ : 2 ^ j * (2 ^ (k + 1) * n) = N) (sl : ⟨M{N}|(St)) (st : St)
    (γ : Fin j → R) (w : Fin (2 ^ (k + 1) * n) → R) (x : R) :
    UniPoly.eval (claimRoundPoly h₂ sl st γ w) x =
      (halfPairing h₂ sl st γ w 0 0 <• (1 - x) + halfPairing h₂ sl st γ w 0 1 <• x) <• (1 - x) +
        (halfPairing h₂ sl st γ w 1 0 <• (1 - x) + halfPairing h₂ sl st γ w 1 1 <• x) <• x := by
  simp only [claimRoundPoly, UniPoly.eval, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, pow_zero, pow_one, pow_two, MulOpposite.op_one, one_smul,
    MulOpposite.op_mul, mul_smul, MulOpposite.op_sub, sub_smul, smul_add, smul_sub]
  abel

/-- At a central challenge, the round polynomial of the claim on one block is the claim on the
folded block, with one more variable of the form fixed. -/
theorem eval_claimRoundPoly (h₁ : 2 ^ (j + 1) * (2 ^ k * n) = N)
    (h₂ : 2 ^ j * (2 ^ (k + 1) * n) = N) (sl : ⟨M{N}|(St)) (st : St) (γ : Fin j → R)
    (w : Fin (2 ^ (k + 1) * n) → R) (x : R) (h_x : ∀ y, Commute x y) :
    UniPoly.eval (claimRoundPoly h₂ sl st γ w) x =
      ⟪(⊙[j + 1] (castForm h₁ sl)) (st, Fin.snoc γ x) 0, foldFlat w x⟫ := by
  have h_one : ∀ y, Commute (1 - x) y := fun y ↦ (Commute.one_left y).sub_left (h_x y)
  have h_term (s : M) (E χ w₀ w₁ : R) (h_χ : ∀ y, Commute χ y) :
      s <• (E * χ * (w₀ * (1 - x) + w₁ * x)) =
        (s <• (E * w₀) <• (1 - x) + s <• (E * w₁) <• x) <• χ := by
    have h_eq : E * χ * (w₀ * (1 - x) + w₁ * x) = (E * w₀ * (1 - x) + E * w₁ * x) * χ := by
      rw [mul_assoc, (h_χ _).eq]
      noncomm_ring
    rw [h_eq]
    simp only [MulOpposite.op_mul, MulOpposite.op_add, mul_smul, add_smul]
  have h₀ : (((0 : Fin 2) : ℕ) : R) * x + (1 - (((0 : Fin 2) : ℕ) : R)) * (1 - x) = 1 - x := by
    simp
  have h₁' : (((1 : Fin 2) : ℕ) : R) * x + (1 - (((1 : Fin 2) : ℕ) : R)) * (1 - x) = x := by
    simp
  rw [eval_claimRoundPoly_eq, innerProd_fixing_foldFlat h₁ h₂]
  simp only [halfPairing, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Fin.sum_univ_two, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [h₀, h₁', h_term _ _ _ _ _ h_one, h_term _ _ _ _ _ h_x]

/-- The values of the round polynomial of the claim on one block at `0` and `1` add up to the
claim on the block. -/
theorem claimRoundPoly_sum (h₁ : 2 ^ (j + 1) * (2 ^ k * n) = N)
    (h₂ : 2 ^ j * (2 ^ (k + 1) * n) = N) (sl : ⟨M{N}|(St)) (st : St) (γ : Fin j → R)
    (w : Fin (2 ^ (k + 1) * n) → R) :
    UniPoly.eval (claimRoundPoly h₂ sl st γ w) (0 : R) +
        UniPoly.eval (claimRoundPoly h₂ sl st γ w) (1 : R) =
      ⟪(⊙[j] (castForm h₂ sl)) (st, γ) 0, w⟫ := by
  rw [eval_claimRoundPoly h₁ h₂ sl st γ w 0 Commute.zero_left,
    eval_claimRoundPoly h₁ h₂ sl st γ w 1 Commute.one_left, innerProd_fixing_step_sum h₁ h₂]

variable {ℓ a dₛ : ℕ}

/-- The round polynomial of the claim on the message: the sum of the round polynomials of the main
and the auxiliary block, times `ε`. -/
def claimStepPoly {Nℓ Nₐ : ℕ} (hℓ₂ : 2 ^ j * (2 ^ (k + 1) * ℓ) = Nℓ)
    (hₐ₂ : 2 ^ j * (2 ^ (k + 1) * a) = Nₐ) (sl : ⟨M{Nℓ}|(St)) (slₐ : ⟨M{Nₐ}|(St)) (st : St)
    (ε : R) (γ : Fin j → R) (f : Fin (2 ^ (k + 1) * ℓ + 2 ^ (k + 1) * a) → R) : UniPoly M dₛ :=
  UniPoly.resize dₛ fun i ↦
    (claimRoundPoly hℓ₂ sl st γ (fun i ↦ f (Fin.castAdd _ i)) i +
      claimRoundPoly hₐ₂ slₐ st γ (fun i ↦ f (Fin.natAdd _ i)) i) <• ε

/-- The value of `claimStepPoly` at a point that commutes with `ε`, from the two blocks. -/
theorem eval_claimStepPoly_eq {Nℓ Nₐ : ℕ} (h_d : 3 ≤ dₛ)
    (hℓ₂ : 2 ^ j * (2 ^ (k + 1) * ℓ) = Nℓ) (hₐ₂ : 2 ^ j * (2 ^ (k + 1) * a) = Nₐ)
    (sl : ⟨M{Nℓ}|(St)) (slₐ : ⟨M{Nₐ}|(St)) (st : St) (ε : R) (γ : Fin j → R)
    (f : Fin (2 ^ (k + 1) * ℓ + 2 ^ (k + 1) * a) → R) (x : R) (h_x : Commute x ε) :
    UniPoly.eval (claimStepPoly (dₛ := dₛ) hℓ₂ hₐ₂ sl slₐ st ε γ f) x =
      (UniPoly.eval (claimRoundPoly hℓ₂ sl st γ (fun i ↦ f (Fin.castAdd _ i))) x +
        UniPoly.eval (claimRoundPoly hₐ₂ slₐ st γ (fun i ↦ f (Fin.natAdd _ i))) x) <• ε := by
  unfold claimStepPoly
  rw [UniPoly.eval_resize h_d]
  exact (UniPoly.eval_smul_of_commute
    (claimRoundPoly hℓ₂ sl st γ (fun i ↦ f (Fin.castAdd _ i)) +
      claimRoundPoly hₐ₂ slₐ st γ (fun i ↦ f (Fin.natAdd _ i))) ε x h_x).trans
    (by rw [UniPoly.eval_add])

/-- At a central challenge, the round polynomial of the claim is the claim on the folded message,
with one more variable of the forms fixed. -/
theorem eval_claimStepPoly {Nℓ Nₐ : ℕ} (h_d : 3 ≤ dₛ)
    (hℓ₁ : 2 ^ (j + 1) * (2 ^ k * ℓ) = Nℓ) (hℓ₂ : 2 ^ j * (2 ^ (k + 1) * ℓ) = Nℓ)
    (hₐ₁ : 2 ^ (j + 1) * (2 ^ k * a) = Nₐ) (hₐ₂ : 2 ^ j * (2 ^ (k + 1) * a) = Nₐ)
    (sl : ⟨M{Nℓ}|(St)) (slₐ : ⟨M{Nₐ}|(St)) (st : St) (ε : R) (γ : Fin j → R)
    (f : Fin (2 ^ (k + 1) * ℓ + 2 ^ (k + 1) * a) → R) (x : R) (h_x : ∀ y, Commute x y) :
    UniPoly.eval (claimStepPoly (dₛ := dₛ) hℓ₂ hₐ₂ sl slₐ st ε γ f) x =
      ⟪slsla (⊙[j + 1] (castForm hℓ₁ sl)) (⊙[j + 1] (castForm hₐ₁ slₐ)) (st, Fin.snoc γ x) 0,
        foldMsg f x⟫ <• ε := by
  rw [eval_claimStepPoly_eq h_d hℓ₂ hₐ₂ sl slₐ st ε γ f x (h_x ε),
    eval_claimRoundPoly hℓ₁ hℓ₂ sl st γ _ x h_x, eval_claimRoundPoly hₐ₁ hₐ₂ slₐ st γ _ x h_x]
  simp only [innerProd_slsla, foldMsg, Fin.append_left, Fin.append_right]

/-- The values of the round polynomial of the claim at `0` and `1` add up to the claim on the
message. -/
theorem claimStepPoly_sum {Nℓ Nₐ : ℕ} (h_d : 3 ≤ dₛ)
    (hℓ₁ : 2 ^ (j + 1) * (2 ^ k * ℓ) = Nℓ) (hℓ₂ : 2 ^ j * (2 ^ (k + 1) * ℓ) = Nℓ)
    (hₐ₁ : 2 ^ (j + 1) * (2 ^ k * a) = Nₐ) (hₐ₂ : 2 ^ j * (2 ^ (k + 1) * a) = Nₐ)
    (sl : ⟨M{Nℓ}|(St)) (slₐ : ⟨M{Nₐ}|(St)) (st : St) (ε : R) (γ : Fin j → R)
    (f : Fin (2 ^ (k + 1) * ℓ + 2 ^ (k + 1) * a) → R) :
    UniPoly.eval (claimStepPoly (dₛ := dₛ) hℓ₂ hₐ₂ sl slₐ st ε γ f) (0 : R) +
        UniPoly.eval (claimStepPoly (dₛ := dₛ) hℓ₂ hₐ₂ sl slₐ st ε γ f) (1 : R) =
      ⟪slsla (⊙[j] (castForm hℓ₂ sl)) (⊙[j] (castForm hₐ₂ slₐ)) (st, γ) 0, f⟫ <• ε := by
  rw [eval_claimStepPoly_eq h_d hℓ₂ hₐ₂ sl slₐ st ε γ f 0 (Commute.zero_left ε),
    eval_claimStepPoly_eq h_d hℓ₂ hₐ₂ sl slₐ st ε γ f 1 (Commute.one_left ε), ← smul_add,
    add_add_add_comm, claimRoundPoly_sum hℓ₁ hℓ₂, claimRoundPoly_sum hₐ₁ hₐ₂, innerProd_slsla]

end Zook

end Whir
