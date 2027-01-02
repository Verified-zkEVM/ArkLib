/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/
module

public import ArkLib.Commitments.Functional.BitZ.GrandProduct.Identities

/-!
# BitZ grand product: final linear claim and tensor MLE factorization

At the bottom of the grand-product reduction of [BGKLSW26, Construction 6.2], the verifier holds
a claim `eval α (MLE L_{r₁}) = μ` on the BitZ leaf layer `L_{r₁}(b, c) = (y_b - 1) * g_{b,c} + 1`
at point `α = Fin.append α₁ α₂`.

This file proves:
* `eqTilde` sums to `1` over the Boolean hypercube, so the constant term `+ 1` contributes `1`.
* The final claim is equivalent to the linear inner product `∑ z, u z * g z = μ - 1`, where
  `u (b, c) = u₁ b * eqTilde c α₂` and `u₁ b = (y_b - 1) * eqTilde b α₁`.
* The MLE of `u` factors as `eval (Fin.append θ₁ θ₂) (MLE u) = eval θ₁ (MLE u₁) * eqTilde θ₂ α₂`.

## References

* [Bloemen, R., Garreta, A., Kostrzewa, M., Londhe, S., Soukhanov, L., and Wu, J.,
    *BitZ: proofs and commitments in arbitrary rings through binary fields*][BGKLSW26]
-/

@[expose] public section

open Finset MvPolynomial

namespace BitZ.GrandProduct

section FinalLinear

variable {K : Type*} [CommRing K]

/-- The equality kernel sums to `1` over the Boolean hypercube. -/
theorem sum_eqTilde_eq_one {m : ℕ} (α : Fin m → K) :
    ∑ x : Fin m → Fin 2, eqTilde (x : Fin m → K) α = 1 := by
  have h := MLE_eval α (fun _ : Fin m → Fin 2 => (1 : K))
  have hconst : MLE (fun _ : Fin m → Fin 2 => (1 : K)) = 1 := by
    refine eq_of_degreeOf_le_one_of_eval_zeroOne_eq (R := K) (n := m) _ _ ?_ ?_ ?_
    · intro i; exact MLE_degreeOf _ i
    · intro i; simp
    · intro x; simp [MLE_eval_zeroOne]
  rw [hconst, map_one] at h
  simpa using h.symm

/-- First factor `u₁(b) = (y_b - 1) * eqTilde b α₁` of the final linear weight vector. -/
noncomputable def finalWeightLeft {r₁ : ℕ} (y : (Fin r₁ → Fin 2) → K)
    (α₁ : Fin r₁ → K) (b : Fin r₁ → Fin 2) : K :=
  (y b - 1) * eqTilde (b : Fin r₁ → K) α₁

/-- Full final linear weight vector `u(b, c) = u₁(b) * eqTilde c α₂`. -/
noncomputable def finalWeight {r₁ r₂ : ℕ} (y : (Fin r₁ → Fin 2) → K)
    (α₁ : Fin r₁ → K) (α₂ : Fin r₂ → K) (z : Fin (r₁ + r₂) → Fin 2) : K :=
  finalWeightLeft y α₁ (splitLeft z) * eqTilde (splitRight z : Fin r₂ → K) α₂

/-- `finalWeight` equals `(y_{splitLeft z} - 1) * eqTilde z (Fin.append α₁ α₂)`. -/
theorem finalWeight_eq_mul_eqTilde {r₁ r₂ : ℕ} (y : (Fin r₁ → Fin 2) → K)
    (α₁ : Fin r₁ → K) (α₂ : Fin r₂ → K) (z : Fin (r₁ + r₂) → Fin 2) :
    finalWeight y α₁ α₂ z =
      (y (splitLeft z) - 1) * eqTilde (z : Fin (r₁ + r₂) → K) (Fin.append α₁ α₂) := by
  unfold finalWeight finalWeightLeft
  have hz : (z : Fin (r₁ + r₂) → K) =
      Fin.append (splitLeft z : Fin r₁ → K) (splitRight z : Fin r₂ → K) := by
    ext j
    induction j using Fin.addCases with
    | left i => simp [splitLeft, Fin.append_left]
    | right i => simp [splitRight, Fin.append_right]
  rw [hz, eqTilde_append]
  ring

/-- **Final linear claim identity.** Evaluating the MLE of the BitZ leaf layer at
`Fin.append α₁ α₂` equals `1 + ∑ z, finalWeight y α₁ α₂ z * g z`. -/
theorem mle_bitzLeaf_eq_one_add_inner {r₁ r₂ : ℕ}
    (y : (Fin r₁ → Fin 2) → K) (g : (Fin (r₁ + r₂) → Fin 2) → K)
    (α₁ : Fin r₁ → K) (α₂ : Fin r₂ → K) :
    MvPolynomial.eval (Fin.append α₁ α₂) (MLE (bitzLeaf y g)) =
      1 + ∑ z : Fin (r₁ + r₂) → Fin 2, finalWeight y α₁ α₂ z * g z := by
  rw [MLE_eval]
  have hsplit : ∑ z : Fin (r₁ + r₂) → Fin 2,
      eqTilde (z : Fin (r₁ + r₂) → K) (Fin.append α₁ α₂) * bitzLeaf y g z =
    (∑ z : Fin (r₁ + r₂) → Fin 2, eqTilde (z : Fin (r₁ + r₂) → K) (Fin.append α₁ α₂)) +
    (∑ z : Fin (r₁ + r₂) → Fin 2, finalWeight y α₁ α₂ z * g z) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [bitzLeaf, bitFactor, finalWeight_eq_mul_eqTilde]
    ring
  rw [hsplit, sum_eqTilde_eq_one]

/-- Subtracting `1`: the bottom-layer claim `eval (Fin.append α₁ α₂) (MLE (bitzLeaf y g)) = μ` is
equivalent to the linear claim `∑ z, finalWeight y α₁ α₂ z * g z = μ - 1`. -/
theorem mle_bitzLeaf_eq_iff_inner_eq_sub_one {r₁ r₂ : ℕ}
    (y : (Fin r₁ → Fin 2) → K) (g : (Fin (r₁ + r₂) → Fin 2) → K)
    (α₁ : Fin r₁ → K) (α₂ : Fin r₂ → K) (μ : K) :
    MvPolynomial.eval (Fin.append α₁ α₂) (MLE (bitzLeaf y g)) = μ ↔
      ∑ z : Fin (r₁ + r₂) → Fin 2, finalWeight y α₁ α₂ z * g z = μ - 1 := by
  rw [mle_bitzLeaf_eq_one_add_inner]
  exact eq_sub_iff_add_eq'.symm

/-- **Tensor factorization of the final weight MLE.**
`eval (Fin.append θ₁ θ₂) (MLE (finalWeight y α₁ α₂)) =
  eval θ₁ (MLE (finalWeightLeft y α₁)) * eqTilde θ₂ α₂`. -/
theorem mle_finalWeight_append {r₁ r₂ : ℕ}
    (y : (Fin r₁ → Fin 2) → K) (α₁ : Fin r₁ → K) (α₂ : Fin r₂ → K)
    (θ₁ : Fin r₁ → K) (θ₂ : Fin r₂ → K) :
    MvPolynomial.eval (Fin.append θ₁ θ₂) (MLE (finalWeight y α₁ α₂)) =
      MvPolynomial.eval θ₁ (MLE (finalWeightLeft y α₁)) * eqTilde θ₂ α₂ := by
  rw [MLE_eval, MLE_eval]
  let e : ((Fin r₁ → Fin 2) × (Fin r₂ → Fin 2)) ≃ (Fin (r₁ + r₂) → Fin 2) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun z => (splitLeft z, splitRight z)
      left_inv := fun ⟨b, c⟩ => by simp
      right_inv := fun z => append_splitLeft_splitRight z }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hterm : ∀ b : Fin r₁ → Fin 2, ∀ c : Fin r₂ → Fin 2,
      eqTilde ((Fin.append b c : Fin (r₁ + r₂) → Fin 2) : Fin (r₁ + r₂) → K) (Fin.append θ₁ θ₂) *
        finalWeight y α₁ α₂ (Fin.append b c) =
      (eqTilde (b : Fin r₁ → K) θ₁ * finalWeightLeft y α₁ b) *
        (eqTilde (c : Fin r₂ → K) θ₂ * eqTilde (c : Fin r₂ → K) α₂) := by
    intro b c
    have hcast : ((Fin.append b c : Fin (r₁ + r₂) → Fin 2) : Fin (r₁ + r₂) → K) =
        Fin.append (b : Fin r₁ → K) (c : Fin r₂ → K) := by
      ext j
      induction j using Fin.addCases with
      | left i => simp [Fin.append_left]
      | right i => simp [Fin.append_right]
    rw [show ((Fin.append b c : Fin (r₁ + r₂) → Fin 2) : Fin (r₁ + r₂) → K) =
        Fin.append (b : Fin r₁ → K) (c : Fin r₂ → K) from hcast,
      eqTilde_append, finalWeight, splitLeft_append, splitRight_append]
    ring
  dsimp only [e, Equiv.coe_fn_mk]
  simp_rw [hterm, ← mul_sum]
  rw [← sum_mul]
  congr 1
  rw [← mle_eqTilde_eval α₂ θ₂, MLE_eval]

end FinalLinear

end BitZ.GrandProduct
