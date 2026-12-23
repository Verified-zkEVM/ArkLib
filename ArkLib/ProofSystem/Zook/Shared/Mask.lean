/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Defs

/-! # ZOOK: the masks of the rows

The mask `σ` of Construction 6.4 of [CFW26] determines the masks `s_b(σ) = ŝ(b)` of the rows of
an interleaved word. This map is injective: at the point `b` whose coordinates from `i₀` on are
`1`, the mask of the row is the sum of the `σ i` with `i₀ ≤ i`.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

variable {R : Type} [Ring R] {k dₘ dₛ : ℕ}

/-- The point of the hypercube whose coordinates from `i₀` on are `1`. -/
def stepPoint (i₀ : Fin (k + 1)) : BHypercube k :=
  fun j ↦ if i₀.val ≤ j.val then 1 else 0

/-- The mask of the row at `stepPoint i₀` is the sum of the `σ i` with `i₀ ≤ i`. -/
theorem s_b_stepPoint (σ : Mask R k dₘ dₛ) (i₀ : Fin (k + 1)) (ue : Fin (p dₘ dₛ)) :
    s_b σ (stepPoint i₀) ue = ∑ i ∈ Finset.Ici i₀, σ i ue := by
  unfold s_b s_hat
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i₀ ≤ i)]
  have h_ge : ∀ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ i₀ ≤ i),
      σ i ue * ((List.finRange k).filter (fun j ↦ i.val ≤ j.val) |>.map
        (fun j ↦ ((stepPoint i₀ j : Fin 2) : R))).prod = σ i ue := by
    intro i h_i
    rw [List.prod_eq_one, mul_one]
    intro x h_x
    obtain ⟨j, h_j, rfl⟩ := List.mem_map.mp h_x
    have h_le : i₀.val ≤ j.val :=
      (Fin.le_def.mp (Finset.mem_filter.mp h_i).2).trans (by simpa using (List.mem_filter.mp h_j).2)
    simp [stepPoint, h_le]
  have h_lt : ∀ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ ¬ i₀ ≤ i),
      σ i ue * ((List.finRange k).filter (fun j ↦ i.val ≤ j.val) |>.map
        (fun j ↦ ((stepPoint i₀ j : Fin 2) : R))).prod = 0 := by
    intro i h_i
    have h_i' : i.val < i₀.val := Fin.lt_def.mp (not_le.mp (Finset.mem_filter.mp h_i).2)
    rw [List.prod_eq_zero, mul_zero]
    refine List.mem_map.mpr ⟨⟨i.val, by omega⟩,
      List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true le_rfl⟩, ?_⟩
    simp [stepPoint, (Finset.mem_filter.mp h_i).2]
  rw [Finset.sum_congr rfl h_ge, Finset.sum_congr rfl h_lt, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- The mask `σ` is determined by the masks of the rows. -/
theorem s_b_injective : Function.Injective (s_b : Mask R k dₘ dₛ → BHypercube k → _) := by
  intro σ σ' h
  have h_sum (i₀ : Fin (k + 1)) (ue : Fin (p dₘ dₛ)) :
      ∑ i ∈ Finset.Ici i₀, σ i ue = ∑ i ∈ Finset.Ici i₀, σ' i ue := by
    rw [← s_b_stepPoint, ← s_b_stepPoint, h]
  funext i₀ ue
  induction i₀ using Fin.reverseInduction with
  | last =>
    have h_Ici : Finset.Ici (Fin.last k) = {Fin.last k} := by
      ext i
      simp [Fin.last_le_iff]
    have h_last := h_sum (Fin.last k) ue
    rwa [h_Ici, Finset.sum_singleton, Finset.sum_singleton] at h_last
  | cast j ih =>
    have h_j := h_sum j.castSucc ue
    have h_succ := h_sum j.succ ue
    have h_split : Finset.Ici j.castSucc = insert j.castSucc (Finset.Ici j.succ) := by
      ext i
      simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_succ]
      omega
    have h_not : j.castSucc ∉ Finset.Ici j.succ := by
      simp [Fin.le_def]
    rw [h_split, Finset.sum_insert h_not, Finset.sum_insert h_not, h_succ] at h_j
    exact add_right_cancel h_j

end Zook

end Whir
