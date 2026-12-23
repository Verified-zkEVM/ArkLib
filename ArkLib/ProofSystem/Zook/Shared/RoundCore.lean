/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Shared.Bounds
public import ArkLib.ProofSystem.Zook.Shared.Polynomial

/-! # ZOOK: one sumcheck round, abstractly

The probabilistic core of item 2 of the error bounds in the proof of Lemma 6.6 of [CFW26], stated
for an arbitrary additive code and an arbitrary function `T` from codewords and challenges to
claims.

## Correspondence with [CFW26]

* `round_core`: Lemma 6.6, item 2 of the error bounds in its proof.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open OracleComp
open scoped ENNReal RightActions

section Union

variable {α : Type} [SampleableType α]

/-- Union bound over a set of candidates, possibly infinite: if each candidate's event has
probability at most `e` under a uniform draw, some candidate's event has probability at most
`|T| · e`. -/
theorem prEvent_exists_mem_le_encard_mul {β : Type} (T : Set β) (bad : β → α → Prop) (e : ℝ≥0∞)
    (h : ∀ t ∈ T, Pr{let x ← $ᵗ α}[bad t x] ≤ e) :
    Pr{let x ← $ᵗ α}[∃ t ∈ T, bad t x] ≤ (T.encard : ℝ≥0∞) * e := by
  by_cases h_e : e = 0
  · refine le_of_eq_of_le ((SampleableType.prEvent_uniformSample_eq_zero_iff _).mpr ?_) bot_le
    rintro x ⟨t, h_t, h_b⟩
    exact (SampleableType.prEvent_uniformSample_eq_zero_iff (bad t)).mp
      (le_antisymm ((h t h_t).trans_eq h_e) bot_le) x h_b
  · by_cases h_fin : T.Finite
    · refine le_trans (prEvent_mono _ _ _ fun x ⟨t, h_t, h_b⟩ ↦
          (⟨t, h_fin.mem_toFinset.mpr h_t, h_b⟩ : ∃ t ∈ h_fin.toFinset, bad t x))
        ((prEvent_exists_finset_le_card_mul h_fin.toFinset _ bad
          fun t h_t ↦ h t (h_fin.mem_toFinset.mp h_t)).trans (le_of_eq ?_))
      rw [h_fin.encard_eq_coe_toFinset_card]
      rfl
    · rw [Set.encard_eq_top_iff.mpr h_fin]
      simp [ENNReal.top_mul h_e]

end Union

section Pil

variable {R M : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  (Ch : Set R) [SampleableType Ch] [Finite Ch] {d : ℕ}

/-- Evaluation is additive: subtraction. -/
theorem UniPoly.eval_sub (h h' : UniPoly M d) (x : R) :
    (h - h').eval x = h.eval x - h'.eval x := by
  simp [UniPoly.eval, smul_sub, Finset.sum_sub_distrib]

/-- A nonzero polynomial of degree below `d` vanishes at a uniform challenge with probability at
most `ϵ_pil(C, 1, d)`. -/
theorem prEvent_eval_eq_zero_le (q : UniPoly M d) (h : q ≠ 0) :
    Pr{let g ← $ᵗ Ch}[q.eval (g : R) = 0] ≤ ϵ_pil M Ch 1 d := by
  let P : (Fin 1 → Fin d) → M := fun e ↦ q (e 0)
  have h_P : P ≠ 0 := fun h_0 ↦ h (funext fun i ↦ by simpa [P] using congrFun h_0 fun _ ↦ i)
  have h_eval (τ : Fin 1 → Ch) : eval P (fun j ↦ (τ j : R)) = q.eval (τ 0 : R) := by
    unfold eval UniPoly.eval
    rw [← (Equiv.funUnique (Fin 1) (Fin d)).symm.sum_comp]
    simp [P, show List.finRange 1 = [0] from rfl]
  rw [← prEvent_uniformSample_fin_one Ch fun g ↦ q.eval (g : R) = 0]
  simp only [← h_eval]
  exact le_iSup₂ (f := fun (p : (Fin 1 → Fin d) → M) (_ : p ≠ 0) ↦
    Pr{let τ ← $ᵗ (Fin 1 → Ch)}[eval p (fun j ↦ (τ j : R)) = 0]) P h_P

end Pil

section Core

variable {R M A ι : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [AddCommGroup A] [Module Rᵐᵒᵖ A] [Fintype ι]
  {Ch : Set R} [SampleableType Ch] [Finite Ch] {d : ℕ}

/-- The pairs of codewords that agree with the two halves `F₀`, `F₁` on a common large set. -/
def halfCandidates (C : Set (ι → A)) (δ : ℝ) (F₀ F₁ : ι → A) : Set ((ι → A) × (ι → A)) :=
  { c | c.1 ∈ C ∧ c.2 ∈ C ∧ ∃ S : Finset ι, (1 - δ) * Fintype.card ι ≤ S.card ∧
    ∀ x ∈ S, F₀ x = c.1 x ∧ F₁ x = c.2 x }

/-- One sumcheck round, abstractly. A codeword close to the fold `F₀ · (1 - g) + F₁ · g` either
witnesses a failure of mutual correlated agreement, or is the fold of a pair of codewords close to
`(F₀, F₁)`, whose polynomial `q` then agrees with `h` at `g` although the two differ. -/
theorem round_core
    (C : Set (ι → A)) (δ : ℝ)
    (F₀ F₁ : ι → A)
    (T : (ι → A) → Ch → M)
    (h : UniPoly M d) (μ : M)
    (h_add : ∀ u ∈ C, ∀ v ∈ C, u + v ∈ C)
    (h_comb : ∀ u ∈ C, ∀ v ∈ C, ∀ g : Ch,
      (fun x ↦ u x <• (1 - (g : R)) + v x <• (g : R)) ∈ C)
    (h_unique : ∀ u ∈ C, ∀ v ∈ C, ∀ S : Finset ι,
      (1 - δ) * Fintype.card ι ≤ S.card → (∀ x ∈ S, u x = v x) → u = v)
    (h_cand : ∀ c ∈ halfCandidates C δ F₀ F₁,
      ∃ q : UniPoly M d, q.eval (0 : R) + q.eval (1 : R) ≠ μ ∧
        ∀ g : Ch, T (fun x ↦ c.1 x <• (1 - (g : R)) + c.2 x <• (g : R)) g = q.eval (g : R)) :
    Pr{let g ← $ᵗ Ch}[
      h.eval (0 : R) + h.eval (1 : R) = μ ∧
      ∃ u ∈ C, (∃ S : Finset ι, (1 - δ) * Fintype.card ι ≤ S.card ∧
        ∀ x ∈ S, F₀ x <• (1 - (g : R)) + F₁ x <• (g : R) = u x) ∧
        T u g = h.eval (g : R)] ≤
      ϵ_mca Ch C δ + ((halfCandidates C δ F₀ F₁).encard : ℝ≥0∞) * ϵ_pil M Ch 1 d := by
  classical
  let f : Fin 2 → ι → A := ![F₀, F₁ - F₀]
  let mcaBad : Ch → Prop := fun g ↦ ∃ S : Finset ι,
    (1 - δ) * Fintype.card ι ≤ S.card ∧
    (∃ u ∈ C, ∀ x ∈ S, f 0 x + f 1 x <• (g : R) = u x) ∧
    (∃ i, ∀ u ∈ C, ∃ x ∈ S, f i x ≠ u x)
  have h_mca : Pr{let g ← $ᵗ Ch}[mcaBad g] ≤ ϵ_mca Ch C δ :=
    le_iSup (fun f : Fin 2 → ι → A ↦ Pr{let g ← $ᵗ Ch}[
      ∃ S : Finset ι,
        (1 - δ) * Fintype.card ι ≤ S.card ∧
        (∃ u ∈ C, ∀ x ∈ S, f 0 x + f 1 x <• (g : R) = u x) ∧
        (∃ i, ∀ u ∈ C, ∃ x ∈ S, f i x ≠ u x)]) f
  let q : (ι → A) × (ι → A) → UniPoly M d := fun c ↦
    if h_c : c ∈ halfCandidates C δ F₀ F₁ then Classical.choose (h_cand c h_c) else 0
  let bad : (ι → A) × (ι → A) → Ch → Prop := fun c g ↦
    h.eval (0 : R) + h.eval (1 : R) = μ ∧ (h - q c).eval (g : R) = 0
  have h_each : ∀ c ∈ halfCandidates C δ F₀ F₁,
      Pr{let g ← $ᵗ Ch}[bad c g] ≤ ϵ_pil M Ch 1 d := by
    intro c h_c
    by_cases h_sum : h.eval (0 : R) + h.eval (1 : R) = μ
    · have h_ne : h - q c ≠ 0 := fun h_0 ↦ by
        have h_q := (Classical.choose_spec (h_cand c h_c)).1
        rw [show h = q c from sub_eq_zero.mp h_0] at h_sum
        simp only [q, dite_eq_left h_c] at h_sum
        exact h_q h_sum
      exact le_trans (prEvent_mono _ _ _ fun g h_b ↦ h_b.2)
        (prEvent_eval_eq_zero_le Ch (h - q c) h_ne)
    · exact le_of_eq_of_le
        ((SampleableType.prEvent_uniformSample_eq_zero_iff _).mpr fun g h_b ↦ h_sum h_b.1)
        bot_le
  refine le_trans (prEvent_mono _ _ _ fun g h_ev ↦ ?_)
    ((prEvent_or_le _ mcaBad fun g ↦ ∃ c ∈ halfCandidates C δ F₀ F₁, bad c g).trans
      (add_le_add h_mca (prEvent_exists_mem_le_encard_mul _ bad _ h_each)))
  obtain ⟨h_sum, u, h_u, ⟨S, h_S, h_agree⟩, h_T⟩ := h_ev
  by_cases h_b : mcaBad g
  · exact Or.inl h_b
  refine Or.inr ?_
  have h_G : ∀ x ∈ S, f 0 x + f 1 x <• (g : R) = u x := fun x h_x ↦ by
    rw [← h_agree x h_x]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, smul_sub,
      MulOpposite.op_sub, MulOpposite.op_one, sub_smul, one_smul]
    abel
  have h_all : ∀ i, ∃ v ∈ C, ∀ x ∈ S, f i x = v x := by
    by_contra h_n
    simp only [not_forall, not_exists, not_and] at h_n
    obtain ⟨i, h_i⟩ := h_n
    exact h_b ⟨S, h_S, ⟨u, h_u, h_G⟩, i, fun v h_v ↦ by
      obtain ⟨x, h_x, h_ne⟩ := h_i v h_v
      exact ⟨x, h_x, h_ne⟩⟩
  obtain ⟨v₀, h_v₀, h_0⟩ := h_all 0
  obtain ⟨w, h_w, h_1⟩ := h_all 1
  have h_F₀ : ∀ x ∈ S, F₀ x = v₀ x := fun x h_x ↦ h_0 x h_x
  have h_F₁ : ∀ x ∈ S, F₁ x = (v₀ + w) x := fun x h_x ↦ by
    have h_a := h_0 x h_x
    have h_b' := h_1 x h_x
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply] at h_a h_b'
    change F₁ x = v₀ x + w x
    rw [← h_a, ← h_b']
    abel
  have h_c : (v₀, v₀ + w) ∈ halfCandidates C δ F₀ F₁ :=
    ⟨h_v₀, h_add v₀ h_v₀ w h_w, S, h_S, fun x h_x ↦ ⟨h_F₀ x h_x, h_F₁ x h_x⟩⟩
  refine ⟨(v₀, v₀ + w), h_c, h_sum, ?_⟩
  have h_u_eq : u = fun x ↦ v₀ x <• (1 - (g : R)) + (v₀ + w) x <• (g : R) := by
    refine h_unique u h_u _ (h_comb v₀ h_v₀ (v₀ + w) (h_add v₀ h_v₀ w h_w) g) S h_S
      fun x h_x ↦ ?_
    rw [← h_agree x h_x, h_F₀ x h_x, h_F₁ x h_x]
  have h_spec := (Classical.choose_spec (h_cand _ h_c)).2 g
  rw [UniPoly.eval_sub, sub_eq_zero]
  simp only [q, dite_eq_left h_c]
  rw [← h_T, h_u_eq]
  exact h_spec

end Core

end Zook

end Whir

end
