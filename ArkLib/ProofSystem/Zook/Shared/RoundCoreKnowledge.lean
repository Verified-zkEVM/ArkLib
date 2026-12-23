/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Shared.RoundCore

/-! # ZOOK: one sumcheck round, abstractly, with its bad event

The knowledge form of `round_core` (item 2 of the error bounds in the proof of Lemma 6.6 of
[CFW26]). The bad event `RoundBad` does not mention a codeword close to the fold: mutual correlated
agreement fails, or a candidate pair has a claim polynomial with a wrong sum that agrees with the
prover's polynomial at the challenge. The event is bounded for every pair of halves
(`prEvent_roundBad_le`). Outside the event, a codeword close to the fold with the right claim is the
fold of a candidate pair with the right sum (`exists_halfCandidate_of_not_roundBad`).

## Correspondence with [CFW26]

* `McaBad`: Definition 3.19.
* `RoundBad`, `exists_halfCandidate_of_not_roundBad`: Lemma 6.6, item 2 of the error bounds in its
  proof.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open OracleComp
open scoped ENNReal RightActions

section Core

variable {R M A ι : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [AddCommGroup A] [Module Rᵐᵒᵖ A] [Fintype ι]
  {Ch : Set R} {d : ℕ}

/-- Mutual correlated agreement fails at `g` for the pair `(F₀, F₁ - F₀)`: the combination
`F₀ + (F₁ - F₀) · g` agrees with a codeword on a large set on which one of the two words agrees with
no codeword. -/
def McaBad (C : Set (ι → A)) (δ : ℝ) (F₀ F₁ : ι → A) (g : Ch) : Prop :=
  let f : Fin 2 → ι → A := ![F₀, F₁ - F₀]
  ∃ S : Finset ι,
    (1 - δ) * Fintype.card ι ≤ S.card ∧
    (∃ u ∈ C, ∀ x ∈ S, f 0 x + f 1 x <• (g : R) = u x) ∧
    (∃ i, ∀ u ∈ C, ∃ x ∈ S, f i x ≠ u x)

/-- The bad event of one sumcheck round, abstractly. Mutual correlated agreement fails at `g`, or
the prover's polynomial `h` has the sum `μ` and some candidate pair has a claim polynomial with a
different sum that agrees with `h` at `g`. -/
def RoundBad (C : Set (ι → A)) (δ : ℝ) (F₀ F₁ : ι → A)
    (q : (ι → A) × (ι → A) → UniPoly M d) (h : UniPoly M d) (μ : M) (g : Ch) : Prop :=
  McaBad C δ F₀ F₁ g ∨ ∃ c ∈ halfCandidates C δ F₀ F₁,
    h.eval (0 : R) + h.eval (1 : R) = μ ∧ (q c).eval (0 : R) + (q c).eval (1 : R) ≠ μ ∧
      (q c).eval (g : R) = h.eval (g : R)

/-- The bad event of one sumcheck round has probability at most
`ϵ_mca(C, δ) + |candidates| · ϵ_pil(C, 1, d)`, for every pair of halves and every family of claim
polynomials. A candidate whose polynomial has a wrong sum differs from `h`, so the two agree at a
root of a nonzero polynomial of degree below `d`. -/
theorem prEvent_roundBad_le [SampleableType Ch] [Finite Ch]
    (C : Set (ι → A)) (δ : ℝ)
    (F₀ F₁ : ι → A)
    (q : (ι → A) × (ι → A) → UniPoly M d)
    (h : UniPoly M d) (μ : M) :
    Pr{let g ← $ᵗ Ch}[RoundBad C δ F₀ F₁ q h μ g] ≤
      ϵ_mca Ch C δ + ((halfCandidates C δ F₀ F₁).encard : ℝ≥0∞) * ϵ_pil M Ch 1 d := by
  classical
  have h_mca : Pr{let g ← $ᵗ Ch}[McaBad C δ F₀ F₁ g] ≤ ϵ_mca Ch C δ :=
    le_iSup (fun f : Fin 2 → ι → A ↦ Pr{let g ← $ᵗ Ch}[
      ∃ S : Finset ι,
        (1 - δ) * Fintype.card ι ≤ S.card ∧
        (∃ u ∈ C, ∀ x ∈ S, f 0 x + f 1 x <• (g : R) = u x) ∧
        (∃ i, ∀ u ∈ C, ∃ x ∈ S, f i x ≠ u x)]) ![F₀, F₁ - F₀]
  let bad : (ι → A) × (ι → A) → Ch → Prop := fun c g ↦
    h.eval (0 : R) + h.eval (1 : R) = μ ∧ (q c).eval (0 : R) + (q c).eval (1 : R) ≠ μ ∧
      (q c).eval (g : R) = h.eval (g : R)
  have h_each : ∀ c ∈ halfCandidates C δ F₀ F₁,
      Pr{let g ← $ᵗ Ch}[bad c g] ≤ ϵ_pil M Ch 1 d := by
    intro c _
    by_cases h_eq : h - q c = 0
    · refine le_of_eq_of_le
        ((SampleableType.prEvent_uniformSample_eq_zero_iff _).mpr fun g h_b ↦ ?_) bot_le
      obtain ⟨h_sum, h_ne, -⟩ := h_b
      rw [← sub_eq_zero.mp h_eq] at h_ne
      exact h_ne h_sum
    · exact le_trans (prEvent_mono _ _ _ fun g h_b ↦ by
          rw [UniPoly.eval_sub, h_b.2.2, sub_self])
        (prEvent_eval_eq_zero_le Ch (h - q c) h_eq)
  exact (prEvent_or_le _ (McaBad C δ F₀ F₁) fun g ↦ ∃ c ∈ halfCandidates C δ F₀ F₁, bad c g).trans
    (add_le_add h_mca (prEvent_exists_mem_le_encard_mul _ bad _ h_each))

/-- Outside the bad event of one sumcheck round, a codeword `u` that agrees with the fold
`F₀ · (1 - g) + F₁ · g` on a large set `S` and whose claim is `h(g)` is the fold of a candidate
pair. The halves of the pair agree with `F₀` and `F₁` on `S`, and its claim polynomial has the sum
`μ`. -/
theorem exists_halfCandidate_of_not_roundBad
    (C : Set (ι → A)) (δ : ℝ)
    (F₀ F₁ : ι → A)
    (T : (ι → A) → Ch → M)
    (q : (ι → A) × (ι → A) → UniPoly M d)
    (h : UniPoly M d) (μ : M)
    (h_add : ∀ u ∈ C, ∀ v ∈ C, u + v ∈ C)
    (h_comb : ∀ u ∈ C, ∀ v ∈ C, ∀ g : Ch,
      (fun x ↦ u x <• (1 - (g : R)) + v x <• (g : R)) ∈ C)
    (h_unique : ∀ u ∈ C, ∀ v ∈ C, ∀ S : Finset ι,
      (1 - δ) * Fintype.card ι ≤ S.card → (∀ x ∈ S, u x = v x) → u = v)
    (h_q : ∀ c ∈ halfCandidates C δ F₀ F₁, ∀ g : Ch,
      T (fun x ↦ c.1 x <• (1 - (g : R)) + c.2 x <• (g : R)) g = (q c).eval (g : R))
    (g : Ch)
    (h_bad : ¬ RoundBad C δ F₀ F₁ q h μ g)
    (h_sum : h.eval (0 : R) + h.eval (1 : R) = μ)
    (u : ι → A) (h_u : u ∈ C)
    (S : Finset ι) (h_S : (1 - δ) * Fintype.card ι ≤ S.card)
    (h_agree : ∀ x ∈ S, F₀ x <• (1 - (g : R)) + F₁ x <• (g : R) = u x)
    (h_T : T u g = h.eval (g : R)) :
    ∃ c ∈ halfCandidates C δ F₀ F₁, (∀ x ∈ S, F₀ x = c.1 x ∧ F₁ x = c.2 x) ∧
      u = (fun x ↦ c.1 x <• (1 - (g : R)) + c.2 x <• (g : R)) ∧
      (q c).eval (0 : R) + (q c).eval (1 : R) = μ := by
  classical
  let f : Fin 2 → ι → A := ![F₀, F₁ - F₀]
  have h_G : ∀ x ∈ S, f 0 x + f 1 x <• (g : R) = u x := fun x h_x ↦ by
    rw [← h_agree x h_x]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, smul_sub,
      MulOpposite.op_sub, MulOpposite.op_one, sub_smul, one_smul]
    abel
  have h_all : ∀ i, ∃ v ∈ C, ∀ x ∈ S, f i x = v x := by
    by_contra h_n
    simp only [not_forall, not_exists, not_and] at h_n
    obtain ⟨i, h_i⟩ := h_n
    exact h_bad (Or.inl ⟨S, h_S, ⟨u, h_u, h_G⟩, i, fun v h_v ↦ by
      obtain ⟨x, h_x, h_ne⟩ := h_i v h_v
      exact ⟨x, h_x, h_ne⟩⟩)
  obtain ⟨v₀, h_v₀, h_0⟩ := h_all 0
  obtain ⟨w, h_w, h_1⟩ := h_all 1
  have h_F₀ : ∀ x ∈ S, F₀ x = v₀ x := fun x h_x ↦ h_0 x h_x
  have h_F₁ : ∀ x ∈ S, F₁ x = (v₀ + w) x := fun x h_x ↦ by
    have h_a := h_0 x h_x
    have h_b := h_1 x h_x
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply] at h_a h_b
    change F₁ x = v₀ x + w x
    rw [← h_a, ← h_b]
    abel
  have h_c : (v₀, v₀ + w) ∈ halfCandidates C δ F₀ F₁ :=
    ⟨h_v₀, h_add v₀ h_v₀ w h_w, S, h_S, fun x h_x ↦ ⟨h_F₀ x h_x, h_F₁ x h_x⟩⟩
  have h_u_eq : u = fun x ↦ v₀ x <• (1 - (g : R)) + (v₀ + w) x <• (g : R) := by
    refine h_unique u h_u _ (h_comb v₀ h_v₀ (v₀ + w) (h_add v₀ h_v₀ w h_w) g) S h_S
      fun x h_x ↦ ?_
    rw [← h_agree x h_x, h_F₀ x h_x, h_F₁ x h_x]
  refine ⟨(v₀, v₀ + w), h_c, fun x h_x ↦ ⟨h_F₀ x h_x, h_F₁ x h_x⟩, h_u_eq, ?_⟩
  by_contra h_ne
  refine h_bad (Or.inr ⟨(v₀, v₀ + w), h_c, h_sum, h_ne, ?_⟩)
  rw [← h_T, h_u_eq]
  exact (h_q _ h_c g).symm

end Core

end Zook

end Whir

end
