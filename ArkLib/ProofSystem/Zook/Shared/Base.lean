/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Shared.CodeSwitchBounds

/-! # ZOOK: the soundness bounds of the base case

Lemma 7.4 of [CFW26] as bounds on uniform draws: the combination randomness `γ` and the spot
checks of the non-succinct protocol of Construction 7.2.

## Correspondence with [CFW26]

* `base_core`: Lemma 7.4, item 1 of the error bounds in its proof.
* `BaseClose`: the state of Lemma 7.4 after the combination randomness.
* `base_challenge_spec`: Lemma 7.4, item 1 of the error bounds in its proof.
* `spot_challenge_spec`: Lemma 7.4, item 2 of the error bounds in its proof.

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
  [AddCommMonoid A] [Module Rᵐᵒᵖ A] [Fintype ι]
  {Ch : Set R} [SampleableType Ch] [Finite Ch]

/-- The combination step of the base case, abstractly. A codeword close to `g + y · γ` either
witnesses a failure of mutual correlated agreement, or is the combination of a pair of codewords
close to `(g, y)`, whose claim is then a nonzero polynomial of degree below `2` in `γ`. -/
theorem base_core
    (C : Set (ι → A)) (δ : ℝ)
    (g y : ι → A)
    (P : (ι → A) → Ch → Prop)
    (h_comb : ∀ u ∈ C, ∀ v ∈ C, ∀ γ : Ch, (fun x ↦ u x + v x <• (γ : R)) ∈ C)
    (h_unique : ∀ u ∈ C, ∀ v ∈ C, ∀ S : Finset ι,
      (1 - δ) * Fintype.card ι ≤ S.card → (∀ x ∈ S, u x = v x) → u = v)
    (h_cand : ∀ c ∈ halfCandidates C δ g y,
      ∃ c₀ c₁ : M, c₁ ≠ 0 ∧
        ∀ γ : Ch, P (fun x ↦ c.1 x + c.2 x <• (γ : R)) γ → c₀ + c₁ <• (γ : R) = 0) :
    Pr{let γ ← $ᵗ Ch}[
      ∃ u ∈ C, (∃ S : Finset ι, (1 - δ) * Fintype.card ι ≤ S.card ∧
        ∀ x ∈ S, g x + y x <• (γ : R) = u x) ∧ P u γ] ≤
      ϵ_mca Ch C δ + ((halfCandidates C δ g y).encard : ℝ≥0∞) * ϵ_pil M Ch 1 2 := by
  classical
  let f : Fin 2 → ι → A := ![g, y]
  let mcaBad : Ch → Prop := fun γ ↦ ∃ S : Finset ι,
    (1 - δ) * Fintype.card ι ≤ S.card ∧
    (∃ u ∈ C, ∀ x ∈ S, f 0 x + f 1 x <• (γ : R) = u x) ∧
    (∃ i, ∀ u ∈ C, ∃ x ∈ S, f i x ≠ u x)
  have h_mca : Pr{let γ ← $ᵗ Ch}[mcaBad γ] ≤ ϵ_mca Ch C δ :=
    le_iSup (fun f : Fin 2 → ι → A ↦ Pr{let γ ← $ᵗ Ch}[
      ∃ S : Finset ι,
        (1 - δ) * Fintype.card ι ≤ S.card ∧
        (∃ u ∈ C, ∀ x ∈ S, f 0 x + f 1 x <• (γ : R) = u x) ∧
        (∃ i, ∀ u ∈ C, ∃ x ∈ S, f i x ≠ u x)]) f
  let bad : (ι → A) × (ι → A) → Ch → Prop := fun c γ ↦
    P (fun x ↦ c.1 x + c.2 x <• (γ : R)) γ
  have h_each : ∀ c ∈ halfCandidates C δ g y,
      Pr{let γ ← $ᵗ Ch}[bad c γ] ≤ ϵ_pil M Ch 1 2 := by
    intro c h_c
    obtain ⟨c₀, c₁, h_ne, h_imp⟩ := h_cand c h_c
    exact le_trans (prEvent_mono _ _ _ h_imp) (prEvent_affine_eq_zero_le Ch c₀ c₁ h_ne)
  refine le_trans (prEvent_mono _ _ _ fun γ h_ev ↦ ?_)
    ((prEvent_or_le _ mcaBad fun γ ↦ ∃ c ∈ halfCandidates C δ g y, bad c γ).trans
      (add_le_add h_mca (prEvent_exists_mem_le_encard_mul _ bad _ h_each)))
  obtain ⟨u, h_u, ⟨S, h_S, h_agree⟩, h_P⟩ := h_ev
  by_cases h_b : mcaBad γ
  · exact Or.inl h_b
  refine Or.inr ?_
  have h_all : ∀ i, ∃ v ∈ C, ∀ x ∈ S, f i x = v x := by
    by_contra h_n
    simp only [not_forall, not_exists, not_and] at h_n
    obtain ⟨i, h_i⟩ := h_n
    exact h_b ⟨S, h_S, ⟨u, h_u, h_agree⟩, i, fun v h_v ↦ by
      obtain ⟨x, h_x, h_ne⟩ := h_i v h_v
      exact ⟨x, h_x, h_ne⟩⟩
  obtain ⟨v₀, h_v₀, h_0⟩ := h_all 0
  obtain ⟨v₁, h_v₁, h_1⟩ := h_all 1
  have h_c : (v₀, v₁) ∈ halfCandidates C δ g y :=
    ⟨h_v₀, h_v₁, S, h_S, fun x h_x ↦ ⟨h_0 x h_x, h_1 x h_x⟩⟩
  refine ⟨(v₀, v₁), h_c, ?_⟩
  have h_u_eq : u = fun x ↦ v₀ x + v₁ x <• (γ : R) :=
    h_unique u h_u _ (h_comb v₀ h_v₀ v₁ h_v₁ γ) S h_S fun x h_x ↦ by
      rw [← h_agree x h_x]
      exact congrArg₂ (fun a b ↦ a + b <• (γ : R)) (h_0 x h_x) (h_1 x h_x)
  change P (fun x ↦ v₀ x + v₁ x <• (γ : R)) γ
  rw [← h_u_eq]
  exact h_P

end Core

section Pair

variable {ι A : Type}

/-- The word with two rows whose rows are the given words. -/
def pairWord (c : (ι → A) × (ι → A)) : ι → BHypercube 1 → A :=
  fun z b ↦ if b 0 = 0 then c.1 z else c.2 z

theorem pairWord_injective : Function.Injective (pairWord : (ι → A) × (ι → A) → _) := by
  intro c c' h
  refine Prod.ext (funext fun z ↦ ?_) (funext fun z ↦ ?_)
  · simpa [pairWord] using congrFun (congrFun h z) fun _ ↦ 0
  · simpa [pairWord] using congrFun (congrFun h z) fun _ ↦ 1

theorem pairWord_mem_ic (C : Set (ι → A)) (c : (ι → A) × (ι → A)) (h₁ : c.1 ∈ C) (h₂ : c.2 ∈ C) :
    pairWord c ∈ ic C (BHypercube 1) := by
  intro b
  by_cases h_b : b 0 = 0
  · have h_row : (fun z ↦ pairWord c z b) = c.1 := funext fun z ↦ by simp [pairWord, h_b]
    change (fun z ↦ pairWord c z b) ∈ C
    rw [h_row]
    exact h₁
  · have h_row : (fun z ↦ pairWord c z b) = c.2 := funext fun z ↦ by simp [pairWord, h_b]
    change (fun z ↦ pairWord c z b) ∈ C
    rw [h_row]
    exact h₂

variable [Fintype ι] [Nonempty ι] [DecidableEq A]

omit [DecidableEq A] in
/-- The pairs of codewords close to `(g, y)` number at most the list size of the code with two
rows. -/
theorem encard_halfCandidates_le (C : Set (ι → A)) (δ : ℝ) (g y : ι → A) :
    (halfCandidates C δ g y).encard ≤ Λ(ic C (BHypercube 1), δ) := by
  classical
  have h_sub : pairWord '' halfCandidates C δ g y ⊆
      Code.closeCodewordsRel (ic C (BHypercube 1)) (pairWord (g, y)) δ := by
    rintro _ ⟨c, ⟨h_c₁, h_c₂, S, h_S, h_agree⟩, rfl⟩
    exact Code.mem_closeCodewordsRel_iff.mpr ⟨pairWord_mem_ic C c h_c₁ h_c₂,
      (relHammingDist_le_iff_exists_agree _ _ δ).mpr ⟨S, h_S, fun x h_x ↦ funext fun b ↦ by
        simp only [pairWord, (h_agree x h_x).1, (h_agree x h_x).2]⟩⟩
  have h_le := (Set.encard_le_encard h_sub).trans
    (Code.encard_closeCodewordsRel_le_Lambda _ δ (pairWord (g, y)))
  rwa [pairWord_injective.encard_image] at h_le

/-- Below the minimum distance, codewords that agree on a set of relative size `1 - δ` are
equal. -/
theorem eq_of_agree_of_lt_minDist' (C : Set (ι → A)) (δ : ℝ)
    (h_δ : δ < (Code.minRelHammingDistCode C : ℝ)) (u v : ι → A) (h_u : u ∈ C) (h_v : v ∈ C)
    (S : Finset ι) (h_S : (1 - δ) * Fintype.card ι ≤ S.card) (h_agree : ∀ x ∈ S, u x = v x) :
    u = v := by
  by_contra h_ne
  have h_min : Code.minRelHammingDistCode C ≤ δᵣ(u, v) :=
    Code.minRelHammingDistCode_le ⟨(u, v), ⟨h_u, h_v, h_ne⟩, rfl⟩
  have h_close : (δᵣ(u, v) : ℝ) ≤ δ :=
    (relHammingDist_le_iff_exists_agree u v δ).mpr ⟨S, h_S, h_agree⟩
  have h_cast : (Code.minRelHammingDistCode C : ℝ) ≤ δᵣ(u, v) := by exact_mod_cast h_min
  linarith

end Pair

section Specs

variable {R M «Σ» ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»] [DecidableEq «Σ»] [Fintype ι] [Nonempty ι]
  {ℓ r t : ℕ} {Ch : Set R}

omit [Fintype ι] [Nonempty ι] [DecidableEq «Σ»] [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»] in
theorem innerProd_add_smul (w : Fin ℓ → M) (G F : Fin ℓ → R) (γ : R) :
    ⟪w, G + F <• γ⟫ = ⟪w, G⟫ + ⟪w, F⟫ <• γ := by
  simp [innerProd, Finset.sum_add_distrib, Finset.smul_sum, add_smul, mul_smul]

/-- The state of the base case after the combination randomness: the answer of some prover encodes
to a word close to `g + y · γ` and passes the target check. -/
def BaseClose (Enc_C : Encoding R ℓ r ι «Σ») (sl : ⟨M{ℓ}|(St)) (δ : ℝ) (μ : M) (st : St)
    (y g : ι → «Σ») (μt : M) (γ : Ch) : Prop :=
  ∃ fs rs, (δᵣ(fun x ↦ g x + y x <• (γ : R), Enc_C (fs, rs)) : ℝ) ≤ δ ∧
    ⟪sl st 0, fs⟫ = μt + μ <• (γ : R)

variable (M Ch) in
/-- The error of the combination randomness of the base case:
`ϵ_mca(C, δ) + Λ(C^{≡2}, δ) · ϵ_pil(C, 1, 2)`. -/
noncomputable def baseError [SampleableType Ch] (C : Set (ι → «Σ»)) (δ : ℝ) : ℝ≥0∞ :=
  ϵ_mca Ch C δ + Λ(ic C (BHypercube 1), δ) * ϵ_pil M Ch 1 2

/-- Combination randomness of the base case. Let the encoding be injective and let `δ` be below the
minimum relative distance of the code. For an input outside the relaxed language, `BaseClose` holds
at a uniform `γ` with probability at most `baseError`. -/
theorem base_challenge_spec [SampleableType Ch] [Finite Ch]
    (Enc_C : (Fin ℓ → R) × (Fin r → R) →ₗ[Rᵐᵒᵖ] (ι → «Σ»)) (sl : ⟨M{ℓ}|(St)) (δ : ℝ)
    (h_inj : Function.Injective Enc_C)
    (h_δ : δ < (Code.minRelHammingDistCode (Set.range Enc_C) : ℝ))
    (μ : M) (st : St) (y g : ι → «Σ») (μt : M)
    (h_x : ((μ, st), y) ∉ relaxedLanguage Enc_C sl δ) :
    Pr{let γ ← $ᵗ Ch}[BaseClose Enc_C sl δ μ st y g μt γ] ≤
      baseError M Ch (Set.range Enc_C) δ := by
  let P : (ι → «Σ») → Ch → Prop := fun u γ ↦
    ∃ fs rs, Enc_C (fs, rs) = u ∧ ⟪sl st 0, fs⟫ = μt + μ <• (γ : R)
  refine le_trans (prEvent_mono _ _ _ fun γ ⟨fs, rs, h_d, h_t⟩ ↦
      (⟨Enc_C (fs, rs), ⟨_, rfl⟩, (relHammingDist_le_iff_exists_agree _ _ δ).mp h_d,
        fs, rs, rfl, h_t⟩ : ∃ u ∈ Set.range Enc_C,
          (∃ S : Finset ι, (1 - δ) * Fintype.card ι ≤ S.card ∧
            ∀ x ∈ S, g x + y x <• (γ : R) = u x) ∧ P u γ))
    ((base_core (Set.range Enc_C) δ g y P ?_
      (fun u h_u v h_v ↦ eq_of_agree_of_lt_minDist' _ δ h_δ u v h_u h_v) ?_).trans
      (add_le_add le_rfl (mul_le_mul'
        (ENat.toENNReal_le.mpr (encard_halfCandidates_le _ δ g y)) le_rfl)))
  · rintro _ ⟨w, rfl⟩ _ ⟨w', rfl⟩ γ
    exact ⟨w + w' <• (γ : R), by rw [map_add, map_smul]; rfl⟩
  · rintro ⟨_, _⟩ ⟨⟨⟨G, R'⟩, rfl⟩, ⟨⟨F, Rr⟩, rfl⟩, S, h_S, h_agree⟩
    have h_ne : ⟪sl st 0, F⟫ ≠ μ := fun h_eq ↦
      h_x ⟨F, Rr, Enc_C (F, Rr), (relHammingDist_le_iff_exists_agree _ _ δ).mpr
        ⟨S, h_S, fun x h_x ↦ (h_agree x h_x).2⟩, rfl, h_eq⟩
    refine ⟨⟪sl st 0, G⟫ - μt, ⟪sl st 0, F⟫ - μ, sub_ne_zero.mpr h_ne, ?_⟩
    rintro γ ⟨fs, rs, h_enc, h_t⟩
    have h_lin : (fun x ↦ Enc_C (G, R') x + Enc_C (F, Rr) x <• (γ : R)) =
        Enc_C ((G, R') + (F, Rr) <• (γ : R)) := by
      rw [map_add, map_smul]
      rfl
    have h_fs : fs = G + F <• (γ : R) := congrArg Prod.fst (h_inj (h_enc.trans h_lin))
    rw [h_fs, innerProd_add_smul] at h_t
    rw [smul_sub, sub_add_sub_comm, h_t, sub_self]

/-- Spot checks of the base case. Without `BaseClose`, the target check and the `t` spot checks pass
with probability at most `(1 - δ)^t`. -/
theorem spot_challenge_spec [SampleableType ι]
    (Enc_C : Encoding R ℓ r ι «Σ») (sl : ⟨M{ℓ}|(St)) (δ : ℝ)
    (μ : M) (st : St) (y g : ι → «Σ») (μt : M) (γ : Ch) (ans : (Fin ℓ → R) × (Fin r → R))
    (h_close : ¬ BaseClose Enc_C sl δ μ st y g μt γ) :
    Pr{let Q ← $ᵗ (Fin t → ι)}[
      ⟪sl st 0, ans.1⟫ = μt + μ <• (γ : R) ∧
        ∀ i, Enc_C ans (Q i) = g (Q i) + y (Q i) <• (γ : R)] ≤
      ENNReal.ofReal ((1 - δ) ^ t) := by
  by_cases h_t : ⟪sl st 0, ans.1⟫ = μt + μ <• (γ : R)
  · have h_far : ¬ (δᵣ(fun x ↦ g x + y x <• (γ : R), Enc_C ans) : ℝ) ≤ δ := fun h_d ↦
      h_close ⟨ans.1, ans.2, h_d, h_t⟩
    exact le_trans (prEvent_mono _ _ _ fun Q h i ↦ (h.2 i).symm)
      (prEvent_forall_agree_le _ (Enc_C ans) δ t h_far)
  · exact le_of_eq_of_le
      ((SampleableType.prEvent_uniformSample_eq_zero_iff _).mpr fun Q h ↦ h_t h.1) bot_le

end Specs

end Zook

end Whir

end
