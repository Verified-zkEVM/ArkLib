/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.Interactive.Choreo.Soundness
public import ArkLib.Interactive.Security.Implications.BadEvents
public import ArkLib.ProofSystem.Zook.Interaction.Sumcheck
public import ArkLib.ProofSystem.Zook.Shared.Fold
public import ArkLib.ProofSystem.Zook.Shared.RoundCore

/-! # ZOOK: round-by-round soundness of the zero-knowledge sumcheck

Lemma 6.6 of [CFW26] for the script `sumcheck`. The languages come from `relationPre` and
`relationMid` by quantifying over the witness.

## Correspondence with [CFW26]

* `inputLanguage`: Definition 5.7.
* `midLanguage`: the state of Lemma 6.6.
* `mask_challenge_spec`: Lemma 6.6, item 1 of the error bounds in its proof.
* `round_challenge_spec`: Lemma 6.6, item 2 of the error bounds in its proof.
* `sumcheckError`, `sumcheck_rbrSoundness`: Lemma 6.6.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open Interactive Interactive.Choreo Interaction OracleComp
open PFunctor FreeM
open scoped ENNReal RightActions

variable {R M «Σ» ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»] [DecidableEq «Σ»] [Fintype ι] [Nonempty ι]
  {K ℓ a dₘ dₛ r : ℕ}
  {Ch : Set R}

section Definitions

variable (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)
  (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M) (δ : ℝ)

/-- The input language: some witness satisfies `relationPre`. -/
def inputLanguage :
    Set ((M × St) × (interleavedSlot ι «Σ» (K + 0)).bundle.Data) :=
  { x | ∃ f rand ybar, relationPre (k := K) Enc_C sl slₐ δ x.1.1 x.1.2 x.2 f rand ybar }

/-- The language after `j` sumcheck rounds: some witness satisfies `relationMid`. -/
def midLanguage (j : ℕ) :
    Set (RoundStatement M St Ch j × (interleavedSlot ι «Σ» (K + 0)).bundle.Data) :=
  { x | ∃ (k : ℕ) (h : K = j + k) (f : Fin (2 ^ k * ℓ + 2 ^ k * a) → R)
      (rand : Fin (2 ^ k * (p dₘ dₛ + r)) → R),
    relationMid Enc_C j (castForm (two_pow_split h ℓ) sl) (castForm (two_pow_split h a) slₐ) m δ
      x.1.1.1 x.1.1.2.1 (x.1.1.2.2 : R) (fun i ↦ (x.1.2 i : R)) (splitRows h x.2) f rand
      (Enc_C_flat Enc_C f rand) }

/-- The output language: the conditions of `relationMid` after all `K` rounds, on the folded
oracle. -/
def outputLanguage :
    Set (OutputStatement M St R Ch K dₘ × (interleavedSlot ι «Σ» 0).bundle.Data) :=
  { x | ∃ (f : Fin (2 ^ 0 * ℓ + 2 ^ 0 * a) → R) (rand : Fin (2 ^ 0 * (p dₘ dₛ + r)) → R),
    δᵣ(x.2, Enc_C_flat Enc_C f rand) ≤ δ ∧
    Ψ K m (fun i ↦ (x.1.2.1.1.2 i : R)) (rowMasks rand) +
      ⟪slsla (⊙[K] (castForm (two_pow_split (Nat.add_zero K).symm ℓ) sl))
        (⊙[K] (castForm (two_pow_split (Nat.add_zero K).symm a) slₐ))
        (x.1.2.1.1.1, fun i ↦ (x.1.2.1.1.2 i : R)) 0, f⟫ <• (x.1.2.1.2 : R) = x.1.1 }

end Definitions

section Errors

variable (M) (Ch) [SampleableType Ch]

/-- The error of the combination randomness: `Λ(C^{≡2^K}, δ) · ϵ_pil(C, 1, 2)`. -/
noncomputable def maskError (C : Set (ι → «Σ»)) (K : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  Λ(ic C (BHypercube K), δ) * ϵ_pil M Ch 1 2

/-- The error of sumcheck round `j` (counted from `0`):
`ϵ_mca(C^{≡2^(K-j-1)}, δ) + Λ(C^{≡2^(K-j)}, δ) · ϵ_pil(C, 1, dₛ)`. -/
noncomputable def roundError (C : Set (ι → «Σ»)) (K dₛ : ℕ) (δ : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ϵ_mca Ch (ic C (BHypercube (K - (j + 1)))) δ +
    Λ(ic C (BHypercube (K - j)), δ) * ϵ_pil M Ch 1 dₛ

end Errors

section Challenges

variable [SampleableType Ch]
  (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → «Σ»))
  (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M) (δ : ℝ)

omit [DecidableEq M] in
/-- Combination randomness. A codeword of the list around `y` has `⟨sl(st), f⟩ ≠ μ`, so its
condition is a nonzero polynomial of degree below `2` in `ε`. -/
theorem mask_challenge_spec
    [Finite Ch]
    (h_inj : Function.Injective Enc_C)
    (μ : M)
    (st : St)
    (y : InterleavedWord ι «Σ» (K + 0))
    (μt : M)
    (h_x : ((μ, st), y) ∉ inputLanguage Enc_C sl slₐ δ) :
    Pr{let ε ← $ᵗ Ch}[
      (((μt + μ <• (ε : R), st, ε), (Fin.elim0 : Fin 0 → Ch)), y) ∈
        midLanguage Enc_C sl slₐ m δ 0] ≤
      maskError M Ch (Set.range Enc_C) K δ := by
  classical
  let γ₀ : Fin 0 → R := fun i ↦ ((Fin.elim0 : Fin 0 → Ch) i : R)
  let bad : (ι → BHypercube K → «Σ») → Ch → Prop := fun u ε ↦
    ∃ (f : Fin (2 ^ K * ℓ + 2 ^ K * a) → R) (rand : Fin (2 ^ K * (p dₘ dₛ + r)) → R),
      Enc_C_flat Enc_C f rand = u ∧
      Ψ 0 m γ₀ (rowMasks rand) + ⟪slsla sl slₐ st 0, f⟫ <• (ε : R) = μt + μ <• (ε : R)
  have h_event : ∀ ε : Ch,
      (((μt + μ <• (ε : R), st, ε), (Fin.elim0 : Fin 0 → Ch)), y) ∈
        midLanguage Enc_C sl slₐ m δ 0 →
      ∃ u ∈ Code.closeCodewordsRel (ic (Set.range Enc_C) (BHypercube K)) y δ, bad u ε := by
    rintro ε ⟨k, h, f, rand, -, h_dist, h_sum⟩
    obtain rfl : k = K := by omega
    rw [fold_zero_splitRows] at h_dist
    refine ⟨Enc_C_flat Enc_C f rand, Code.mem_closeCodewordsRel_iff.mpr
      ⟨Enc_C_flat_mem_ic _ f rand, h_dist⟩, f, rand, rfl, ?_⟩
    have h_form : slsla (⊙[0] (castForm (two_pow_split h ℓ) sl))
        (⊙[0] (castForm (two_pow_split h a) slₐ)) (st, γ₀) = slsla sl slₐ st := by
      unfold slsla
      rw [fixing_zero_castForm, fixing_zero_castForm]
    rw [← h_form]
    exact h_sum
  have h_bad : ∀ u ∈ Code.closeCodewordsRel (ic (Set.range Enc_C) (BHypercube K)) y δ,
      Pr{let ε ← $ᵗ Ch}[bad u ε] ≤ ϵ_pil M Ch 1 2 := by
    intro u h_u
    by_cases h_ex : ∃ (f : Fin (2 ^ K * ℓ + 2 ^ K * a) → R)
        (rand : Fin (2 ^ K * (p dₘ dₛ + r)) → R), Enc_C_flat Enc_C f rand = u
    · obtain ⟨f₀, rand₀, rfl⟩ := h_ex
      have h_ne : ⟪slsla sl slₐ st 0, f₀⟫ ≠ μ := fun h_eq ↦
        h_x ⟨f₀, rand₀, Enc_C_flat Enc_C f₀ rand₀, (Code.mem_closeCodewordsRel_iff.mp h_u).2,
          rfl, h_eq⟩
      refine le_trans (prEvent_mono _ _ _ fun ε h_b ↦ ?_)
        (prEvent_affine_eq_zero_le Ch (Ψ 0 m γ₀ (rowMasks rand₀) - μt)
          (⟪slsla sl slₐ st 0, f₀⟫ - μ) (sub_ne_zero.mpr h_ne))
      obtain ⟨f, rand, h_enc, h_eq⟩ := h_b
      obtain ⟨rfl, rfl⟩ := Enc_C_flat_injective Enc_C h_inj h_enc
      rw [smul_sub, sub_add_sub_comm, h_eq, sub_self]
    · exact le_of_eq_of_le
        ((SampleableType.prEvent_uniformSample_eq_zero_iff _).mpr
          fun ε ⟨f, rand, h_enc, _⟩ ↦ h_ex ⟨f, rand, h_enc⟩)
        bot_le
  refine le_trans (prEvent_mono _ _ _ h_event) ?_
  by_cases h_pil : ϵ_pil M Ch 1 2 = 0
  · refine le_of_eq_of_le ((SampleableType.prEvent_uniformSample_eq_zero_iff _).mpr ?_)
      bot_le
    rintro ε ⟨u, h_u, h_b⟩
    exact (SampleableType.prEvent_uniformSample_eq_zero_iff (bad u)).mp
      (le_antisymm ((h_bad u h_u).trans_eq h_pil) bot_le) ε h_b
  · by_cases h_fin :
        (Code.closeCodewordsRel (ic (Set.range Enc_C) (BHypercube K)) y δ).Finite
    · refine le_trans (prEvent_mono _ _ _ fun ε ⟨u, h_u, h_b⟩ ↦
          (⟨u, h_fin.mem_toFinset.mpr h_u, h_b⟩ : ∃ u ∈ h_fin.toFinset, bad u ε))
        ((prEvent_exists_finset_le_card_mul h_fin.toFinset _ bad
          fun u h_u ↦ h_bad u (h_fin.mem_toFinset.mp h_u)).trans ?_)
      unfold maskError
      have h_le := Code.encard_closeCodewordsRel_le_Lambda
        (ic (Set.range Enc_C) (BHypercube K)) δ y
      rw [h_fin.encard_eq_coe_toFinset_card] at h_le
      have h_card : (h_fin.toFinset.card : ℝ≥0∞) ≤
          (Λ(ic (Set.range Enc_C) (BHypercube K), δ) : ℝ≥0∞) := by
        exact_mod_cast ENat.toENNReal_le.mpr h_le
      exact mul_le_mul' h_card le_rfl
    · have h_top : Λ(ic (Set.range Enc_C) (BHypercube K), δ) = ⊤ :=
        top_le_iff.mp ((Set.encard_eq_top_iff.mpr h_fin) ▸
          Code.encard_closeCodewordsRel_le_Lambda (ic (Set.range Enc_C) (BHypercube K)) δ y)
      unfold maskError
      rw [h_top]
      simp [ENNReal.top_mul h_pil]


omit [DecidableEq M] in
/-- Sumcheck challenge. A codeword close to the next fold either breaks mutual correlated agreement
or is the fold of a codeword close to the current one, whose claim is a polynomial that differs from
the prover's. -/
theorem round_challenge_spec
    [Finite Ch]
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c)
    (h_inj : Function.Injective Enc_C)
    (h_δ : δ < (Code.minRelHammingDistCode (Set.range Enc_C) : ℝ))
    (h_d : 3 ≤ dₛ)
    (j : ℕ)
    (h_j : j < K)
    (μ : M)
    (st : St)
    (ε : Ch)
    (γ : Fin j → Ch)
    (y : InterleavedWord ι «Σ» (K + 0))
    (h : UniPoly M dₛ)
    (h_x : (((μ, st, ε), γ), y) ∉ midLanguage Enc_C sl slₐ m δ j) :
    Pr{let g ← $ᵗ Ch}[
      h.eval (0 : R) + h.eval (1 : R) = μ ∧
      (((h.eval (g : R), st, ε), Fin.snoc γ g), y) ∈
        midLanguage Enc_C sl slₐ m δ (j + 1)] ≤
      roundError M Ch (Set.range Enc_C) K dₛ δ j := by
  classical
  let : AddCommGroup «Σ» := Module.addCommMonoidToAddCommGroup Rᵐᵒᵖ
  obtain ⟨k, rfl⟩ : ∃ k, K = j + 1 + k := ⟨K - (j + 1), by omega⟩
  have h₁ : j + 1 + k = j + (k + 1) := by omega
  let γR : Fin j → R := fun i ↦ (γ i : R)
  have h_snoc (g : Ch) :
      (fun i ↦ ((Fin.snoc γ g : Fin (j + 1) → Ch) i : R)) = Fin.snoc γR (g : R) := by
    funext i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp [γR]
  let C : Set (ι → BHypercube k → «Σ») := ic (Set.range Enc_C) (BHypercube k)
  let Fj : InterleavedWord ι «Σ» (k + 1) := fold j (splitRows h₁ y) γR
  let F₀ : ι → BHypercube k → «Σ» := fun z c ↦ Fj z (Fin.cons 0 c)
  let F₁ : ι → BHypercube k → «Σ» := fun z c ↦ Fj z (Fin.cons 1 c)
  let claim : R → (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) → (Fin (2 ^ k * (p dₘ dₛ + r)) → R) → M :=
    fun x f rand ↦ Ψ (j + 1) m (Fin.snoc γR x) (rowMasks rand) +
      ⟪slsla (⊙[j + 1] (castForm (two_pow_split rfl ℓ) sl))
        (⊙[j + 1] (castForm (two_pow_split rfl a) slₐ)) (st, Fin.snoc γR x) 0, f⟫ <• (ε : R)
  let T : (ι → BHypercube k → «Σ») → Ch → M := fun u g ↦
    if h_u : ∃ w : (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) × (Fin (2 ^ k * (p dₘ dₛ + r)) → R),
        Enc_C_flat Enc_C w.1 w.2 = u then
      claim (g : R) h_u.choose.1 h_u.choose.2
    else 0
  have h_T (f : Fin (2 ^ k * ℓ + 2 ^ k * a) → R) (rand : Fin (2 ^ k * (p dₘ dₛ + r)) → R)
      (g : Ch) : T (Enc_C_flat Enc_C f rand) g = claim (g : R) f rand := by
    have h_u : ∃ w : (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) × (Fin (2 ^ k * (p dₘ dₛ + r)) → R),
        Enc_C_flat Enc_C w.1 w.2 = Enc_C_flat Enc_C f rand := ⟨(f, rand), rfl⟩
    obtain ⟨h_f, h_r⟩ := Enc_C_flat_injective Enc_C h_inj h_u.choose_spec
    simp only [T, h_u, ↓reduceDIte]
    rw [h_f, h_r]
  have h_event : ∀ g : Ch,
      (h.eval (0 : R) + h.eval (1 : R) = μ ∧
        (((h.eval (g : R), st, ε), Fin.snoc γ g), y) ∈ midLanguage Enc_C sl slₐ m δ (j + 1)) →
      h.eval (0 : R) + h.eval (1 : R) = μ ∧
        ∃ u ∈ C, (∃ S : Finset ι, (1 - δ) * Fintype.card ι ≤ S.card ∧
          ∀ x ∈ S, F₀ x <• (1 - (g : R)) + F₁ x <• (g : R) = u x) ∧
          T u g = h.eval (g : R) := by
    rintro g ⟨h_sum, k', h', f, rand, -, h_dist, h_claim⟩
    obtain rfl : k' = k := by omega
    simp only [h_snoc] at h_dist h_claim
    refine ⟨h_sum, Enc_C_flat Enc_C f rand, Enc_C_flat_mem_ic _ f rand, ?_, ?_⟩
    · obtain ⟨S, h_S, h_agree⟩ := (relHammingDist_le_iff_exists_agree _ _ δ).mp h_dist
      refine ⟨S, h_S, fun x h_x ↦ ?_⟩
      rw [← h_agree x h_x]
      funext c
      exact (fold_succ h₁ (splitRows h' y) γR (g : R) x c).symm
    · rw [h_T]
      exact h_claim
  have h_cand : ∀ c ∈ halfCandidates C δ F₀ F₁,
      ∃ q : UniPoly M dₛ, q.eval (0 : R) + q.eval (1 : R) ≠ μ ∧
        ∀ g : Ch, T (fun x ↦ c.1 x <• (1 - (g : R)) + c.2 x <• (g : R)) g = q.eval (g : R) := by
    rintro c ⟨h_c₁, h_c₂, S, h_S, h_agree⟩
    obtain ⟨f, rand, h_enc⟩ := exists_Enc_C_flat_eq Enc_C (joinHalves c)
      (joinHalves_mem_ic _ c h_c₁ h_c₂)
    obtain ⟨q, h_q_sum, h_q⟩ := claim_step h_d (two_pow_split rfl ℓ) (two_pow_split h₁ ℓ)
      (two_pow_split rfl a) (two_pow_split h₁ a) sl slₐ m st (ε : R) γR f rand
    refine ⟨q, fun h_eq ↦ h_x ⟨k + 1, h₁, f, rand, rfl, ?_, h_q_sum ▸ h_eq⟩, fun g ↦ ?_⟩
    · rw [h_enc]
      exact (relHammingDist_le_iff_exists_agree _ _ δ).mpr ⟨S, h_S, fun x h_x ↦
        eq_joinHalves Fj c x (h_agree x h_x).1 (h_agree x h_x).2⟩
    · have h_comb : (fun x ↦ c.1 x <• (1 - (g : R)) + c.2 x <• (g : R)) =
          Enc_C_flat Enc_C (foldMsg f (g : R)) (foldFlat rand (g : R)) := by
        funext z b
        rw [Enc_C_flat_fold, h_enc, joinHalves_cons_zero, joinHalves_cons_one]
        rfl
      rw [h_comb, h_T]
      exact (h_q (g : R) (h_central g)).symm
  have h_list : ((halfCandidates C δ F₀ F₁).encard : ℝ≥0∞) ≤
      (Λ(ic (Set.range Enc_C) (BHypercube (k + 1)), δ) : ℝ≥0∞) := by
    have h_sub : joinHalves '' halfCandidates C δ F₀ F₁ ⊆
        Code.closeCodewordsRel (ic (Set.range Enc_C) (BHypercube (k + 1))) Fj δ := by
      rintro _ ⟨c, ⟨h_c₁, h_c₂, S, h_S, h_agree⟩, rfl⟩
      exact Code.mem_closeCodewordsRel_iff.mpr ⟨joinHalves_mem_ic _ c h_c₁ h_c₂,
        (relHammingDist_le_iff_exists_agree _ _ δ).mpr ⟨S, h_S, fun x h_x ↦
          eq_joinHalves Fj c x (h_agree x h_x).1 (h_agree x h_x).2⟩⟩
    have h_le := (Set.encard_le_encard h_sub).trans
      (Code.encard_closeCodewordsRel_le_Lambda _ δ Fj)
    rw [joinHalves_injective.encard_image] at h_le
    exact_mod_cast ENat.toENNReal_le.mpr h_le
  refine le_trans (prEvent_mono _ _ _ h_event)
    ((round_core C δ F₀ F₁ T h μ (fun u h_u v h_v ↦ add_mem_ic_range Enc_C u v h_u h_v)
      (fun u h_u v h_v g ↦ comb_mem_ic_range Enc_C u v h_u h_v _ _)
      (fun u h_u v h_v ↦ eq_of_agree_of_lt_minDist _ δ h_δ u v h_u h_v) h_cand).trans ?_)
  unfold roundError
  rw [show j + 1 + k - (j + 1) = k by omega, show j + 1 + k - j = k + 1 by omega]
  exact add_le_add le_rfl (mul_le_mul' h_list le_rfl)

end Challenges

section Rounds

variable [SampleableType Ch]
  (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → «Σ»))
  (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M) (δ : ℝ)

omit [DecidableEq M] in
/-- Round-by-round soundness of the mask round. -/
theorem maskRound_rbrSoundness
    [Finite Ch]
    (h_inj : Function.Injective Enc_C) :
    (oracleVerifier
      (maskRound (ι := ι) («Σ» := «Σ») (St := St) (Ch := Ch) (k := K) (ℓ := ℓ) (a := a)
        (dₛ := dₛ) (r := r) m)).rbrSoundness
      (inputLanguage Enc_C sl slₐ δ) (midLanguage Enc_C sl slₐ m δ 0)
      (fun _ ↦ maskError M Ch (Set.range Enc_C) K δ) := by
  refine oracleVerifier_rbrSoundnessUsing_of_badEvents _ _ _ _ _
    (fun x ↦ .message fun μt ↦ .oracleChallenge
      (fun ε ↦ (((μt + x.1.1 <• (ε : R), x.1.2, ε), (Fin.elim0 : Fin 0 → Ch)), x.2) ∈
        midLanguage Enc_C sl slₐ m δ 0)
      fun _ ↦ .done)
    (fun x h_x ↦ by
      intro μt
      exact ⟨mask_challenge_spec Enc_C sl slₐ m δ h_inj x.1.1 x.1.2 x.2 μt h_x,
        fun _ _ ↦ trivial⟩)
    fun x _ tr _ h_out ↦ ?_
  obtain ⟨⟨μ, st⟩, y⟩ := x
  obtain ⟨μt, ε, ⟨⟩⟩ := tr
  exact Or.inl h_out

/-- Round-by-round soundness of sumcheck round `j`. -/
theorem sumcheckRound_rbrSoundness
    [Finite Ch]
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c)
    (h_inj : Function.Injective Enc_C)
    (h_δ : δ < (Code.minRelHammingDistCode (Set.range Enc_C) : ℝ))
    (h_d : 3 ≤ dₛ)
    (sl' : ⟨M{2 ^ K * ℓ}|(St)) (slₐ' : ⟨M{2 ^ K * a}|(St))
    (j : ℕ)
    (h_j : j < K) :
    (oracleVerifier
      (sumcheckRound (ι := ι) («Σ» := «Σ») (Ch := Ch) (dₛ := dₛ) (r := r) m sl' slₐ'
        j)).rbrSoundness
      (midLanguage Enc_C sl slₐ m δ j) (midLanguage Enc_C sl slₐ m δ (j + 1))
      (fun _ ↦ roundError M Ch (Set.range Enc_C) K dₛ δ j) := by
  refine oracleVerifier_rbrSoundnessUsing_of_badEvents _ _ _ _ _
    (fun x ↦ .message fun h ↦ .oracleChallenge
      (fun g ↦ h.eval (0 : R) + h.eval (1 : R) = x.1.1.1 ∧
        (((h.eval (g : R), x.1.1.2.1, x.1.1.2.2), Fin.snoc x.1.2 g), x.2) ∈
          midLanguage Enc_C sl slₐ m δ (j + 1))
      fun _ ↦ .done)
    (fun x h_x ↦ by
      intro h
      exact ⟨round_challenge_spec Enc_C sl slₐ m δ h_central h_inj h_δ h_d j h_j x.1.1.1 x.1.1.2.1
        x.1.1.2.2 x.1.2 x.2 h h_x, fun _ _ ↦ trivial⟩)
    fun x _ tr h_checks h_out ↦ ?_
  obtain ⟨⟨⟨μ, st, ε⟩, γ⟩, y⟩ := x
  obtain ⟨h, g, ⟨⟩⟩ := tr
  exact Or.inl ⟨by simpa using h_checks _ List.mem_cons_self, h_out⟩

omit [SampleableType Ch] [DecidableEq M] [Nonempty ι] in
/-- Round-by-round soundness of the output step, which has no challenge. -/
theorem foldOutput_rbrSoundness :
    (oracleVerifier
      (foldOutput (ι := ι) («Σ» := «Σ») (St := St) (Ch := Ch) (k := K) (ℓ := ℓ) (a := a)
        (dₛ := dₛ) (r := r) m)).rbrSoundness
      (midLanguage Enc_C sl slₐ m δ K) (outputLanguage Enc_C sl slₐ m δ)
      (fun _ ↦ 0) := by
  refine oracleVerifier_rbrSoundnessUsing_of_badEvents _ _ _ _ _ (fun _ ↦ .done)
    (fun _ _ ↦ trivial) fun x h_x tr _ h_out ↦ h_x ?_
  obtain ⟨⟨⟨μ, st, ε⟩, γ⟩, y⟩ := x
  obtain ⟨⟩ := tr
  obtain ⟨f, rand, h_dist, h_sum⟩ := h_out
  exact ⟨0, (Nat.add_zero K).symm, f, rand, rfl, h_dist, h_sum⟩

end Rounds

section Protocol

variable [SampleableType Ch]
  (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → «Σ»))
  (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M) (δ : ℝ)

variable (M Ch) in
/-- The round-by-round errors of the zero-knowledge sumcheck: `maskError` at the combination
randomness and `roundError` at the challenge of round `j`. -/
noncomputable def sumcheckError (C : Set (ι → «Σ»)) (K dₛ : ℕ) (δ : ℝ) :
    ChallengeNode oracleRoles (sumcheckProtocolSpec M Ch K dₛ) → ℝ≥0∞ :=
  combineDraw (m := fun _ ↦ ℝ≥0∞) oracleRoles (maskProtocolSpec M Ch)
    (fun _ ↦ repeatProtocolSpec (fun _ ↦ roundProtocolSpec M Ch dₛ) K OracleProtocolSpec.done)
    (fun _ ↦ maskError M Ch C K δ)
    fun _ ↦ repeatNodes (M := fun _ ↦ ℝ≥0∞) K _ (fun j _ ↦ roundError M Ch C K dₛ δ j)
      (fun _ ↦ 0)

/-- Round-by-round soundness of the zero-knowledge sumcheck. -/
theorem sumcheck_rbrSoundness
    [Finite Ch]
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c)
    (h_inj : Function.Injective Enc_C)
    (h_δ : δ < (Code.minRelHammingDistCode (Set.range Enc_C) : ℝ))
    (h_d : 3 ≤ dₛ)
    (sl' : ⟨M{2 ^ K * ℓ}|(St)) (slₐ' : ⟨M{2 ^ K * a}|(St)) :
    (oracleVerifier
      (sumcheck (ι := ι) («Σ» := «Σ») (Ch := Ch) (dₛ := dₛ) (r := r) m sl' slₐ')).rbrSoundness
      (inputLanguage Enc_C sl slₐ δ) (outputLanguage Enc_C sl slₐ m δ)
      (sumcheckError M Ch (Set.range Enc_C) K dₛ δ) := by
  rw [Choreo.rbrSoundness_iff_uniformDraw, uniformDraw_append]
  exact rbrSoundnessUsing_bind _ _
    (maskRound_rbrSoundness Enc_C sl slₐ m δ h_inj)
    (rbrSoundness_repeatUp
      (T := fun j ↦ RoundStatement M St Ch j)
      (B := fun _ ↦ (interleavedSlot ι «Σ» (K + 0)).bundle)
      (W := fun _ ↦ FoldedWitness R ℓ a dₘ dₛ r)
      (p := fun _ ↦ roundProtocolSpec M Ch dₛ)
      K (fun j x ↦ sumcheckRound m sl' slₐ' j x) (fun x ↦ foldOutput m x)
      (midLanguage Enc_C sl slₐ m δ) (fun j _ ↦ roundError M Ch (Set.range Enc_C) K dₛ δ j)
      (εTail := fun _ ↦ 0)
      (fun j ↦ sumcheckRound_rbrSoundness Enc_C sl slₐ m δ h_central h_inj h_δ h_d sl' slₐ' j
        j.isLt)
      (foldOutput_rbrSoundness Enc_C sl slₐ m δ))

end Protocol

end Zook

end Whir

end
