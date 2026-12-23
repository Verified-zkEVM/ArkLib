/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Shared.Base

/-! # ZOOK: the bad events of the base case

The knowledge forms of `base_core`, `base_challenge_spec` and `spot_challenge_spec` (Lemma 7.4 of
[CFW26]). The bad events do not mention a witness, and they are bounded for every input.

`CombBad` is the abstract event of the combination randomness `γ`: mutual correlated agreement
fails for `(g, y)`, or a candidate pair has an affine claim with a nonzero slope that vanishes at
`γ` (`prEvent_combBad_le`). `BaseBad` is this event for the base case: a pair of codewords close
to `(g, y)` has a wrong input claim and satisfies the target equation at `γ`
(`base_challenge_knowledge`). Outside `BaseBad`, an answer that passes the target check and whose
codeword agrees with `g + y · γ` on a large set gives a witness whose codeword agrees with `y` on
that set (`exists_witness_of_not_baseBad`). `SpotBad` is the event of the spot checks: the checks
pass although the codeword of the answer is far from `g + y · γ` (`spot_challenge_knowledge`).

## Correspondence with [CFW26]

* `CombMcaBad`: Definition 3.19.
* `CombBad`, `exists_halfCandidate_of_not_combMcaBad`, `exists_halfCandidate_of_not_combBad`,
  `BaseBad`, `base_challenge_knowledge`, `exists_witness_of_not_baseBad`: Lemma 7.4, item 1 of the
  error bounds in its proof.
* `SpotBad`, `spot_challenge_knowledge`: Lemma 7.4, item 2 of the error bounds in its proof.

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
  {Ch : Set R}

/-- Mutual correlated agreement fails at `γ` for the pair `(g, y)`: the combination `g + y · γ`
agrees with a codeword on a large set on which one of the two words agrees with no codeword. -/
def CombMcaBad (C : Set (ι → A)) (δ : ℝ) (g y : ι → A) (γ : Ch) : Prop :=
  let f : Fin 2 → ι → A := ![g, y]
  ∃ S : Finset ι,
    (1 - δ) * Fintype.card ι ≤ S.card ∧
    (∃ u ∈ C, ∀ x ∈ S, f 0 x + f 1 x <• (γ : R) = u x) ∧
    (∃ i, ∀ u ∈ C, ∃ x ∈ S, f i x ≠ u x)

/-- The bad event of the combination step of the base case, abstractly. Mutual correlated agreement
fails at `γ`, or some candidate pair `c` has an affine claim `c₀ c + c₁ c · γ` with a nonzero slope
that vanishes at `γ`. -/
def CombBad (C : Set (ι → A)) (δ : ℝ) (g y : ι → A)
    (c₀ c₁ : (ι → A) × (ι → A) → M) (γ : Ch) : Prop :=
  CombMcaBad C δ g y γ ∨ ∃ c ∈ halfCandidates C δ g y, c₁ c ≠ 0 ∧ c₀ c + c₁ c <• (γ : R) = 0

/-- The bad event of the combination step has probability at most
`ϵ_mca(C, δ) + |candidates| · ϵ_pil(C, 1, 2)`, for every pair of words and every family of affine
claims. A claim with a nonzero slope is a nonzero polynomial of degree below `2` in `γ`. -/
theorem prEvent_combBad_le [SampleableType Ch] [Finite Ch]
    (C : Set (ι → A)) (δ : ℝ)
    (g y : ι → A)
    (c₀ c₁ : (ι → A) × (ι → A) → M) :
    Pr{let γ ← $ᵗ Ch}[CombBad C δ g y c₀ c₁ γ] ≤
      ϵ_mca Ch C δ + ((halfCandidates C δ g y).encard : ℝ≥0∞) * ϵ_pil M Ch 1 2 := by
  classical
  have h_mca : Pr{let γ ← $ᵗ Ch}[CombMcaBad C δ g y γ] ≤ ϵ_mca Ch C δ :=
    le_iSup (fun f : Fin 2 → ι → A ↦ Pr{let γ ← $ᵗ Ch}[
      ∃ S : Finset ι,
        (1 - δ) * Fintype.card ι ≤ S.card ∧
        (∃ u ∈ C, ∀ x ∈ S, f 0 x + f 1 x <• (γ : R) = u x) ∧
        (∃ i, ∀ u ∈ C, ∃ x ∈ S, f i x ≠ u x)]) ![g, y]
  let bad : (ι → A) × (ι → A) → Ch → Prop := fun c γ ↦
    c₁ c ≠ 0 ∧ c₀ c + c₁ c <• (γ : R) = 0
  have h_each : ∀ c ∈ halfCandidates C δ g y,
      Pr{let γ ← $ᵗ Ch}[bad c γ] ≤ ϵ_pil M Ch 1 2 := by
    intro c _
    by_cases h_ne : c₁ c = 0
    · exact le_of_eq_of_le
        ((SampleableType.prEvent_uniformSample_eq_zero_iff _).mpr fun γ h_b ↦ h_b.1 h_ne) bot_le
    · exact le_trans (prEvent_mono _ _ _ fun γ h_b ↦ h_b.2)
        (prEvent_affine_eq_zero_le Ch (c₀ c) (c₁ c) h_ne)
  exact (prEvent_or_le _ (CombMcaBad C δ g y) fun γ ↦ ∃ c ∈ halfCandidates C δ g y, bad c γ).trans
    (add_le_add h_mca (prEvent_exists_mem_le_encard_mul _ bad _ h_each))

/-- Without a failure of mutual correlated agreement at `γ`, a codeword `u` that agrees with
`g + y · γ` on a large set `S` is the combination of a candidate pair whose components agree with
`g` and `y` on `S`. -/
theorem exists_halfCandidate_of_not_combMcaBad
    (C : Set (ι → A)) (δ : ℝ)
    (g y : ι → A)
    (h_comb : ∀ u ∈ C, ∀ v ∈ C, ∀ γ : Ch, (fun x ↦ u x + v x <• (γ : R)) ∈ C)
    (h_unique : ∀ u ∈ C, ∀ v ∈ C, ∀ S : Finset ι,
      (1 - δ) * Fintype.card ι ≤ S.card → (∀ x ∈ S, u x = v x) → u = v)
    (γ : Ch)
    (h_bad : ¬ CombMcaBad C δ g y γ)
    (u : ι → A) (h_u : u ∈ C)
    (S : Finset ι) (h_S : (1 - δ) * Fintype.card ι ≤ S.card)
    (h_agree : ∀ x ∈ S, g x + y x <• (γ : R) = u x) :
    ∃ c ∈ halfCandidates C δ g y, (∀ x ∈ S, g x = c.1 x ∧ y x = c.2 x) ∧
      u = fun x ↦ c.1 x + c.2 x <• (γ : R) := by
  classical
  let f : Fin 2 → ι → A := ![g, y]
  have h_all : ∀ i, ∃ v ∈ C, ∀ x ∈ S, f i x = v x := by
    by_contra h_n
    simp only [not_forall, not_exists, not_and] at h_n
    obtain ⟨i, h_i⟩ := h_n
    exact h_bad ⟨S, h_S, ⟨u, h_u, h_agree⟩, i, fun v h_v ↦ by
      obtain ⟨x, h_x, h_ne⟩ := h_i v h_v
      exact ⟨x, h_x, h_ne⟩⟩
  obtain ⟨v₀, h_v₀, h_0⟩ := h_all 0
  obtain ⟨v₁, h_v₁, h_1⟩ := h_all 1
  refine ⟨(v₀, v₁), ⟨h_v₀, h_v₁, S, h_S, fun x h_x ↦ ⟨h_0 x h_x, h_1 x h_x⟩⟩,
    fun x h_x ↦ ⟨h_0 x h_x, h_1 x h_x⟩, ?_⟩
  exact h_unique u h_u _ (h_comb v₀ h_v₀ v₁ h_v₁ γ) S h_S fun x h_x ↦ by
    rw [← h_agree x h_x]
    exact congrArg₂ (fun a b ↦ a + b <• (γ : R)) (h_0 x h_x) (h_1 x h_x)

/-- Outside the bad event of the combination step, a codeword `u` that agrees with `g + y · γ` on a
large set `S` is the combination of a candidate pair whose components agree with `g` and `y` on `S`,
and whose affine claim vanishes at `γ` only if its slope is zero. -/
theorem exists_halfCandidate_of_not_combBad
    (C : Set (ι → A)) (δ : ℝ)
    (g y : ι → A)
    (c₀ c₁ : (ι → A) × (ι → A) → M)
    (h_comb : ∀ u ∈ C, ∀ v ∈ C, ∀ γ : Ch, (fun x ↦ u x + v x <• (γ : R)) ∈ C)
    (h_unique : ∀ u ∈ C, ∀ v ∈ C, ∀ S : Finset ι,
      (1 - δ) * Fintype.card ι ≤ S.card → (∀ x ∈ S, u x = v x) → u = v)
    (γ : Ch)
    (h_bad : ¬ CombBad C δ g y c₀ c₁ γ)
    (u : ι → A) (h_u : u ∈ C)
    (S : Finset ι) (h_S : (1 - δ) * Fintype.card ι ≤ S.card)
    (h_agree : ∀ x ∈ S, g x + y x <• (γ : R) = u x) :
    ∃ c ∈ halfCandidates C δ g y, (∀ x ∈ S, g x = c.1 x ∧ y x = c.2 x) ∧
      u = (fun x ↦ c.1 x + c.2 x <• (γ : R)) ∧
      (c₀ c + c₁ c <• (γ : R) = 0 → c₁ c = 0) := by
  obtain ⟨c, h_c, h_halves, h_eq⟩ := exists_halfCandidate_of_not_combMcaBad C δ g y h_comb
    h_unique γ (fun h_m ↦ h_bad (Or.inl h_m)) u h_u S h_S h_agree
  refine ⟨c, h_c, h_halves, h_eq, fun h_zero ↦ ?_⟩
  by_contra h_ne
  exact h_bad (Or.inr ⟨c, h_c, h_ne, h_zero⟩)

end Core

section Specs

variable {R M «Σ» ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»] [DecidableEq «Σ»] [Fintype ι] [Nonempty ι]
  {ℓ r t : ℕ} {Ch : Set R}

/-- The bad event of the combination randomness of the base case. Mutual correlated agreement fails
at `γ` for the pair `(g, y)`, or a pair of codewords close to `(g, y)`, with messages `G` and `F`,
has a wrong input claim `⟨sl(st), F⟩ ≠ μ` and satisfies the target equation
`⟨sl(st), G⟩ + ⟨sl(st), F⟩ · γ = μ̃ + μ · γ`. -/
def BaseBad (Enc_C : Encoding R ℓ r ι «Σ») (sl : ⟨M{ℓ}|(St)) (δ : ℝ) (μ : M) (st : St)
    (y g : ι → «Σ») (μt : M) (γ : Ch) : Prop :=
  CombMcaBad (Set.range Enc_C) δ g y γ ∨
    ∃ G F : (Fin ℓ → R) × (Fin r → R),
      (Enc_C G, Enc_C F) ∈ halfCandidates (Set.range Enc_C) δ g y ∧
      ⟪sl st 0, F.1⟫ ≠ μ ∧
      ⟪sl st 0, G.1⟫ + ⟪sl st 0, F.1⟫ <• (γ : R) = μt + μ <• (γ : R)

omit [DecidableEq «Σ»] in
/-- Combination randomness of the base case, for every input. The bad event has probability at most
`baseError`: the candidate pairs are in the list around `(g, y)` of the code with two rows, and a
pair with a wrong input claim satisfies the target equation at a root of a nonzero affine
polynomial. -/
theorem base_challenge_knowledge [SampleableType Ch] [Finite Ch]
    (Enc_C : (Fin ℓ → R) × (Fin r → R) →ₗ[Rᵐᵒᵖ] (ι → «Σ»)) (sl : ⟨M{ℓ}|(St)) (δ : ℝ)
    (h_inj : Function.Injective Enc_C)
    (μ : M) (st : St) (y g : ι → «Σ») (μt : M) :
    Pr{let γ ← $ᵗ Ch}[BaseBad Enc_C sl δ μ st y g μt γ] ≤
      baseError M Ch (Set.range Enc_C) δ := by
  classical
  let claim : (ι → «Σ») → M := fun u ↦
    if h_u : ∃ w : (Fin ℓ → R) × (Fin r → R), Enc_C w = u then ⟪sl st 0, h_u.choose.1⟫ else 0
  have h_claim (w : (Fin ℓ → R) × (Fin r → R)) : claim (Enc_C w) = ⟪sl st 0, w.1⟫ := by
    have h_u : ∃ w' : (Fin ℓ → R) × (Fin r → R), Enc_C w' = Enc_C w := ⟨w, rfl⟩
    simp only [claim, h_u, ↓reduceDIte]
    rw [h_inj h_u.choose_spec]
  refine le_trans (prEvent_mono _ _ _ fun γ h_b ↦ ?_)
    ((prEvent_combBad_le (Set.range Enc_C) δ g y (fun c ↦ claim c.1 - μt)
      (fun c ↦ claim c.2 - μ)).trans
      (add_le_add le_rfl (mul_le_mul'
        (ENat.toENNReal_le.mpr (encard_halfCandidates_le _ δ g y)) le_rfl)))
  rcases h_b with h_m | ⟨G, F, h_c, h_ne, h_t⟩
  · exact Or.inl h_m
  · refine Or.inr ⟨(Enc_C G, Enc_C F), h_c, ?_, ?_⟩
    · change claim (Enc_C F) - μ ≠ 0
      rw [h_claim]
      exact sub_ne_zero.mpr h_ne
    · change claim (Enc_C G) - μt + (claim (Enc_C F) - μ) <• (γ : R) = 0
      rw [h_claim, h_claim, smul_sub, sub_add_sub_comm, h_t, sub_self]

/-- Outside the bad event of the combination randomness, an answer that passes the target check and
whose codeword agrees with `g + y · γ` on a large set `S` gives a witness of the input claim whose
codeword agrees with `y` on `S`. Both `g` and `y` agree with codewords on `S`, the answer is the
combination of their messages, and the target equation gives the input claim. -/
theorem exists_witness_of_not_baseBad
    (Enc_C : (Fin ℓ → R) × (Fin r → R) →ₗ[Rᵐᵒᵖ] (ι → «Σ»)) (sl : ⟨M{ℓ}|(St)) (δ : ℝ)
    (h_inj : Function.Injective Enc_C)
    (h_δ : δ < (Code.minRelHammingDistCode (Set.range Enc_C) : ℝ))
    (μ : M) (st : St) (y g : ι → «Σ») (μt : M) (γ : Ch)
    (h_bad : ¬ BaseBad Enc_C sl δ μ st y g μt γ)
    (ans : (Fin ℓ → R) × (Fin r → R))
    (S : Finset ι) (h_S : (1 - δ) * Fintype.card ι ≤ S.card)
    (h_agree : ∀ x ∈ S, g x + y x <• (γ : R) = Enc_C ans x)
    (h_t : ⟪sl st 0, ans.1⟫ = μt + μ <• (γ : R)) :
    ∃ w : (Fin ℓ → R) × (Fin r → R), (∀ x ∈ S, y x = Enc_C w x) ∧ ⟪sl st 0, w.1⟫ = μ := by
  obtain ⟨⟨_, _⟩, h_c, h_halves, h_eq⟩ := exists_halfCandidate_of_not_combMcaBad
    (Set.range Enc_C) δ g y
    (by
      rintro _ ⟨w, rfl⟩ _ ⟨w', rfl⟩ γ
      exact ⟨w + w' <• (γ : R), by rw [map_add, map_smul]; rfl⟩)
    (fun u h_u v h_v ↦ eq_of_agree_of_lt_minDist' _ δ h_δ u v h_u h_v) γ
    (fun h_m ↦ h_bad (Or.inl h_m)) (Enc_C ans) ⟨ans, rfl⟩ S h_S h_agree
  obtain ⟨⟨G, rfl⟩, ⟨F, rfl⟩, -⟩ := id h_c
  have h_lin : (fun x ↦ Enc_C G x + Enc_C F x <• (γ : R)) = Enc_C (G + F <• (γ : R)) := by
    rw [map_add, map_smul]
    rfl
  have h_fs : ans.1 = G.1 + F.1 <• (γ : R) := congrArg Prod.fst (h_inj (h_eq.trans h_lin))
  rw [h_fs, innerProd_add_smul] at h_t
  refine ⟨F, fun x h_x ↦ (h_halves x h_x).2, ?_⟩
  by_contra h_ne
  exact h_bad (Or.inr ⟨G, F, h_c, h_ne, h_t⟩)

/-- The bad event of the spot checks of the base case: the target check and the spot checks pass at
`Q` although the codeword of the answer is far from `g + y · γ`. -/
def SpotBad (Enc_C : Encoding R ℓ r ι «Σ») (sl : ⟨M{ℓ}|(St)) (δ : ℝ) (μ : M) (st : St)
    (y g : ι → «Σ») (μt : M) (γ : Ch) (ans : (Fin ℓ → R) × (Fin r → R)) (Q : Fin t → ι) : Prop :=
  ¬ (δᵣ(fun x ↦ g x + y x <• (γ : R), Enc_C ans) : ℝ) ≤ δ ∧
    ⟪sl st 0, ans.1⟫ = μt + μ <• (γ : R) ∧
    ∀ i, Enc_C ans (Q i) = g (Q i) + y (Q i) <• (γ : R)

/-- Spot checks of the base case, for every input. The bad event has probability at most
`(1 - δ)^t`: all `t` positions fall in the agreement set of two words that are far apart. -/
theorem spot_challenge_knowledge [SampleableType ι]
    (Enc_C : Encoding R ℓ r ι «Σ») (sl : ⟨M{ℓ}|(St)) (δ : ℝ)
    (μ : M) (st : St) (y g : ι → «Σ») (μt : M) (γ : Ch) (ans : (Fin ℓ → R) × (Fin r → R)) :
    Pr{let Q ← $ᵗ (Fin t → ι)}[SpotBad Enc_C sl δ μ st y g μt γ ans Q] ≤
      ENNReal.ofReal ((1 - δ) ^ t) := by
  by_cases h_far : (δᵣ(fun x ↦ g x + y x <• (γ : R), Enc_C ans) : ℝ) ≤ δ
  · exact le_of_eq_of_le
      ((SampleableType.prEvent_uniformSample_eq_zero_iff _).mpr fun Q h ↦ h.1 h_far) bot_le
  · exact le_trans (prEvent_mono _ _ _ fun Q h i ↦ (h.2.2 i).symm)
      (prEvent_forall_agree_le _ (Enc_C ans) δ t h_far)

end Specs

end Zook

end Whir

end
