/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import Mathlib.Data.Sym.Card
public import ArkLib.ProofSystem.Zook.Shared.CodeSwitch
public import ArkLib.ProofSystem.Zook.Shared.RoundCore

/-! # ZOOK: the soundness bounds of the code switch

Lemma 9.1 and Lemma 9.11 of [CFW26] as bounds on uniform draws: an out-of-domain sample separates
the messages of the list, uniform queries catch a far word, and the batching randomness catches a
nonzero discrepancy.

## Correspondence with [CFW26]

* `relaxedLanguage`: Definition 5.7.
* `OodCollision`: the event `Coll(g, ρ_ood)` of Lemma 9.11.
* `ood_challenge_spec`: Lemma 9.1.
* `shift_challenge_spec`: Lemma 9.11, the final round.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open OracleComp
open scoped ENNReal RightActions

section Prob

variable {α β : Type} [SampleableType α]

/-- Union bound over unordered pairs of distinct candidates: a symmetric event that has
probability at most `e` for each pair has probability at most `|S|² / 2 · e` for some pair. -/
theorem prEvent_exists_pair_le {γ : Type} (S : Set γ) (bad : γ → γ → α → Prop) (e : ℝ≥0∞)
    (h_symm : ∀ u v x, bad u v x → bad v u x)
    (h : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Pr{let x ← $ᵗ α}[bad u v x] ≤ e) :
    Pr{let x ← $ᵗ α}[∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ bad u v x] ≤ (S.encard : ℝ≥0∞) ^ 2 / 2 * e := by
  classical
  by_cases h_fin : S.Finite
  · let T : Finset (Sym2 γ) := h_fin.toFinset.offDiag.image Sym2.mk.uncurry
    let badT : Sym2 γ → α → Prop := fun z x ↦ ∃ u v, z = s(u, v) ∧ bad u v x
    have h_each : ∀ z ∈ T, Pr{let x ← $ᵗ α}[badT z x] ≤ e := by
      intro z h_z
      obtain ⟨⟨u₀, v₀⟩, h_mem, rfl⟩ := Finset.mem_image.mp h_z
      obtain ⟨h_u, h_v, h_ne⟩ := Finset.mem_offDiag.mp h_mem
      refine le_trans (prEvent_mono _ _ _ fun x ⟨u, v, h_eq, h_b⟩ ↦ ?_)
        (h u₀ (h_fin.mem_toFinset.mp h_u) v₀ (h_fin.mem_toFinset.mp h_v) h_ne)
      rcases Sym2.eq_iff.mp h_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h_b
      · exact h_symm _ _ _ h_b
    refine le_trans (prEvent_mono _ _ _ fun x ⟨u, h_u, v, h_v, h_ne, h_b⟩ ↦
        (⟨s(u, v), Finset.mem_image.mpr ⟨(u, v), Finset.mem_offDiag.mpr
          ⟨h_fin.mem_toFinset.mpr h_u, h_fin.mem_toFinset.mpr h_v, h_ne⟩, rfl⟩, u, v, rfl, h_b⟩ :
          ∃ z ∈ T, badT z x))
      ((prEvent_exists_finset_le_card_mul T _ badT h_each).trans (mul_le_mul' ?_ le_rfl))
    have h_card : T.card = h_fin.toFinset.card.choose 2 := Sym2.card_image_offDiag _
    have h_nat : h_fin.toFinset.card.choose 2 * 2 ≤ h_fin.toFinset.card ^ 2 := by
      rw [Nat.choose_two_right, sq]
      exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    rw [h_card, h_fin.encard_eq_coe_toFinset_card,
      ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    exact_mod_cast h_nat
  · by_cases h_e : e = 0
    · refine le_of_eq_of_le ((SampleableType.prEvent_uniformSample_eq_zero_iff _).mpr ?_) bot_le
      rintro x ⟨u, h_u, v, h_v, h_ne, h_b⟩
      exact (SampleableType.prEvent_uniformSample_eq_zero_iff (bad u v)).mp
        (le_antisymm ((h u h_u v h_v h_ne).trans_eq h_e) bot_le) x h_b
    · rw [Set.encard_eq_top_iff.mpr h_fin, ENat.toENNReal_top, ENNReal.top_pow two_ne_zero,
        ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top, ENNReal.top_mul h_e]
      exact le_top

/-- A uniform pair: an event that has probability at most `e` in the second coordinate, for every
first coordinate outside `P`, has probability at most `Pr[P] + e`. -/
theorem prEvent_uniformSample_prod_le [SampleableType β] (P : α → Prop) (Q : α × β → Prop)
    (e : ℝ≥0∞) (h : ∀ a, ¬ P a → Pr{let b ← $ᵗ β}[Q (a, b)] ≤ e) :
    Pr{let c ← $ᵗ (α × β)}[Q c] ≤ Pr{let a ← $ᵗ α}[P a] + e := by
  rw [SampleableType.uniformSample_prod_eq_bind]
  refine prEvent_bind_le_prEvent_add _ _ P Q fun a h_a ↦ ?_
  simpa using h a h_a

end Prob

section Query

variable {ι A : Type} [Fintype ι] [Nonempty ι] [SampleableType ι] [DecidableEq A]

/-- Uniform queries: words that are not `δ`-close agree at `t` uniform positions with probability
at most `(1 - δ) ^ t`. -/
theorem prEvent_forall_agree_le (u v : ι → A) (δ : ℝ) (t : ℕ) (h : ¬ (δᵣ(u, v) : ℝ) ≤ δ) :
    Pr{let xs ← $ᵗ (Fin t → ι)}[∀ i, u (xs i) = v (xs i)] ≤ ENNReal.ofReal ((1 - δ) ^ t) := by
  classical
  let S : Finset ι := Finset.univ.filter fun x ↦ u x = v x
  have h_lt : (S.card : ℝ) < (1 - δ) * Fintype.card ι := by
    by_contra h_c
    exact h ((relHammingDist_le_iff_exists_agree u v δ).mpr
      ⟨S, not_lt.mp h_c, fun x h_x ↦ (Finset.mem_filter.mp h_x).2⟩)
  have h_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have h_filter : (Finset.univ.filter fun xs : Fin t → ι ↦ ∀ i, u (xs i) = v (xs i)) =
      Fintype.piFinset fun _ ↦ S := by
    ext xs
    simp [S, Fintype.mem_piFinset]
  have h_real : ENNReal.ofReal (((S.card : ℝ) / Fintype.card ι) ^ t) =
      ((S.card ^ t : ℕ) : ℝ≥0∞) / ((Fintype.card ι ^ t : ℕ) : ℝ≥0∞) := by
    rw [div_pow, ENNReal.ofReal_div_of_pos (by positivity), ← Nat.cast_pow, ← Nat.cast_pow,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [SampleableType.prEvent_uniformSample, h_filter, Fintype.card_piFinset_const,
    Fintype.card_fun, Fintype.card_fin, ← h_real]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ t)
  rw [div_le_iff₀ h_pos]
  exact h_lt.le

end Query

section Specs

variable {R M «Σ'» A ι ι' St Dood Dze : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [DecidableEq M] [DecidableEq «Σ'»] [DecidableEq A]
  [Fintype ι] [Nonempty ι] [Fintype ι'] [Nonempty ι']
  {ℓ r rood r' w t tood n s : ℕ}

/-- The language of the relaxed relation `R̃^δ_{C,sl}`: some witness satisfies it. -/
def relaxedLanguage (Enc_C : Encoding R n s ι A) (sl : ⟨M{n}|(St)) (δ : ℝ) :
    Set ((M × St) × (ι → A)) :=
  { x | ∃ f rand ybar, R_tilde_C_sl Enc_C sl δ x.1.1 x.1.2 x.2 f rand ybar }

/-- The event `Coll(g, ρ_ood)`: two codewords of the list around `g` encode distinct messages with
the same out-of-domain answers. -/
def OodCollision (Enc_C' : Encoding R n s ι' «Σ'») (zeood : Dood → Matrix (Fin tood) (Fin n) M)
    (δ' : ℝ) (g : ι' → «Σ'») (ρood : Dood) : Prop :=
  ∃ G G' rand rand', (δᵣ(g, Enc_C' (G, rand)) : ℝ) ≤ δ' ∧ (δᵣ(g, Enc_C' (G', rand')) : ℝ) ≤ δ' ∧
    G ≠ G' ∧ zeood ρood ⋆ᵥ G = zeood ρood ⋆ᵥ G'

omit [DecidableEq M] [Nonempty ι'] in
/-- Out-of-domain samples. If the encoding of `C'` is injective, a uniform sample `ρ_ood` of a
zero-evader with error `ε_ood` satisfies `OodCollision` with probability at most
`Λ(C', δ')² / 2 · ε_ood`. -/
theorem ood_challenge_spec [SampleableType Dood]
    (Enc_C' : Encoding R n s ι' «Σ'») (zeood : Dood → Matrix (Fin tood) (Fin n) M)
    (δ' : ℝ) (εood : ℝ≥0∞)
    (h_inj' : Function.Injective Enc_C')
    (h_ood : IsZeroEvaderR R zeood εood)
    (g : ι' → «Σ'») :
    Pr{let ρood ← $ᵗ Dood}[OodCollision Enc_C' zeood δ' g ρood] ≤
      (Λ(Set.range Enc_C', δ') : ℝ≥0∞) ^ 2 / 2 * εood := by
  classical
  let Ms : Set (Fin n → R) := { G | ∃ rand, (δᵣ(g, Enc_C' (G, rand)) : ℝ) ≤ δ' }
  let φ : (Fin n → R) → ι' → «Σ'» := fun G ↦
    Enc_C' (G, Classical.epsilon fun rand ↦ (δᵣ(g, Enc_C' (G, rand)) : ℝ) ≤ δ')
  have h_maps : Set.MapsTo φ Ms (Code.closeCodewordsRel (Set.range Enc_C') g δ') := fun G h_G ↦
    Code.mem_closeCodewordsRel_iff.mpr ⟨⟨_, rfl⟩, Classical.epsilon_spec h_G⟩
  have h_injOn : Set.InjOn φ Ms := fun G _ G' _ h_eq ↦ (Prod.mk.inj (h_inj' h_eq)).1
  have h_card : (Ms.encard : ℝ≥0∞) ≤ (Λ(Set.range Enc_C', δ') : ℝ≥0∞) :=
    ENat.toENNReal_le.mpr ((Set.encard_le_encard_of_injOn h_maps h_injOn).trans
      (Code.encard_closeCodewordsRel_le_Lambda _ δ' g))
  refine le_trans (prEvent_mono _ _ _ fun ρood ⟨G, G', rand, rand', h_d, h_d', h_ne, h_eq⟩ ↦
      (⟨G, ⟨rand, h_d⟩, G', ⟨rand', h_d'⟩, h_ne, h_eq⟩ :
        ∃ G ∈ Ms, ∃ G' ∈ Ms, G ≠ G' ∧ zeood ρood ⋆ᵥ G = zeood ρood ⋆ᵥ G'))
    ((prEvent_exists_pair_le Ms (fun G G' ρood ↦ zeood ρood ⋆ᵥ G = zeood ρood ⋆ᵥ G') εood
      (fun _ _ _ h_eq ↦ h_eq.symm) fun G _ G' _ h_ne ↦ ?_).trans
      (mul_le_mul' (ENNReal.div_le_div_right (pow_le_pow_left' h_card 2) 2) le_rfl))
  refine le_trans (prEvent_mono _ _ _ fun ρood h_eq ↦ ?_) (h_ood (G - G') (sub_ne_zero.mpr h_ne))
  rw [lcMatVec_sub, h_eq, sub_self]

/-- In-domain queries and batching, the final round of the code switch. Without a collision, at most
one message of the list matches the out-of-domain answers. Either its input codeword is far from `y`
and the queries catch it, or a discrepancy is nonzero and the batching catches it. -/
theorem shift_challenge_spec [SampleableType ι] [SampleableType Dze]
    (Enc_C : (Fin ℓ → R) × (Fin r → R) →ₗ[Rᵐᵒᵖ] (ι → Fin w → M))
    (Enc_C' : Encoding R (ℓ + r + rood) r' ι' «Σ'»)
    (sl : ⟨M{ℓ}|(St))
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (δ δ' : ℝ) (εzero : ℝ≥0∞)
    (h_inj' : Function.Injective Enc_C')
    (h_central : ∀ ρ i (x : R), Commute (ze ρ i 0) x)
    (h_ze : IsZeroEvaderM M ze εzero)
    (μ : M) (st : St) (y : ι → Fin w → M) (g : ι' → «Σ'») (ρood : Dood) (ys : Fin tood → M)
    (h_x : ((μ, st), y) ∉ relaxedLanguage Enc_C sl δ)
    (h_coll : ¬ OodCollision Enc_C' zeood δ' g ρood) :
    Pr{let c ← $ᵗ ((Fin t → ι) × Dze)}[
      (((switchClaims μ ys (fun i ↦ y (c.1 i)) ᵥ⋆ ze c.2) 0, switchState st ρood c.1 c.2), g) ∈
        relaxedLanguage Enc_C' (switchForm sl Enc_C zeood ze) δ'] ≤
      ENNReal.ofReal ((1 - δ) ^ t) + (Λ(Set.range Enc_C', δ') : ℝ≥0∞) * εzero := by
  classical
  let actual : (Fin (ℓ + r + rood) → R) → (Fin t → ι) → Fin (1 + tood + t * w) → M := fun G xs ↦
    switchClaims ⟪sl st 0, switchMain G⟫ (zeood ρood ⋆ᵥ G)
      fun i ↦ Enc_C (switchMain G, switchRand G) (xs i)
  let claimed : (Fin t → ι) → Fin (1 + tood + t * w) → M := fun xs ↦
    switchClaims μ ys fun i ↦ y (xs i)
  let P : (Fin t → ι) → Prop := fun xs ↦
    ∃ G rand, (δᵣ(g, Enc_C' (G, rand)) : ℝ) ≤ δ' ∧ actual G xs = claimed xs
  have h_out : ∀ (xs : Fin t → ι) (ρ : Dze),
      (((switchClaims μ ys (fun i ↦ y (xs i)) ᵥ⋆ ze ρ) 0, switchState st ρood xs ρ), g) ∈
        relaxedLanguage Enc_C' (switchForm sl Enc_C zeood ze) δ' →
      ∃ G rand, (δᵣ(g, Enc_C' (G, rand)) : ℝ) ≤ δ' ∧
        ((actual G xs - claimed xs) ᵥ⋆ ze ρ) 0 = 0 := by
    rintro xs ρ ⟨G, rand, gbar, h_dist, rfl, h_claim⟩
    refine ⟨G, rand, h_dist, ?_⟩
    rw [innerProd_switchForm _ _ _ _ h_central, innerProd_switchRows] at h_claim
    rw [lcVecMat_sub, h_claim, sub_self]
  refine le_trans (prEvent_uniformSample_prod_le P _ _ fun xs h_P ↦ ?_) (add_le_add ?_ le_rfl)
  · let bad : (ι' → «Σ'») → Dze → Prop := fun u ρ ↦
      ∃ G rand, Enc_C' (G, rand) = u ∧ ((actual G xs - claimed xs) ᵥ⋆ ze ρ) 0 = 0
    refine le_trans (prEvent_mono _ _ _ fun ρ h_m ↦ ?_)
      ((prEvent_exists_mem_le_encard_mul (Code.closeCodewordsRel (Set.range Enc_C') g δ') bad
        εzero fun u h_u ↦ ?_).trans (mul_le_mul'
          (ENat.toENNReal_le.mpr (Code.encard_closeCodewordsRel_le_Lambda _ δ' g)) le_rfl))
    · obtain ⟨G, rand, h_dist, h_z⟩ := h_out xs ρ h_m
      exact ⟨Enc_C' (G, rand), Code.mem_closeCodewordsRel_iff.mpr ⟨⟨_, rfl⟩, h_dist⟩, G, rand,
        rfl, h_z⟩
    · by_cases h_ex : ∃ G rand, Enc_C' (G, rand) = u
      · obtain ⟨G₀, rand₀, rfl⟩ := h_ex
        have h_ne : actual G₀ xs - claimed xs ≠ 0 := fun h_0 ↦
          h_P ⟨G₀, rand₀, (Code.mem_closeCodewordsRel_iff.mp h_u).2, sub_eq_zero.mp h_0⟩
        refine le_trans (prEvent_mono _ _ _ fun ρ ⟨G, rand, h_enc, h_z⟩ ↦ ?_) (h_ze _ h_ne)
        rw [(Prod.mk.inj (h_inj' h_enc)).1] at h_z
        funext c
        rw [Subsingleton.elim c 0]
        exact h_z
      · refine le_of_eq_of_le ((SampleableType.prEvent_uniformSample_eq_zero_iff _).mpr ?_) bot_le
        rintro ρ ⟨G, rand, h_enc, -⟩
        exact h_ex ⟨G, rand, h_enc⟩
  · by_cases h_ex : ∃ G rand, (δᵣ(g, Enc_C' (G, rand)) : ℝ) ≤ δ' ∧
        ⟪sl st 0, switchMain G⟫ = μ ∧ zeood ρood ⋆ᵥ G = ys
    · obtain ⟨G₀, rand₀, h_d₀, h_μ₀, h_ys₀⟩ := h_ex
      have h_far : ¬ (δᵣ(y, Enc_C (switchMain G₀, switchRand G₀)) : ℝ) ≤ δ := fun h_c ↦
        h_x ⟨_, _, _, h_c, rfl, h_μ₀⟩
      refine le_trans (prEvent_mono _ _ _ fun xs ⟨G, rand, h_d, h_eq⟩ ↦ ?_)
        (prEvent_forall_agree_le y (Enc_C (switchMain G₀, switchRand G₀)) δ t h_far)
      obtain ⟨-, h_ys, h_vals⟩ := switchClaims_injective h_eq
      have h_G : G = G₀ := by
        by_contra h_ne
        exact h_coll ⟨G, G₀, rand, rand₀, h_d, h_d₀, h_ne, h_ys.trans h_ys₀.symm⟩
      rw [h_G] at h_vals
      exact fun i ↦ (congrFun h_vals i).symm
    · refine le_of_eq_of_le ((SampleableType.prEvent_uniformSample_eq_zero_iff _).mpr ?_) bot_le
      rintro xs ⟨G, rand, h_d, h_eq⟩
      exact h_ex ⟨G, rand, h_d, (switchClaims_injective h_eq).1,
        (switchClaims_injective h_eq).2.1⟩

end Specs

end Zook

end Whir

end
