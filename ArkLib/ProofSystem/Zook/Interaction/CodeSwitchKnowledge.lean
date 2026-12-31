/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.Interactive.Choreo.KnowledgeBadEvents
public import ArkLib.ProofSystem.Zook.Interaction.CodeSwitchSoundness
public import ArkLib.ProofSystem.Zook.Interaction.KnowledgeGlue

/-! # ZOOK: round-by-round knowledge soundness of the code switch

Lemma 9.11 of [CFW26] for the script `codeSwitch`, between the relaxed relations `R̃^δ_{C,sl}` and
`R̃^δ'_{C',sl'}` with the message and the randomness of the code as the witness
(`relaxedRelation`).

The extractor is that of [CFW26]: from a witness `(G, r')` of the output relation it returns the
blocks `(switchMain G, switchRand G)` of the message `G` of the new code. Its bad events are an
out-of-domain collision (`OodCollision`) and `ShiftBad`: a message of the list around the new word
satisfies the batched claim, and its blocks are not a witness of the input relation.

## Correspondence with [CFW26]

* `relaxedRelation`: Definition 5.7.
* `ShiftBad`, `shift_challenge_knowledge`: Lemma 9.11, the final round.
* `codeSwitch_rbrKnowledgeSoundness`: Lemma 9.11.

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

section Relations

variable {R M A ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq A]
  [Fintype ι] [Nonempty ι] {n s : ℕ}

/-- The relaxed relation `R̃^δ_{C,sl}` with the message and the randomness as the witness: the
codeword of the witness is close to the word, and the message satisfies the claim. -/
def relaxedRelation (Enc_C : Encoding R n s ι A) (sl : ⟨M{n}|(St)) (δ : ℝ)
    (x : (M × St) × (ι → A)) (w : (Fin n → R) × (Fin s → R)) : Prop :=
  R_tilde_C_sl Enc_C sl δ x.1.1 x.1.2 x.2 w.1 w.2 (Enc_C w)

/-- The language of the relaxed relation is the language of `relaxedRelation`. -/
theorem relaxedLanguage_eq (Enc_C : Encoding R n s ι A) (sl : ⟨M{n}|(St)) (δ : ℝ) :
    relaxedLanguage Enc_C sl δ = {x | ∃ w, relaxedRelation Enc_C sl δ x w} := by
  ext x
  constructor
  · rintro ⟨f, rand, ybar, h_d, h_y, h_μ⟩
    obtain rfl : ybar = Enc_C (f, rand) := h_y
    exact ⟨(f, rand), h_d, rfl, h_μ⟩
  · rintro ⟨w, h⟩
    exact ⟨w.1, w.2, _, h⟩

end Relations

section Challenges

variable {R M «Σ'» ι ι' St Dood Dze : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [DecidableEq M] [DecidableEq «Σ'»]
  [Fintype ι] [Nonempty ι] [Fintype ι'] [Nonempty ι']
  {ℓ r rood r' w t tood : ℕ}

/-- The bad event of the queries and the batching: a witness of the output relation after the
challenge `c`, whose message has blocks that are not a witness of the input relation. -/
def ShiftBad (Enc_C : Encoding R ℓ r ι (Fin w → M))
    (Enc_C' : Encoding R (ℓ + r + rood) r' ι' «Σ'»)
    (sl : ⟨M{ℓ}|(St))
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (δ δ' : ℝ) (μ : M) (st : St) (y : ι → Fin w → M) (g : ι' → «Σ'») (ρood : Dood)
    (ys : Fin tood → M) (c : (Fin t → ι) × Dze) : Prop :=
  ∃ w' : (Fin (ℓ + r + rood) → R) × (Fin r' → R),
    relaxedRelation Enc_C' (switchForm sl Enc_C zeood ze) δ'
      (((switchClaims μ ys (fun i ↦ y (c.1 i)) ᵥ⋆ ze c.2) 0, switchState st ρood c.1 c.2), g)
      w' ∧
    ¬ relaxedRelation Enc_C sl δ ((μ, st), y) (switchMain w'.1, switchRand w'.1)

/-- In-domain queries and batching, for every input. Without a collision, at most one message of the
list matches the out-of-domain answers. If its blocks are not a witness of the input relation,
either its claim differs from the input claim, or its input codeword is far from `y` and the queries
catch it. A nonzero discrepancy is caught by the batching. -/
theorem shift_challenge_knowledge [SampleableType ι] [SampleableType Dze]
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
    (h_coll : ¬ OodCollision Enc_C' zeood δ' g ρood) :
    Pr{let c ← $ᵗ ((Fin t → ι) × Dze)}[
      ShiftBad Enc_C Enc_C' sl zeood ze δ δ' μ st y g ρood ys c] ≤
      ENNReal.ofReal ((1 - δ) ^ t) + (Λ(Set.range Enc_C', δ') : ℝ≥0∞) * εzero := by
  classical
  let actual : (Fin (ℓ + r + rood) → R) → (Fin t → ι) → Fin (1 + tood + t * w) → M := fun G xs ↦
    switchClaims ⟪sl st 0, switchMain G⟫ (zeood ρood ⋆ᵥ G)
      fun i ↦ Enc_C (switchMain G, switchRand G) (xs i)
  let claimed : (Fin t → ι) → Fin (1 + tood + t * w) → M := fun xs ↦
    switchClaims μ ys fun i ↦ y (xs i)
  let Rel : (Fin (ℓ + r + rood) → R) → Prop := fun G ↦
    relaxedRelation Enc_C sl δ ((μ, st), y) (switchMain G, switchRand G)
  let P : (Fin t → ι) → Prop := fun xs ↦
    ∃ G rand, (δᵣ(g, Enc_C' (G, rand)) : ℝ) ≤ δ' ∧ actual G xs = claimed xs ∧ ¬ Rel G
  have h_out : ∀ (xs : Fin t → ι) (ρ : Dze),
      ShiftBad Enc_C Enc_C' sl zeood ze δ δ' μ st y g ρood ys (xs, ρ) →
      ∃ G rand, (δᵣ(g, Enc_C' (G, rand)) : ℝ) ≤ δ' ∧
        ((actual G xs - claimed xs) ᵥ⋆ ze ρ) 0 = 0 ∧ ¬ Rel G := by
    rintro xs ρ ⟨⟨G, rand⟩, ⟨h_dist, -, h_claim⟩, h_not⟩
    refine ⟨G, rand, h_dist, ?_, h_not⟩
    rw [innerProd_switchForm _ _ _ _ h_central, innerProd_switchRows] at h_claim
    rw [lcVecMat_sub, h_claim, sub_self]
  refine le_trans (prEvent_uniformSample_prod_le P _ _ fun xs h_P ↦ ?_) (add_le_add ?_ le_rfl)
  · let bad : (ι' → «Σ'») → Dze → Prop := fun u ρ ↦
      ∃ G rand, Enc_C' (G, rand) = u ∧ ((actual G xs - claimed xs) ᵥ⋆ ze ρ) 0 = 0 ∧ ¬ Rel G
    refine le_trans (prEvent_mono _ _ _ fun ρ h_m ↦ ?_)
      ((prEvent_exists_mem_le_encard_mul (Code.closeCodewordsRel (Set.range Enc_C') g δ') bad
        εzero fun u h_u ↦ ?_).trans (mul_le_mul'
          (ENat.toENNReal_le.mpr (Code.encard_closeCodewordsRel_le_Lambda _ δ' g)) le_rfl))
    · obtain ⟨G, rand, h_dist, h_z, h_not⟩ := h_out xs ρ h_m
      exact ⟨Enc_C' (G, rand), Code.mem_closeCodewordsRel_iff.mpr ⟨⟨_, rfl⟩, h_dist⟩, G, rand,
        rfl, h_z, h_not⟩
    · by_cases h_ex : ∃ G rand, Enc_C' (G, rand) = u ∧ ¬ Rel G
      · obtain ⟨G₀, rand₀, rfl, h_not₀⟩ := h_ex
        have h_ne : actual G₀ xs - claimed xs ≠ 0 := fun h_0 ↦
          h_P ⟨G₀, rand₀, (Code.mem_closeCodewordsRel_iff.mp h_u).2, sub_eq_zero.mp h_0, h_not₀⟩
        refine le_trans (prEvent_mono _ _ _ fun ρ ⟨G, rand, h_enc, h_z, _⟩ ↦ ?_) (h_ze _ h_ne)
        rw [(Prod.mk.inj (h_inj' h_enc)).1] at h_z
        funext c
        rw [Subsingleton.elim c 0]
        exact h_z
      · refine le_of_eq_of_le ((SampleableType.prEvent_uniformSample_eq_zero_iff _).mpr ?_) bot_le
        rintro ρ ⟨G, rand, h_enc, -, h_not⟩
        exact h_ex ⟨G, rand, h_enc, h_not⟩
  · by_cases h_ex : ∃ G rand, (δᵣ(g, Enc_C' (G, rand)) : ℝ) ≤ δ' ∧
        ⟪sl st 0, switchMain G⟫ = μ ∧ zeood ρood ⋆ᵥ G = ys ∧ ¬ Rel G
    · obtain ⟨G₀, rand₀, h_d₀, h_μ₀, h_ys₀, h_not₀⟩ := h_ex
      have h_far : ¬ (δᵣ(y, Enc_C (switchMain G₀, switchRand G₀)) : ℝ) ≤ δ := fun h_c ↦
        h_not₀ ⟨h_c, rfl, h_μ₀⟩
      refine le_trans (prEvent_mono _ _ _ fun xs ⟨G, rand, h_d, h_eq, _⟩ ↦ ?_)
        (prEvent_forall_agree_le y (Enc_C (switchMain G₀, switchRand G₀)) δ t h_far)
      obtain ⟨-, h_ys, h_vals⟩ := switchClaims_injective h_eq
      have h_G : G = G₀ := by
        by_contra h_ne
        exact h_coll ⟨G, G₀, rand, rand₀, h_d, h_d₀, h_ne, h_ys.trans h_ys₀.symm⟩
      rw [h_G] at h_vals
      exact fun i ↦ (congrFun h_vals i).symm
    · refine le_of_eq_of_le ((SampleableType.prEvent_uniformSample_eq_zero_iff _).mpr ?_) bot_le
      rintro xs ⟨G, rand, h_d, h_eq, h_not⟩
      exact h_ex ⟨G, rand, h_d, (switchClaims_injective h_eq).1,
        (switchClaims_injective h_eq).2.1, h_not⟩

end Challenges

section Rounds

variable {R M «Σ'» ι ι' St Dood Dze W' : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [DecidableEq M] [DecidableEq «Σ'»]
  [Fintype ι] [Nonempty ι] [Fintype ι'] [Nonempty ι']
  {ℓ r rood r' w t tood : ℕ}
  [SampleableType ι] [SampleableType Dood] [SampleableType Dze]

/-- Round-by-round knowledge soundness of the code switch. The extractor returns the blocks
`(switchMain G, switchRand G)` of the message `G` of a witness of the output relation. -/
theorem codeSwitch_rbrKnowledgeSoundness
    [SampleableType R] {rP : ℕ}
    (Enc_C : (Fin ℓ → R) × (Fin r → R) →ₗ[Rᵐᵒᵖ] (ι → Fin w → M))
    (Enc_C' : Encoding R (ℓ + r + rood) r' ι' «Σ'»)
    (encP : Encoding R (ℓ + r + rood) rP ι' «Σ'»)
    (sl : ⟨M{ℓ}|(St))
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (next : (Fin (ℓ + r + rood) → R) × (Fin rP → R) → W')
    (δ δ' : ℝ) (εood εzero : ℝ≥0∞)
    (h_inj' : Function.Injective Enc_C')
    (h_central : ∀ ρ i (x : R), Commute (ze ρ i 0) x)
    (h_ood : IsZeroEvaderR R zeood εood)
    (h_ze : IsZeroEvaderM M ze εzero) :
    (oracleVerifier (codeSwitch (ι := ι) (St := St) encP zeood ze next)).rbrKnowledgeSoundness
      {p | relaxedRelation Enc_C sl δ p.1 p.2}
      {p | relaxedRelation Enc_C' (switchForm sl Enc_C zeood ze) δ' p.1 p.2}
      (codeSwitchError M «Σ'» ι ι' Dood Dze (Set.range Enc_C') t tood δ δ' εood εzero) := by
  refine oracleVerifier_rbrKnowledgeSoundnessUsing_of_badEvents _ _ _ _ _
    (fun x ↦ .oracle fun g ↦ .oracleChallenge
      (fun ρood ↦ OodCollision Enc_C' zeood δ' g ρood)
      fun ρood ↦ .message fun ys ↦ .oracleChallenge
        (fun c ↦ ShiftBad Enc_C Enc_C' sl zeood ze δ δ' x.1.1 x.1.2 x.2 g ρood ys c)
        fun _ ↦ .done)
    (fun _ _ w' ↦ (switchMain w'.1, switchRand w'.1))
    (fun x ↦ by
      intro g
      refine ⟨ood_challenge_spec Enc_C' zeood δ' εood h_inj' h_ood g, fun ρood h_coll ↦ ?_⟩
      intro ys
      exact ⟨shift_challenge_knowledge Enc_C Enc_C' sl zeood ze δ δ' εzero h_inj' h_central h_ze
        x.1.1 x.1.2 x.2 g ρood ys h_coll, fun _ _ ↦ trivial⟩)
    fun x tr w' _ h_out ↦ ?_
  obtain ⟨⟨μ, st⟩, y⟩ := x
  obtain ⟨g, ρood, ys, c, ⟨⟩⟩ := tr
  rw [eval_codeSwitch encP zeood ze next] at h_out
  by_cases h_in : relaxedRelation Enc_C sl δ ((μ, st), y) (switchMain w'.1, switchRand w'.1)
  · exact Or.inl h_in
  · exact Or.inr (Or.inr (Or.inl ⟨w', h_out, h_in⟩))

end Rounds

end Zook

end Whir
