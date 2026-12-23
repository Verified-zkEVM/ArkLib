/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Interaction.Knowledge

/-! # ZOOK: round-by-round knowledge soundness of the sumcheck

Lemma 6.6 of [CFW26]. The witness after `j` rounds is the message and the randomness of the
interleaved code with `2^k` rows, `K = j + k`, where every row has its own mask (`MidWitness`,
`midRelation`).

The extractor of the combination randomness is the identity (`maskWitness`), and its bad event is
`MaskBad`: a codeword close to the oracle has a wrong claim and satisfies the combined claim. The
output step translates the witness. The extractor of a sumcheck round chooses a witness for now;
the extractor of [CFW26] decodes the two halves of the fold by erasure correction. -/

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

/-- A witness of the state of the sumcheck: the number `k` of variables left, and the message and
the randomness of the interleaved code with `2 ^ k` rows. -/
abbrev MidWitness (R : Type) (ℓ a p r : ℕ) : Type :=
  Σ k, FlatWitness R k ℓ a p r

section Definitions

variable (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)
  (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M) (δ : ℝ)

/-- The state of Lemma 6.6 of [CFW26] after `j` sumcheck rounds, as a relation: `relationMid` for
the witness, whose codeword is its encoding. -/
def midRelation (j : ℕ)
    (x : RoundStatement M St Ch j × (interleavedSlot ι «Σ» (K + 0)).bundle.Data)
    (w : MidWitness R ℓ a (p dₘ dₛ) r) : Prop :=
  ∃ h : K = j + w.1,
    relationMid Enc_C j (castForm (two_pow_split h ℓ) sl) (castForm (two_pow_split h a) slₐ) m δ
      x.1.1.1 x.1.1.2.1 (x.1.1.2.2 : R) (fun i ↦ (x.1.2 i : R)) (splitRows h x.2) w.2.1 w.2.2
      (Enc_C_flat Enc_C w.2.1 w.2.2)

omit [DecidableEq M] [Nonempty ι] in
/-- The language after `j` rounds is the language of the relation after `j` rounds. -/
theorem midLanguage_eq (j : ℕ) :
    midLanguage (Ch := Ch) Enc_C sl slₐ m δ j = {x | ∃ w, midRelation Enc_C sl slₐ m δ j x w} := by
  ext x
  constructor
  · rintro ⟨k, h, f, rand, h_rel⟩
    exact ⟨⟨k, f, rand⟩, h, h_rel⟩
  · rintro ⟨⟨k, f, rand⟩, h, h_rel⟩
    exact ⟨k, h, f, rand, h_rel⟩

/-- The output relation of the sumcheck: the conditions of `relationMid` after all `K` rounds, on
the folded oracle, for a witness with one row. -/
def foldedRelation
    (x : OutputStatement M St R Ch K dₘ × (interleavedSlot ι «Σ» 0).bundle.Data)
    (w : FlatWitness R 0 ℓ a (p dₘ dₛ) r) : Prop :=
  δᵣ(x.2, Enc_C_flat Enc_C w.1 w.2) ≤ δ ∧
    Ψ K m (fun i ↦ (x.1.2.1.1.2 i : R)) (rowMasks w.2) +
      ⟪slsla (⊙[K] (castForm (two_pow_split (Nat.add_zero K).symm ℓ) sl))
        (⊙[K] (castForm (two_pow_split (Nat.add_zero K).symm a) slₐ))
        (x.1.2.1.1.1, fun i ↦ (x.1.2.1.1.2 i : R)) 0, w.1⟫ <• (x.1.2.1.2 : R) = x.1.1

omit [DecidableEq M] [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»] [Nonempty ι] in
/-- The output language is the language of the output relation. -/
theorem outputLanguage_eq :
    outputLanguage (Ch := Ch) Enc_C sl slₐ m δ =
      {x | ∃ w, foldedRelation Enc_C sl slₐ m δ x w} := by
  ext x
  constructor
  · rintro ⟨f, rand, h⟩
    exact ⟨(f, rand), h⟩
  · rintro ⟨w, h⟩
    exact ⟨w.1, w.2, h⟩

/-- The bad event of the combination randomness (Lemma 6.6 of [CFW26], item 1): a codeword close
to the oracle has a wrong claim, and satisfies the combined claim at `ε`. -/
def MaskBad (μ : M) (st : St) (y : InterleavedWord ι «Σ» (K + 0)) (μt : M) (ε : Ch) : Prop :=
  ∃ (f : Fin (2 ^ K * ℓ + 2 ^ K * a) → R) (rand : Fin (2 ^ K * (p dₘ dₛ + r)) → R),
    δᵣ(y, Enc_C_flat Enc_C f rand) ≤ δ ∧ ⟪slsla sl slₐ st 0, f⟫ ≠ μ ∧
    Ψ 0 m (fun i ↦ ((Fin.elim0 : Fin 0 → Ch) i : R)) (rowMasks rand) +
      ⟪slsla sl slₐ st 0, f⟫ <• (ε : R) = μt + μ <• (ε : R)

end Definitions

/-- The extractor of the combination randomness (Lemma 6.6 of [CFW26]): the identity on a witness
with all `K` variables left. -/
def maskWitness {p : ℕ} (w : MidWitness R ℓ a p r) : FlatWitness R K ℓ a p r :=
  if h : w.1 = K then h ▸ w.2 else 0

section Challenges

variable [SampleableType Ch]
  (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → «Σ»))
  (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M) (δ : ℝ)

omit [DecidableEq M] [Nonempty ι] in
/-- Combination randomness (Lemma 6.6 of [CFW26], item 1), for every input. A codeword of the list
around `y` with a wrong claim satisfies the combined claim at a root of a nonzero polynomial of
degree below `2` in `ε`. -/
theorem mask_challenge_knowledge
    [Finite Ch]
    (h_inj : Function.Injective Enc_C)
    (μ : M) (st : St) (y : InterleavedWord ι «Σ» (K + 0)) (μt : M) :
    Pr{let ε ← $ᵗ Ch}[MaskBad Enc_C sl slₐ m δ μ st y μt ε] ≤
      maskError M Ch (Set.range Enc_C) K δ := by
  classical
  let γ₀ : Fin 0 → R := fun i ↦ ((Fin.elim0 : Fin 0 → Ch) i : R)
  let bad : (ι → BHypercube K → «Σ») → Ch → Prop := fun u ε ↦
    ∃ (f : Fin (2 ^ K * ℓ + 2 ^ K * a) → R) (rand : Fin (2 ^ K * (p dₘ dₛ + r)) → R),
      Enc_C_flat Enc_C f rand = u ∧ ⟪slsla sl slₐ st 0, f⟫ ≠ μ ∧
      Ψ 0 m γ₀ (rowMasks rand) + ⟪slsla sl slₐ st 0, f⟫ <• (ε : R) = μt + μ <• (ε : R)
  have h_event : ∀ ε : Ch, MaskBad Enc_C sl slₐ m δ μ st y μt ε →
      ∃ u ∈ Code.closeCodewordsRel (ic (Set.range Enc_C) (BHypercube K)) y δ, bad u ε := by
    rintro ε ⟨f, rand, h_dist, h_ne, h_sum⟩
    exact ⟨Enc_C_flat Enc_C f rand, Code.mem_closeCodewordsRel_iff.mpr
      ⟨Enc_C_flat_mem_ic _ f rand, h_dist⟩, f, rand, rfl, h_ne, h_sum⟩
  have h_bad : ∀ u ∈ Code.closeCodewordsRel (ic (Set.range Enc_C) (BHypercube K)) y δ,
      Pr{let ε ← $ᵗ Ch}[bad u ε] ≤ ϵ_pil M Ch 1 2 := by
    intro u _
    by_cases h_ex : ∃ (f : Fin (2 ^ K * ℓ + 2 ^ K * a) → R)
        (rand : Fin (2 ^ K * (p dₘ dₛ + r)) → R),
        Enc_C_flat Enc_C f rand = u ∧ ⟪slsla sl slₐ st 0, f⟫ ≠ μ
    · obtain ⟨f₀, rand₀, rfl, h_ne⟩ := h_ex
      refine le_trans (prEvent_mono _ _ _ fun ε h_b ↦ ?_)
        (prEvent_affine_eq_zero_le Ch (Ψ 0 m γ₀ (rowMasks rand₀) - μt)
          (⟪slsla sl slₐ st 0, f₀⟫ - μ) (sub_ne_zero.mpr h_ne))
      obtain ⟨f, rand, h_enc, -, h_eq⟩ := h_b
      obtain ⟨rfl, rfl⟩ := Enc_C_flat_injective Enc_C h_inj h_enc
      rw [smul_sub, sub_add_sub_comm, h_eq, sub_self]
    · exact le_of_eq_of_le
        ((SampleableType.prEvent_uniformSample_eq_zero_iff _).mpr
          fun ε ⟨f, rand, h_enc, h_ne, _⟩ ↦ h_ex ⟨f, rand, h_enc, h_ne⟩)
        bot_le
  refine le_trans (prEvent_mono _ _ _ h_event)
    ((prEvent_exists_mem_le_encard_mul _ bad _ h_bad).trans ?_)
  unfold maskError
  refine mul_le_mul' ?_ le_rfl
  exact_mod_cast ENat.toENNReal_le.mpr
    (Code.encard_closeCodewordsRel_le_Lambda (ic (Set.range Enc_C) (BHypercube K)) δ y)

end Challenges

section Rounds

variable [SampleableType Ch]
  (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → «Σ»))
  (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M) (δ : ℝ)

omit [DecidableEq M] [SampleableType Ch] in
/-- The extractor of the combination randomness is correct unless the bad event occurs: a witness
of the state after `ε` is a witness of the input relation, or it has a wrong claim. -/
theorem inputRelation_maskWitness
    (μ : M) (st : St) (y : InterleavedWord ι «Σ» (K + 0)) (μt : M) (ε : Ch)
    (w : MidWitness R ℓ a (p dₘ dₛ) r)
    (h_w : midRelation Enc_C sl slₐ m δ 0
      (((μt + μ <• (ε : R), st, ε), (Fin.elim0 : Fin 0 → Ch)), y) w) :
    inputRelation Enc_C sl slₐ δ ((μ, st), y) (maskWitness w) ∨
      MaskBad Enc_C sl slₐ m δ μ st y μt ε := by
  obtain ⟨k, f, rand⟩ := w
  obtain ⟨h, -, h_dist, h_sum⟩ := h_w
  change K = 0 + k at h
  obtain rfl : k = K := by omega
  change δᵣ(fold 0 (splitRows h y) (fun i ↦ ((Fin.elim0 : Fin 0 → Ch) i : R)),
    Enc_C_flat Enc_C f rand) ≤ δ at h_dist
  change Ψ 0 m (fun i ↦ ((Fin.elim0 : Fin 0 → Ch) i : R)) (rowMasks rand) +
    ⟪slsla (⊙[0] (castForm (two_pow_split h ℓ) sl)) (⊙[0] (castForm (two_pow_split h a) slₐ))
      (st, fun i ↦ ((Fin.elim0 : Fin 0 → Ch) i : R)) 0, f⟫ <• (ε : R) =
    μt + μ <• (ε : R) at h_sum
  rw [fold_zero_splitRows] at h_dist
  have h_form : slsla (⊙[0] (castForm (two_pow_split h ℓ) sl))
      (⊙[0] (castForm (two_pow_split h a) slₐ))
      (st, fun i ↦ ((Fin.elim0 : Fin 0 → Ch) i : R)) = slsla sl slₐ st := by
    unfold slsla
    rw [fixing_zero_castForm, fixing_zero_castForm]
  rw [h_form] at h_sum
  by_cases h_eq : ⟪slsla sl slₐ st 0, f⟫ = μ
  · refine Or.inl ?_
    simp only [maskWitness, dite_true]
    exact ⟨h_dist, rfl, h_eq⟩
  · exact Or.inr ⟨f, rand, h_dist, h_eq, h_sum⟩

omit [DecidableEq M] in
/-- Round-by-round knowledge soundness of the mask round (Lemma 6.6 of [CFW26], item 1). The
extractor is the identity. -/
theorem maskRound_rbrKnowledgeSoundness
    [Finite Ch]
    (h_inj : Function.Injective Enc_C) :
    (oracleVerifier
      (maskRound (ι := ι) («Σ» := «Σ») (St := St) (Ch := Ch) (k := K) (ℓ := ℓ) (a := a)
        (dₛ := dₛ) (r := r) m)).rbrKnowledgeSoundness
      (inputRelation Enc_C sl slₐ δ) (fun _ _ ↦ midRelation Enc_C sl slₐ m δ 0)
      (fun _ ↦ maskError M Ch (Set.range Enc_C) K δ) := by
  refine oracleVerifier_rbrKnowledgeSoundnessUsing_of_badEvents _ _ _ _ _
    (fun x ↦ .message fun μt ↦ .oracleChallenge
      (fun ε ↦ MaskBad Enc_C sl slₐ m δ x.1.1 x.1.2 x.2 μt ε) fun _ ↦ .done)
    (fun _ _ w ↦ maskWitness w)
    (fun x ↦ by
      intro μt
      exact ⟨mask_challenge_knowledge Enc_C sl slₐ m δ h_inj x.1.1 x.1.2 x.2 μt,
        fun _ _ ↦ trivial⟩)
    fun x tr w _ h_out ↦ ?_
  obtain ⟨⟨μ, st⟩, y⟩ := x
  obtain ⟨μt, ε, ⟨⟩⟩ := tr
  exact (inputRelation_maskWitness Enc_C sl slₐ m δ μ st y μt ε w h_out).imp id Or.inl

omit [SampleableType Ch] [DecidableEq M] [Nonempty ι] in
/-- Round-by-round knowledge soundness of the output step, which has no challenge. The extractor
reads a witness with one row as a witness with no variable left. -/
theorem foldOutput_rbrKnowledgeSoundness :
    (oracleVerifier
      (foldOutput (ι := ι) («Σ» := «Σ») (St := St) (Ch := Ch) (k := K) (ℓ := ℓ) (a := a)
        (dₛ := dₛ) (r := r) m)).rbrKnowledgeSoundness
      (midRelation Enc_C sl slₐ m δ K) (fun _ _ ↦ foldedRelation Enc_C sl slₐ m δ)
      (fun _ ↦ 0) := by
  refine oracleVerifier_rbrKnowledgeSoundnessUsing_of_badEvents _ _ _ _ _ (fun _ ↦ .done)
    (fun _ _ w ↦ (⟨0, w⟩ : MidWitness R ℓ a (p dₘ dₛ) r)) (fun _ ↦ trivial)
    fun x tr w _ h_out ↦ Or.inl ?_
  obtain ⟨⟨⟨μ, st, ε⟩, γ⟩, y⟩ := x
  obtain ⟨⟩ := tr
  obtain ⟨h_dist, h_sum⟩ := h_out
  exact ⟨(Nat.add_zero K).symm, rfl, h_dist, h_sum⟩

/-- Round-by-round knowledge soundness of sumcheck round `j` (Lemma 6.6 of [CFW26], item 2). The
extractor chooses a witness. -/
theorem sumcheckRound_rbrKnowledgeSoundness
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
        j)).rbrKnowledgeSoundness
      (midRelation Enc_C sl slₐ m δ j) (fun _ _ ↦ midRelation Enc_C sl slₐ m δ (j + 1))
      (fun _ ↦ roundError M Ch (Set.range Enc_C) K dₛ δ j) := by
  have h := sumcheckRound_rbrSoundness Enc_C sl slₐ m δ h_central h_inj h_δ h_d sl' slₐ' j h_j
  rw [Choreo.rbrSoundness_iff_uniformDraw, midLanguage_eq, midLanguage_eq] at h
  have : Nonempty (MidWitness R ℓ a (p dₘ dₛ) r) := ⟨⟨0, 0⟩⟩
  exact rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing h

end Rounds

section Protocol

variable [SampleableType Ch]
  (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → «Σ»))
  (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M) (δ : ℝ)

/-- Round-by-round knowledge soundness of the zero-knowledge sumcheck (Lemma 6.6 of [CFW26]). -/
theorem sumcheck_rbrKnowledgeSoundness
    [Finite Ch]
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c)
    (h_inj : Function.Injective Enc_C)
    (h_δ : δ < (Code.minRelHammingDistCode (Set.range Enc_C) : ℝ))
    (h_d : 3 ≤ dₛ)
    (sl' : ⟨M{2 ^ K * ℓ}|(St)) (slₐ' : ⟨M{2 ^ K * a}|(St)) :
    (oracleVerifier
      (sumcheck (ι := ι) («Σ» := «Σ») (Ch := Ch) (dₛ := dₛ) (r := r) m sl'
        slₐ')).rbrKnowledgeSoundness
      (inputRelation Enc_C sl slₐ δ) (fun _ _ ↦ foldedRelation Enc_C sl slₐ m δ)
      (sumcheckError M Ch (Set.range Enc_C) K dₛ δ) := by
  rw [Choreo.rbrKnowledgeSoundness_iff_uniformDraw, uniformDraw_append]
  exact rbrKnowledgeSoundnessUsing_bind _ _
    (maskRound_rbrKnowledgeSoundness Enc_C sl slₐ m δ h_inj)
    (rbrKnowledgeSoundness_repeatUp
      (T := fun j ↦ RoundStatement M St Ch j)
      (B := fun _ ↦ (interleavedSlot ι «Σ» (K + 0)).bundle)
      (W := fun _ ↦ FoldedWitness R ℓ a dₘ dₛ r)
      (p := fun _ ↦ roundProtocolSpec M Ch dₛ)
      (Wit := fun _ ↦ MidWitness R ℓ a (p dₘ dₛ) r)
      (relOut := foldedRelation Enc_C sl slₐ m δ)
      K (fun j x ↦ sumcheckRound m sl' slₐ' j x) (fun x ↦ foldOutput m x)
      (midRelation Enc_C sl slₐ m δ) (fun j _ ↦ roundError M Ch (Set.range Enc_C) K dₛ δ j)
      (εTail := fun _ ↦ 0)
      (fun j ↦ sumcheckRound_rbrKnowledgeSoundness Enc_C sl slₐ m δ h_central h_inj h_δ h_d sl'
        slₐ' j j.isLt)
      (foldOutput_rbrKnowledgeSoundness Enc_C sl slₐ m δ))

end Protocol

end Zook

end Whir
