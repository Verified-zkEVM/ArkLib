/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Interaction.CodeSwitchKnowledge
public import ArkLib.ProofSystem.Zook.Interaction.SumcheckRoundKnowledge

/-! # ZOOK: round-by-round knowledge soundness of a stage

Theorem 9.12 of [CFW26]: a stage is round-by-round knowledge sound from the relation of one
interleaved code to the relation of the next (`inputRelation`), with the errors `stageError`.

The proof composes the knowledge soundness of the sumcheck (Lemma 6.6) and of the code switch
(Lemma 9.11). Between them, `toSwitch` reads a message of `C^{+p}` with its seed as a witness of
the folded relation (`flatOfPlus`), and the message of the next interleaved code is the message of
the code switch reindexed along `h_dim`.

## Correspondence with [CFW26]

* `stage_rbrKnowledgeSoundness`: Theorem 9.12, with the extractors of the paper.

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

section Reindex

variable {R M A ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq A]
  [Fintype ι] [Nonempty ι] {n n' s : ℕ}

/-- A witness of the relaxed relation of an encoding, reindexed along `n' = n`, is a witness of
the relaxed relation of the reindexed encoding. -/
theorem relaxedRelation_castEncoding (h : n' = n)
    (Enc_C : Encoding R n s ι A) (sl : ⟨M{n'}|(St)) (δ : ℝ) (x : (M × St) × (ι → A))
    (w : (Fin n → R) × (Fin s → R)) :
    relaxedRelation (castEncoding h Enc_C) sl δ x (fun i ↦ w.1 (Fin.cast h i), w.2) ↔
      relaxedRelation Enc_C (castForm h.symm sl) δ x w := by
  subst h
  rfl

end Reindex

section Plus

variable {R M «Σ» ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»] [DecidableEq «Σ»] [Fintype ι] [Nonempty ι]
  {K ℓ a dₘ dₛ r : ℕ} {Ch : Set R}

/-- A message `(main, aux, mask)` of `C^{+p}` with its seed, as the message and the randomness of
the interleaved code with one row. This is the witness translation of `toSwitch`. -/
def flatOfPlus {p : ℕ} (x : (Fin (ℓ + a + p) → R) × (Fin r → R)) : FlatWitness R 0 ℓ a p r :=
  (Fin.append ((rowBlocks R 0 ℓ).symm fun _ i ↦ x.1 (Fin.castAdd p (Fin.castAdd a i)))
      ((rowBlocks R 0 a).symm fun _ i ↦ x.1 (Fin.castAdd p (Fin.natAdd ℓ i))),
    (rowBlocks R 0 (p + r)).symm fun _ ↦ Fin.append (fun i ↦ x.1 (Fin.natAdd (ℓ + a) i)) x.2)

/-- A witness of the claim of the code switch on `C^{+p}` gives a witness of the output claim of
the sumcheck. -/
theorem foldedRelation_flatOfPlus
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c)
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → «Σ»))
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M) (δ : ℝ)
    (x : OutputStatement M St R Ch K dₘ) (y : InterleavedWord ι «Σ» 0)
    (w' : (Fin (ℓ + a + p dₘ dₛ) → R) × (Fin r → R))
    (h : relaxedRelation (plusEnc Enc_C) (sumcheckForm m sl slₐ) δ
      ((x.1, x.2), fun z ↦ y z Fin.elim0) w') :
    foldedRelation Enc_C sl slₐ m δ (x, y) (flatOfPlus w') := by
  obtain ⟨F, seed⟩ := w'
  obtain ⟨h_d, -, h_claim⟩ := h
  let main : Fin ℓ → R := fun i ↦ F (Fin.castAdd _ (Fin.castAdd a i))
  let aux : Fin a → R := fun i ↦ F (Fin.castAdd _ (Fin.natAdd ℓ i))
  let mask : Fin (p dₘ dₛ) → R := fun i ↦ F (Fin.natAdd (ℓ + a) i)
  have h_w : flatOfPlus (F, seed) =
      (Fin.append ((rowBlocks R 0 ℓ).symm fun _ ↦ main) ((rowBlocks R 0 a).symm fun _ ↦ aux),
        (rowBlocks R 0 (p dₘ dₛ + r)).symm fun _ ↦ Fin.append mask seed) := rfl
  rw [h_w]
  refine ⟨?_, ?_⟩
  · obtain ⟨S, h_S, h_agree⟩ := (relHammingDist_le_iff_exists_agree _ _ δ).mp h_d
    refine (relHammingDist_le_iff_exists_agree _ _ δ).mpr ⟨S, h_S, fun z h_z ↦ funext fun b ↦ ?_⟩
    rw [Enc_C_flat_apply, Subsingleton.elim b Fin.elim0]
    exact h_agree z h_z
  · have h_comm (w : M) (c : R) : (w <• (x.2.1.2 : R)) <• c = (w <• c) <• (x.2.1.2 : R) := by
      rw [← mul_smul, ← mul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
        h_central x.2.1.2 c]
    have h_masks : rowMasks ((rowBlocks R 0 (p dₘ dₛ + r)).symm fun _ ↦ Fin.append mask seed) =
        fun _ ↦ mask := by
      funext b i
      simp [rowMasks]
    rw [h_masks, slsla_apply, innerProd_rowBlocks_zero (by simp),
      innerProd_rowBlocks_zero (by simp), ← h_claim, Ψ,
      Fintype.sum_subsingleton _ (Fin.elim0 : BHypercube 0)]
    simp only [innerProd, sumcheckForm, Matrix.of_apply, Fin.sum_univ_add, Fin.append_left,
      Fin.append_right, h_comm, ← Finset.smul_sum, smul_add, main, aux, mask]
    abel

end Plus

section Stage

variable {R M «Σ₂» ι ι' St Dood Dze : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [DecidableEq M] [DecidableEq «Σ₂»]
  [Fintype ι] [Nonempty ι] [Fintype ι'] [Nonempty ι']
  {K ℓ a r K' ℓ' a' r' dₘ dₛ rood w t tood : ℕ} {Ch : Set R}

omit [DecidableEq M] in
/-- The relation of the interleaved code, for the two halves of a linear form, is the relaxed
relation of the flat interleaved encoding. -/
theorem inputRelation_leftForm_rightForm
    (Enc_C₂ : MessageWithRandomness R ℓ' a' (p dₘ dₛ) r' → ι' → «Σ₂»)
    (S : ⟨M{2 ^ K' * ℓ' + 2 ^ K' * a'}|(St)) (δ : ℝ) :
    inputRelation Enc_C₂ (leftForm S) (rightForm S) δ =
      relaxedRelation (Function.uncurry (Enc_C_flat Enc_C₂)) S δ := by
  funext x w
  unfold inputRelation relationPre
  rw [slsla_leftForm_rightForm]
  rfl

/-- Round-by-round knowledge soundness of `toSwitch`, which has no challenge. The extractor is
`flatOfPlus`. -/
theorem toSwitch_rbrKnowledgeSoundness
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c)
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → Fin w → M))
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M) (δ : ℝ) :
    (oracleVerifier (toSwitch (ι := ι) (w := w) (K := K) (ℓ := ℓ) (a := a) (dₘ := dₘ) (dₛ := dₛ)
      (r := r) (M := M) (St := St) (Ch := Ch))).rbrKnowledgeSoundness
      {p | foldedRelation Enc_C sl slₐ m δ p.1 p.2}
      {p | relaxedRelation (plusEnc Enc_C) (sumcheckForm m sl slₐ) δ p.1 p.2}
      (fun _ ↦ 0) := by
  refine oracleVerifier_rbrKnowledgeSoundnessUsing_of_badEvents _ _ _ _ _ (fun _ ↦ .done)
    (fun _ _ w' ↦ flatOfPlus w') (fun _ ↦ trivial) fun x tr w' _ h_out ↦ Or.inl ?_
  obtain ⟨x, y⟩ := x
  obtain ⟨⟩ := tr
  exact foldedRelation_flatOfPlus h_central Enc_C sl slₐ m δ x y w' h_out

variable [SampleableType Ch] [SampleableType ι] [SampleableType Dood] [SampleableType Dze]

omit [SampleableType Ch] in
/-- Round-by-round knowledge soundness of the code switch of a stage, from the relaxed relation of
`C^{+p}` to the relation of the next interleaved code. The extractor of the code switch reads the
message of the next interleaved code along `h_dim`. -/
theorem stageSwitch_rbrKnowledgeSoundness
    [SampleableType R]
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → Fin w → M))
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M) (δ δ' : ℝ)
    (Enc_C₂ : MessageWithRandomness R ℓ' a' (p dₘ dₛ) r' → ι' → «Σ₂»)
    (h_inj₂ : Function.Injective Enc_C₂)
    (h_dim : ℓ + a + p dₘ dₛ + r + rood = 2 ^ K' * ℓ' + 2 ^ K' * a')
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ dₛ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (εood εzero : ℝ≥0∞)
    (h_central_ze : ∀ ρ i (x : R), Commute (ze ρ i 0) x)
    (h_ood : IsZeroEvaderR R zeood εood)
    (h_ze : IsZeroEvaderM M ze εzero) :
    (oracleVerifier (codeSwitch (ι := ι) (St := SumcheckState M St R Ch K dₘ)
      (castEncoding h_dim (Function.uncurry (Enc_C_flat' Enc_C₂))) zeood ze
      (fun x ↦ (fun i ↦ x.1 (Fin.cast h_dim.symm i), x.2)))).rbrKnowledgeSoundness
      {p | relaxedRelation (plusEnc Enc_C) (sumcheckForm m sl slₐ) δ p.1 p.2}
      {p | inputRelation Enc_C₂
        (leftForm (castForm h_dim.symm
          (switchForm (sumcheckForm m sl slₐ) (plusEnc Enc_C) zeood ze)))
        (rightForm (castForm h_dim.symm
          (switchForm (sumcheckForm m sl slₐ) (plusEnc Enc_C) zeood ze))) δ' p.1 p.2}
      (codeSwitchError M (BHypercube K' → «Σ₂») ι ι' Dood Dze
        (ic (Set.range Enc_C₂) (BHypercube K')) t tood δ δ' εood εzero) := by
  have h_cs := codeSwitch_rbrKnowledgeSoundness (plusEnc Enc_C)
    (castEncoding h_dim (Function.uncurry (Enc_C_flat Enc_C₂)))
    (castEncoding h_dim (Function.uncurry (Enc_C_flat' Enc_C₂)))
    (sumcheckForm (Ch := Ch) m sl slₐ) zeood ze
    (fun x ↦ (fun i ↦ x.1 (Fin.cast h_dim.symm i), x.2)) δ δ' εood εzero
    (castEncoding_injective h_dim _ fun x x' h_eq ↦
      Prod.ext (Enc_C_flat_injective Enc_C₂ h_inj₂ h_eq).1
        (Enc_C_flat_injective Enc_C₂ h_inj₂ h_eq).2)
    h_central_ze h_ood h_ze
  rw [range_castEncoding, range_uncurry_Enc_C_flat,
    Choreo.rbrKnowledgeSoundness_iff_uniformDraw] at h_cs
  rw [Choreo.rbrKnowledgeSoundness_iff_uniformDraw]
  refine rbrKnowledgeSoundnessUsing_of_imp (fun _ w ↦ w)
    (fun w ↦ (fun i ↦ w.1 (Fin.cast h_dim i), w.2)) (fun _ _ h ↦ h) (fun y w h ↦ ?_) h_cs
  rw [inputRelation_leftForm_rightForm] at h
  exact (relaxedRelation_castEncoding h_dim _ _ δ' y w).mpr h

/-- Round-by-round knowledge soundness of a stage, from the relation of the interleaved code to the
relation of the next one. The extractors are the identity at the combination randomness, erasure
correction on the agreement set at a sumcheck round (`unfoldWitness`), and the blocks of the new
message at the code switch. -/
theorem stage_rbrKnowledgeSoundness
    [Finite Ch] [SampleableType R]
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c)
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → Fin w → M))
    (h_inj : Function.Injective Enc_C)
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M) (δ δ' : ℝ)
    (h_δ : δ < (Code.minRelHammingDistCode (Set.range Enc_C) : ℝ))
    (h_d : 3 ≤ dₛ)
    (sl' : ⟨M{2 ^ K * ℓ}|(St)) (slₐ' : ⟨M{2 ^ K * a}|(St))
    (Enc_C₂ : MessageWithRandomness R ℓ' a' (p dₘ dₛ) r' → ι' → «Σ₂»)
    (h_inj₂ : Function.Injective Enc_C₂)
    (h_dim : ℓ + a + p dₘ dₛ + r + rood = 2 ^ K' * ℓ' + 2 ^ K' * a')
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ dₛ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (εood εzero : ℝ≥0∞)
    (h_central_ze : ∀ ρ i (x : R), Commute (ze ρ i 0) x)
    (h_ood : IsZeroEvaderR R zeood εood)
    (h_ze : IsZeroEvaderM M ze εzero) :
    (oracleVerifier (stage m sl' slₐ' Enc_C₂ h_dim zeood ze)).rbrKnowledgeSoundness
      {p | inputRelation Enc_C sl slₐ δ p.1 p.2}
      {p | inputRelation Enc_C₂
        (leftForm (castForm h_dim.symm
          (switchForm (sumcheckForm m sl slₐ) (plusEnc Enc_C) zeood ze)))
        (rightForm (castForm h_dim.symm
          (switchForm (sumcheckForm m sl slₐ) (plusEnc Enc_C) zeood ze))) δ' p.1 p.2}
      (stageError M «Σ₂» ι ι' Dood Dze Ch (Set.range Enc_C)
        (ic (Set.range Enc_C₂) (BHypercube K')) K dₛ t tood δ δ' εood εzero) := by
  have h_cs := stageSwitch_rbrKnowledgeSoundness (Ch := Ch) Enc_C sl slₐ m δ δ' Enc_C₂ h_inj₂
    h_dim zeood ze εood εzero h_central_ze h_ood h_ze
  have h_tail := rbrKnowledgeSoundnessUsing_bind _ _
    (foldOutput_rbrKnowledgeSoundness Enc_C sl slₐ m δ)
    (rbrKnowledgeSoundnessUsing_bind _ _
      (toSwitch_rbrKnowledgeSoundness h_central Enc_C sl slₐ m δ) h_cs)
  have h_loop := rbrKnowledgeSoundness_repeatUp
      (T := fun j ↦ RoundStatement M St Ch j)
      (B := fun _ ↦ (interleavedSlot ι (Fin w → M) (K + 0)).bundle)
      (W := fun _ ↦ FoldedWitness R ℓ a dₘ dₛ r)
      (p := fun _ ↦ roundProtocolSpec M Ch dₛ)
      (Wit := fun _ ↦ MidWitness R ℓ a (p dₘ dₛ) r)
      (outputRelation := {p | inputRelation Enc_C₂
        (leftForm (castForm h_dim.symm
          (switchForm (sumcheckForm m sl slₐ) (plusEnc Enc_C) zeood ze)))
        (rightForm (castForm h_dim.symm
          (switchForm (sumcheckForm m sl slₐ) (plusEnc Enc_C) zeood ze))) δ' p.1 p.2})
      K (fun j x ↦ sumcheckRound m sl' slₐ' j x)
      (fun x ↦ (foldOutput m x).bind fun y ↦ (toSwitch y).bind fun z ↦
        codeSwitch (castEncoding h_dim (Function.uncurry (Enc_C_flat' Enc_C₂))) zeood ze
          (fun x ↦ (fun i ↦ x.1 (Fin.cast h_dim.symm i), x.2)) z)
      (fun j ↦ {p | midRelation Enc_C sl slₐ m δ j p.1 p.2})
      (fun j _ ↦ roundError M Ch (Set.range Enc_C) K dₛ δ j)
      (fun j ↦ sumcheckRound_rbrKnowledgeSoundness Enc_C sl slₐ m δ h_central h_inj h_δ h_d sl'
        slₐ' j j.isLt)
      h_tail
  rw [Choreo.rbrKnowledgeSoundness_iff_uniformDraw, uniformDraw_append]
  exact rbrKnowledgeSoundnessUsing_bind _ _
    (maskRound_rbrKnowledgeSoundness Enc_C sl slₐ m δ h_inj) h_loop

end Stage

end Zook

end Whir
