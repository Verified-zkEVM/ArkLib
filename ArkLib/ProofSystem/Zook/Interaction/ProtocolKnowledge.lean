/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Interaction.StageKnowledge

/-! # ZOOK: round-by-round knowledge soundness of the protocol

Theorem 10.2 of [CFW26]: ZOOK is round-by-round knowledge sound with relaxation
`R̃^{δ₀}_{C_in,0, sl₀}` (`inputRelation`) and the errors `zookError`.

The proof composes the knowledge soundness of the stages (Theorem 9.12) with that of the base
case (Lemma 7.4). The extractor of a stage is that of `stage_rbrKnowledgeSoundness`, and the
extractor of `toBase` is the identity. The extractor of the base case chooses a witness for now;
the extractor of [CFW26] decodes the input word by erasure correction. -/

@[expose] public section

namespace Whir

namespace Zook

open Interactive Interactive.Choreo Interaction OracleComp
open PFunctor FreeM
open scoped ENNReal RightActions

section Base

variable {R M «Σ» ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»] [DecidableEq «Σ»] [Fintype ι] [Nonempty ι]
  {K ℓ a r dₘ dₛ t : ℕ} {Ch : Set R}

omit [DecidableEq M] in
/-- Round-by-round knowledge soundness of `toBase`, which has no challenge. The extractor is the
identity: a witness of the plain code whose symbols are the columns is a witness of the
interleaved code. -/
theorem toBase_rbrKnowledgeSoundness
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → «Σ»))
    (S : ⟨M{2 ^ K * ℓ + 2 ^ K * a}|(St)) (δ : ℝ) :
    (oracleVerifier (toBase (R := R) (ι := ι) («Σ» := «Σ») (M := M) (St := St) (K := K)
      (ℓ := ℓ) (a := a) (dₘ := dₘ) (dₛ := dₛ) (r := r))).rbrKnowledgeSoundness
      (inputRelation Enc_C (leftForm S) (rightForm S) δ)
      (fun _ _ ↦ relaxedRelation (Enc_C_flatₗ Enc_C) S δ)
      (fun _ ↦ 0) := by
  refine oracleVerifier_rbrKnowledgeSoundnessUsing_of_badEvents _ _ _ _ _ (fun _ ↦ .done)
    (fun _ _ w ↦ w) (fun _ ↦ trivial) fun x tr w _ h_out ↦ Or.inl ?_
  obtain ⟨⟩ := tr
  rw [inputRelation_leftForm_rightForm]
  exact h_out

variable [SampleableType ι] [SampleableType Ch]

/-- Round-by-round knowledge soundness of the base case (Lemma 7.4 of [CFW26]). The base case
outputs no claim, so its output relation is true. The extractor chooses a witness. -/
theorem baseCase_rbrKnowledgeSoundness
    [Finite Ch] [SampleableType R]
    (Enc_C : (Fin ℓ → R) × (Fin r → R) →ₗ[Rᵐᵒᵖ] (ι → «Σ»))
    (sl : ⟨M{ℓ}|(St))
    (δ : ℝ)
    (h_inj : Function.Injective Enc_C)
    (h_δ : δ < (Code.minRelHammingDistCode (Set.range Enc_C) : ℝ)) :
    (oracleVerifier (baseCase (Ch := Ch) (t := t) Enc_C sl)).rbrKnowledgeSoundness
      (relaxedRelation Enc_C sl δ) (fun _ _ _ (_ : Unit) ↦ True)
      (baseCaseError R M «Σ» ι Ch (Set.range Enc_C) ℓ r t δ) := by
  have h := baseCase_rbrSoundness (Ch := Ch) (t := t) Enc_C sl δ h_inj h_δ
  rw [Choreo.rbrSoundness_iff_uniformDraw, relaxedLanguage_eq] at h
  rw [Choreo.rbrKnowledgeSoundness_iff_uniformDraw]
  refine rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing ?_
  rwa [show {y : OracleVerifier.Output Unit OracleBundle.empty | ∃ _ : Unit, True} = Set.univ from
    Set.eq_univ_of_forall fun _ ↦ ⟨(), trivial⟩]

end Base

section Protocol

variable {R M St₀ : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  {Ch : Set R} {dₘ dₛ w : ℕ}
  {ι Dood Dze : ℕ → Type} {K ℓ a r rood tood t : ℕ → ℕ}
  [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)] [∀ i, SampleableType (ι i)]
  [∀ i, SampleableType (Dood i)] [∀ i, SampleableType (Dze i)] [SampleableType Ch]

/-- **Round-by-round knowledge soundness of ZOOK** (Theorem 10.2 of [CFW26]), with relaxation
`R̃^{δ₀}_{C_in,0, sl₀}` and the errors of `zook_rbrSoundness`, by composition of the stages and the
base case. The extractors of the combination randomness, of the code switch and of the steps
without a challenge are explicit. The extractors of a sumcheck round and of the base case choose a
witness. -/
theorem zook_rbrKnowledgeSoundness_comp
    [Finite Ch] [SampleableType R]
    (N : ℕ)
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c)
    (h_d : 3 ≤ dₛ)
    (m : Fin dₘ → M)
    (Enc : ∀ i, MessageWithRandomness R (ℓ i) (a i) (p dₘ dₛ) (r i) →ₗ[Rᵐᵒᵖ] (ι i → Fin w → M))
    (h_inj : ∀ i, Function.Injective (Enc i))
    (δ : ℕ → ℝ)
    (h_δ : ∀ i < N, δ i < (Code.minRelHammingDistCode (Set.range (Enc i)) : ℝ))
    (h_δ_base : δ N <
      (Code.minRelHammingDistCode (Set.range (Enc_C_flatₗ (k := K N) (Enc N))) : ℝ))
    (h_dim : ∀ i, ℓ i + a i + p dₘ dₛ + r i + rood i =
      2 ^ K (i + 1) * ℓ (i + 1) + 2 ^ K (i + 1) * a (i + 1))
    (zeood : ∀ i, Dood i →
      Matrix (Fin (tood i)) (Fin (ℓ i + a i + p dₘ dₛ + r i + rood i)) M)
    (ze : ∀ i, Dze i → Matrix (Fin (1 + tood i + t i * w)) (Fin 1) R)
    (εood εzero : ℕ → ℝ≥0∞)
    (h_central_ze : ∀ i ρ j (x : R), Commute (ze i ρ j 0) x)
    (h_ood : ∀ i, IsZeroEvaderR R (zeood i) (εood i))
    (h_ze : ∀ i, IsZeroEvaderM M (ze i) (εzero i))
    (S₀ : ⟨M{2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0}|(St₀)) :
    (oracleVerifier (zook (Ch := Ch) N m Enc h_dim zeood ze S₀)).rbrKnowledgeSoundness
      (inputRelation (Enc 0) (leftForm S₀) (rightForm S₀) (δ 0))
      (fun _ _ _ (_ : Unit) ↦ True) (zookError N Enc δ εood εzero) := by
  have h_base := baseCase_rbrKnowledgeSoundness (Ch := Ch) (t := t N) (Enc_C_flatₗ (Enc N))
    (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ N) (δ N)
    (fun x x' h_eq ↦ Prod.ext (Enc_C_flat_injective (Enc N) (h_inj N) h_eq).1
      (Enc_C_flat_injective (Enc N) (h_inj N) h_eq).2)
    h_δ_base
  have h_tail := rbrKnowledgeSoundnessUsing_bind _ _
    (toBase_rbrKnowledgeSoundness (Enc N) (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ N) (δ N))
    h_base
  have h_stage : ∀ i : Fin N, _ := fun i ↦
    stage_rbrKnowledgeSoundness h_central (Enc i) (h_inj i)
      (leftForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i))
      (rightForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i)) m (δ i) (δ (i + 1))
      (h_δ i i.isLt) h_d
      (leftForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i))
      (rightForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i)) (Enc (i + 1)) (h_inj (i + 1))
      (h_dim i) (zeood i) (ze i) (εood i) (εzero i) (h_central_ze i) (h_ood i) (h_ze i)
  exact rbrKnowledgeSoundness_repeatUp
    (T := fun i ↦ M × zookState M St₀ R Ch ι Dood Dze K dₘ t tood w i)
    (B := fun i ↦ (interleavedSlot (ι i) (Fin w → M) (K i + 0)).bundle)
    (W := fun i ↦ MaskedWitness R (K i) (ℓ i) (a i) dₘ dₛ (r i))
    (p := fun i ↦ stageProtocolSpec M (Fin w → M) (ι i) (ι (i + 1)) Ch (Dood i) (Dze i) (K i)
      (K (i + 1)) dₛ (t i) (tood i))
    (Wit := fun i ↦ FlatWitness R (K i) (ℓ i) (a i) (p dₘ dₛ) (r i))
    (relOut := fun _ (_ : Unit) ↦ True)
    N
    (fun i x ↦ stage m (leftForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i))
      (rightForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i)) (Enc (i + 1))
      (h_dim i) (zeood i) (ze i) x)
    (fun x ↦ (toBase x).bind fun y ↦
      baseCase (Enc_C_flatₗ (Enc N)) (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ N) y)
    (fun i ↦ inputRelation (Enc i) (leftForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i))
      (rightForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i)) (δ i))
    (fun i ↦ stageError M (Fin w → M) (ι i) (ι (i + 1)) (Dood i) (Dze i) Ch (Set.range (Enc i))
      (ic (Set.range (Enc (i + 1))) (BHypercube (K (i + 1)))) (K i) dₛ (t i) (tood i)
      (δ i) (δ (i + 1)) (εood i) (εzero i))
    h_stage h_tail

end Protocol

end Zook

end Whir
