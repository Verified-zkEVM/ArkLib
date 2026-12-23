/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Interaction.KnowledgeGlue
public import ArkLib.ProofSystem.Zook.Interaction.Protocol

/-! # ZOOK: round-by-round knowledge soundness

Theorem 10.2 of [CFW26] states round-by-round knowledge soundness with relaxation
`R̃^{δ₁}_{C_in,1, sl₀}`. `inputRelation` is this relation with the message and the randomness of
the rows as the witness, and `zook_rbrKnowledgeSoundness` is the statement, with the errors of
`zook_rbrSoundness`.

The notion of the interaction layer asks for an extractor and bounds no running time. The theorem
here follows from round-by-round soundness, with an extractor that chooses a witness. The
extractors of [CFW26], which decode by erasure correction, are the subject of the files that
prove knowledge soundness of each script. -/

@[expose] public section

namespace Whir

namespace Zook

open Interactive Interactive.Choreo Interaction OracleComp
open PFunctor FreeM
open scoped ENNReal RightActions

section Relations

variable {R M «Σ» ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [DecidableEq «Σ»] [Fintype ι] [Nonempty ι] {K ℓ a dₘ dₛ r : ℕ}

/-- The relaxed relation `R̃^δ_{C^{≡2^K}, sl}` of the interleaved code (Definition 5.7 of [CFW26]),
with the message and the randomness of the rows as the witness. Every row has its own mask. -/
def inputRelation (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (δ : ℝ)
    (x : (M × St) × (interleavedSlot ι «Σ» (K + 0)).bundle.Data)
    (w : FlatWitness R K ℓ a (p dₘ dₛ) r) : Prop :=
  relationPre (k := K) Enc_C sl slₐ δ x.1.1 x.1.2 x.2 w.1 w.2 (Enc_C_flat Enc_C w.1 w.2)

/-- The input language is the language of the input relation. -/
theorem inputLanguage_eq (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (δ : ℝ) :
    inputLanguage Enc_C sl slₐ δ = {x | ∃ w, inputRelation Enc_C sl slₐ δ x w} := by
  ext x
  constructor
  · rintro ⟨f, rand, ybar, h_d, h_y, h_μ⟩
    obtain rfl : ybar = Enc_C_flat Enc_C f rand := h_y
    exact ⟨(f, rand), h_d, rfl, h_μ⟩
  · rintro ⟨w, h⟩
    exact ⟨w.1, w.2, _, h⟩

end Relations

section Protocol

variable {R M St₀ : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  {Ch : Set R} {dₘ dₛ w : ℕ}
  {ι Dood Dze : ℕ → Type} {K ℓ a r rood tood t : ℕ → ℕ}
  [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)] [∀ i, SampleableType (ι i)]
  [∀ i, SampleableType (Dood i)] [∀ i, SampleableType (Dze i)] [SampleableType Ch]

/-- **Round-by-round knowledge soundness of ZOOK** (Theorem 10.2 of [CFW26]), with relaxation
`R̃^{δ₀}_{C_in,0, sl₀}` and the errors of `zook_rbrSoundness`. The extractor chooses a witness. -/
theorem zook_rbrKnowledgeSoundness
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
  have h := zook_rbrSoundness N h_central h_d m Enc h_inj δ h_δ h_δ_base h_dim zeood ze εood
    εzero h_central_ze h_ood h_ze S₀
  rw [Choreo.rbrSoundness_iff_uniformDraw, inputLanguage_eq] at h
  rw [Choreo.rbrKnowledgeSoundness_iff_uniformDraw]
  refine rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing ?_
  rwa [show {y : OracleVerifier.Output Unit OracleBundle.empty | ∃ _ : Unit, True} = Set.univ from
    Set.eq_univ_of_forall fun _ ↦ ⟨(), trivial⟩]

end Protocol

end Zook

end Whir
