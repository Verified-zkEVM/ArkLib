/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Interaction.BaseKnowledge
public import ArkLib.ProofSystem.Zook.Interaction.StageKnowledge

/-! # ZOOK: round-by-round knowledge soundness of the protocol

Theorem 10.2 of [CFW26]: ZOOK is round-by-round knowledge sound with relaxation
`R̃^{δ₀}_{C_in,0, sl₀}` (`inputRelation`, with the levels counted from `0`) and the errors
`zookError`.

The proof composes the knowledge soundness of the stages (Theorem 9.12) with that of the base
case (Lemma 7.4). The extractors are those of [CFW26]: that of a stage is the extractor of
`stage_rbrKnowledgeSoundness`, that of `toBase` is the identity, and that of the base case is
`baseWitness`. The two that decode, `unfoldWitness` and `baseWitness`, are erasure correction on
an agreement set; they are chosen, not computed.

## What the statement says

The notion of the interaction layer asks that some extractor exists and bounds no running time,
so the extraction time of Theorem 10.2 is not formalised. A statement of this form also follows
from `zook_rbrSoundness`, with an extractor that chooses a witness. That the extractors are those
of [CFW26] is a property of the proof. It is in the lemmas on the extractors
(`inputRelation_maskWitness`, `midRelation_unfoldWitness`, `relaxedRelation_baseWitness`) and in
the bounds on the bad events for every input (the `*_challenge_knowledge` lemmas).

In a witness of the relaxation every row has its own mask and its own seed, as in the proof of
Lemma 6.6 of [CFW26]: a malicious prover need not use the masks of Construction 6.4. The relation
of completeness (`relationPreZK`) has the masks of Construction 6.4.

## Correspondence with [CFW26]

* `zook_rbrKnowledgeSoundness`: Theorem 10.2.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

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
      {p | inputRelation Enc_C (leftForm S) (rightForm S) δ p.1 p.2}
      {p | relaxedRelation (Enc_C_flatₗ Enc_C) S δ p.1 p.2}
      (fun _ ↦ 0) := by
  refine oracleVerifier_rbrKnowledgeSoundnessUsing_of_badEvents _ _ _ _ _ (fun _ ↦ .done)
    (fun _ _ w ↦ w) (fun _ ↦ trivial) fun x tr w _ h_out ↦ Or.inl ?_
  obtain ⟨⟩ := tr
  rw [inputRelation_leftForm_rightForm]
  exact h_out

end Base

section Protocol

variable {R M St₀ : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  {Ch : Set R} {dₘ dₛ w : ℕ}
  {ι Dood Dze : ℕ → Type} {K ℓ a r rood tood t : ℕ → ℕ}
  [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)] [∀ i, SampleableType (ι i)]
  [∀ i, SampleableType (Dood i)] [∀ i, SampleableType (Dze i)] [SampleableType Ch]

/-- **Round-by-round knowledge soundness of ZOOK**, with relaxation `R̃^{δ₀}_{C_in,0, sl₀}` and the
errors of `zook_rbrSoundness`, by composition of the stages and the base case. The extractors of the
combination randomness, of the code switch and of the steps without a challenge are explicit. The
extractors of a sumcheck round and of the base case choose a witness. No extraction time is
bounded. -/
theorem zook_rbrKnowledgeSoundness
    [Finite Ch] [SampleableType R]
    (N : ℕ)
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c)
    (h_d : 3 ≤ dₛ)
    (m : Fin dₘ → M)
    (Enc : ∀ i, MessageWithRandomness R (ℓ i) (a i) (p dₘ dₛ) (r i) →ₗ[Rᵐᵒᵖ] (ι i → Fin w → M))
    (h_inj : ∀ i ≤ N, Function.Injective (Enc i))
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
    (h_central_ze : ∀ i < N, ∀ ρ j (x : R), Commute (ze i ρ j 0) x)
    (h_ood : ∀ i < N, IsZeroEvaderR R (zeood i) (εood i))
    (h_ze : ∀ i < N, IsZeroEvaderM M (ze i) (εzero i))
    (S₀ : ⟨M{2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0}|(St₀)) :
    (oracleVerifier (zook (Ch := Ch) N m Enc h_dim zeood ze S₀)).rbrKnowledgeSoundness
      {p | inputRelation (Enc 0) (leftForm S₀) (rightForm S₀) (δ 0) p.1 p.2}
      (Set.univ : Set (_ × Unit)) (zookError N Enc δ εood εzero) := by
  have h_base := baseCase_rbrKnowledgeSoundness (Ch := Ch) (t := t N) (Enc_C_flatₗ (Enc N))
    (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ N) (δ N)
    (fun x x' h_eq ↦ Prod.ext (Enc_C_flat_injective (Enc N) (h_inj N le_rfl) h_eq).1
      (Enc_C_flat_injective (Enc N) (h_inj N le_rfl) h_eq).2)
    h_δ_base
  have h_tail := rbrKnowledgeSoundnessUsing_bind _ _
    (toBase_rbrKnowledgeSoundness (Enc N) (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ N) (δ N))
    h_base
  have h_stage : ∀ i : Fin N, _ := fun i ↦
    stage_rbrKnowledgeSoundness h_central (Enc i) (h_inj i i.isLt.le)
      (leftForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i))
      (rightForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i)) m (δ i) (δ (i + 1))
      (h_δ i i.isLt) h_d
      (leftForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i))
      (rightForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i)) (Enc (i + 1))
      (h_inj (i + 1) i.isLt) (h_dim i) (zeood i) (ze i) (εood i) (εzero i) (h_central_ze i i.isLt)
      (h_ood i i.isLt) (h_ze i i.isLt)
  exact rbrKnowledgeSoundness_repeatUp
    (T := fun i ↦ M × zookState M St₀ R Ch ι Dood Dze K dₘ t tood w i)
    (B := fun i ↦ (interleavedSlot (ι i) (Fin w → M) (K i + 0)).bundle)
    (W := fun i ↦ MaskedWitness R (K i) (ℓ i) (a i) dₘ dₛ (r i))
    (p := fun i ↦ stageProtocolSpec M (Fin w → M) (ι i) (ι (i + 1)) Ch (Dood i) (Dze i) (K i)
      (K (i + 1)) dₛ (t i) (tood i))
    (Wit := fun i ↦ FlatWitness R (K i) (ℓ i) (a i) (p dₘ dₛ) (r i))
    (outputRelation := (Set.univ : Set (_ × Unit)))
    N
    (fun i x ↦ stage m (leftForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i))
      (rightForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i)) (Enc (i + 1))
      (h_dim i) (zeood i) (ze i) x)
    (fun x ↦ (toBase x).bind fun y ↦
      baseCase (Enc_C_flatₗ (Enc N)) (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ N) y)
    (fun i ↦ {p | inputRelation (Enc i) (leftForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i))
      (rightForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i)) (δ i) p.1 p.2})
    (fun i ↦ stageError M (Fin w → M) (ι i) (ι (i + 1)) (Dood i) (Dze i) Ch (Set.range (Enc i))
      (ic (Set.range (Enc (i + 1))) (BHypercube (K (i + 1)))) (K i) dₛ (t i) (tood i)
      (δ i) (δ (i + 1)) (εood i) (εzero i))
    h_stage h_tail

end Protocol

end Zook

