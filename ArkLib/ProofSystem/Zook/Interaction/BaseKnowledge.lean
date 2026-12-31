/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Interaction.Base
public import ArkLib.ProofSystem.Zook.Interaction.CodeSwitchKnowledge
public import ArkLib.ProofSystem.Zook.Interaction.SumcheckRoundKnowledge
public import ArkLib.ProofSystem.Zook.Shared.BaseKnowledge

/-! # ZOOK: knowledge soundness of the base case

Lemma 7.4 of [CFW26] for the script `baseCase`, with the extractor of [CFW26]. The extractor
`baseWitness` reads the answer `(f*, r*)` from the transcript, takes the agreement set of its
codeword with `g + y · γ`, and decodes the input word `y` on this set. The bad events are
`BaseBad` at the combination randomness and `SpotBad` at the spot checks. Both are bounded for
every input, and outside them the extractor is correct (`relaxedRelation_baseWitness`).

## Correspondence with [CFW26]

* `baseWitness`: Lemma 7.4, the extractor of the combination randomness.
* `relaxedRelation_baseWitness`, `baseCase_rbrKnowledgeSoundness`: Lemma 7.4.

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
  {ℓ r t : ℕ} {Ch : Set R}

/-- The extractor of the base case. Let `(f*, r*)` be the answer of the prover, and let `S` be the
agreement set of its codeword with `g + y · γ`. The extractor returns a witness whose codeword
agrees with the input word `y` on `S`. It returns the zero witness if there is none.

This is erasure correction of `y` on the set `S`. The definition chooses the witness and does not
compute it: an erasure-correction algorithm for the code would compute it. -/
noncomputable def baseWitness (Enc_C : Encoding R ℓ r ι «Σ») (y g : ι → «Σ») (γ : Ch)
    (ans : (Fin ℓ → R) × (Fin r → R)) : (Fin ℓ → R) × (Fin r → R) :=
  open Classical in
  if h_ex : ∃ w : (Fin ℓ → R) × (Fin r → R),
      ∀ z ∈ agreementSet (Enc_C ans) (fun x ↦ g x + y x <• (γ : R)), y z = Enc_C w z then
    h_ex.choose
  else 0

omit [DecidableEq M] in
/-- The extractor of the base case is correct unless a bad event occurs. Let the answer pass the
target check and the spot checks at `Q`. If its codeword is far from `g + y · γ`, the bad event of
the spot checks occurs. Otherwise the agreement set is large, and outside the bad event of the
combination randomness some witness of the input claim has a codeword that agrees with `y` on this
set. Below the minimum distance it is the witness that the extractor decodes. -/
theorem relaxedRelation_baseWitness
    (Enc_C : (Fin ℓ → R) × (Fin r → R) →ₗ[Rᵐᵒᵖ] (ι → «Σ»)) (sl : ⟨M{ℓ}|(St)) (δ : ℝ)
    (h_inj : Function.Injective Enc_C)
    (h_δ : δ < (Code.minRelHammingDistCode (Set.range Enc_C) : ℝ))
    (μ : M) (st : St) (y g : ι → «Σ») (μt : M) (γ : Ch) (ans : (Fin ℓ → R) × (Fin r → R))
    (Q : Fin t → ι)
    (h_target : ⟪sl st 0, ans.1⟫ = μt + μ <• (γ : R))
    (h_spot : ∀ i, Enc_C ans (Q i) = g (Q i) + y (Q i) <• (γ : R)) :
    relaxedRelation Enc_C sl δ ((μ, st), y) (baseWitness Enc_C y g γ ans) ∨
      BaseBad Enc_C sl δ μ st y g μt γ ∨ SpotBad Enc_C sl δ μ st y g μt γ ans Q := by
  classical
  by_cases h_d : (δᵣ(fun x ↦ g x + y x <• (γ : R), Enc_C ans) : ℝ) ≤ δ
  swap
  · exact Or.inr (Or.inr ⟨h_d, h_target, h_spot⟩)
  by_cases h_bad : BaseBad Enc_C sl δ μ st y g μt γ
  · exact Or.inr (Or.inl h_bad)
  refine Or.inl ?_
  let S : Finset ι := agreementSet (Enc_C ans) (fun x ↦ g x + y x <• (γ : R))
  have h_S : (1 - δ) * Fintype.card ι ≤ S.card := by
    obtain ⟨S', h_S', h_agree'⟩ := (relHammingDist_le_iff_exists_agree _ _ δ).mp h_d
    exact le_card_agreementSet _ _ δ ((relHammingDist_le_iff_exists_agree _ _ δ).mpr
      ⟨S', h_S', fun x h_x ↦ (h_agree' x h_x).symm⟩)
  obtain ⟨w, h_w, h_μ⟩ := exists_witness_of_not_baseBad Enc_C sl δ h_inj h_δ μ st y g μt γ h_bad
    ans S h_S (fun x h_x ↦ ((mem_agreementSet _ _ x).mp h_x).symm) h_target
  have h_ex : ∃ w' : (Fin ℓ → R) × (Fin r → R), ∀ z ∈ S, y z = Enc_C w' z := ⟨w, h_w⟩
  have h_choose : h_ex.choose = w :=
    h_inj (eq_of_agree_of_lt_minDist' _ δ h_δ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩ S h_S
      fun z h_z ↦ (h_ex.choose_spec z h_z).symm.trans (h_w z h_z))
  have h_dec : baseWitness Enc_C y g γ ans = h_ex.choose := dite_eq_left h_ex
  rw [h_dec, h_choose]
  exact ⟨(relHammingDist_le_iff_exists_agree _ _ δ).mpr ⟨S, h_S, h_w⟩, rfl, h_μ⟩

variable [SampleableType ι] [SampleableType Ch]

/-- Round-by-round knowledge soundness of the base case, with the extractor `baseWitness`, which
decodes the input word on the agreement set of the answer. The base case outputs no claim, so its
output relation is true. -/
theorem baseCase_rbrKnowledgeSoundness
    [Finite Ch] [SampleableType R]
    (Enc_C : (Fin ℓ → R) × (Fin r → R) →ₗ[Rᵐᵒᵖ] (ι → «Σ»))
    (sl : ⟨M{ℓ}|(St))
    (δ : ℝ)
    (h_inj : Function.Injective Enc_C)
    (h_δ : δ < (Code.minRelHammingDistCode (Set.range Enc_C) : ℝ)) :
    (oracleVerifier (baseCase (Ch := Ch) (t := t) Enc_C sl)).rbrKnowledgeSoundness
      {p | relaxedRelation Enc_C sl δ p.1 p.2} (Set.univ : Set (_ × Unit))
      (baseCaseError R M «Σ» ι Ch (Set.range Enc_C) ℓ r t δ) := by
  refine oracleVerifier_rbrKnowledgeSoundnessUsing_of_badEvents _ _ _ _ _
    (fun x ↦ .oracle fun g ↦ .message fun μt ↦ .oracleChallenge
      (fun γ ↦ BaseBad Enc_C sl δ x.1.1 x.1.2 x.2 g μt γ)
      fun γ ↦ .message fun ans ↦ .oracleChallenge
        (fun Q ↦ SpotBad Enc_C sl δ x.1.1 x.1.2 x.2 g μt γ ans Q)
        fun _ ↦ .done)
    (fun x tr _ ↦ baseWitness Enc_C x.2 tr.1 tr.2.2.1 tr.2.2.2.1)
    (fun x ↦ by
      intro g μt
      refine ⟨base_challenge_knowledge Enc_C sl δ h_inj x.1.1 x.1.2 x.2 g μt, fun γ _ ↦ ?_⟩
      intro ans
      exact ⟨spot_challenge_knowledge Enc_C sl δ x.1.1 x.1.2 x.2 g μt γ ans,
        fun _ _ ↦ trivial⟩)
    fun x tr _ h_checks _ ↦ ?_
  obtain ⟨⟨μ, st⟩, y⟩ := x
  obtain ⟨g, μt, γ, ans, Q, ⟨⟩⟩ := tr
  rw [eval_baseCase Enc_C sl] at h_checks
  exact (relaxedRelation_baseWitness Enc_C sl δ h_inj h_δ μ st y g μt γ ans Q
    (by simpa using h_checks _ List.mem_cons_self)
    (by simpa using h_checks _ (List.mem_cons_of_mem _ List.mem_cons_self))).imp id
    (Or.imp id Or.inl)

end Zook

end Whir

end
