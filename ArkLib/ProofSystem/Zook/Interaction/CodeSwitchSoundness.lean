/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.Interactive.Choreo.Soundness
public import ArkLib.Interactive.Security.Implications.BadEvents
public import ArkLib.ProofSystem.Zook.Interaction.CodeSwitch
public import ArkLib.ProofSystem.Zook.Shared.CodeSwitchBounds

/-! # ZOOK: round-by-round soundness of the code switch

Lemma 9.11 of [CFW26] for the script `codeSwitch`, between the languages of the relaxed relations
`R̃^δ_{C,sl}` and `R̃^δ'_{C',sl'}`.

## Correspondence with [CFW26]

* `codeSwitchError`, `codeSwitch_rbrSoundness`: Lemma 9.11.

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

section Rounds

variable {R M «Σ'» ι ι' St Dood Dze W' : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [DecidableEq M] [DecidableEq «Σ'»]
  [Fintype ι] [Nonempty ι] [Fintype ι'] [Nonempty ι']
  {ℓ r rood r' w t tood : ℕ}

omit [DecidableEq M] [DecidableEq «Σ'»] [Fintype ι] [Nonempty ι] [Fintype ι'] [Nonempty ι'] in
/-- On the transcript `(g, ρ_ood, ys, (xs, ρ))`, the code switch makes no checks and outputs the
batched claim, with the values of `y` at the queried positions, and the word `g`. -/
theorem eval_codeSwitch
    [SampleableType R]
    (Enc_C' : Encoding R (ℓ + r + rood) r' ι' «Σ'»)
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (next : (Fin (ℓ + r + rood) → R) × (Fin r' → R) → W')
    (μ : M) (st : St) (y : ι → Fin w → M) (g : ι' → «Σ'») (ρood : Dood) (ys : Fin tood → M)
    (c : (Fin t → ι) × Dze) :
    (codeSwitch (ι := ι) Enc_C' zeood ze next (μ, st)).eval y ⟨g, ρood, ys, c, ⟨⟩⟩ =
      ([], ((switchClaims μ ys (fun i ↦ y (c.1 i)) ᵥ⋆ ze c.2) 0, switchState st ρood c.1 c.2),
        g) := by
  simp only [codeSwitch, withInputOracles, Choreo.eval, VerifierComp.eval_monadBind,
    VerifierComp.eval_monadPure, List.append_nil]
  rw [VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ ↦ rfl]
  rfl

variable [SampleableType ι] [SampleableType Dood] [SampleableType Dze]

variable (M «Σ'» ι ι' Dood Dze) in
/-- The errors of the code switch: `Λ(C', δ')² / 2 · ε_ood` at the out-of-domain sample and
`(1 - δ)^t + Λ(C', δ') · ε_zero` at the queries and the batching. -/
noncomputable def codeSwitchError (C' : Set (ι' → «Σ'»)) (t tood : ℕ) (δ δ' : ℝ)
    (εood εzero : ℝ≥0∞) :
    ChallengeNode oracleRoles (codeSwitchProtocolSpec M «Σ'» ι ι' Dood Dze t tood) → ℝ≥0∞
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => (Λ(C', δ') : ℝ≥0∞) ^ 2 / 2 * εood
  | _ => ENNReal.ofReal ((1 - δ) ^ t) + (Λ(C', δ') : ℝ≥0∞) * εzero

/-- Round-by-round soundness of the code switch. The honest prover encodes with `encP`, and the
output language is that of the encoding `Enc_C'`: the verifier does not depend on either. -/
theorem codeSwitch_rbrSoundness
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
    (oracleVerifier (codeSwitch (ι := ι) (St := St) encP zeood ze next)).rbrSoundness
      (relaxedLanguage Enc_C sl δ) (relaxedLanguage Enc_C' (switchForm sl Enc_C zeood ze) δ')
      (codeSwitchError M «Σ'» ι ι' Dood Dze (Set.range Enc_C') t tood δ δ' εood εzero) := by
  refine oracleVerifier_rbrSoundnessUsing_of_badEvents _ _ _ _ _
    (fun x ↦ .oracle fun g ↦ .oracleChallenge
      (fun ρood ↦ OodCollision Enc_C' zeood δ' g ρood)
      fun ρood ↦ .message fun ys ↦ .oracleChallenge
        (fun c ↦ (((switchClaims x.1.1 ys (fun i ↦ x.2 (c.1 i)) ᵥ⋆ ze c.2) 0,
            switchState x.1.2 ρood c.1 c.2), g) ∈
          relaxedLanguage Enc_C' (switchForm sl Enc_C zeood ze) δ')
        fun _ ↦ .done)
    (fun x h_x ↦ by
      intro g
      refine ⟨ood_challenge_spec Enc_C' zeood δ' εood h_inj' h_ood g, fun ρood h_coll ↦ ?_⟩
      intro ys
      exact ⟨shift_challenge_spec Enc_C Enc_C' sl zeood ze δ δ' εzero h_inj' h_central h_ze
        x.1.1 x.1.2 x.2 g ρood ys h_x h_coll, fun _ _ ↦ trivial⟩)
    fun x _ tr _ h_out ↦ ?_
  obtain ⟨⟨μ, st⟩, y⟩ := x
  obtain ⟨g, ρood, ys, c, ⟨⟩⟩ := tr
  rw [eval_codeSwitch encP zeood ze next] at h_out
  exact Or.inr (Or.inl h_out)

end Rounds

end Zook

end Whir

end
