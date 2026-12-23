/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.Interactive.Choreo.Soundness
public import ArkLib.Interactive.Security.Implications.BadEvents
public import ArkLib.ProofSystem.Zook.Interaction.CodeSwitch
public import ArkLib.ProofSystem.Zook.Shared.Base

/-! # ZOOK: the base case as a `Choreo` script

Construction 7.2 of [CFW26], the non-succinct protocol for `R_{C,sl}`, and its round-by-round
soundness (Lemma 7.4).

The witness is the message and the randomness `(f, r)`. The honest prover samples the mask
`(g, r')` and keeps it in its state.

## Correspondence with [CFW26]

* `baseCase`: Construction 7.2.
* `baseCaseError`, `baseCase_rbrSoundness`: Lemma 7.4.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open Interactive Interactive.Choreo Interaction OracleComp
open PFunctor FreeM
open scoped Interactive.Choreo.ProtocolNotation ENNReal RightActions

variable {R M «Σ» ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»] [DecidableEq «Σ»]
  {ℓ r t : ℕ} {Ch : Set R}

variable (R M «Σ» ι) in
/-- The protocol spec of the base case: the mask word and its claim, the combination randomness,
the answer, then the spot-check positions. -/
abbrev baseProtocolSpec (Ch : Type) (ℓ r t : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.oracle (ι → «Σ») OracleInterface.instFunction <|
    OracleProtocolSpec.message M fun _ ↦
      OracleProtocolSpec.challenge Ch <|
        OracleProtocolSpec.message ((Fin ℓ → R) × (Fin r → R)) fun _ ↦
          OracleProtocolSpec.challenge (Fin t → ι) OracleProtocolSpec.done

/-- The base case: the prover sends the encoding of a fresh mask and its claim, then the mask plus
the witness times the challenge `γ`. The verifier makes the target check and the spot checks at `t`
positions. -/
def baseCase
    [SampleableType R]
    (Enc_C : Encoding R ℓ r ι «Σ»)
    (sl : ⟨M{ℓ}|(St)) :
    OracleScript
      (M × St) (wordSlot ι «Σ»).bundle
      Unit OracleBundle.empty
      (baseProtocolSpec R M «Σ» ι Ch ℓ r t)
      ((Fin ℓ → R) × (Fin r → R))
      (((Fin ℓ → R) × (Fin r → R)) × ((Fin ℓ → R) × (Fin r → R))) :=
  protocol
    input (μ, st), oracles y, witness wit
    prover runs mask ← $ᵗ ((Fin ℓ → R) × (Fin r → R))
    prover sends oracle g : ι → «Σ» := Enc_C mask, witness (wit, mask)
    prover sends μt : M := ⟪sl st 0, wit.2.1⟫
    verifier sends challenge γ : Ch
    prover sends ans : (Fin ℓ → R) × (Fin r → R) :=
      (wit.2.1 + wit.1.1 <• (γ : R), wit.2.2 + wit.1.2 <• (γ : R))
    verifier sends challenge Q : Fin t → ι
    verifier queries ys i : «Σ» := y (Q i) for i < t
    verifier queries gs i : «Σ» := g (Q i) for i < t
    verifier checks "target" : ⟪sl st 0, ans.1⟫ = μt + μ <• (γ : R)
    verifier checks "spot" : ∀ i, Enc_C ans (Q i) = gs i + ys i <• (γ : R)
    output ()

/-- On the transcript `(g, μ̃, γ, (f*, r*), Q)`, the base case makes the target check and the spot
checks on the values of `y` and `g` at `Q`. -/
theorem eval_baseCase
    [SampleableType R]
    (Enc_C : Encoding R ℓ r ι «Σ»)
    (sl : ⟨M{ℓ}|(St))
    (μ : M) (st : St) (y g : ι → «Σ») (μt : M) (γ : Ch) (ans : (Fin ℓ → R) × (Fin r → R))
    (Q : Fin t → ι) :
    ((baseCase Enc_C sl (μ, st)).eval y ⟨g, μt, γ, ans, Q, ⟨⟩⟩).1 =
      [⟨"target", decide (⟪sl st 0, ans.1⟫ = μt + μ <• (γ : R))⟩,
        ⟨"spot", decide (∀ i, Enc_C ans (Q i) = g (Q i) + y (Q i) <• (γ : R))⟩] := by
  simp only [baseCase, withInputOracles, Choreo.eval, VerifierComp.eval_monadBind,
    VerifierComp.eval_monadPure, List.append_nil]
  rw [VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ ↦ rfl,
    VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ ↦ rfl]
  rfl

variable [Fintype ι] [Nonempty ι] [SampleableType ι] [SampleableType Ch]

variable (R M «Σ» ι Ch) in
/-- The errors of the base case: `ϵ_mca(C, δ) + Λ(C^{≡2}, δ) · ϵ_pil(C, 1, 2)` at the combination
randomness and `(1 - δ)^t` at the spot checks. -/
noncomputable def baseCaseError (C : Set (ι → «Σ»)) (ℓ r t : ℕ) (δ : ℝ) :
    ChallengeNode oracleRoles (baseProtocolSpec R M «Σ» ι Ch ℓ r t) → ℝ≥0∞
  | ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, _⟩ => baseError M Ch C δ
  | _ => ENNReal.ofReal ((1 - δ) ^ t)

/-- Round-by-round soundness of the base case. -/
theorem baseCase_rbrSoundness
    [Finite Ch] [SampleableType R]
    (Enc_C : (Fin ℓ → R) × (Fin r → R) →ₗ[Rᵐᵒᵖ] (ι → «Σ»))
    (sl : ⟨M{ℓ}|(St))
    (δ : ℝ)
    (h_inj : Function.Injective Enc_C)
    (h_δ : δ < (Code.minRelHammingDistCode (Set.range Enc_C) : ℝ)) :
    (oracleVerifier (baseCase (Ch := Ch) (t := t) Enc_C sl)).rbrSoundness
      (relaxedLanguage Enc_C sl δ) Set.univ
      (baseCaseError R M «Σ» ι Ch (Set.range Enc_C) ℓ r t δ) := by
  refine oracleVerifier_rbrSoundnessUsing_of_badEvents _ _ _ _ _
    (fun x ↦ .oracle fun g ↦ .message fun μt ↦ .oracleChallenge
      (fun γ ↦ BaseClose Enc_C sl δ x.1.1 x.1.2 x.2 g μt γ)
      fun γ ↦ .message fun ans ↦ .oracleChallenge
        (fun Q ↦ ⟪sl x.1.2 0, ans.1⟫ = μt + x.1.1 <• (γ : R) ∧
          ∀ i, Enc_C ans (Q i) = g (Q i) + x.2 (Q i) <• (γ : R))
        fun _ ↦ .done)
    (fun x h_x ↦ by
      intro g μt
      refine ⟨base_challenge_spec Enc_C sl δ h_inj h_δ x.1.1 x.1.2 x.2 g μt h_x,
        fun γ h_close ↦ ?_⟩
      intro ans
      exact ⟨spot_challenge_spec Enc_C sl δ x.1.1 x.1.2 x.2 g μt γ ans h_close,
        fun _ _ ↦ trivial⟩)
    fun x _ tr h_checks _ ↦ ?_
  obtain ⟨⟨μ, st⟩, y⟩ := x
  obtain ⟨g, μt, γ, ans, Q, ⟨⟩⟩ := tr
  rw [eval_baseCase Enc_C sl] at h_checks
  exact Or.inr (Or.inl ⟨by simpa using h_checks _ List.mem_cons_self,
    by simpa using h_checks _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)

end Zook

end Whir

end
