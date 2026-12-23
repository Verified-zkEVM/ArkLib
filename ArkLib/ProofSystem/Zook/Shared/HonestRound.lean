/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Shared.ClaimPoly
public import ArkLib.ProofSystem.Zook.Shared.MaskStep

/-! # ZOOK: the honest round polynomial

The honest prover of Construction 6.4 of [CFW26] sends `ĥ_j(X) = ∑_b H(γ, X, b)`, where
`H = U_{σ,m} + ⟨⊙ᵏ sl(st, ·), f(·)⟩ · ε`. Its coefficients are those of the round polynomial of the
mask polynomial (`maskStepPoly`) plus those of the round polynomial of the claim on the message
(`claimStepPoly`). `honestStepPoly_spec` gives it the properties that `claim_step` states for a
polynomial that is not computed: those of the polynomial of equation (8) of [CFW26] plus the term of
the message.

## Correspondence with [CFW26]

* `honestStepPoly`: the honest round polynomial of Construction 6.4.
* `honestStepPoly_spec`: the polynomial of equation (8) plus the term of the message, as in item 2
  of the error bounds in the proof of Lemma 6.6.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open scoped RightActions

variable {R M St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] {j k ℓ a dₘ dₛ : ℕ}

/-- The honest round polynomial of the zero-knowledge sumcheck: the round polynomial of the mask
polynomial of `σ` plus the round polynomial of the claim on the message `f`. -/
def honestStepPoly {Nℓ Nₐ : ℕ} (hℓ₂ : 2 ^ j * (2 ^ (k + 1) * ℓ) = Nℓ)
    (hₐ₂ : 2 ^ j * (2 ^ (k + 1) * a) = Nₐ) (sl : ⟨M{Nℓ}|(St)) (slₐ : ⟨M{Nₐ}|(St))
    (m : Fin dₘ → M) (st : St) (ε : R) (γ : Fin j → R)
    (f : Fin (2 ^ (k + 1) * ℓ + 2 ^ (k + 1) * a) → R) (σ : Mask R (k + 1) dₘ dₛ) : UniPoly M dₛ :=
  maskStepPoly dₛ m σ γ + claimStepPoly hℓ₂ hₐ₂ sl slₐ st ε γ f

/-- The values of the honest round polynomial at `0` and `1` add up to the claim before the round,
and its value at a central challenge is the claim after it. The masks of the rows are those of the
mask `σ` before the round and of `maskFix σ x` after it. -/
theorem honestStepPoly_spec {Nℓ Nₐ : ℕ} (h_d : 3 ≤ dₛ)
    (hℓ₁ : 2 ^ (j + 1) * (2 ^ k * ℓ) = Nℓ) (hℓ₂ : 2 ^ j * (2 ^ (k + 1) * ℓ) = Nℓ)
    (hₐ₁ : 2 ^ (j + 1) * (2 ^ k * a) = Nₐ) (hₐ₂ : 2 ^ j * (2 ^ (k + 1) * a) = Nₐ)
    (sl : ⟨M{Nℓ}|(St)) (slₐ : ⟨M{Nₐ}|(St)) (m : Fin dₘ → M) (st : St) (ε : R) (γ : Fin j → R)
    (h_γ : ∀ i y, Commute (γ i) y)
    (f : Fin (2 ^ (k + 1) * ℓ + 2 ^ (k + 1) * a) → R) (σ : Mask R (k + 1) dₘ dₛ) :
    UniPoly.eval (honestStepPoly hℓ₂ hₐ₂ sl slₐ m st ε γ f σ) (0 : R) +
        UniPoly.eval (honestStepPoly hℓ₂ hₐ₂ sl slₐ m st ε γ f σ) (1 : R) =
      Ψ j m γ (fun b ↦ s_b σ b) +
        ⟪slsla (⊙[j] (castForm hℓ₂ sl)) (⊙[j] (castForm hₐ₂ slₐ)) (st, γ) 0, f⟫ <• ε ∧
    ∀ x : R, (∀ y, Commute x y) →
      UniPoly.eval (honestStepPoly hℓ₂ hₐ₂ sl slₐ m st ε γ f σ) x =
        Ψ (j + 1) m (Fin.snoc γ x) (fun c ↦ s_b (maskFix σ x) c) +
          ⟪slsla (⊙[j + 1] (castForm hℓ₁ sl)) (⊙[j + 1] (castForm hₐ₁ slₐ)) (st, Fin.snoc γ x) 0,
            foldMsg f x⟫ <• ε := by
  refine ⟨?_, fun x h_x ↦ ?_⟩
  · simp only [honestStepPoly, UniPoly.eval_add]
    rw [add_add_add_comm, maskStepPoly_sum (by omega) m σ γ h_γ,
      claimStepPoly_sum h_d hℓ₁ hℓ₂ hₐ₁ hₐ₂]
  · simp only [honestStepPoly, UniPoly.eval_add]
    rw [eval_maskStepPoly (by omega) m σ γ h_γ x h_x,
      eval_claimStepPoly h_d hℓ₁ hℓ₂ hₐ₁ hₐ₂ sl slₐ st ε γ f x h_x]

end Zook

end Whir
