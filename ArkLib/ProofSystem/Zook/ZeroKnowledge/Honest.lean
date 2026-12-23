/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Interaction.Completeness
public import ArkLib.ProofSystem.Zook.Shared.MaskSumcheck

/-! # ZOOK: the transcript of the honest sumcheck prover

The honest prover of Construction 6.4 of [CFW26], as functions of its state and of the challenges:
the round polynomials (`honestRounds`), the state after the rounds (`foldAll`) and the claim after
the rounds (`finalClaim`). They iterate the functions of the script: `honestRoundPoly` and
`foldWitness`.

## Main statements

* `honestRounds_eq_maskRounds_add`: the round polynomials are those of the mask polynomial plus
  those of the prover with the mask `0`. This is the decomposition `τ = π_γ(σ) + u` in the proof
  of Lemma 6.5 of [CFW26].
* `roundRelation_honestRounds`: from a state that satisfies the round relation, the round
  polynomials are consistent with the claim, and the state after the rounds satisfies the round
  relation with the claim after the rounds.

## Correspondence with [CFW26]

* `honestRounds_eq_maskRounds_add`: the decomposition `τ = π_γ(σ) + u` in the proof of Lemma 6.5.
* `roundRelation_honestRounds`: the completeness paragraph of Construction 6.4.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open scoped RightActions

section Zero

variable {R M : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] {k dₘ dₛ d : ℕ}

omit [AddCommGroup M] [Module Rᵐᵒᵖ M] in
/-- Fixing a variable of the mask `0` gives the mask `0`. -/
theorem maskFix_zero (x : R) : maskFix (0 : Mask R (k + 1) dₘ dₛ) x = 0 := by
  funext i ue
  simp [maskFix]

/-- The mask `0` has the columns `0`. -/
theorem maskCols_zero (m : Fin dₘ → M) : maskCols m (0 : Mask R k dₘ (d + 2)) = 0 := by
  funext e i
  simp [maskCols]

/-- The round polynomial of the columns `0` is `0`. -/
theorem maskRoundPoly_zero (g : Fin d → R) :
    maskRoundPoly k (0 : Fin (d + 1) → Fin (k + 2) → M) g = 0 := by
  have h := maskRoundPoly_add (0 : Fin (d + 1) → Fin (k + 2) → M) 0 g
  rw [add_zero] at h
  exact left_eq_add.mp h

end Zero

section Challenges

variable {R : Type} {Ch : Set R} {K : ℕ}

theorem coe_snoc_challenge {j : ℕ} (γ : Fin j → Ch) (g : Ch) :
    (fun i ↦ ((Fin.snoc γ g : Fin (j + 1) → Ch) i : R)) = Fin.snoc (fun i ↦ (γ i : R)) (g : R) := by
  funext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp

theorem append_snoc_tail {j n : ℕ} (γ' : Fin j → Ch) (γ : Fin (n + 1) → Ch)
    (h : K = j + (n + 1)) (h' : K = j + 1 + n) :
    (fun i ↦ Fin.append (Fin.snoc γ' (γ 0) : Fin (j + 1) → Ch) (Fin.tail γ) (Fin.cast h' i)) =
      fun i ↦ Fin.append γ' γ (Fin.cast h i) := by
  rw [append_snoc_eq γ' (γ 0) (Fin.tail γ) (by omega), Fin.cons_self_tail]
  rfl

theorem append_elim0_cast (γ : Fin K → Ch) :
    (fun i ↦ Fin.append (Fin.elim0 : Fin 0 → Ch) γ (Fin.cast (Nat.zero_add K).symm i)) = γ := by
  funext i
  rw [show Fin.cast (Nat.zero_add K).symm i = Fin.natAdd 0 i from Fin.ext (by simp),
    Fin.append_right]

end Challenges

variable {R M «Σ» ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»] {K ℓ a dₘ dₛ d r : ℕ} {Ch : Set R}

/-- The honest round polynomials of the `n` rounds that remain, from the prover's state `w` after
the challenges `γ'`. -/
def honestRounds (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (st : St)
    (ε : Ch) : (n : ℕ) → {j : ℕ} → (Fin j → Ch) → FoldedWitness R ℓ a dₘ dₛ r → (Fin n → Ch) →
      Fin n → UniPoly M dₛ
  | 0, _, _, _, _ => Fin.elim0
  | n + 1, _, γ', w, γ => Fin.cons (honestRoundPoly m sl slₐ st (ε : R) (fun i ↦ (γ' i : R)) w)
      (honestRounds m sl slₐ st ε n (Fin.snoc γ' (γ 0)) (foldWitness (γ 0 : R) w) (Fin.tail γ))

/-- The prover's state after the challenges `γ`. -/
def foldAll : (n : ℕ) → FoldedWitness R ℓ a dₘ dₛ r → (Fin n → Ch) → FoldedWitness R ℓ a dₘ dₛ r
  | 0, w, _ => w
  | n + 1, w, γ => foldAll n (foldWitness (γ 0 : R) w) (Fin.tail γ)

/-- The claim after `n` rounds: the value of the last round polynomial at its challenge, or the
claim `μ` if there is no round. -/
def finalClaim {D : ℕ} : (n : ℕ) → M → (Fin n → R) → (Fin n → UniPoly M D) → M
  | 0, μ, _, _ => μ
  | n + 1, _, γ, h => finalClaim n (UniPoly.eval (h 0) (γ 0)) (Fin.tail γ) (Fin.tail h)

/-- **The honest round polynomials are those of the mask polynomial plus those of the mask `0`.**
The seeds do not matter. -/
theorem honestRounds_eq_maskRounds_add {r' : ℕ} (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St))
    (slₐ : ⟨M{2 ^ K * a}|(St)) (st : St) (ε : Ch) :
    ∀ (n j : ℕ) (_ : K = j + n) (γ' : Fin j → Ch) (f : Fin (2 ^ n * ℓ + 2 ^ n * a) → R)
      (σ : Mask R n dₘ (d + 2)) (seed : Rows R n r) (seed' : Rows R n r') (γ : Fin n → Ch),
      honestRounds m sl slₐ st ε n γ' (⟨n, f, σ, seed⟩ : FoldedWitness R ℓ a dₘ (d + 2) r) γ =
        maskRounds n (maskCols m σ) (roundWeights fun i ↦ (γ' i : R)) (fun i ↦ (γ i : R)) +
          honestRounds m sl slₐ st ε n γ' (⟨n, f, 0, seed'⟩ : FoldedWitness R ℓ a dₘ (d + 2) r') γ
  | 0, _, _, _, _, _, _, _, _ => funext fun i ↦ i.elim0
  | n + 1, j, h, γ', f, σ, seed, seed', γ => by
    have h_head (r₀ : ℕ) (σ' : Mask R (n + 1) dₘ (d + 2)) (sd : Rows R (n + 1) r₀) :
        honestRoundPoly m sl slₐ st (ε : R) (fun i ↦ (γ' i : R))
          (⟨n + 1, f, σ', sd⟩ : FoldedWitness R ℓ a dₘ (d + 2) r₀) =
        maskRoundPoly n (maskCols m σ') (roundWeights fun i ↦ (γ' i : R)) +
          claimStepPoly (two_pow_split h ℓ) (two_pow_split h a) sl slₐ st (ε : R)
            (fun i ↦ (γ' i : R)) f := by
      simp [honestRoundPoly, honestStepPoly, maskStepPoly, h]
    have h_tail := honestRounds_eq_maskRounds_add m sl slₐ st ε n (j + 1) (by omega)
      (Fin.snoc γ' (γ 0)) (foldMsg f (γ 0 : R)) (maskFix σ (γ 0 : R)) (foldRows seed (γ 0 : R))
      (foldRows seed' (γ 0 : R)) (Fin.tail γ)
    rw [coe_snoc_challenge, roundWeights_snoc, maskCols_maskFix] at h_tail
    have h_fold (r₀ : ℕ) (σ' : Mask R (n + 1) dₘ (d + 2)) (sd : Rows R (n + 1) r₀) :
        foldWitness (γ 0 : R) (⟨n + 1, f, σ', sd⟩ : FoldedWitness R ℓ a dₘ (d + 2) r₀) =
          ⟨n, foldMsg f (γ 0 : R), maskFix σ' (γ 0 : R), foldRows sd (γ 0 : R)⟩ :=
      rfl
    rw [honestRounds, honestRounds, maskRounds, ← cons_add_cons, h_fold, h_fold, maskFix_zero,
      h_tail, h_head r σ seed, h_head r' 0 seed', maskCols_zero, maskRoundPoly_zero, zero_add]
    rfl

/-- **The honest transcript.** From a state that satisfies the round relation after `j` rounds, the
round polynomials of the `n` rounds that remain are consistent with the claim, and the state after
them satisfies the round relation with the claim after them. -/
theorem roundRelation_honestRounds
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c) (h_d : 3 ≤ dₛ)
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → «Σ»))
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M) (st : St) (ε : Ch)
    (y : (interleavedSlot ι «Σ» (K + 0)).bundle.Data) :
    ∀ (n j : ℕ) (h : K = j + n) (γ' : Fin j → Ch) (w : FoldedWitness R ℓ a dₘ dₛ r) (μ : M)
      (γ : Fin n → Ch), ((((μ, st, ε), γ'), y), w) ∈ roundRelation Enc_C sl slₐ m j →
      Consistent n (fun i ↦ (γ i : R)) μ (honestRounds m sl slₐ st ε n γ' w γ) ∧
        ((((finalClaim n μ (fun i ↦ (γ i : R)) (honestRounds m sl slₐ st ε n γ' w γ), st, ε),
          fun i ↦ Fin.append γ' γ (Fin.cast h i)), y), foldAll n w γ) ∈
          roundRelation Enc_C sl slₐ m K
  | 0, j, h, γ', w, μ, γ, h_w => by
    obtain rfl : j = K := by omega
    have h_pre : (fun i ↦ Fin.append γ' γ (Fin.cast h i)) = γ' := by
      funext i
      exact Fin.append_left γ' γ i
    refine ⟨trivial, ?_⟩
    rw [h_pre]
    exact h_w
  | n + 1, j, h, γ', w, μ, γ, h_w => by
    have h' : K = j + 1 + n := by omega
    obtain ⟨h_sum, h_next⟩ :=
      roundRelation_succ h_central h_d Enc_C sl slₐ m j (by omega) μ st ε γ' y w h_w (γ 0)
    obtain ⟨h_cons, h_fin⟩ := roundRelation_honestRounds h_central h_d Enc_C sl slₐ m st ε y n
      (j + 1) h' (Fin.snoc γ' (γ 0)) (foldWitness (γ 0 : R) w) _ (Fin.tail γ) h_next
    refine ⟨⟨h_sum, h_cons⟩, ?_⟩
    rw [← append_snoc_tail γ' γ h h']
    exact h_fin

end Zook

end Whir
