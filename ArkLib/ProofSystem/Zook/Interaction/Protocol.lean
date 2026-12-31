/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Interaction.Base
public import ArkLib.ProofSystem.Zook.Interaction.Stage

/-! # ZOOK: the protocol

Theorem 10.2 of [CFW26]: `N` stages, each a zero-knowledge sumcheck and a code switch, then the
base case. The codes, their sizes and the sampling domains are families indexed by the stage. The
state of the claim and its linear form are built stage by stage (`zookState`, `zookForm`).

The base case runs on the interleaved code of stage `N`, with its columns as symbols. The paper
takes `K N = 0` there, and gives the last code no mask. Here every code has a mask of length
`p dₘ dₛ`.

## Correspondence with [CFW26]

* `zook`, `zookError`, `zook_rbrSoundness`: Theorem 10.2.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Zook

open Interactive Interactive.Choreo Interaction OracleComp
open PFunctor FreeM
open scoped Interactive.Choreo.ProtocolNotation ENNReal RightActions

section ToBase

variable {R M «Σ» ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»] [DecidableEq «Σ»] [Fintype ι] [Nonempty ι]
  {K ℓ a r dₘ dₛ : ℕ}

/-- The claim on an interleaved code read as a claim on a plain code whose symbols are the
columns. The honest prover's randomness, a mask and the seeds of the rows, becomes the randomness
of the rows. -/
def toBase :
    OracleScript
      (M × St) (interleavedSlot ι «Σ» (K + 0)).bundle
      (M × St) (wordSlot ι (BHypercube K → «Σ»)).bundle
      OracleProtocolSpec.done
      (MaskedWitness R K ℓ a dₘ dₛ r) (FlatWitness R K ℓ a (p dₘ dₛ) r) :=
  protocol
    input x, oracles f, witness wit
    output x, oracles f, witness (wit.1, interpretRandomness wit.2)

omit [DecidableEq M] in
/-- Round-by-round soundness of `toBase`, which has no challenge. -/
theorem toBase_rbrSoundness
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → «Σ»))
    (S : ⟨M{2 ^ K * ℓ + 2 ^ K * a}|(St)) (δ : ℝ) :
    (oracleVerifier (toBase (R := R) (ι := ι) («Σ» := «Σ») (M := M) (St := St) (K := K)
      (ℓ := ℓ) (a := a) (dₘ := dₘ) (dₛ := dₛ) (r := r))).rbrSoundness
      (inputLanguage Enc_C (leftForm S) (rightForm S) δ)
      (relaxedLanguage (Enc_C_flatₗ Enc_C) S δ)
      (fun _ ↦ 0) := by
  refine oracleVerifier_rbrSoundnessUsing_of_badEvents _ _ _ _ _ (fun _ ↦ .done)
    (fun _ _ ↦ trivial) fun x h_x tr _ h_out ↦ h_x ?_
  obtain ⟨⟩ := tr
  rw [inputLanguage_leftForm_rightForm]
  exact h_out

end ToBase

section Protocol

variable {R M St₀ : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  {Ch : Set R} {dₘ dₛ w : ℕ}
  {ι Dood Dze : ℕ → Type} {K ℓ a r rood tood t : ℕ → ℕ}

/-- The state of the claim before stage `i`: the input state, extended by the randomness of the
stages before `i`. -/
def zookState (M St₀ R Ch : Type) (ι Dood Dze : ℕ → Type) (K : ℕ → ℕ) (dₘ : ℕ)
    (t tood : ℕ → ℕ) (w : ℕ) :
    ℕ → Type
  | 0 => St₀
  | i + 1 => StageState M (zookState M St₀ R Ch ι Dood Dze K dₘ t tood w i) R Ch (ι i) (Dood i)
      (Dze i) (K i) dₘ (t i) (tood i) w

/-- The linear form of the claim before stage `i`, on the main and auxiliary blocks together. Each
stage batches the form of the stage before with the out-of-domain rows and the generator form. -/
def zookForm
    (m : Fin dₘ → M)
    (Enc : ∀ i, MessageWithRandomness R (ℓ i) (a i) (p dₘ dₛ) (r i) →ₗ[Rᵐᵒᵖ] (ι i → Fin w → M))
    (h_dim : ∀ i, ℓ i + a i + p dₘ dₛ + r i + rood i =
      2 ^ K (i + 1) * ℓ (i + 1) + 2 ^ K (i + 1) * a (i + 1))
    (zeood : ∀ i, Dood i →
      Matrix (Fin (tood i)) (Fin (ℓ i + a i + p dₘ dₛ + r i + rood i)) M)
    (ze : ∀ i, Dze i → Matrix (Fin (1 + tood i + t i * w)) (Fin 1) R)
    (S₀ : ⟨M{2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0}|(St₀)) :
    (i : ℕ) → ⟨M{2 ^ K i * ℓ i + 2 ^ K i * a i}|(zookState M St₀ R Ch ι Dood Dze K dₘ t tood w i)
  | 0 => S₀
  | i + 1 => castForm (h_dim i).symm
      (switchForm
        (sumcheckForm m (leftForm (zookForm m Enc h_dim zeood ze S₀ i))
          (rightForm (zookForm m Enc h_dim zeood ze S₀ i)))
        (plusEnc (Enc i)) (zeood i) (ze i))

/-- The protocol spec of ZOOK: `N` stages, then the base case. -/
abbrev zookProtocolSpec (R M Ch : Type) (ι Dood Dze : ℕ → Type) (K ℓ a r : ℕ → ℕ)
    (dₘ dₛ w : ℕ) (t tood : ℕ → ℕ) (N : ℕ) : OracleProtocolSpec :=
  repeatProtocolSpec
    (fun i ↦ stageProtocolSpec M (Fin w → M) (ι i) (ι (i + 1)) Ch (Dood i) (Dze i) (K i)
      (K (i + 1)) dₛ (t i) (tood i))
    N
    (baseProtocolSpec R M (BHypercube (K N) → Fin w → M) (ι N) Ch
      (2 ^ K N * ℓ N + 2 ^ K N * a N) (2 ^ K N * (p dₘ dₛ + r N)) (t N))

/-- ZOOK: `N` stages, each a zero-knowledge sumcheck and a code switch, then the base case on the
last interleaved code. -/
def zook
    [SampleableType R]
    (N : ℕ)
    (m : Fin dₘ → M)
    (Enc : ∀ i, MessageWithRandomness R (ℓ i) (a i) (p dₘ dₛ) (r i) →ₗ[Rᵐᵒᵖ] (ι i → Fin w → M))
    (h_dim : ∀ i, ℓ i + a i + p dₘ dₛ + r i + rood i =
      2 ^ K (i + 1) * ℓ (i + 1) + 2 ^ K (i + 1) * a (i + 1))
    (zeood : ∀ i, Dood i →
      Matrix (Fin (tood i)) (Fin (ℓ i + a i + p dₘ dₛ + r i + rood i)) M)
    (ze : ∀ i, Dze i → Matrix (Fin (1 + tood i + t i * w)) (Fin 1) R)
    (S₀ : ⟨M{2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0}|(St₀)) :
    OracleScript
      (M × St₀) (interleavedSlot (ι 0) (Fin w → M) (K 0 + 0)).bundle
      Unit OracleBundle.empty
      (zookProtocolSpec R M Ch ι Dood Dze K ℓ a r dₘ dₛ w t tood N)
      (MaskedWitness R (K 0) (ℓ 0) (a 0) dₘ dₛ (r 0))
      (FlatWitness R (K N) (ℓ N) (a N) (p dₘ dₛ) (r N) ×
        FlatWitness R (K N) (ℓ N) (a N) (p dₘ dₛ) (r N)) :=
  protocol
    input statement
    repeat i < N,
        statement (M × zookState M St₀ R Ch ι Dood Dze K dₘ t tood w i),
        oracles (interleavedSlot (ι i) (Fin w → M) (K i + 0)).bundle,
        witness (MaskedWitness R (K i) (ℓ i) (a i) dₘ dₛ (r i)),
        protocol
          stageProtocolSpec M (Fin w → M) (ι i) (ι (i + 1)) Ch (Dood i) (Dze i) (K i)
            (K (i + 1)) dₛ (t i) (tood i)
      run stage m (leftForm (zookForm m Enc h_dim zeood ze S₀ i))
        (rightForm (zookForm m Enc h_dim zeood ze S₀ i)) (Enc (i + 1)) (h_dim i) (zeood i) (ze i)
    run toBase
    run baseCase (Enc_C_flatₗ (Enc N)) (zookForm m Enc h_dim zeood ze S₀ N)

variable [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)] [∀ i, SampleableType (ι i)]
  [∀ i, SampleableType (Dood i)] [∀ i, SampleableType (Dze i)] [SampleableType Ch]

/-- The challenges of ZOOK are uniform. Instance search finds the evidence from the parts of the
protocol; naming it keeps the evidence small where the protocol is used. -/
instance zookProtocolSpec.hasUniformChallenges (N : ℕ) :
    HasUniformChallenges (zookProtocolSpec R M Ch ι Dood Dze K ℓ a r dₘ dₛ w t tood N) :=
  inferInstance

/-- The errors of ZOOK: those of each stage, then those of the base case. -/
noncomputable def zookError
    (N : ℕ)
    (Enc : ∀ i, MessageWithRandomness R (ℓ i) (a i) (p dₘ dₛ) (r i) →ₗ[Rᵐᵒᵖ] (ι i → Fin w → M))
    (δ : ℕ → ℝ) (εood εzero : ℕ → ℝ≥0∞) :
    ChallengeNode oracleRoles (zookProtocolSpec R M Ch ι Dood Dze K ℓ a r dₘ dₛ w t tood N) →
      ℝ≥0∞ :=
  repeatNodes (M := fun _ ↦ ℝ≥0∞) N _
    (fun i ↦ stageError M (Fin w → M) (ι i) (ι (i + 1)) (Dood i) (Dze i) Ch (Set.range (Enc i))
      (ic (Set.range (Enc (i + 1))) (BHypercube (K (i + 1)))) (K i) dₛ (t i) (tood i)
      (δ i) (δ (i + 1)) (εood i) (εzero i))
    (baseCaseError R M (BHypercube (K N) → Fin w → M) (ι N) Ch
      (Set.range (Enc_C_flatₗ (k := K N) (Enc N)))
      (2 ^ K N * ℓ N + 2 ^ K N * a N) (2 ^ K N * (p dₘ dₛ + r N)) (t N) (δ N))

/-- Round-by-round soundness of ZOOK. For `S₀ = slsla sl slₐ` the input language is
`inputLanguage (Enc 0) sl slₐ (δ 0)`, by `leftForm_slsla` and `rightForm_slsla`. -/
theorem zook_rbrSoundness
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
    (oracleVerifier (zook (Ch := Ch) N m Enc h_dim zeood ze S₀)).rbrSoundness
      (inputLanguage (Enc 0) (leftForm S₀) (rightForm S₀) (δ 0)) Set.univ
      (zookError N Enc δ εood εzero) := by
  have h_tail := rbrSoundnessUsing_bind _ _
    (toBase_rbrSoundness (Enc N) (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ N) (δ N))
    (baseCase_rbrSoundness (Ch := Ch) (t := t N) (Enc_C_flatₗ (Enc N))
      (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ N) (δ N)
      (fun x x' h_eq ↦ Prod.ext (Enc_C_flat_injective (Enc N) (h_inj N le_rfl) h_eq).1
        (Enc_C_flat_injective (Enc N) (h_inj N le_rfl) h_eq).2)
      h_δ_base)
  exact rbrSoundness_repeatUp
    (T := fun i ↦ M × zookState M St₀ R Ch ι Dood Dze K dₘ t tood w i)
    (B := fun i ↦ (interleavedSlot (ι i) (Fin w → M) (K i + 0)).bundle)
    (W := fun i ↦ MaskedWitness R (K i) (ℓ i) (a i) dₘ dₛ (r i))
    (p := fun i ↦ stageProtocolSpec M (Fin w → M) (ι i) (ι (i + 1)) Ch (Dood i) (Dze i) (K i)
      (K (i + 1)) dₛ (t i) (tood i))
    N
    (fun i x ↦ stage m (leftForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i))
      (rightForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i)) (Enc (i + 1))
      (h_dim i) (zeood i) (ze i) x)
    (fun x ↦ (toBase x).bind fun y ↦
      baseCase (Enc_C_flatₗ (Enc N)) (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ N) y)
    (fun i ↦ inputLanguage (Enc i) (leftForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i))
      (rightForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i)) (δ i))
    (fun i ↦ stageError M (Fin w → M) (ι i) (ι (i + 1)) (Dood i) (Dze i) Ch (Set.range (Enc i))
      (ic (Set.range (Enc (i + 1))) (BHypercube (K (i + 1)))) (K i) dₛ (t i) (tood i)
      (δ i) (δ (i + 1)) (εood i) (εzero i))
    (fun i ↦ stage_rbrSoundness h_central (Enc i) (h_inj i i.isLt.le)
      (leftForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i))
      (rightForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i)) m (δ i) (δ (i + 1))
      (h_δ i i.isLt) h_d
      (leftForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i))
      (rightForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i)) (Enc (i + 1))
      (h_inj (i + 1) i.isLt) (h_dim i) (zeood i) (ze i) (εood i) (εzero i) (h_central_ze i i.isLt)
      (h_ood i i.isLt) (h_ze i i.isLt))
    h_tail

end Protocol

end Zook

end
