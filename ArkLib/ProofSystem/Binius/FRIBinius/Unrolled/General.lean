/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao, Alexander Hicks
-/
module

public import ArkLib.ProofSystem.Binius.FRIBinius.Unrolled.Spec
public import ArkLib.OracleReduction.Security.GuardedBridges

/-!
# Unrolled FRI-Binius

The unrolled small-field polynomial commitment of [DP24] runs the ring-switching product
sum-check inside the Binary Basefold sum-check-and-fold loop:

1. the tensor batching head (`TensorPrefix.headVerifier`) checks the carrier message against the
   original claim, samples the batching challenge, and outputs a product claim
   `s₀ = ∑_y A(y) · t'(y)` for the packed polynomial `t'` with the ring-switching multiplier
   `A = TensorPrefix.multiplier`;
2. the Binary Basefold opening of that product claim (`ProductClaim.openingVerifier`) runs the
   sum-check-and-fold loop and the query phase at the same multiplier. Its final check is
   `s_ℓ' = A(r') · c`, where the verifier's value of `A(r')` equals `compute_final_eq_value`
   (`TensorPrefix.multiplier_evaluate_eq_compute_final_eq_value`).

The input relation is the one of the composition with a separate ring-switching sum-check,
`TensorPrefix.relIn (biniusProfile κ L K β) h_l (binaryBasefoldInput …)`: the claimed evaluation of
the source `t` and unique-radius compatibility of its packed polynomial with the first oracle
(`Conformance.mem_relIn_iff`). Perfect completeness uses its `strictView`, which requires the
exact encoding.

## What the security statements assert

* `fullVerifier_rbrKnowledgeSoundness` is `Verifier.rbrKnowledgeSoundness`, with per-challenge
  error `fullError`. Its extractors may be inefficient; since the source type is inhabited, it is
  equivalent to round-by-round soundness of the languages
  (`Verifier.rbrSoundness_iff_rbrKnowledgeSoundness`).
* `fullVerifier_knowledgeSoundness` is terminal knowledge soundness with an unbounded extractor,
  hence equivalent to relation soundness (`Verifier.knowledgeSoundness_iff_relationSoundness`).
* `fullVerifier_soundness` is soundness for the language of the input relation.

Both ordinary theorems use the sum of `fullError`: the batching error plus the Binary Basefold
opening’s challenge-error sum (`fullError_sum`). Their `withBlockSize` corollaries use the
closed-form bound with the folding coefficient `ϑ / (2^ϑ - 1)`. None verifies extraction time.

`L` and `K` have characteristic two. Packing uses a `K`-basis `β` of `L`. Binary Basefold
uses a separate `𝔽₂`-basis `b` of `L` with `b 0 = 1`. For `r = [L : 𝔽₂]` the rate condition
here is `ℓ' + R < r`, where `ℓ'` is the packed arity; Construction 5.1 asks for `r ≥ ℓ + R`
with the source arity `ℓ`.

## Computability

The verifier and reduction are noncomputable because the shared batching head and the Binary
Basefold phases are. Making them executable concerns those phases, not this composition.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Construction 5.1 and §5.2.
-/

@[expose] public section

namespace Binius.FRIBinius.Unrolled

open OracleSpec OracleComp ProtocolSpec Module RingSwitching RingSwitching.Packing
open Binius.BinaryBasefold
open scoped NNReal Binius.FRIBinius

variable (κ : ℕ) {L : Type} [Field L] [Fintype L] [DecidableEq L] [SampleableType L]
variable (K : Type) [Field K] [Algebra K L]
variable (β : Basis (Fin (2 ^ κ)) K L)
variable {𝔽₂ : Type} [Field 𝔽₂] [Fintype 𝔽₂] [Fact (Fintype.card 𝔽₂ = 2)]
  [Algebra 𝔽₂ L] {r : ℕ} [NeZero r] (b : Basis (Fin r) 𝔽₂ L)
variable [DecidableEq 𝔽₂] [Fact (b 0 = 1)]
variable {ℓ ℓ' R ϑ : ℕ} [NeZero ℓ'] [NeZero R] [NeZero ϑ] [Fact (ϑ ∣ ℓ')]
variable (h_rate : ℓ' + R < r) (h_l : ℓ = ℓ' + κ)

/-! ## Protocol definitions -/

noncomputable instance (γ : ℕ) : ∀ i, OracleInterface
    ((pSpec κ K β b (ϑ := ϑ) h_rate γ).Message i) :=
  instOracleInterfaceMessageAppend

noncomputable instance (γ : ℕ) : ∀ i, SampleableType
    ((pSpec κ K β b (ϑ := ϑ) h_rate γ).Challenge i) :=
  instSampleableTypeChallengeAppend

/-- The Binary Basefold opening of the head's product claim at the ring-switching multiplier. -/
noncomputable def tailVerifier (γ : ℕ) :=
  ProductClaim.openingVerifier 𝔽₂ b (TensorPrefix.multiplier (biniusProfile κ L K β) h_l)
    (ProductSumcheck.Statement.claim (m := ℓ')) γ (ϑ := ϑ) (h_rate := h_rate)

/-- The honest Binary Basefold opening of the head's product claim. -/
noncomputable def tailReduction (γ : ℕ) :=
  ProductClaim.openingReduction 𝔽₂ b (TensorPrefix.multiplier (biniusProfile κ L K β) h_l)
    (ProductSumcheck.Statement.claim (m := ℓ')) (Equiv.refl _) γ (ϑ := ϑ)
    (h_rate := h_rate)

/-- The unrolled FRI-Binius verifier: the tensor batching head, then `tailVerifier`. -/
noncomputable def fullVerifier (γ : ℕ) :=
  OracleVerifier.append (Oₛ₃ := fun i : Empty => nomatch i)
    (TensorPrefix.headVerifier (biniusProfile κ L K β) h_l
      (binaryBasefoldInput L b ℓ' R ϑ h_rate))
    (tailVerifier κ K β b (ϑ := ϑ) h_rate h_l γ)

/-- The unrolled FRI-Binius reduction: the honest head, then `tailReduction`. Its verifier is
`fullVerifier` (`fullReduction_verifier`). -/
noncomputable def fullReduction (γ : ℕ) :=
  OracleReduction.append (Oₛ₃ := fun i : Empty => nomatch i)
    (TensorPrefix.headReduction (biniusProfile κ L K β) h_l
      (binaryBasefoldInput L b ℓ' R ϑ h_rate))
    (tailReduction κ K β b (ϑ := ϑ) h_rate h_l γ)

/-- Completeness and soundness concern the same verifier. -/
theorem fullReduction_verifier (γ : ℕ) :
    (fullReduction κ K β b (ϑ := ϑ) h_rate h_l γ).verifier (Oₛₒ := fun i : Empty => nomatch i) =
      fullVerifier κ K β b (ϑ := ϑ) h_rate h_l γ := rfl

/-! ## Security

### The head's product claim -/

omit [DecidableEq 𝔽₂] [Fact (b 0 = 1)] [NeZero R] in
/-- The head's output relation is the product-claim relation of Binary Basefold at the
ring-switching multiplier. -/
theorem headRelOut_eq :
    TensorPrefix.headRelOut (biniusProfile κ L K β) h_l
        (binaryBasefoldInput L b ℓ' R ϑ h_rate) =
      ProductClaim.inputRelation 𝔽₂ b (TensorPrefix.multiplier (biniusProfile κ L K β) h_l)
        (ProductSumcheck.Statement.claim (m := ℓ')) (Equiv.refl _) (ϑ := ϑ)
        (h_rate := h_rate) := by
  ext ⟨⟨s, ost⟩, p⟩
  rw [ProductSumcheck.rel_zero]
  simp only [MvPolynomial.aeval_def]
  rfl

omit [DecidableEq 𝔽₂] [Fact (b 0 = 1)] [NeZero R] in
/-- The head's strict output relation is the strict product-claim relation of Binary Basefold
at the ring-switching multiplier. -/
theorem headRelOut_strictView_eq :
    TensorPrefix.headRelOut (biniusProfile κ L K β) h_l
        (binaryBasefoldInput L b ℓ' R ϑ h_rate).strictView =
      ProductClaim.strictInputRelation 𝔽₂ b
        (TensorPrefix.multiplier (biniusProfile κ L K β) h_l)
        (ProductSumcheck.Statement.claim (m := ℓ')) (Equiv.refl _) (ϑ := ϑ)
        (h_rate := h_rate) := by
  ext ⟨⟨s, ost⟩, p⟩
  rw [ProductSumcheck.rel_zero]
  simp only [MvPolynomial.aeval_def]
  rfl

/-! ### Round-by-round knowledge soundness -/

/-- The Binary Basefold opening is round-by-round knowledge sound from the head's product claim
to acceptance. -/
theorem tailVerifier_rbrKnowledgeSoundness (γ : ℕ) {σ : Type}
    (init : ProbComp σ) (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    ((tailVerifier κ K β b (ϑ := ϑ) h_rate h_l γ).toVerifier
      (Oₛₒ := fun i : Empty => nomatch i)).rbrKnowledgeSoundness init impl
      (TensorPrefix.headRelOut (biniusProfile κ L K β) h_l
        (binaryBasefoldInput L b ℓ' R ϑ h_rate))
      acceptRejectOracleRel (ProductClaim.openingError 𝔽₂ b γ (ϑ := ϑ) (h_rate := h_rate)) :=
  ProductClaim.openingVerifier_rbrKnowledgeSoundness 𝔽₂ b
    (TensorPrefix.multiplier (biniusProfile κ L K β) h_l)
    (ProductSumcheck.Statement.claim (m := ℓ')) (Equiv.refl _) _ γ init impl
    (headRelOut_eq κ K β b h_rate h_l).ge

/-- Round-by-round knowledge soundness of unrolled FRI-Binius, with error `fullError`. -/
theorem fullVerifier_rbrKnowledgeSoundness (γ : ℕ) {σ : Type}
    (init : ProbComp σ) (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    ((fullVerifier κ K β b (ϑ := ϑ) h_rate h_l γ).toVerifier
      (Oₛₒ := fun i : Empty => nomatch i)).rbrKnowledgeSoundness init impl
      (TensorPrefix.relIn (biniusProfile κ L K β) h_l
        (binaryBasefoldInput L b ℓ' R ϑ h_rate))
      acceptRejectOracleRel (fullError κ K β b (ϑ := ϑ) h_rate γ) :=
  OracleVerifier.append_rbrKnowledgeSoundness_of_guarded_first
    (Oₛ₃ := fun i : Empty => nomatch i) _ _
    (TensorPrefix.headGuardedForm (biniusProfile κ L K β) h_l
      (binaryBasefoldInput L b ℓ' R ϑ h_rate))
    (TensorPrefix.headVerifier_rbrKnowledgeSoundness (biniusProfile κ L K β) h_l _
      (binaryBasefold_initialCompatibility_functional L b ℓ' R ϑ h_rate) init impl)
    (tailVerifier_rbrKnowledgeSoundness κ K β b (ϑ := ϑ) h_rate h_l γ init impl)

/-! ### Knowledge soundness and soundness -/

/-- Ordinary knowledge soundness at the sum of the challenge errors. -/
theorem fullVerifier_knowledgeSoundness (γ : ℕ) {σ : Type}
    (init : ProbComp σ) (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    OracleProof.knowledgeSoundness init impl
      (TensorPrefix.relIn (biniusProfile κ L K β) h_l
        (binaryBasefoldInput L b ℓ' R ϑ h_rate))
      (fullVerifier κ K β b (ϑ := ϑ) h_rate h_l γ)
      (∑ j, fullError κ K β b (ϑ := ϑ) h_rate γ j) :=
  Verifier.GuardedForm.knowledgeSoundness_of_rbrKnowledgeSoundness
    (Verifier.GuardedForm.ofEmpty _ (fun _ => (false, fun i : Empty => nomatch i)))
    (fullVerifier_rbrKnowledgeSoundness κ K β b (ϑ := ϑ) h_rate h_l γ init impl)

/-- Soundness for the language of the input relation at the sum of the challenge errors. -/
theorem fullVerifier_soundness (γ : ℕ) {σ : Type}
    (init : ProbComp σ) (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    OracleProof.soundness init impl
      (TensorPrefix.relIn (biniusProfile κ L K β) h_l
        (binaryBasefoldInput L b ℓ' R ϑ h_rate)).language
      (fullVerifier κ K β b (ϑ := ϑ) h_rate h_l γ)
      (∑ j, fullError κ K β b (ϑ := ϑ) h_rate γ j) :=
  Verifier.GuardedForm.soundness_of_rbrSoundness
    (Verifier.GuardedForm.ofEmpty _ (fun _ => (false, fun i => nomatch i)))
    (Verifier.rbrSoundness_of_rbrKnowledgeSoundness
      (fullVerifier_rbrKnowledgeSoundness κ K β b (ϑ := ϑ) h_rate h_l γ init impl))

/-- Knowledge soundness with the error bound retaining the folding block size. -/
theorem fullVerifier_knowledgeSoundness_withBlockSize (γ : ℕ) {σ : Type}
    (init : ProbComp σ) (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    OracleProof.knowledgeSoundness init impl
      (TensorPrefix.relIn (biniusProfile κ L K β) h_l
        (binaryBasefoldInput L b ℓ' R ϑ h_rate))
      (fullVerifier κ K β b (ϑ := ϑ) h_rate h_l γ)
      (concreteErrorWithBlockSize κ (L := L) (ℓ' := ℓ') (R := R) (ϑ := ϑ) γ) :=
  Verifier.knowledgeSoundness_error_mono init impl
    (fullError_sum_le_concreteWithBlockSize κ K β b (ϑ := ϑ) h_rate γ)
    (fullVerifier_knowledgeSoundness κ K β b (ϑ := ϑ) h_rate h_l γ init impl)

/-- Soundness for the language of the input relation with the error bound retaining the folding
block size. -/
theorem fullVerifier_soundness_withBlockSize (γ : ℕ) {σ : Type}
    (init : ProbComp σ) (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    OracleProof.soundness init impl
      (TensorPrefix.relIn (biniusProfile κ L K β) h_l
        (binaryBasefoldInput L b ℓ' R ϑ h_rate)).language
      (fullVerifier κ K β b (ϑ := ϑ) h_rate h_l γ)
      (concreteErrorWithBlockSize κ (L := L) (ℓ' := ℓ') (R := R) (ϑ := ϑ) γ) :=
  Verifier.soundness_error_mono init impl
    (fullError_sum_le_concreteWithBlockSize κ K β b (ϑ := ϑ) h_rate γ)
    (fullVerifier_soundness κ K β b (ϑ := ϑ) h_rate h_l γ init impl)

/-! ### Perfect completeness -/

/-- Perfect completeness of unrolled FRI-Binius for exact packed encodings. -/
theorem fullReduction_perfectCompleteness (γ : ℕ) {σ : Type}
    (init : ProbComp σ) (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    OracleProof.perfectCompleteness
      (oracleProof := fullReduction κ K β b (ϑ := ϑ) h_rate h_l γ)
      (relation := TensorPrefix.relIn (biniusProfile κ L K β) h_l
        (binaryBasefoldInput L b ℓ' R ϑ h_rate).strictView) (init := init) (impl := impl) := by
  have hhead := TensorPrefix.headReduction_perfectCompleteness (biniusProfile κ L K β) h_l
    (binaryBasefoldInput L b ℓ' R ϑ h_rate).strictView init impl
  rw [TensorPrefix.headReduction_strictView_eq] at hhead
  apply OracleReduction.append_perfectCompleteness_of_guarded_verifiers
    (Oₛ₃ := fun i : Empty => nomatch i)
    (TensorPrefix.headReduction (biniusProfile κ L K β) h_l
      (binaryBasefoldInput L b ℓ' R ϑ h_rate))
    (tailReduction κ K β b (ϑ := ϑ) h_rate h_l γ)
    (TensorPrefix.headGuardedForm (biniusProfile κ L K β) h_l
      (binaryBasefoldInput L b ℓ' R ϑ h_rate))
    (Verifier.GuardedForm.ofEmpty _ (fun _ => (false, fun i => nomatch i)))
    (fun _ => Or.inl inferInstance) hhead
  intro s
  exact ProductClaim.openingReduction_perfectCompleteness 𝔽₂ b
    (TensorPrefix.multiplier (biniusProfile κ L K β) h_l)
    (ProductSumcheck.Statement.claim (m := ℓ')) (Equiv.refl _) _ γ (pure s) impl
    (headRelOut_strictView_eq κ K β b h_rate h_l).le

/-- Unrolled FRI-Binius is perfectly complete for exact packed encodings and knowledge sound
at the sum of the challenge errors for unique-radius compatibility. -/
theorem fullReduction_perfectCompleteness_and_knowledgeSoundness (γ : ℕ) {σ : Type}
    (init : ProbComp σ) (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    OracleProof.perfectCompleteness
        (oracleProof := fullReduction κ K β b (ϑ := ϑ) h_rate h_l γ)
        (relation := TensorPrefix.relIn (biniusProfile κ L K β) h_l
          (binaryBasefoldInput L b ℓ' R ϑ h_rate).strictView) (init := init) (impl := impl) ∧
      OracleProof.knowledgeSoundness init impl
        (TensorPrefix.relIn (biniusProfile κ L K β) h_l
          (binaryBasefoldInput L b ℓ' R ϑ h_rate))
        (fullVerifier κ K β b (ϑ := ϑ) h_rate h_l γ)
        (∑ j, fullError κ K β b (ϑ := ϑ) h_rate γ j) :=
  ⟨fullReduction_perfectCompleteness κ K β b (ϑ := ϑ) h_rate h_l γ init impl,
    fullVerifier_knowledgeSoundness κ K β b (ϑ := ϑ) h_rate h_l γ init impl⟩

end Binius.FRIBinius.Unrolled
