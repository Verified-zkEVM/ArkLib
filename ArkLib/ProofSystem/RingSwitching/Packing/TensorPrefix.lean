/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao, Alexander Hicks
-/
module

public import ArkLib.ProofSystem.RingSwitching.Packing.RingSwitch
public import ArkLib.ProofSystem.RingSwitching.Packing.Prelude
public import ArkLib.ProofSystem.RingSwitching.Packing.TensorPrefix.Basic

/-!
# Prefix ring switching through the shared protocol

DP24 packs the leading Boolean variables in the profile basis. The transmitted first message
has the original carrier type `P.A`: its column equivalence decodes the component evaluations.
The sampled batching challenge remains `L^κ`; the shared scalar rounds and matrix terminal
check then reduce to an evaluation of the same committed packed polynomial.

Operational definitions use the equality-fold rule over commutative rings. Collision bounds
use its separately certified strategy and no-zero-divisors hypothesis. Commitment compatibility
is a relation, with no honest coverage assumption in the security theorem. The head collision
law needs only equality of compatible carrier evaluations at the fixed query; full round-by-round
security also uses uniqueness of the packed polynomial through sumcheck.

The layout, the identities between the shared head and the original Construction 3.1 formulas,
and the target-collision bound are in `Packing.TensorPrefix.Basic`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Construction 3.1.
-/

@[expose] public section

noncomputable section
namespace RingSwitching.Packing.TensorPrefix
open Module MvPolynomial ProtocolSpec OracleSpec OracleComp Sumcheck.Structured
  Probability ProbabilityTheory
open scoped NNReal ENNReal

variable {K L : Type} [CommRing K] [CommRing L] [Algebra K L]
  {κ ℓ ℓ' : ℕ} (P : RingSwitchingProfile K L κ) (h_l : ℓ = ℓ' + κ)

section Program
variable [SampleableType L]

variable (a : AbstractOStmtIn L ℓ')

/-- The unchanged carrier/challenge wire followed by the shared scalar rounds. -/
abbrev pSpec := RingSwitch.pSpec (M := P.A) (PackingData.ofBasis P.basis) ℓ'
  (BatchingRule.eqFold L κ)

/-- The verifier is an instance of the shared ring-switching verifier. -/
def verifier := RingSwitch.verifier (PackingData.ofBasis P.basis) ℓ' (layout P h_l)
  (messageEquiv P) (BatchingRule.eqFold L κ) (commitment a)

/-- The prover and verifier are an instance of the shared reduction. -/
def reduction := RingSwitch.reduction (PackingData.ofBasis P.basis) ℓ' (layout P h_l)
  (messageEquiv P) (BatchingRule.eqFold L κ) (commitment a)

/-- Using strict compatibility leaves the verifier unchanged. -/
theorem verifier_strictView_eq : verifier P h_l a.strictView = verifier P h_l a := rfl

/-- Using strict compatibility leaves the prover and verifier unchanged. -/
theorem reduction_strictView_eq : reduction P h_l a.strictView = reduction P h_l a := rfl

/-- Every valid initial claim completes on the same commitment, at every oracle state. -/
theorem perfectCompleteness {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    (reduction P h_l a).perfectCompleteness init impl (relIn P h_l a)
      ((commitment a).evalRelWithContext ((Fin ℓ → L) × (Fin κ → L))) :=
  RingSwitch.perfectCompleteness (PackingData.ofBasis P.basis) ℓ' (layout P h_l)
    (messageEquiv P) (BatchingRule.eqFold L κ) (commitment a) init impl

/-- The original carrier message followed by the batching challenge. -/
abbrev headPSpec := Head.pSpec (M := P.A) (PackingData.ofBasis P.basis) (BatchingRule.eqFold L κ)

/-- The tensor batching head alone: the original carrier message and the batching challenge.
It reduces the original claim to the product claim `headRelOut`, for a backend that runs its own
product sum-check instead of the shared one. -/
def headVerifier := Head.verifier (PackingData.ofBasis P.basis) ℓ' (layout P h_l)
  (messageEquiv P) (BatchingRule.eqFold L κ) (commitment a)

open scoped Classical in
/-- The batching head's guard: the original carrier check, then the product claim. -/
def headGuardedForm : (headVerifier P h_l a).toVerifier.GuardedForm :=
  Head.guardedForm (PackingData.ofBasis P.basis) ℓ' (layout P h_l) (messageEquiv P)
    (BatchingRule.eqFold L κ) (commitment a)

/-- The honest prover and verifier of the tensor batching head. -/
def headReduction := Head.reduction (PackingData.ofBasis P.basis) ℓ' (layout P h_l)
  (messageEquiv P) (BatchingRule.eqFold L κ) (commitment a)

/-- Using strict compatibility leaves the head's prover and verifier unchanged. -/
theorem headReduction_strictView_eq : headReduction P h_l a.strictView = headReduction P h_l a :=
  rfl

/-- The head is perfectly complete from every valid original claim to the product claim. -/
theorem headReduction_perfectCompleteness {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    (headReduction P h_l a).perfectCompleteness init impl (relIn P h_l a) (headRelOut P h_l a) :=
  Head.perfectCompleteness (PackingData.ofBasis P.basis) ℓ' (layout P h_l)
    (messageEquiv P) (BatchingRule.eqFold L κ) (commitment a) init impl

open scoped Classical in
/-- The shared head executes the original carrier check and row target. -/
theorem headVerifier_eq :
    headVerifier P h_l a =
      scalarRoundOracleVerifier (oSpec := []ₒ) (OStmt := (commitment a).OStmt)
        (fun stmt z => performCheckOriginalEvaluation κ L K P ℓ ℓ' h_l stmt.2 stmt.1 z = true)
        (fun stmt z c => (⟨(stmt.1, c), Fin.elim0, compute_s0 κ L K P z c⟩ :
          Head.Output (PackingData.ofBasis P.basis) ℓ' (layout P h_l)
            (BatchingRule.eqFold L κ))) := by
  unfold headVerifier Head.verifier
  congr 1
  · funext stmt z
    exact propext (check_iff P h_l stmt.1 stmt.2 z)
  · funext stmt z c
    change (⟨(stmt.1, c), Fin.elim0, _⟩ : Head.Output
      (PackingData.ofBasis P.basis) ℓ' (layout P h_l) (BatchingRule.eqFold L κ)) = _
    exact congrArg (fun t => (⟨(stmt.1, c), Fin.elim0, t⟩ : Head.Output
      (PackingData.ofBasis P.basis) ℓ' (layout P h_l) (BatchingRule.eqFold L κ)))
      (derivedTarget_messageEquiv_eq_compute_s0 P z c)

end Program

section Security
variable [NoZeroDivisors L] [Fintype L] [SampleableType L] (a : AbstractOStmtIn L ℓ')

/-- The batching loss on the head's one challenge. -/
abbrev headRbrError : (headPSpec P).ChallengeIdx → ℝ≥0 :=
  Head.rbrError (M := P.A) (PackingData.ofBasis P.basis) (BatchingStrategy.eqFold L κ)

/-- The head's challenge-error sum is the batching loss `κ/|L|`. -/
theorem headRbrError_sum : ∑ i, headRbrError P i = (κ : ℝ≥0) / Fintype.card L := by
  change ∑ _i : (headPSpec P).ChallengeIdx, (κ : ℝ≥0) / Fintype.card L = _
  rw [Finset.sum_const, Finset.card_univ, Head.card_challengeIdx, one_smul]

/-- The shared strategy assigns the original batching loss to the carrier wire. -/
abbrev rbrError := RingSwitch.rbrError (M := P.A) (PackingData.ofBasis P.basis) ℓ'
  (BatchingStrategy.eqFold L κ)

/-- The verifier inherits the shared round-by-round security proof. -/
theorem rbrKnowledgeSoundness (h : a.Functional) {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    (verifier P h_l a).toVerifier.rbrKnowledgeSoundness init impl (relIn P h_l a)
      ((commitment a).evalRelWithContext ((Fin ℓ → L) × (Fin κ → L))) (rbrError P) :=
  RingSwitch.rbrKnowledgeSoundness (PackingData.ofBasis P.basis) ℓ' (layout P h_l)
    (messageEquiv P) (BatchingStrategy.eqFold L κ) (commitment a) (commitment_functional a h)
    (fun _ _ h => h) init impl

/-- The tensor batching head is round-by-round knowledge sound from the original claim to the
product claim at the head's extractor and knowledge-state function, with the batching loss
`κ/|L|` on its one challenge. -/
theorem headVerifier_rbrKnowledgeSoundnessWith (h : a.Functional) {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    Verifier.rbrKnowledgeSoundnessWith init impl (relIn P h_l a) (headRelOut P h_l a)
      (headVerifier P h_l a).toVerifier
      (Head.WitMid (PackingData.ofBasis P.basis) ℓ' (layout P h_l))
      (Head.extractor (M := P.A) (PackingData.ofBasis P.basis) ℓ' (layout P h_l)
        (BatchingRule.eqFold L κ) (commitment a))
      (Head.knowledgeStateFunction (PackingData.ofBasis P.basis) ℓ' (layout P h_l)
        (messageEquiv P) (BatchingRule.eqFold L κ) (commitment a) init impl)
      (headRbrError P) :=
  Head.rbrKnowledgeSoundnessWith (PackingData.ofBasis P.basis) ℓ' (layout P h_l)
    (messageEquiv P) (BatchingStrategy.eqFold L κ) (commitment a) (commitment_functional a h)
    (fun _ _ h => h) init impl

/-- The tensor batching head is round-by-round knowledge sound from the original claim to the
product claim, with the batching loss `κ/|L|` on its one challenge. -/
theorem headVerifier_rbrKnowledgeSoundness (h : a.Functional) {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    (headVerifier P h_l a).toVerifier.rbrKnowledgeSoundness init impl (relIn P h_l a)
      (headRelOut P h_l a) (headRbrError P) :=
  (Verifier.rbrKnowledgeSoundness_iff_exists_with init impl _ _ _ _).mpr
    ⟨_, _, _, headVerifier_rbrKnowledgeSoundnessWith P h_l a h init impl⟩

/-- The challenge-index sum is `κ/|L| + 2ℓ'/|L|`. -/
theorem rbrError_sum : ∑ i, rbrError (ℓ' := ℓ') P i =
    (κ : ℝ≥0) / Fintype.card L + (ℓ' : ℝ≥0) * (2 / Fintype.card L) :=
  RingSwitch.rbrError_sum (M := P.A) (PackingData.ofBasis P.basis) ℓ'
    (BatchingStrategy.eqFold L κ)

/-- Prefix packing is complete and round-by-round knowledge sound, with total
challenge error `κ / card L + 2ℓ' / card L`. -/
theorem perfectCompleteness_and_rbrKnowledgeSoundness
    (h : a.Functional) {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    (reduction P h_l a).perfectCompleteness init impl (relIn P h_l a)
        ((commitment a).evalRelWithContext ((Fin ℓ → L) × (Fin κ → L))) ∧
      (verifier P h_l a).toVerifier.rbrKnowledgeSoundness init impl (relIn P h_l a)
        ((commitment a).evalRelWithContext ((Fin ℓ → L) × (Fin κ → L))) (rbrError P) ∧
      (∑ i, rbrError (ℓ' := ℓ') P i) =
        (κ : ℝ≥0) / Fintype.card L + (ℓ' : ℝ≥0) * (2 / Fintype.card L) := by
  have hgeneric := RingSwitch.perfectCompleteness_and_rbrKnowledgeSoundness
      (PackingData.ofBasis P.basis) ℓ' (layout P h_l) (messageEquiv P)
      (BatchingStrategy.eqFold L κ) (commitment a) (commitment_functional a h)
      (fun _ _ h => h) init impl
  exact ⟨hgeneric.1, hgeneric.2.1, hgeneric.2.2⟩

/-- Prefix packing is knowledge sound with error `κ/|L| + 2ℓ'/|L|`. -/
theorem knowledgeSoundness (h : a.Functional) {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    (verifier P h_l a).knowledgeSoundness init impl (relIn P h_l a)
      ((commitment a).evalRelWithContext ((Fin ℓ → L) × (Fin κ → L)))
      ((κ : ℝ≥0) / Fintype.card L + (ℓ' : ℝ≥0) * (2 / Fintype.card L)) :=
  RingSwitch.knowledgeSoundness (PackingData.ofBasis P.basis) ℓ' (layout P h_l)
    (messageEquiv P) (BatchingStrategy.eqFold L κ) (commitment a) (commitment_functional a h)
    (fun _ _ h => h) init impl

/-- Prefix packing is perfectly complete and knowledge sound with error `κ/|L| + 2ℓ'/|L|`. -/
theorem perfectCompleteness_and_knowledgeSoundness
    (h : a.Functional) {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl []ₒ (StateT σ ProbComp)) :
    (reduction P h_l a).perfectCompleteness init impl (relIn P h_l a)
        ((commitment a).evalRelWithContext ((Fin ℓ → L) × (Fin κ → L))) ∧
      (verifier P h_l a).knowledgeSoundness init impl (relIn P h_l a)
        ((commitment a).evalRelWithContext ((Fin ℓ → L) × (Fin κ → L)))
        ((κ : ℝ≥0) / Fintype.card L + (ℓ' : ℝ≥0) * (2 / Fintype.card L)) :=
  ⟨perfectCompleteness P h_l a init impl, knowledgeSoundness P h_l a h init impl⟩

end Security
end RingSwitching.Packing.TensorPrefix
