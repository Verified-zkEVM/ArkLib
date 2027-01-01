/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao, Alexander Hicks
-/
module

public import ArkLib.ProofSystem.RingSwitching.Packing.Head.Basic
public import ArkLib.ProofSystem.RingSwitching.Packing.Compatibility
public import ArkLib.ProofSystem.RingSwitching.Packing.BatchingAlgebra
public import ArkLib.ProofSystem.RingSwitching.Packing.FinalAlgebra

/-!
# Prefix packing: layout, identities and the target-collision bound

DP24 Construction 3.1 packs the leading `κ` Boolean variables of a multilinear polynomial over
`K` in the basis of `L / K`. This file states the prefix layout as an instance of the shared
ring-switching head (`Packing.Head.Basic`) and proves that the head's check, batching target,
honest message, extracted witness and terminal multiplier are the original Construction 3.1
formulas.

## Main definitions

* `RingSwitching.Packing.TensorPrefix.layout`: the prefix layout, with the original source
  dimension and evaluation query.
* `RingSwitching.Packing.TensorPrefix.messageEquiv`: the column coordinates of the original
  carrier `P.A`.
* `RingSwitching.Packing.TensorPrefix.commitment`: compatibility with the original packed-polynomial
  oracle statement.
* `RingSwitching.Packing.TensorPrefix.multiplier`: the public multiplier of the batched product
  claim.

## Main statements

* `RingSwitching.Packing.TensorPrefix.check_iff`: the head's check on the decoded carrier is the
  original check `performCheckOriginalEvaluation`.
* `RingSwitching.Packing.TensorPrefix.derivedTarget_messageEquiv_eq_compute_s0`: the batching
  target is the original row-coordinate target `compute_s0`.
* `RingSwitching.Packing.TensorPrefix.messageEquiv_symm_partials_eq_embedded_MLP_eval`: the honest
  message is the original embedded carrier evaluation.
* `RingSwitching.Packing.TensorPrefix.multiplier_evaluate_eq_compute_final_eq_value`: the terminal
  multiplier evaluates to the original `compute_final_eq_value`.
* `RingSwitching.Packing.TensorPrefix.pr_exists_target_collision_le_of_embedded_eval_eq`: an
  incorrect carrier has the batching target of the correct one with probability at most `κ/|L|`.

## Implementation notes

The prefix ring-switching protocol and its security theorems are in `Packing.TensorPrefix`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Construction 3.1.
-/

@[expose] public section

noncomputable section
namespace RingSwitching.Packing.TensorPrefix
open Module MvPolynomial Sumcheck.Structured Probability ProbabilityTheory
open scoped NNReal ENNReal

variable {K L : Type} [CommRing K] [CommRing L] [Algebra K L]
  {κ ℓ ℓ' : ℕ} (P : RingSwitchingProfile K L κ) (h_l : ℓ = ℓ' + κ)

/-- Prefix packing with the original source dimension and evaluation query. -/
def layout : ClaimLayout (PackingData.ofBasis P.basis) ℓ' where
  Source := MultilinearPoly K ℓ
  Query := Fin ℓ → L
  components := (sourceDimensionEquiv h_l).trans (splitFirstEquiv κ ℓ')
  point := getEvaluationPointSuffix κ L ℓ ℓ' h_l
  weight r v := eqTilde (v : Fin κ → L) (fun i => r ⟨i.val, by omega⟩)
  eval r t := aeval r t.val
  reconstruct q p := aeval_eq_sum_splitFirst h_l p q

/-- Compatibility with the original packed-polynomial oracle statement. -/
abbrev commitment (a : AbstractOStmtIn L ℓ') : PackedCommitment L ℓ' :=
  a.toPackedCommitment

/-- Functional oracle compatibility is exactly the shared binding assumption. -/
theorem commitment_functional (a : AbstractOStmtIn L ℓ') (h : a.Functional) :
    (commitment a).Functional := fun h₁ h₂ => h _ _ _ h₁ h₂

/-- The original carrier is encoded by its column coordinates. -/
def messageEquiv : P.A ≃ ((Fin κ → Fin 2) → L) := P.columnEquiv.toEquiv

/-- The scalar relation on the original query and source polynomial. -/
abbrev relIn (a : AbstractOStmtIn L ℓ') :=
  Head.relIn (PackingData.ofBasis P.basis) ℓ' (layout P h_l) (commitment a)

section Program
variable [SampleableType L]

/-- The public multiplier of the batched product claim. Its evaluator computes
`compute_final_eq_value` (`multiplier_evaluate_eq_compute_final_eq_value`). -/
abbrev multiplier :=
  Head.multiplier (PackingData.ofBasis P.basis) ℓ' (layout P h_l) (BatchingRule.eqFold L κ)

/-- The batching head's output relation: the product claim for the committed packed polynomial
with `multiplier`. -/
abbrev headRelOut (a : AbstractOStmtIn L ℓ') :=
  Head.relOut (PackingData.ofBasis P.basis) ℓ' (layout P h_l) (BatchingRule.eqFold L κ)
    (commitment a)

omit [SampleableType L] in
/-- The head verifier decodes the original carrier before the original scalar check. -/
theorem check_iff [DecidableEq L] (r : Fin ℓ → L) (s : L) (z : P.A) :
    Head.check (PackingData.ofBasis P.basis) ℓ' (layout P h_l) (r, s)
        (messageEquiv P z) ↔
      performCheckOriginalEvaluation κ L K P ℓ ℓ' h_l s r z = true := by
  unfold performCheckOriginalEvaluation
  rw [decide_eq_true_iff, eqWeightedCoordSum_eq_sum]
  rfl

/-- The shared batching target is the original row-coordinate target. -/
theorem derivedTarget_messageEquiv_eq_compute_s0 (z : P.A) (c : Fin κ → L) :
    (PackingData.ofBasis P.basis).derivedTarget (messageEquiv P z)
        ((BatchingRule.eqFold L κ).weight c) = compute_s0 κ L K P z c := by
  change (PackingData.ofBasis P.basis).derivedTarget (P.decomposeColumns z)
    (fun u => eqTilde (u : Fin κ → L) c) = _
  rw [compute_s0_eq_sum, PackingData.derivedTarget, P.transpose_decomposeColumns]
  rfl

omit [SampleableType L] in
/-- The shared packed witness is the original basis packing of the Boolean table. -/
theorem packedMLE_components_eq_packMLE (t : MultilinearPoly K ℓ) :
    (PackingData.ofBasis P.basis).packedMLE ((layout P h_l).components t) =
      packMLE κ L K ℓ ℓ' h_l P.basis t :=
  (packMLE_eq_packedMLE h_l P.basis t).symm

omit [SampleableType L] in
/-- The transmitted honest message equals the original embedded carrier evaluation. -/
theorem messageEquiv_symm_partials_eq_embedded_MLP_eval (r : Fin ℓ → L) (t : MultilinearPoly K ℓ) :
    (messageEquiv P).symm
        (Head.partials (PackingData.ofBasis P.basis) ℓ' (layout P h_l) r t) =
      embedded_MLP_eval κ L K P ℓ ℓ' h_l
        (packMLE κ L K ℓ ℓ' h_l P.basis t) r := by
  apply (messageEquiv P).injective
  rw [Equiv.apply_symm_apply]
  funext i
  change aeval (getEvaluationPointSuffix κ L ℓ ℓ' h_l r)
      ((layout P h_l).components t i).val = P.decomposeColumns
      (embedded_MLP_eval κ L K P ℓ ℓ' h_l (packMLE κ L K ℓ ℓ' h_l P.basis t) r) i
  rw [columns_embedded_MLP_eval, ← packedMLE_components_eq_packMLE,
    (PackingData.ofBasis P.basis).unpack_packedMLE]

omit [SampleableType L] in
/-- The shared extractor recovers the original source by basis-coordinate unpacking. -/
theorem components_symm_unpack_eq_unpackMLE (p : MultilinearPoly L ℓ') :
    (layout P h_l).components.symm ((PackingData.ofBasis P.basis).unpack p) =
      unpackMLE κ L K ℓ ℓ' h_l P.basis p := by
  apply (sourceDimensionEquiv h_l).injective
  change (sourceDimensionEquiv h_l)
    ((sourceDimensionEquiv h_l).symm
      (joinFirst κ ℓ' ((PackingData.ofBasis P.basis).unpack p))) = _
  rw [Equiv.apply_symm_apply]
  exact (unpackMLE_eq_joinFirst h_l P.basis p).symm

/-- The matrix terminal evaluates the original public equality multiplier. -/
theorem multiplier_evaluate_eq_compute_final_eq_value (r : Fin ℓ → L) (c : Fin κ → L) (r' : Fin
    ℓ' → L) :
    (multiplier P h_l).evaluate (r, c) r' = compute_final_eq_value κ L K P ℓ ℓ' h_l r r' c := by
  rw [(Head.multiplier (PackingData.ofBasis P.basis) ℓ' (layout P h_l)
    (BatchingRule.eqFold L κ)).evaluate_eq]
  rw [compute_final_eq_value_eq_eval, compute_A_MLE_eq_multiplier]
  rfl

end Program

section Security
variable [NoZeroDivisors L] [Fintype L] [SampleableType L] (a : AbstractOStmtIn L ℓ')

/-- If compatible packed polynomials have the same carrier evaluation at the fixed query,
an incorrect carrier has the same batching target with probability at most `κ/|L|`. -/
theorem pr_exists_target_collision_le_of_embedded_eval_eq
    (r : Fin ℓ → L) (ost : ∀ j, a.OStmtIn j) (z : P.A)
    (hbind : ∀ p p', a.initialCompatibility (p, ost) →
      a.initialCompatibility (p', ost) →
      embedded_MLP_eval κ L K P ℓ ℓ' h_l p r =
        embedded_MLP_eval κ L K P ℓ ℓ' h_l p' r) :
    Pr{let c ← $ᵗ (Fin κ → L)}[∃ p,
      a.initialCompatibility (p, ost) ∧ embedded_MLP_eval κ L K P ℓ ℓ' h_l p r ≠ z ∧
        compute_s0 κ L K P z c =
          compute_s0 κ L K P (embedded_MLP_eval κ L K P ℓ ℓ' h_l p r) c] ≤
      (((κ : ℝ≥0) / Fintype.card L : ℝ≥0) : ℝ≥0∞) := by
  let data := PackingData.ofBasis P.basis
  have hpartials : ∀ p p' : MultilinearPoly L ℓ',
      (commitment a).commitsTo ost p → (commitment a).commitsTo ost p' → ∀ i,
        aeval ((layout P h_l).point r) (data.unpack p i).val =
          aeval ((layout P h_l).point r) (data.unpack p' i).val := by
    intro p p' hp hp' i
    exact (columns_embedded_MLP_eval P h_l p r i).symm.trans
      ((congrArg (fun t => P.decomposeColumns t i) (hbind p p' hp hp')).trans
        (columns_embedded_MLP_eval P h_l p' r i))
  refine (prEvent_mono _ _ _ fun c h => ?_).trans
    (Head.pr_exists_derivedTarget_le_of_partials_eq data ℓ' (layout P h_l)
      (BatchingStrategy.eqFold L κ) (commitment a) (fun _ _ h => h) r ost
      (messageEquiv P z) hpartials)
  obtain ⟨p, hp, hwrong, heq⟩ := h
  refine ⟨p, hp, ?_, ?_⟩
  · intro hopen
    apply hwrong
    apply P.columnEquiv.injective
    funext i
    exact (columns_embedded_MLP_eval P h_l p r i).trans (hopen i).symm
  · change (data.derivedTarget (messageEquiv P z) ((BatchingRule.eqFold L κ).weight c), p) ∈ _
    rw [derivedTarget_messageEquiv_eq_compute_s0 P z c, heq, ←
      derivedTarget_messageEquiv_eq_compute_s0 P (embedded_MLP_eval κ L K P ℓ ℓ' h_l p r) c]
    exact data.sumcheckClaimRel_derivedTarget_of_openingClaimRel
      ((BatchingRule.eqFold L κ).weight c) ((layout P h_l).point r)
      (messageEquiv P (embedded_MLP_eval κ L K P ℓ ℓ' h_l p r)) p
      (columns_embedded_MLP_eval P h_l p r)

end Security

end RingSwitching.Packing.TensorPrefix
