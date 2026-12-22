/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Batched.Head
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.FinalQuery
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Proofs.SumcheckState

/-!
# Sumcheck transitions of the batched Binius64 suffix

The optional mask challenge fixes the target and the witness table before the first
sumcheck message. Subsequent field draws each have the compressed sumcheck error.

## Main definitions

* `partialSumcheckState`

## Main statements

* `partialSumcheckState_empty_iff_suffixClaimHolds`
* `partialSumcheckState_iff_completed_of_full`
* `partialSumcheckState_push_round_back`
* `prob_partialSumcheckState_push_challenge_le`
* `prob_partialSumcheckState_joint_transition_le`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Batched

open Batched MvPolynomial OracleComp OracleSpec
open AdditiveFri.Batch (Config)
open scoped BigOperators ENNReal NNReal Binius.Binius64

variable {config : Config}

/-- The running sumcheck claim is the witness residual, and any pending message
is the honest compressed polynomial for that residual. -/
def partialSumcheckState (stmt : SuffixStatement Ghash config)
    (rounds : Array (CompressedSumcheck.RoundMessage Ghash)) (challenges : Array Ghash)
    (witness : RoundWitness Ghash config) : Prop :=
  let gamma := stmt.mask.map Prod.snd
  let a := multiplierTable config (combinedTransparents stmt.relation)
  let p := witnessTable config (prepareRoundOracles witness stmt.relation) gamma
  ∃ target, openingTarget stmt.relation.claim gamma (stmt.mask.map Prod.fst) = some target ∧
    CompressedSumcheck.finalClaim target (rounds.toList.zip challenges.toList) =
      hypercubeSum (sumcheckChallengeCount config) (MLE a * MLE p) challenges.size
        (fun j => challenges.getD j.val 0) ∧
    ∀ (h : challenges.size < sumcheckChallengeCount config) (msg : CompressedSumcheck.RoundMessage
      Ghash),
      rounds[challenges.size]? = some msg →
        msg = CompressedSumcheck.honestMessage ⟨challenges.size, h⟩ a p
          (fun j => challenges.getD j.val 0)

/-- At the empty suffix, the residual is the effective Boolean product sum. -/
theorem partialSumcheckState_empty_iff_suffixClaimHolds (stmt : SuffixStatement Ghash config)
    (witness : RoundWitness Ghash config) :
    partialSumcheckState stmt #[] #[] witness ↔ suffixClaimHolds stmt witness := by
  simp only [partialSumcheckState, suffixClaimHolds, Array.size_empty,
    List.zip_nil_left, CompressedSumcheck.finalClaim, List.foldl_nil, Array.getElem?_empty,
    reduceCtorEq, IsEmpty.forall_iff, implies_true, and_true]
  have hEmpty : (fun j : Fin 0 => (#[] : Array Ghash).getD j.val 0) = Fin.elim0 :=
    funext fun j => j.elim0
  rw [hEmpty, hypercubeSum_zero]
  simp only [eval_mul, MLE_eval_zeroOne, mul_comm, exists_eq_right]

/-- Once all messages and challenges are present, this is the completed residual
condition used by the final query verifier. -/
theorem partialSumcheckState_iff_completed_of_full (stmt : SuffixStatement Ghash config)
    (rounds : Array (CompressedSumcheck.RoundMessage Ghash)) (challenges : Array Ghash)
    (witness : RoundWitness Ghash config) (hRounds : rounds.size = challenges.size)
    (hCount : challenges.size = sumcheckChallengeCount config) :
    partialSumcheckState stmt rounds challenges witness ↔
      completedSumcheckState config stmt.relation (stmt.mask.map Prod.snd)
        (stmt.mask.map Prod.fst) rounds challenges witness := by
  let a := multiplierTable config (combinedTransparents stmt.relation)
  let p := witnessTable config (prepareRoundOracles witness stmt.relation) (stmt.mask.map Prod.snd)
  have hResidual := congrArg (fun k => hypercubeSum (sumcheckChallengeCount config)
    (MLE a * MLE p) k (fun j => challenges.getD j.val 0)) hCount
  have hPoint (j : Fin (sumcheckChallengeCount config)) :
      challenges.getD j.val 0 = challenges[j.val]?.getD 0 := Array.getD_eq_getD_getElem?
  have hEval : hypercubeSum (sumcheckChallengeCount config) (MLE a * MLE p) challenges.size
      (fun j => challenges.getD j.val 0) =
      hypercubeSum (sumcheckChallengeCount config) (MLE a * MLE p)
        (sumcheckChallengeCount config) (fun j => challenges[j.val]?.getD 0) := by
    exact hResidual.trans (congrArg _ (funext hPoint))
  unfold partialSumcheckState completedSumcheckState
  simp only [Opening.roundTarget, hRounds, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    hCount, lt_self_iff_false, IsEmpty.forall_iff, and_true]
  change (∃ target, _ ∧ CompressedSumcheck.finalClaim target _ = _) ↔
    ∃ target, _ ∧ some (CompressedSumcheck.finalClaim target _) = some _
  simp only [Option.some.injEq]
  exact exists_congr fun target => and_congr_right fun _ => by
    rw [show hypercubeSum (sumcheckChallengeCount config) (MLE a * MLE p) challenges.size
      (fun j => challenges.getD j.val 0) = _ from hEval]

private theorem zip_push_round {F : Type} (rounds : Array (CompressedSumcheck.RoundMessage F))
    (challenges : Array F) (msg : CompressedSumcheck.RoundMessage F) (hSize : rounds.size =
      challenges.size) :
    (rounds.push msg).toList.zip challenges.toList = rounds.toList.zip challenges.toList := by
  calc
    _ = (rounds.toList ++ [msg]).zip (challenges.toList ++ []) := by simp
    _ = _ := by rw [List.zip_append (by simpa using hSize)]; simp

/-- A prover message adds the pending-polynomial condition. It cannot repair a
false previous residual, because it has not been evaluated at a challenge yet. -/
theorem partialSumcheckState_push_round_back (stmt : SuffixStatement Ghash config)
    (rounds : Array (CompressedSumcheck.RoundMessage Ghash)) (challenges : Array Ghash)
    (msg : CompressedSumcheck.RoundMessage Ghash) (witness : RoundWitness Ghash config)
    (hRounds : rounds.size = challenges.size)
    (hAfter : partialSumcheckState stmt (rounds.push msg) challenges witness) :
    partialSumcheckState stmt rounds challenges witness := by
  obtain ⟨target, hTarget, hResidual, _⟩ := hAfter
  rw [zip_push_round rounds challenges msg hRounds] at hResidual
  refine ⟨target, hTarget, hResidual, fun _ _ hPending => ?_⟩
  rw [getElem?_neg rounds challenges.size (by omega)] at hPending
  contradiction

/-- At a field node with one pending message, a false partial sumcheck state can
become true with probability at most `2 / |GHASH|`. Compatibility is with the
original input oracles and must identify at most one witness. -/
theorem prob_partialSumcheckState_push_challenge_le (sample : SampleableType Ghash)
    (stmt : SuffixStatement Ghash config)
    (rounds : Array (CompressedSumcheck.RoundMessage Ghash)) (challenges : Array Ghash)
    (hRounds : rounds.size = challenges.size + 1)
    (hCount : challenges.size < sumcheckChallengeCount config)
    (compatible : RoundWitness Ghash config → Prop)
    (unique : ∀ ⦃w w'⦄, compatible w → compatible w' → w = w') :
    Pr{let c ← @uniformSample Ghash sample}[∃ w, compatible w ∧
      ¬ partialSumcheckState stmt rounds challenges w ∧
      partialSumcheckState stmt rounds (challenges.push c) w] ≤
        (((2 : ℝ≥0) / Fintype.card Ghash : ℝ≥0) : ℝ≥0∞) := by
  let : SampleableType Ghash := sample
  cases hTarget : openingTarget stmt.relation.claim (stmt.mask.map Prod.snd)
    (stmt.mask.map Prod.fst) with
  | none =>
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ ?_) zero_le
    rintro c ⟨w, _, _, target, hSome, _⟩
    rw [hTarget] at hSome
    contradiction
  | some target =>
    obtain ⟨rounds, msg, rfl⟩ := Array.exists_push_of_size_eq_add_one hRounds
    have hLength : rounds.size = challenges.size := by simpa using hRounds
    let i : Fin (sumcheckChallengeCount config) := ⟨challenges.size, hCount⟩
    let a := multiplierTable config (combinedTransparents stmt.relation)
    let tableOf := fun w : RoundWitness Ghash config =>
      witnessTable config (prepareRoundOracles w stmt.relation) (stmt.mask.map Prod.snd)
    let compatibleTable := fun p => ∃ w, compatible w ∧ tableOf w = p
    have hUnique : ∀ ⦃p p'⦄, compatibleTable p → compatibleTable p' → p = p' := by
      rintro p p' ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩
      rw [unique hw hw']
    refine (prEvent_mono _ _ _ ?_).trans
      (Opening.prob_roundTarget_push_eq_residual_le i a target rounds challenges msg hLength rfl
        compatibleTable hUnique)
    rintro c ⟨w, hCompatible, hBefore, hAfter⟩
    refine ⟨tableOf w, ⟨w, hCompatible, rfl⟩, ?_, ?_⟩
    · rintro ⟨hResidual, hMessage⟩
      apply hBefore
      refine ⟨target, hTarget, ?_, fun _ received hReceived => ?_⟩
      · rwa [zip_push_round rounds challenges msg hLength]
      · have hRead : (rounds.push msg)[challenges.size]? = some msg := by
          rw [← hLength]
          simp
        exact (Option.some.inj (hReceived.symm.trans hRead)).trans hMessage
    · obtain ⟨afterTarget, hAfterTarget, hResidual, _⟩ := hAfter
      rw [hTarget, Option.some.injEq] at hAfterTarget
      subst afterTarget
      have hSize : (rounds.push msg).size = (challenges.push c).size := by simp [hLength]
      rw [Opening.roundTarget, hSize]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      change some (CompressedSumcheck.finalClaim target ((rounds.push msg).toList.zip
        (challenges.push c).toList)) = _
      rw [hResidual]
      apply congrArg some
      refine (congrArg (fun k => hypercubeSum (sumcheckChallengeCount config)
        (MLE a * MLE (tableOf w)) k (fun j => (challenges.push c).getD j.val 0))
        (Array.size_push (xs := challenges) c)).trans ?_
      rw [Opening.challenge_values_push_eq_snoc]

/-- Add the fresh folding error to the sumcheck error for a combined suffix state.
When there is no new folding bad event, the same witness must satisfy the previous
folding relation. -/
theorem prob_partialSumcheckState_joint_transition_le (sample : SampleableType Ghash)
    (stmt : SuffixStatement Ghash config)
    (rounds : Array (CompressedSumcheck.RoundMessage Ghash)) (challenges : Array Ghash)
    (hRounds : rounds.size = challenges.size + 1)
    (hCount : challenges.size < sumcheckChallengeCount config)
    (compatible foldBefore : RoundWitness Ghash config → Prop)
    (foldAfter : Ghash → RoundWitness Ghash config → Prop)
    (badBefore : Prop) (badAfter : Ghash → Prop)
    (unique : ∀ ⦃w w'⦄, compatible w → compatible w' → w = w')
    (foldBack : ∀ c w, compatible w → ¬ badAfter c → foldAfter c w → foldBefore w) :
    Pr{let c ← @uniformSample Ghash sample}[
      ∃ w, ¬ (badBefore ∨ compatible w ∧ foldBefore w ∧
        partialSumcheckState stmt rounds challenges w) ∧
        (badAfter c ∨ compatible w ∧ foldAfter c w ∧
          partialSumcheckState stmt rounds (challenges.push c) w)] ≤
      Pr{let c ← @uniformSample Ghash sample}[¬ badBefore ∧ badAfter c] +
        (((2 : ℝ≥0) / Fintype.card Ghash : ℝ≥0) : ℝ≥0∞) := by
  let fresh := fun c => ¬ badBefore ∧ badAfter c
  let collision := fun c => ∃ w, compatible w ∧
    ¬ partialSumcheckState stmt rounds challenges w ∧
    partialSumcheckState stmt rounds (challenges.push c) w
  refine (prEvent_mono _ _ (fun c => fresh c ∨ collision c) ?_).trans
    ((prEvent_or_le _ _ _).trans (add_le_add (le_refl _) ?_))
  · rintro c ⟨w, hFalse, hTrue⟩
    by_cases hBad : badAfter c
    · exact Or.inl ⟨fun h => hFalse (Or.inl h), hBad⟩
    · obtain ⟨hCompat, hFold, hAfter⟩ := hTrue.resolve_left hBad
      exact Or.inr ⟨w, hCompat,
        fun h => hFalse (Or.inr ⟨hCompat, foldBack c w hCompat hBad hFold, h⟩), hAfter⟩
  · exact prob_partialSumcheckState_push_challenge_le sample stmt rounds challenges
      hRounds hCount compatible unique

end Binius.Binius64.Batched
