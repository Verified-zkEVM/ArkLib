/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/

import ArkLib.ProofSystem.Binius.Binius64.Batched.Completeness
import ArkLib.ProofSystem.Binius.Binius64.Batched.Soundness
import ArkLib.ProofSystem.Binius.Binius64.Domain

/-!
# Binius64 batched interactive opening regression
-/

namespace Binius.Binius64.Batched.Tests

open Interactive Interaction OracleComp OracleSpec
open Batched
open Binius.Binius64.Opening (Move)
open scoped ENNReal NNReal

private def maskedConfig : AdditiveFri.Batch.Config :=
  ⟨2, 1, #[⟨0, 0, 1⟩, ⟨1, 1, 0⟩], [1], 2⟩

private def plainConfig : AdditiveFri.Batch.Config := { maskedConfig with oracles := #[⟨0, 0, 1⟩] }

example : Batched.hasOpeningProfile maskedConfig = true := by
  simp only [hasOpeningProfile, AdditiveFri.Batch.Config.isValid, AdditiveFri.Config.isValid,
    Bool.and_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true, Array.isEmpty_eq_false_iff, ne_eq, List.all_eq_true,
    decide_eq_true_eq, Array.all_eq_true, Bool.or_eq_true, beq_iff_eq, Array.any_eq_true]
  refine ⟨⟨⟨⟨by decide, ⟨by decide, by decide⟩⟩, ?_⟩, ?_⟩, 0, by decide, by decide⟩ <;>
    · intro i hi
      rcases i with _ | _ | _
      · decide +revert
      · decide +revert
      · have hSize : maskedConfig.oracles.size = 2 := by decide
        omega

example : totalError maskedConfig 2 < 1 := by
  let error : ℝ≥0 := 1 / 2 ^ 128 + (1 / 2 ^ 128 + 2 ^ 3 / 2 ^ 128) +
    (4 * (2 ^ 3 / 2 ^ 128 + 2 / 2 ^ 128) + (1 / 2 + 1 / (2 * 2 ^ 1)) ^ 2)
  have hError : totalError maskedConfig 2 = (error : ℝ≥0∞) := by
    have hField : (2 : ℝ≥0) ^ 128 ≠ 0 := pow_ne_zero _ (by norm_num)
    have hTwo : (2 : ℝ≥0) ≠ 0 := by norm_num
    have hRate : (2 : ℝ≥0) * 2 ^ 1 ≠ 0 := by norm_num
    unfold totalError
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show isMasked maskedConfig = true by decide)),
      show sumcheckChallengeCount maskedConfig = 4 by decide]
    unfold maskHeadError Opening.openingFieldError AdditiveFri.Config.queryError
    rw [show maskedConfig.toFri.logLength = 3 by decide,
      show maskedConfig.toFri.logInvRate = 1 by decide,
      show maskedConfig.toFri.queryCount = 2 by decide, card_ghash,
      show (2 - 1 : ℕ) = 1 by decide]
    simp only [error, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
      ENNReal.coe_add, ENNReal.coe_div hField, ENNReal.coe_div hTwo, ENNReal.coe_div hRate,
      ENNReal.coe_pow, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_one]
  rw [hError, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
  norm_num [error]

run_cmd do
  unless isMasked maskedConfig && !isMasked plainConfig do
    throwError "The prefix chose the wrong mask branch."
  unless decide (suffixSchedule maskedConfig =
      [.polynomial, .fieldChallenge,
        .polynomial, .fieldChallenge,
        .polynomial, .word 3, .fieldChallenge,
        .polynomial, .word 2, .fieldChallenge, .queryChallenge 3 2]) do
    throwError "The masked suffix did not bind oracle indices before the first FRI commitment."
  unless decide (suffixSchedule plainConfig =
      [.polynomial, .fieldChallenge,
        .polynomial, .word 3, .fieldChallenge,
        .polynomial, .word 2, .fieldChallenge, .queryChallenge 3 2]) do
    throwError "The unmasked suffix did not preserve the sumcheck and FRI commitment order."

private def fixedPrefixDraw (γ : Ghash) : (masked : Bool) →
    (c : ChallengeNode oracleRoles (headProtocolSpec Ghash masked)) →
      challengeSpec oracleRoles (headProtocolSpec Ghash masked) c
  | false, ⟨.inl _, _⟩ => (1 : Ghash)
  | false, ⟨.inr ⟨_, impossible⟩, _⟩ => impossible.elim
  | true, ⟨.inl _, _⟩ => (1 : Ghash)
  | true, ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | true, ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, _⟩ => γ
  | true, ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, impossible⟩⟩⟩, _⟩ => impossible.elim

private def fixedSuffixDraw : (moves : List Move) →
    (c : ChallengeNode oracleRoles (Opening.protocolSpecOf Ghash moves)) →
      challengeSpec oracleRoles (Opening.protocolSpecOf Ghash moves) c
  | [], ⟨c, _⟩ => c.elim
  | .polynomial :: _, ⟨.inl _, h⟩ => nomatch h
  | .word _ :: _, ⟨.inl _, h⟩ => nomatch h
  | .fieldChallenge :: _, ⟨.inl _, _⟩ => (1 : Ghash)
  | .queryChallenge n _ :: _, ⟨.inl _, _⟩ =>
    fun i => ⟨i.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
  | .polynomial :: moves, ⟨.inr ⟨_, c⟩, h⟩ => fixedSuffixDraw moves ⟨c, h⟩
  | .word _ :: moves, ⟨.inr ⟨_, c⟩, h⟩ => fixedSuffixDraw moves ⟨c, h⟩
  | .fieldChallenge :: moves, ⟨.inr ⟨_, c⟩, h⟩ => fixedSuffixDraw moves ⟨c, h⟩
  | .queryChallenge _ _ :: moves, ⟨.inr ⟨_, c⟩, h⟩ => fixedSuffixDraw moves ⟨c, h⟩

private def witness (config : AdditiveFri.Batch.Config) : RoundWitness Ghash config where
  message _ j := BF128Ghash.ofBitVec (BitVec.ofNat 128 (j.val + 1))
  mask i := if config.oracles[i].logEarlyBatchSize == 1 then some (fun _ => 1) else none

private def relation (config : AdditiveFri.Batch.Config) (offset : Nat) : LiteralRelation Ghash
  config :=
  let r : LiteralRelation Ghash config := ⟨0, fun i j =>
    if j.val = offset ∧ i.val ≤ offset then 1 else 0⟩
  {r with claim := relationSum (witness config).message r}

private def runProof (config : AdditiveFri.Batch.Config) (γ : Ghash)
    (relations : List (LiteralRelation Ghash config)) : Option Bool := do
  let w := witness config
  let codewords ← encode config (prepareRoundOracles w (relation config 0))
  let input : InputWords Ghash config := fun i j => codewords[i.val]?.bind (·[j.val]?) |>.getD 0
  let privateDraw : QueryImpl unifSpec Id := ⟨fun _ => 0⟩
  let draw : QueryImpl (challengeSpec oracleRoles (protocolSpec Ghash config)) Id :=
    ⟨combineDraw oracleRoles (headProtocolSpec Ghash (isMasked config))
      (fun _ => Opening.protocolSpecOf Ghash (suffixSchedule config))
      (fixedPrefixDraw γ (isMasked config)) (fun _ => fixedSuffixDraw (suffixSchedule config))⟩
  return (simulateQ (privateDraw + draw)
    ((oracleProof config gaoMateerTwiddle).runOutcome relations input w)).2.2.isSome

run_cmd do
  for config in #[maskedConfig, plainConfig] do
    let first := relation config 0
    let second := relation config 1
    unless runProof config 0 [first, second] == some true do
      throwError "The oracle verifier rejected two honestly batched claims."
    unless runProof config 0 [first, {second with claim := second.claim + 1}] == some false do
      throwError "The oracle verifier did not check the second claim at nonzero batching weight."
  unless runProof maskedConfig 1 [relation maskedConfig 0, relation maskedConfig 1] == some true do
    throwError "The oracle verifier rejected the opening of the selected mask."

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``masked_schedule, ``verifier_verifyOn_append, ``oracleProof_verifier,
      ``runOutcome_map_explicitVerdict, ``oracleProof_perfectCompleteness,
      ``exactEncodingRelation_subset_proximityRelation, ``proximityRelation_witness_unique,
      ``prob_combinedClaimGood_of_invalid, ``prob_suffixClaimGood_of_invalid,
      ``Batched.prob_accept_le_queryError_of_false_residual,
      ``batchedHead_rbrKnowledgeSoundness, ``prob_verifyPrefix_le_of_false_state,
      ``suffix_rbrKnowledgeSoundness, ``rbrKnowledgeSoundness, ``sum_batchedRbrError,
      ``oracleProof_nonAdaptiveSoundness, ``oracleProof_nonAdaptiveKnowledgeSoundness] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError "{name} depends on unexpected axioms: {axioms}"

end Binius.Binius64.Batched.Tests
