/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/

import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Completeness
import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Soundness
import ArkLib.ProofSystem.Binius.Binius64.Domain

/-!
# Binius64 interactive proof regression

The honest prover and verifier run through the typed oracle protocol. The fixture uses
default challenge values; the protocol uses independent uniform draws.
-/

open Interactive Interaction OracleComp OracleSpec
open scoped ENNReal NNReal

namespace Binius.Binius64.RingSwitchProtocolTests

private def scheduleConfig : AdditiveFri.Config :=
  ⟨3, 1, 1, [1], 2⟩

open Binius.Binius64.Opening.Move in
run_cmd do
  unless decide (Binius.Binius64.Opening.schedule scheduleConfig =
      [.polynomial, .fieldChallenge,
        .polynomial, .word 4, .fieldChallenge,
        .polynomial, .word 3, .fieldChallenge,
        .polynomial, .fieldChallenge,
        .queryChallenge 4 2]) do
    throwError "The opening schedule committed an oracle or sampled a challenge out of order."

private def testConfig : AdditiveFri.Config := ⟨0, 1, 1, [], 2⟩

example : RingSwitch.totalError testConfig < 1 := by
  let error : ℝ≥0 := 7 / 2 ^ 128 + 1 * (2 ^ 1 / 2 ^ 128 + 2 / 2 ^ 128) +
    (1 / 2 + 1 / (2 * 2 ^ 1)) ^ 2
  have hError : RingSwitch.totalError testConfig = (error : ℝ≥0∞) := by
    have hField : (2 : ℝ≥0) ^ 128 ≠ 0 := pow_ne_zero _ (by norm_num)
    have hTwo : (2 : ℝ≥0) ≠ 0 := by norm_num
    have hRate : (2 : ℝ≥0) * 2 ^ 1 ≠ 0 := by norm_num
    unfold RingSwitch.totalError Binius.Binius64.Opening.openingFieldError
      AdditiveFri.Config.queryError
    rw [show testConfig.challengeCount = 1 by decide, show testConfig.logLength = 1 by decide,
      show testConfig.logInvRate = 1 by decide, show testConfig.queryCount = 2 by decide,
      card_ghash]
    simp only [error, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
      ENNReal.coe_add, ENNReal.coe_div hField, ENNReal.coe_div hTwo, ENNReal.coe_div hRate,
      ENNReal.coe_pow, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_one]
  rw [hError, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
  norm_num [error]

example : (RingSwitch.oracleProof testConfig 0).completeness
    (.ofStateless (RingSwitch.uniformDraw testConfig))
    (RingSwitch.exactEncodingRelation testConfig 0) Set.univ 0 :=
  RingSwitch.oracleProof_perfectCompleteness testConfig 0

example : (RingSwitch.oracleProof testConfig 0).verifier.rbrKnowledgeSoundness
    (fun claim w => (claim, w) ∈ RingSwitch.proximityRelation testConfig 0)
    (W := fun _ _ => Unit) (fun _ _ _ _ => True)
    (RingSwitch.rbrError testConfig
      (Binius.Binius64.Opening.openingRbrError testConfig)) := by
  let : NeZero testConfig.logInvRate := ⟨by decide⟩
  exact RingSwitch.oracleProof_rbrKnowledgeSoundness testConfig 0 (by decide)
    (by decide)

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``RingSwitch.oracleProof_nonAdaptiveKnowledgeSoundness,
      ``RingSwitch.oracleProof_nonAdaptiveSoundness_concrete] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError "{name} depends on unexpected axioms: {axioms}"

private def statement (value : Ghash) : RingSwitch.Statement 1 0 where
  packingPoint := fun _ => 0
  packedPoint := fun _ => 0
  surplusPoint := Fin.elim0
  packedLength := 2
  value := value

private def witness : (Fin 1 → Fin 2) → Ghash :=
  fun point => if point 0 = 0 then 1 else 0

private def runProof (value : Ghash) (input : Binius.Binius64.Opening.Word Ghash 2) : Bool :=
  let proof := RingSwitch.oracleProof testConfig 0
  let privateDraw : QueryImpl unifSpec Id := ⟨fun _ => 0⟩
  let draw : QueryImpl (challengeSpec oracleRoles (RingSwitch.protocolSpec testConfig))
      Id := ⟨fun q => (RingSwitch.uniformDraw testConfig q).defaultResult⟩
  let outcome := simulateQ (privateDraw + draw) (proof.runOutcome (statement value) input witness)
  outcome.2.2.isSome

run_cmd do
  let input : Binius.Binius64.Opening.Word Ghash 2 :=
    fun i => if i.val % 2 = 0 then 1 else 0
  unless runProof 1 input do
    throwError "The interactive Binius64 verifier rejected an honest opening."
  if runProof 0 input then
    throwError "The interactive Binius64 verifier accepted a changed source claim."
  if runProof 1 (fun i => if i.val = 0 then 1 else 0) then
    throwError "The interactive Binius64 verifier accepted a nonconstant folded terminal word."

end Binius.Binius64.RingSwitchProtocolTests
