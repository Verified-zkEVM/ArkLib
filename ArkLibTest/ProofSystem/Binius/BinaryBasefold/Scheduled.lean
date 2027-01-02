/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
import ArkLib.ProofSystem.Binius.BinaryBasefold.Scheduled.Completeness
import ArkLib.ProofSystem.Binius.BinaryBasefold.Scheduled.Soundness
import ArkLib.Interactive.Choreo.Draw
import CompPoly.Fields.Binary.Tower.Fast

/-!
# Executable tests for generalized variable-width interleaved Binary Basefold

Exercises `Binius.BinaryBasefold.Scheduled.scheduledBasefold` over `GF(2^8)` (CompPoly's `BT8`,
basis `β_k = 2^k`):

1. **Standard axioms only:** `#guard_msgs` `#print axioms` pins on `scheduledBasefold_completeness`,
   `scheduledBasefold_rbrKnowledgeSoundness`, `sum_challengeNodesOn_scheduledKnowledgeError_le`,
   `scheduledClosingSteps_rbrKnowledgeSoundness`, and `prob_laneStepBadEvent_le`.
2. **Uniform schedule (`FoldSchedule.uniform 1 1 1 2`):** verifies honest acceptance and rejection
   of a false claim or corrupted initial word.
3. **Non-uniform interleaved schedule (`logBatchSize = 1, widths = [2, 1], logTerm = 1`):**
   verifies honest acceptance, false-claim rejection, and single-lane corruption rejection on a
   5-variable polynomial with a non-`eqTable` multiplier `A`.
4. **Zero-terminal interleaved schedule (`logBatchSize = 2, widths = [1, 2], logTerm = 0`):**
   exercises the `logTerm = 0` terminal boundary case.

## Main definitions

* `Binius.BinaryBasefold.ScheduledTest.scheduledAccepts`: runs the honest prover against the
  verifier of `scheduledBasefold` on deterministic coins.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Section 4.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

/--
info: 'Binius.BinaryBasefold.Scheduled.scheduledBasefold_completeness' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.Scheduled.scheduledBasefold_completeness

/--
info: 'Binius.BinaryBasefold.Scheduled.scheduledBasefold_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.Scheduled.scheduledBasefold_rbrKnowledgeSoundness

/--
info: 'Binius.BinaryBasefold.Scheduled.sum_challengeNodesOn_scheduledKnowledgeError_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.Scheduled.sum_challengeNodesOn_scheduledKnowledgeError_le

/--
info: 'Binius.BinaryBasefold.Scheduled.scheduledClosingSteps_rbrKnowledgeSoundness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.Scheduled.scheduledClosingSteps_rbrKnowledgeSoundness

/--
info: 'Binius.BinaryBasefold.Scheduled.prob_laneStepBadEvent_le' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.Scheduled.prob_laneStepBadEvent_le

namespace Binius.BinaryBasefold.ScheduledTest

open CPoly Interactive Interactive.Choreo OracleComp OracleSpec
open Binius.BinaryBasefold Binius.BinaryBasefold.Scheduled
open ConcreteBinaryTower.Fast
open Sumcheck (Input)

/-- The test field `GF(2^8)`, CompPoly's packed binary tower field at level `3`. -/
abbrev L := BT8

/-- Bijection between `Fin 256` and `BT8` by bit patterns. -/
def bt8Equiv : Fin 256 ≃ L where
  toFun i := ofNat 3 i
  invFun x := ⟨x.toNat, x.isLt⟩
  left_inv i := by
    apply Fin.ext
    simp only [ofNat, FastBT.toNat, UInt64.toNat_ofNat']
    omega
  right_inv x := by
    obtain ⟨v, h⟩ := x
    simp only [ofNat, FastBT.toNat, FastBT.mk.injEq]
    rw [Nat.mod_eq_of_lt h, UInt64.ofNat_toNat]

/-- Uniform sampler on `BT8`. -/
instance : SampleableType L := SampleableType.ofEquiv bt8Equiv

/-- Element of `BT8` with bit pattern `n`. -/
abbrev el (n : ℕ) : L := ofNat 3 n

/-- Standard `F₂`-basis `β_k = 2^k` of `BT8`, with `β₀ = 1`. -/
def β : ℕ → L := fun k => el (2 ^ k)

/-- Sample multilinear polynomial in `n` variables over `BT8`. -/
def tOf (n : ℕ) : Input L 1 n :=
  ⟨CMvPolynomial.MLE fun w => el (3 + 5 * (∑ i, (w i : ℕ) * 2 ^ (i : ℕ)) +
      (∑ i, (w i : ℕ) * 2 ^ (i : ℕ)) ^ 2), CMvPolynomial.degreeOf_MLE_le _⟩

/-- Non-`eqTable` multiplier table `A : ℕ → L`. -/
def sampleMultiplier (j : ℕ) : L := el (19 * j + 7)

/-- Deterministic coins for executable runs. -/
def coins : QueryImpl unifSpec (StateM ℕ) where
  toFun n := modifyGet fun j => (⟨(37 * j + 11) % (n + 1), Nat.mod_lt _ n.succ_pos⟩, j + 1)

/-- Uniform challenge sampler for `scheduledProtocolSpec L s` on deterministic coins. -/
def scheduledChallenges (s : FoldSchedule) :
    QueryImpl (challengeSpec oracleRoles (scheduledProtocolSpec L s)) (StateM ℕ) where
  toFun c := simulateQ coins (Choreo.uniformDraw (scheduledProtocolSpec L s) c)

/-- Run the honest prover against the verifier of `scheduledBasefold` on `(claim, A)` and initial
interleaved oracle `w₀`. -/
def scheduledAccepts (s : FoldSchedule) (claim : L) (A : ℕ → L)
    (w₀ : L → Fin (2 ^ s.logBatchSize) → L) : Bool :=
  let t := tOf s.totalRounds
  let script := scheduledBasefold β s
  ((simulateQ (coins + scheduledChallenges s)
    ((Choreo.oracleVerifier script).run (claim, A) w₀
      ((Choreo.oracleProver script) (claim, A) (encodeInterleaved β s t) t))).run' 0).2.2.isSome

-- Uniform DP24 schedule (`ϑ = 1, k = 1, R = 1, γ = 2`, `logBatchSize = 0`):
-- honest accepts, false claim rejects, corrupted initial word rejects.
/-- info: (true, true, true) -/
#guard_msgs in
#eval
  let s := FoldSchedule.uniform 1 1 1 2
  let t := tOf s.totalRounds
  let claim := tableInnerProduct s.totalRounds sampleMultiplier t
  let w₀ := encodeInterleaved β s t
  (scheduledAccepts s claim sampleMultiplier w₀,
   !scheduledAccepts s (claim + 1) sampleMultiplier w₀,
   !scheduledAccepts s claim sampleMultiplier (fun x u => w₀ x u + 1))

-- Non-uniform interleaved Binius64-style schedule (`logBatchSize = 1, widths = [2, 1],
-- logTerm = 1, logInvRate = 1, queryCount = 2`, `totalRounds = 5`, `logDomain = 5 < 8`):
-- honest accepts, false claim rejects, corrupting a single lane rejects.
/-- info: (true, true, true) -/
#guard_msgs in
#eval
  let s : FoldSchedule :=
    { logBatchSize := 1, widths := [2, 1], logTerm := 1, logInvRate := 1, queryCount := 2 }
  let t := tOf s.totalRounds
  let claim := tableInnerProduct s.totalRounds sampleMultiplier t
  let w₀ := encodeInterleaved β s t
  let badLane : L → Fin (2 ^ s.logBatchSize) → L :=
    fun x u => if u.val == 1 then w₀ x u + 1 else w₀ x u
  (scheduledAccepts s claim sampleMultiplier w₀,
   !scheduledAccepts s (claim + 1) sampleMultiplier w₀,
   !scheduledAccepts s claim sampleMultiplier badLane)

-- Zero-terminal interleaved schedule (`logBatchSize = 2, widths = [1, 2], logTerm = 0`,
-- `logInvRate = 1, queryCount = 2`, `totalRounds = 5`, `logDomain = 4 < 8`):
-- honest accepts, false claim rejects, corrupted lane rejects.
/-- info: (true, true, true) -/
#guard_msgs in
#eval
  let s : FoldSchedule :=
    { logBatchSize := 2, widths := [1, 2], logTerm := 0, logInvRate := 1, queryCount := 2 }
  let t := tOf s.totalRounds
  let claim := tableInnerProduct s.totalRounds sampleMultiplier t
  let w₀ := encodeInterleaved β s t
  (scheduledAccepts s claim sampleMultiplier w₀,
   !scheduledAccepts s (claim + 1) sampleMultiplier w₀,
   !scheduledAccepts s claim sampleMultiplier (fun x u => w₀ x u + 1))

end Binius.BinaryBasefold.ScheduledTest
