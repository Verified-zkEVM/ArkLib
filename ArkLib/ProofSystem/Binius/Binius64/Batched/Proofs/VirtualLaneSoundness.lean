/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Encoding.VirtualLaneWord
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Proofs.FoldingState

/-!
# Lane soundness for batched Binius64

The lane event applies to the virtual interleaving of the received oracles.
Its prefixes run through the early, oracle-index, and later challenge windows, in
that order. At the empty prefix it tests the virtual input columns; at the end of
the lane phase it tests the scalar claims used by the batched query verifier.

## Main statements

* `residual_virtual_lane_word_eq_pointwiseClaim`
* `virtual_lane_compatible_residual`
* `virtual_lane_residual_unique`
* `virtual_laneNear_empty_iff`
* `virtual_laneNear_full_iff`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Batched

open Encoding AdditiveFri.Batch OracleComp OracleSpec
open scoped Binius.Binius64 ENNReal

/-- The scalar residual lane of the virtual word is the executable batched claim. -/
theorem residual_virtual_lane_word_eq_pointwiseClaim (config : Config)
    (inputs : Array (Array Ghash)) (hConfig : config.isValid = true)
    (hInputs : inputSizesMatch config inputs = true) (challenges : Array Ghash)
    (hCount : challenges.size = config.firstChallengeCount) :
    residualLaneWord config.toFri (virtualInterleavedWord config inputs) challenges 0 =
      fun i (_ : Fin 1) => pointwiseClaim config inputs challenges i.val := by
  funext i j
  rw [Fin.eq_zero j]
  exact (pointwiseClaim_eq_residual_virtual_lane_word config inputs challenges
    hConfig hInputs hCount i).symm

/-- A compatible virtual codeword stays compatible at every lane prefix. -/
theorem virtual_lane_compatible_residual (config : Config)
    (domain : Fin (2 ^ config.toFri.logLength) ↪ Ghash) (inputs codewords : Array (Array Ghash))
    (hNear : LaneCompatible domain (2 ^ config.logDimension)
      (virtualColumns config inputs) (virtualColumns config codewords))
    (challenges : Array Ghash) {remaining : ℕ}
    (hWidth : remaining + challenges.size = config.firstChallengeCount) :
    LaneCompatible domain (2 ^ config.logDimension)
      (residualLaneWord config.toFri (virtualInterleavedWord config inputs) challenges remaining)
      (residualLaneWord config.toFri (virtualInterleavedWord config codewords) challenges
        remaining) := by
  have hInitial : LaneCompatible domain (2 ^ config.toFri.logDimension)
      (residualLaneWord config.toFri (virtualInterleavedWord config inputs) #[]
        config.toFri.logBatchSize)
      (residualLaneWord config.toFri (virtualInterleavedWord config codewords) #[]
        config.toFri.logBatchSize) := by
    change LaneCompatible domain (2 ^ config.logDimension)
      (residualLaneWord config.toFri (virtualInterleavedWord config inputs) #[]
        config.firstChallengeCount)
      (residualLaneWord config.toFri (virtualInterleavedWord config codewords) #[]
        config.firstChallengeCount)
    rw [residual_virtual_lane_word_empty config inputs, residual_virtual_lane_word_empty config
      codewords]
    exact hNear
  exact hInitial.residual config.toFri challenges hWidth

/-- The compatible decoding of the completed lane word is the contracted
codeword of any compatible virtual input. -/
theorem virtual_lane_residual_unique (config : Config)
    (domain : Fin (2 ^ config.toFri.logLength) ↪ Ghash) (inputs codewords : Array (Array Ghash))
    (hConfig : config.isValid = true) (hInputs : inputSizesMatch config inputs = true)
    (hNear : LaneCompatible domain (2 ^ config.logDimension)
      (virtualColumns config inputs) (virtualColumns config codewords))
    (challenges : Array Ghash) (hCount : challenges.size = config.firstChallengeCount)
    {coded : Fin (2 ^ config.toFri.logLength) → Fin 1 → Ghash}
    (hCoded : LaneCompatible (n := 0) domain (2 ^ config.logDimension)
      (fun i (_ : Fin 1) => pointwiseClaim config inputs challenges i.val) coded) :
    residualLaneWord config.toFri (virtualInterleavedWord config codewords) challenges 0 =
      coded := by
  have hContracted := virtual_lane_compatible_residual config domain inputs codewords hNear
    challenges (remaining := 0) ((Nat.zero_add _).trans hCount)
  rw [residual_virtual_lane_word_eq_pointwiseClaim config inputs hConfig hInputs challenges
    hCount] at hContracted
  have hLength : 2 ^ config.logDimension ≤ Fintype.card (Fin (2 ^ config.toFri.logLength)) := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  exact hContracted.unique (by positivity) hLength hCoded

/-- Proximity at the empty prefix is precisely proximity of the virtual input columns. -/
theorem virtual_laneNear_empty_iff (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128) (inputs : Array (Array Ghash)) :
    Opening.laneNear hDomain (virtualInterleavedInput config inputs) #[] ↔
      ∃ c, LaneCompatible (Opening.laneDomain hDomain) (2 ^ config.logDimension)
        (virtualColumns config inputs) c := by
  refine (Opening.laneNear_empty_iff hDomain _).trans ?_
  change (∃ c, LaneCompatible (Opening.laneDomain hDomain) (2 ^ config.logDimension)
    (residualLaneWord config.toFri (virtualInterleavedWord config inputs) #[]
      config.firstChallengeCount) c) ↔ _
  rw [residual_virtual_lane_word_empty config inputs]

/-- The completed lane event measures proximity to the scalar word queried by the
batched verifier. The remaining lane index is a singleton. -/
theorem virtual_laneNear_full_iff (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128) (inputs : Array (Array Ghash))
    (hConfig : config.isValid = true) (hInputs : inputSizesMatch config inputs = true)
    (challenges : Array Ghash) (hDone : config.firstChallengeCount ≤ challenges.size) :
    let lanes := challenges.extract 0 config.firstChallengeCount
    Opening.laneNear hDomain (virtualInterleavedInput config inputs) challenges ↔
      ∃ c, LaneCompatible (n := 0) (Opening.laneDomain hDomain) (2 ^ config.logDimension)
        (fun i (_ : Fin 1) => pointwiseClaim config inputs lanes i.val) c := by
  dsimp only
  let lanes := challenges.extract 0 config.firstChallengeCount
  have hCount : lanes.size = config.firstChallengeCount := by
    dsimp only [lanes]
    rw [Array.size_extract_of_le hDone, Nat.sub_zero]
  refine (Opening.laneNear_full_iff hDomain _ _ hDone).trans ?_
  change (∃ c, LaneCompatible (Opening.laneDomain hDomain) (2 ^ config.logDimension)
    (residualLaneWord config.toFri (virtualInterleavedWord config inputs) lanes 0) c) ↔ _
  rw [residual_virtual_lane_word_eq_pointwiseClaim config inputs hConfig hInputs lanes hCount]

/-- The initial virtual input admits a compatible codeword if the scalar query
word is close and no lane bad event occurred. -/
theorem virtual_laneNear_initial_of_full (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128) (inputs : Array (Array Ghash))
    (hConfig : config.isValid = true) (hInputs : inputSizesMatch config inputs = true)
    (challenges : Array Ghash) (hDone : config.firstChallengeCount ≤ challenges.size)
    (hNoBad : ¬ Opening.laneBad hDomain (virtualInterleavedInput config inputs) challenges)
    (hClose : ∃ c, LaneCompatible (n := 0) (Opening.laneDomain hDomain)
      (2 ^ config.logDimension)
      (fun i (_ : Fin 1) =>
        pointwiseClaim config inputs (challenges.extract 0 config.firstChallengeCount) i.val) c) :
    ∃ d, LaneCompatible (Opening.laneDomain hDomain) (2 ^ config.logDimension)
      (virtualColumns config inputs) d := by
  classical
  apply (virtual_laneNear_empty_iff config hDomain inputs).mp
  by_contra hFar
  exact hNoBad ⟨hFar,
    (virtual_laneNear_full_iff config hDomain inputs hConfig hInputs challenges hDone).mpr hClose⟩

/-- At any early, oracle-index, or later lane challenge, fresh proximity of the
virtual word occurs with probability at most the common domain length over the
field size. This bound uses no assumptions on membership of the input words. -/
theorem prob_virtual_laneBad_fresh_le (config : Config) [NeZero config.toFri.logInvRate]
    (sample : SampleableType Ghash) (hDomain : config.toFri.logLength < 128)
    (inputs : Array (Array Ghash)) (challenges : Array Ghash)
    (hLane : challenges.size < config.firstChallengeCount) :
    Pr{let r ← @uniformSample Ghash sample}[
      ¬ Opening.laneBad hDomain (virtualInterleavedInput config inputs) challenges ∧
        Opening.laneBad hDomain (virtualInterleavedInput config inputs) (challenges.push r)] ≤
      (2 : ℝ≥0∞) ^ config.toFri.logLength / 2 ^ 128 :=
  Opening.prob_laneBad_fresh_le sample hDomain (virtualInterleavedInput config inputs)
    challenges hLane

end Binius.Binius64.Batched
