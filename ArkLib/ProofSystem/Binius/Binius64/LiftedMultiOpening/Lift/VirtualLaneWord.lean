/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Lift.LaneSoundness
public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Fri.VirtualInterleaving
import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Fri.Weights

/-!
# Residual lanes of a batched input

The common virtual word presents the heterogeneous batch as one lane word for
the proximity argument. At the end of the lane challenges, its sole residual
lane gives the claims computed by the executable batched verifier.
At any prefix, its remaining symbols are weighted sums of the original virtual lanes.

## Main statements

* `residual_virtual_lane_word_empty`
* `residual_virtual_lane_word_eq_weighted_slots`
* `pointwiseClaim_eq_residual_virtual_lane_word`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.Encoding

open AdditiveFri.Batch
open scoped Binius.Binius64 BigOperators

/-- Before any challenge, the residual word of the virtual input is exactly
the array of virtual columns. -/
theorem residual_virtual_lane_word_empty (config : Config) (inputs : Array (Array Ghash)) :
    residualLaneWord config.toFri (virtualInterleavedWord config inputs) #[]
      config.firstChallengeCount = virtualColumns config inputs := by
  funext i j
  have hEmpty := residualLaneWord_empty config.toFri (virtualInterleavedWord config inputs)
    (size_virtualInterleavedWord config inputs) i j
  exact hEmpty.trans (getD_virtualInterleavedWord config inputs i j)

/-- At any prefix, the residual virtual symbol is the weighted sum of the
original virtual lanes with the prescribed unbound high bits. -/
theorem residual_virtual_lane_word_eq_weighted_slots (config : Config)
    (inputs : Array (Array Ghash)) (challenges : Array Ghash) {remaining : ℕ}
    (hWidth : remaining + challenges.size = config.firstChallengeCount)
    (point : Fin (2 ^ config.toFri.logLength)) (rest : Fin (2 ^ remaining)) :
    residualLaneWord config.toFri (virtualInterleavedWord config inputs)
        challenges remaining point rest =
      ∑ a : Fin (2 ^ challenges.size),
        virtualInterleavedSymbol config inputs point.val (rest.val * 2 ^ challenges.size + a.val)
          * oracleWeight challenges a.val := by
  let width := 2 ^ config.firstChallengeCount
  let output := virtualInterleavedWord config inputs
  let block := output.extract (point.val * width) ((point.val + 1) * width)
  change contractLanes remaining block challenges rest = _
  rw [contractLanes, foldLanes_ofFn_eq_sum]
  apply Finset.sum_congr rfl
  intro a _
  let offset := rest.val * 2 ^ challenges.size + a.val
  have hOffset : offset < width := by
    rw [show width = 2 ^ remaining * 2 ^ challenges.size from by rw [← pow_add, hWidth]]
    calc
      _ < rest.val * 2 ^ challenges.size + 2 ^ challenges.size :=
        Nat.add_lt_add_left a.isLt _
      _ = (rest.val + 1) * 2 ^ challenges.size := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ rest.isLt
  let lane : Fin width := ⟨offset, hOffset⟩
  have hGet :
      block.getD offset 0 = residualLaneWord config.toFri output #[] config.firstChallengeCount
        point lane := by
    change block.getD offset 0 = contractLanes config.firstChallengeCount block #[] lane
    simp [contractLanes, AdditiveFri.foldLanes, laneCoefficients, lane, Array.getD_eq_getD_getElem?]
  have hValue := congrFun (congrFun (residual_virtual_lane_word_empty config inputs) point) lane
  exact congrArg (· * oracleWeight challenges a.val) (hGet.trans hValue)

/-- After every lane challenge, the batch's pointwise query agrees with the sole
remaining lane of the virtual input, including for inputs outside the codes. -/
theorem pointwiseClaim_eq_residual_virtual_lane_word (config : Config)
    (inputs : Array (Array Ghash)) (challenges : Array Ghash)
    (hConfig : config.isValid = true) (hInputs : inputSizesMatch config inputs = true)
    (hCount : challenges.size = config.firstChallengeCount) (i : Fin (2 ^ config.toFri.logLength)) :
    pointwiseClaim config inputs challenges i.val =
      residualLaneWord config.toFri (virtualInterleavedWord config inputs) challenges 0 i 0 := by
  rw [residualLaneWord_full config.toFri (virtualInterleavedWord config inputs) challenges
    (size_virtualInterleavedWord config inputs) hCount i]
  exact pointwiseClaim_eq_foldInterleaved_virtual config inputs challenges hConfig hInputs hCount i

end Binius.Binius64.Encoding
