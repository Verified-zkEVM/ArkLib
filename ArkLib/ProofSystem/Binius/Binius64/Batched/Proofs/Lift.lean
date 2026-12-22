/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Batched.Spec
public import ArkLib.ProofSystem.Binius.Binius64.Encoding.Lift

/-!
# Oracle lifting in the batched Binius64 opening

The witness lift pads the low Reed–Solomon coefficient coordinates and ignores
unused lane coordinates. The resulting encoding is identical to repeating the
local codeword symbols and identifying the corresponding local lanes.

## Main definitions

* `localLaneOfShared`
* `liftedMessageBuffer`

## Main statements

* `liftedMessage_lane_index`
* `encodeInterleaved_liftedMessageBuffer`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Batched

open Encoding
open AdditiveFri.Batch (Config OracleLayout)

private theorem div_append_lane (later maxLater : Nat) (hLater : later ≤ maxLater)
    (position lane : Nat) :
    (position * 2 ^ maxLater + lane) / 2 ^ (maxLater - later) =
      position * 2 ^ later + lane / 2 ^ (maxLater - later) := by
  have hPow : 2 ^ maxLater = 2 ^ (maxLater - later) * 2 ^ later := by
    rw [← pow_add]
    congr 1
    omega
  rw [hPow, Nat.mul_left_comm position, Nat.mul_add_div (Nat.two_pow_pos _)]

/-- Under the opening profile, lifting zeros the low RS coefficient bits and repeats
the ignored low lane bits. The active lane is the suffix of the shared later window. -/
theorem liftedMessage_lane_index {F : Type} [CommRing F] (config : Config) (layout : OracleLayout)
    (message : Array F) (hLift : layout.logLift ≤ config.logDimension)
    (hLater : layout.logLaterBatchSize ≤ config.maxLater)
    (hProfile : layout.logLift = 0 ∨ layout.logLaterBatchSize = 0) (position lane : Nat)
    (hLane : lane < 2 ^ config.maxLater) :
    liftedMessage config layout message (position * 2 ^ config.maxLater + lane) =
      if position % 2 ^ layout.logLift = 0 then
        message.getD ((position / 2 ^ layout.logLift) * 2 ^ layout.logLaterBatchSize +
          lane / 2 ^ (config.maxLater - layout.logLaterBatchSize)) 0
      else 0 := by
  have hUnused : xVariableCount config - messageLogLength config layout =
      (config.maxLater - layout.logLaterBatchSize) + layout.logLift := by
    unfold xVariableCount messageLogLength
    omega
  have hCut := div_append_lane layout.logLaterBatchSize config.maxLater hLater position lane
  dsimp only [liftedMessage]
  rw [hUnused, Nat.add_sub_cancel, pow_add, ← Nat.div_div_eq_div_mul, hCut]
  rcases hProfile with hUnlifted | hNoLanes
  · simp [hUnlifted, Nat.mod_one]
  · have hLaneZero : lane / 2 ^ config.maxLater = 0 := Nat.div_eq_of_lt hLane
    simp [hNoLanes, hLaneZero]

/-- The shared later-lane index restricted to the coordinates used by one oracle. -/
def localLaneOfShared (config : Config) (layout : OracleLayout)
    (hLater : layout.logLaterBatchSize ≤ config.maxLater)
    (lane : Fin (2 ^ config.maxLater)) : Fin (2 ^ layout.logLaterBatchSize) :=
  dropLow (config.maxLater - layout.logLaterBatchSize) (Fin.cast (by congr 1; omega) lane)

/-- The enlarged message buffer, with shared lane coordinates in its low bits. -/
def liftedMessageBuffer (config : Config) (layout : OracleLayout) (message : Array Ghash) :
    Array Ghash :=
  Array.ofFn fun i : Fin (2 ^ (config.logDimension + config.maxLater)) =>
    liftedMessage config layout message i.val

private theorem laneCoefficients_liftedMessageBuffer (config : Config) (layout : OracleLayout)
    (message : Array Ghash) (hLift : layout.logLift ≤ config.logDimension)
    (hLater : layout.logLaterBatchSize ≤ config.maxLater)
    (hProfile : layout.logLift = 0 ∨ layout.logLaterBatchSize = 0)
    (lane : Fin (2 ^ config.maxLater)) (position : Fin (2 ^ config.logDimension)) :
    laneCoefficients config.logDimension config.maxLater (liftedMessageBuffer config layout message)
      lane position =
    strideCoefficients layout.logLift (laneCoefficients (config.logDimension - layout.logLift)
      layout.logLaterBatchSize message (localLaneOfShared config layout hLater lane))
      (Fin.cast (by congr 1; omega) position) := by
  have hIndex : position.val * 2 ^ config.maxLater + lane.val <
      2 ^ (config.logDimension + config.maxLater) := by
    rw [pow_add]
    calc
      _ < (position.val + 1) * 2 ^ config.maxLater := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left lane.isLt _
      _ ≤ _ := Nat.mul_le_mul_right _ position.isLt
  simp only [laneCoefficients, liftedMessageBuffer, Array.getD_eq_getD_getElem?,
    Array.getElem?_ofFn, hIndex, dite_true, Option.getD_some, Fin.val_cast, strideCoefficients]
  rw [liftedMessage_lane_index config layout message hLift hLater hProfile _ _ lane.isLt]
  simp only [Array.getD_eq_getD_getElem?, dropLow, localLaneOfShared, Fin.val_cast]

private theorem encodeLane_congr_dim {dim dim' rate : Nat} (hEq : dim = dim')
    (h : dim + rate < 128) (h' : dim' + rate < 128)
    (coefficients : Fin (2 ^ dim) → Ghash) (coefficients' : Fin (2 ^ dim') → Ghash)
    (hCoeffs : ∀ i, coefficients i = coefficients' (Fin.cast (congrArg (fun n : Nat => 2 ^ n)
      hEq) i)) :
    encodeLane h coefficients = encodeLane h' coefficients' := by
  subst dim'
  have hSame : coefficients = coefficients' := funext hCoeffs
  rw [hSame]

/-- Encoding `liftedMessage` at the shared shape gives the unlifted oracle symbol at
the quotient point and the local later-lane suffix. At this boundary the optional early
mask has already been interpolated into `message`. -/
theorem encodeInterleaved_liftedMessageBuffer (config : Config) (layout : OracleLayout)
    (message : Array Ghash) (hLift : layout.logLift ≤ config.logDimension)
    (hLater : layout.logLaterBatchSize ≤ config.maxLater)
    (hProfile : layout.logLift = 0 ∨ layout.logLaterBatchSize = 0)
    (hDomain : config.logDimension + config.logInvRate < 128) {large small : Array Ghash}
    (hLarge : encodeInterleaved config.logDimension config.logInvRate config.maxLater
      (liftedMessageBuffer config layout message) = some large)
    (hSmall : encodeInterleaved (config.logDimension - layout.logLift) config.logInvRate
      layout.logLaterBatchSize message = some small)
    (point : Fin (2 ^ (config.logDimension + config.logInvRate)))
    (lane : Fin (2 ^ config.maxLater)) :
    large.getD (point.val * 2 ^ config.maxLater + lane.val) 0 =
      small.getD ((point.val / 2 ^ layout.logLift) * 2 ^ layout.logLaterBatchSize +
        lane.val / 2 ^ (config.maxLater - layout.logLaterBatchSize)) 0 := by
  let hSmallDomain : config.logDimension - layout.logLift + config.logInvRate < 128 := by omega
  let width := config.logDimension - layout.logLift
  let localLane := localLaneOfShared config layout hLater lane
  let wideIndex : Fin (2 ^ (width + layout.logLift + config.logInvRate)) :=
    Fin.cast (by dsimp [width]; congr 1; omega) point
  let localPoint : Fin (2 ^ (width + config.logInvRate)) :=
    dropLow layout.logLift (Fin.cast (by congr 1; omega) wideIndex)
  change large.getD (point.val * 2 ^ config.maxLater + lane.val) 0 =
    small.getD (localPoint.val * 2 ^ layout.logLaterBatchSize + localLane.val) 0
  rw [getD_encodeInterleaved hDomain hLarge point lane,
    getD_encodeInterleaved hSmallDomain hSmall localPoint localLane]
  have hWideDomain : width + layout.logLift + config.logInvRate < 128 := by
    dsimp [width]
    omega
  have hDim : config.logDimension = width + layout.logLift := by
    dsimp [width]; omega
  rw [encodeLane_congr_dim hDim hDomain hWideDomain _
    (strideCoefficients layout.logLift
      (laneCoefficients width layout.logLaterBatchSize message localLane))
    (laneCoefficients_liftedMessageBuffer config layout message hLift hLater hProfile lane)]
  exact getD_encodeLane_stride hWideDomain _ wideIndex

end Binius.Binius64.Batched
