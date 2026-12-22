/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Encoding.LaneFolding
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.Lift
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.WitnessEvaluation
public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri.Batch.FirstClaims
import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri.Batch.Weights

/-!
# The first fold of a batched Binius64 opening

Coordinatewise linearity combines the individual Reed–Solomon encodings into the
encoding of a single witness. This witness is the weighted sum of the lifted message
tables, with the later lane challenges already bound.

## Main definitions

* `localLaterChallenges`
* `laterChallenges`

## Main statements

* `getD_encodeLane_weighted_sum`
* `contractLanes_weighted_lifted`
* `getD_fold_shared_lanes_lifted`
* `getD_firstWord_eq_encodeLane_of_shared_weighted`
* `fold_shared_lanes_eq_local`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Encoding

open AdditiveNTT Polynomial
open scoped BigOperators Binius.Binius64

/-- Reed–Solomon encoding commutes with a finite weighted sum of novel coefficients. -/
theorem getD_encodeLane_weighted_sum {ι : Type} [Fintype ι] {dim rate : Nat}
    (hDomain : dim + rate < 128) (weight : ι → Ghash)
    (coefficients : ι → Fin (2 ^ dim) → Ghash)
    (point : Fin (2 ^ (dim + rate))) :
    (encodeLane hDomain (fun j => ∑ i, weight i * coefficients i j)).getD point.val 0 =
      ∑ i, weight i * (encodeLane hDomain (coefficients i)).getD point.val 0 := by
  simp_rw [getD_encodeLane_eq_eval hDomain]
  simp only [polynomialFromNovelCoeffs, eval_finsetSum, eval_mul, eval_C]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

end Binius.Binius64.Encoding

namespace Binius.Binius64.Batched

open Encoding
open AdditiveFri.Batch (Config OracleLayout ignored_low_bits_fold)
open scoped BigOperators Binius.Binius64

private theorem laneCoefficients_weightedLiftedMessageBuffer (config : Config)
    (weight : Fin config.oracles.size → Ghash) (messages : Fin config.oracles.size → Array Ghash)
    (lane : Fin (2 ^ config.maxLater)) (coefficient : Fin (2 ^ config.logDimension)) :
    laneCoefficients config.logDimension config.maxLater
      (weightedLiftedMessageBuffer config weight messages) lane coefficient =
      ∑ i, weight i * laneCoefficients config.logDimension config.maxLater
        (liftedMessageBuffer config config.oracles[i] (messages i)) lane coefficient := by
  have hIndex : coefficient.val * 2 ^ config.maxLater + lane.val <
      2 ^ (config.logDimension + config.maxLater) := by
    rw [pow_add]
    calc
      _ < coefficient.val * 2 ^ config.maxLater + 2 ^ config.maxLater :=
        Nat.add_lt_add_left lane.isLt _
      _ = (coefficient.val + 1) * 2 ^ config.maxLater := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ coefficient.isLt
  simp only [laneCoefficients, weightedLiftedMessageBuffer, liftedMessageBuffer, xVariableCount,
    Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hIndex, Option.getD_some]

/-- Contracting the later lanes of the weighted lifted table commutes with the
oracle-index weighted sum. -/
theorem contractLanes_weighted_lifted (config : Config) (later : Array Ghash)
    (hLater : later.size = config.maxLater) (weight : Fin config.oracles.size → Ghash)
    (messages : Fin config.oracles.size → Array Ghash)
    (coefficient : Fin (2 ^ config.logDimension)) :
    contractLanes config.logDimension (weightedLiftedMessageBuffer config weight messages)
        later coefficient =
      ∑ i, weight i * contractLanes config.logDimension
        (liftedMessageBuffer config config.oracles[i] (messages i)) later coefficient := by
  unfold contractLanes
  let e : Fin (2 ^ later.size) → Fin (2 ^ config.maxLater) :=
    Fin.cast (congrArg (fun n : Nat => 2 ^ n) hLater)
  have hLane (message : Array Ghash) (j : Fin (2 ^ later.size)) :
      laneCoefficients config.logDimension later.size message j coefficient =
        laneCoefficients config.logDimension config.maxLater message (e j) coefficient := by
    simp only [laneCoefficients, e, Fin.val_cast, hLater]
  simp_rw [hLane, laneCoefficients_weightedLiftedMessageBuffer]
  exact foldLanes_weighted_sum later weight _

private theorem array_extract_eq_ofFn_getD {start len : Nat} (word : Array Ghash)
    (hStop : start + len ≤ word.size) :
    word.extract start (start + len) =
      Array.ofFn (fun j : Fin len => word.getD (start + j.val) 0) := by
  apply Array.ext
  · simp only [Array.size_extract_of_le hStop, Nat.add_sub_cancel_left, Array.size_ofFn]
  · intro j _ hj
    have hIn : start + j < word.size := by
      simp only [Array.size_ofFn] at hj
      omega
    rw [Array.getElem_extract, Array.getElem_ofFn, Array.getD_eq_getD_getElem?,
      getElem?_pos word (start + j) hIn, Option.getD_some]

/-- An honest local oracle supplies the shared lane table by reading at the lowered
domain index and dropping the unused low lane bits. -/
theorem getD_fold_shared_lanes_lifted (config : Config) (layout : OracleLayout)
    (message : Array Ghash) {small large : Array Ghash}
    (hLift : layout.logLift ≤ config.logDimension)
    (hLater : layout.logLaterBatchSize ≤ config.maxLater)
    (hProfile : layout.logLift = 0 ∨ layout.logLaterBatchSize = 0)
    (hDomain : config.logDimension + config.logInvRate < 128)
    (hLarge : encodeInterleaved config.logDimension config.logInvRate config.maxLater
      (liftedMessageBuffer config layout message) = some large)
    (hSmall : encodeInterleaved (config.logDimension - layout.logLift) config.logInvRate
      layout.logLaterBatchSize message = some small)
    (later : Array Ghash) (hLaterSize : later.size = config.maxLater)
    (point : Fin (2 ^ (config.logDimension + config.logInvRate))) :
    (AdditiveFri.foldInterleaved (config.logDimension +
      config.logInvRate) large later).getD point.val 0 =
      AdditiveFri.foldLanes (Array.ofFn fun j : Fin (2 ^ later.size) =>
        small.getD ((point.val / 2 ^ layout.logLift) * 2 ^ layout.logLaterBatchSize +
          j.val / 2 ^ (config.maxLater - layout.logLaterBatchSize)) 0) later := by
  let width := 2 ^ later.size
  have hSize : large.size = 2 ^ (config.logDimension + config.logInvRate) * width := by
    simpa only [width, hLaterSize, pow_add] using size_of_encodeInterleaved hLarge
  have hEnd : (point.val + 1) * width ≤ large.size :=
    hSize ▸ Nat.mul_le_mul_right width point.isLt
  have hExtract : large.extract (point.val * width) ((point.val + 1) * width) =
      Array.ofFn fun j : Fin width => large.getD (point.val * width + j.val) 0 := by
    rw [Nat.add_mul, Nat.one_mul]
    exact array_extract_eq_ofFn_getD large (by simpa only [Nat.add_mul, Nat.one_mul] using hEnd)
  rw [AdditiveFri.foldInterleaved, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    dite_eq_left point.isLt, Option.getD_some]
  change AdditiveFri.foldLanes (large.extract (point.val * width) ((point.val + 1) * width)) later =
    _
  rw [hExtract]
  congr 1
  apply congrArg Array.ofFn
  funext j
  have hSymbol := encodeInterleaved_liftedMessageBuffer config layout message hLift hLater hProfile
    hDomain hLarge hSmall point (Fin.cast (congrArg (fun n : Nat => 2 ^ n) hLaterSize) j)
  simpa only [width, hLaterSize, Fin.val_cast] using hSymbol

/-- A weighted first word defined by the shared later-lane blocks is exactly the
encoding of the corresponding weighted lifted message after lane contraction. -/
theorem getD_firstWord_eq_encodeLane_of_shared_weighted (config : Config)
    (hDomain : config.logDimension + config.logInvRate < 128) (hPositive : 0 <
      config.logDimension + config.logInvRate)
    (later : Array Ghash) (hLaterSize : later.size = config.maxLater)
    (weight : Fin config.oracles.size → Ghash)
    (messages smalls : Fin config.oracles.size → Array Ghash)
    (hLift : ∀ i : Fin config.oracles.size, config.oracles[i].logLift ≤ config.logDimension)
    (hLater : ∀ i : Fin config.oracles.size, config.oracles[i].logLaterBatchSize ≤ config.maxLater)
    (hProfile : ∀ i : Fin config.oracles.size,
      config.oracles[i].logLift = 0 ∨ config.oracles[i].logLaterBatchSize = 0)
    (hSmall : ∀ i : Fin config.oracles.size,
      encodeInterleaved (config.logDimension - config.oracles[i].logLift) config.logInvRate
        config.oracles[i].logLaterBatchSize (messages i) = some (smalls i))
    (point : Fin (2 ^ (config.logDimension + config.logInvRate))) :
    (∑ i : Fin config.oracles.size, weight i * AdditiveFri.foldLanes
      (Array.ofFn fun j : Fin (2 ^ later.size) =>
        (smalls i).getD ((point.val / 2 ^ config.oracles[i].logLift) *
          2 ^ config.oracles[i].logLaterBatchSize +
          j.val / 2 ^ (config.maxLater - config.oracles[i].logLaterBatchSize)) 0) later) =
    (encodeLane hDomain (contractLanes config.logDimension
      (weightedLiftedMessageBuffer config weight messages) later)).getD point.val 0 := by
  classical
  have hExist (i : Fin config.oracles.size) : ∃ large,
      encodeInterleaved config.logDimension config.logInvRate config.maxLater
        (liftedMessageBuffer config config.oracles[i] (messages i)) = some large :=
    exists_encodeInterleaved _ hPositive hDomain Array.size_ofFn
  choose larges hLarge using hExist
  have hPointwise (i : Fin config.oracles.size) :
      AdditiveFri.foldLanes (Array.ofFn fun j : Fin (2 ^ later.size) =>
        (smalls i).getD ((point.val / 2 ^ config.oracles[i].logLift) *
          2 ^ config.oracles[i].logLaterBatchSize +
          j.val / 2 ^ (config.maxLater - config.oracles[i].logLaterBatchSize)) 0) later =
      (encodeLane hDomain (contractLanes config.logDimension
        (liftedMessageBuffer config config.oracles[i] (messages i)) later)).getD point.val 0 := by
    rw [← getD_fold_shared_lanes_lifted config config.oracles[i] (messages i)
      (hLift i) (hLater i) (hProfile i) hDomain (hLarge i) (hSmall i) later hLaterSize point]
    apply getD_foldInterleaved_encode hDomain later _ point
    rw [hLaterSize]
    exact hLarge i
  simp_rw [hPointwise]
  rw [show contractLanes config.logDimension (weightedLiftedMessageBuffer config weight messages)
      later = fun j => ∑ i : Fin config.oracles.size, weight i * contractLanes config.logDimension
        (liftedMessageBuffer config config.oracles[i] (messages i)) later j from
    funext (contractLanes_weighted_lifted config later hLaterSize weight messages)]
  exact (getD_encodeLane_weighted_sum hDomain weight _ point).symm

/-! ### Local later challenges and fold step -/
/-- The ordinal suffix of a later lane window read by a local oracle. -/
def localLaterChallenges (config : Config) (layout : OracleLayout)
    (later : Array Ghash) : Array Ghash :=
  later.extract (config.maxLater - layout.logLaterBatchSize) config.maxLater

/-- Repeating local lane symbols over unused low bits leaves the fold unchanged:
the shared fold sees exactly the local later-lane suffix. -/
theorem fold_shared_lanes_eq_local (config : Config) (layout : OracleLayout)
    (small later : Array Ghash) (hLaterSize : later.size = config.maxLater)
    (hLater : layout.logLaterBatchSize ≤ config.maxLater)
    (hLift : layout.logLift ≤ config.logDimension + config.logInvRate)
    (hSize : small.size = 2 ^ (config.logDimension + config.logInvRate - layout.logLift +
      layout.logLaterBatchSize))
    (point : Fin (2 ^ (config.logDimension + config.logInvRate))) :
    let start := (point.val / 2 ^ layout.logLift) * 2 ^ layout.logLaterBatchSize
    AdditiveFri.foldLanes (Array.ofFn fun j : Fin (2 ^ later.size) =>
      small.getD (start + j.val / 2 ^ (config.maxLater - layout.logLaterBatchSize)) 0) later =
      AdditiveFri.foldLanes (small.extract start (start + 2 ^ layout.logLaterBatchSize))
        (localLaterChallenges config layout later) := by
  let skip := config.maxLater - layout.logLaterBatchSize
  let low := later.extract 0 skip
  let high := localLaterChallenges config layout later
  let start := (point.val / 2 ^ layout.logLift) * 2 ^ layout.logLaterBatchSize
  have hLow : low.size = skip := by
    simp only [low, Array.size_extract, Nat.sub_zero, hLaterSize]
    exact min_eq_left (Nat.sub_le _ _)
  have hHigh : high.size = layout.logLaterBatchSize := by
    simp only [high, localLaterChallenges, Array.size_extract, hLaterSize, min_self]
    omega
  have hAppend : low ++ high = later := by
    simp [low, high, localLaterChallenges, skip, Array.extract_append_extract, hLaterSize]
  have hLocalIndex : point.val / 2 ^ layout.logLift <
      2 ^ (config.logDimension + config.logInvRate - layout.logLift) :=
    layout.lowerIndex_lt hLift point.isLt
  have hEnd : start + 2 ^ layout.logLaterBatchSize ≤ small.size := by
    have hFull : small.size = 2 ^ (config.logDimension + config.logInvRate - layout.logLift) *
        2 ^ layout.logLaterBatchSize := by rw [hSize, pow_add]
    unfold start
    rw [hFull, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hLocalIndex
  have hSlice := array_extract_eq_ofFn_getD small hEnd
  have hDrop := ignored_low_bits_fold low high (fun j => small.getD (start + j) 0)
  change AdditiveFri.foldLanes (Array.ofFn fun j : Fin (2 ^ later.size) =>
      small.getD (start + j.val / 2 ^ skip) 0) later =
    AdditiveFri.foldLanes (small.extract start (start + 2 ^ layout.logLaterBatchSize)) high
  rw [hLow, hAppend, hHigh] at hDrop
  rwa [hSlice]

/-- The later coordinates of the first FRI challenge window, after the mask and
oracle-index coordinates. -/
def laterChallenges (config : Config) (challenges : Array Ghash) : Array Ghash :=
  challenges.extract (config.maxEarly + config.logOracleCount) config.firstChallengeCount

private theorem size_laterChallenges (config : Config) (challenges : Array Ghash)
    (hChallenges : challenges.size = config.firstChallengeCount) :
    (laterChallenges config challenges).size = config.maxLater := by
  simp only [laterChallenges, Array.size_extract, hChallenges, min_self,
    Config.firstChallengeCount, Nat.add_sub_cancel_left]

/-- The first word computed by the executable batch algorithm is the encoding of
the weighted lifted message after lane contraction. The local premise specifies
the effect of consuming the optional early mask challenge before the later lanes. -/
theorem getD_firstWord_eq_encodeLane (config : Config)
    (hDomain : config.logDimension + config.logInvRate < 128)
    (hPositive : 0 < config.logDimension + config.logInvRate)
    (inputs : Array (Array Ghash)) (challenges : Array Ghash)
    (hValid : config.isValid = true) (hInputs : AdditiveFri.Batch.inputSizesMatch config inputs =
      true)
    (hChallenges : challenges.size = config.firstChallengeCount)
    (messages smalls : Fin config.oracles.size → Array Ghash)
    (hLift : ∀ i : Fin config.oracles.size, config.oracles[i].logLift ≤ config.logDimension)
    (hLater : ∀ i : Fin config.oracles.size, config.oracles[i].logLaterBatchSize ≤ config.maxLater)
    (hProfile : ∀ i : Fin config.oracles.size,
      config.oracles[i].logLift = 0 ∨ config.oracles[i].logLaterBatchSize = 0)
    (hSmall : ∀ i : Fin config.oracles.size,
      encodeInterleaved (config.logDimension - config.oracles[i].logLift) config.logInvRate
        config.oracles[i].logLaterBatchSize (messages i) = some (smalls i))
    (hLocal : ∀ (i : Fin config.oracles.size)
      (point : Fin (2 ^ (config.logDimension + config.logInvRate))),
      let layout := config.oracles[i]
      let index := layout.lowerIndex point.val
      let width := 2 ^ layout.logBatchSize
      let laterWidth := 2 ^ layout.logLaterBatchSize
      AdditiveFri.foldLanes ((inputs[i.val]?.getD #[]).extract (index * width) (index *
        width + width))
        (AdditiveFri.Batch.laneChallenges config layout challenges) =
      AdditiveFri.foldLanes ((smalls i).extract (index * laterWidth) (index *
        laterWidth + laterWidth))
        (localLaterChallenges config layout (laterChallenges config challenges)))
    {word : Array Ghash} (hWord : AdditiveFri.Batch.firstWord config inputs challenges = some word)
    (point : Fin (2 ^ (config.logDimension + config.logInvRate))) :
    let weight := fun i : Fin config.oracles.size => AdditiveFri.Batch.oracleWeight
      (challenges.extract config.maxEarly (config.maxEarly + config.logOracleCount)) i.val
    word.getD point.val 0 = (encodeLane hDomain (contractLanes config.logDimension
      (weightedLiftedMessageBuffer config weight messages)
      (laterChallenges config challenges))).getD point.val 0 := by
  intro weight
  let later := laterChallenges config challenges
  have hLaterSize : later.size = config.maxLater :=
    size_laterChallenges config challenges hChallenges
  have hActual := AdditiveFri.Batch.firstWord_eq_map_pointwiseClaim config inputs challenges hValid
    hInputs hChallenges
  rw [hWord, Option.some.injEq] at hActual
  have hPoint : point.val < 2 ^ config.toFri.logLength := point.isLt
  rw [hActual, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    getElem?_pos _ point.val (Array.size_range.symm ▸ hPoint),
    Option.map_some, Option.getD_some, Array.getElem_range, AdditiveFri.Batch.pointwiseClaim_eq_sum]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    (getD_firstWord_eq_encodeLane_of_shared_weighted config hDomain hPositive later hLaterSize
      weight messages smalls hLift hLater hProfile hSmall point)
  unfold AdditiveFri.Batch.oracleContribution
  apply congrArg (weight i * ·)
  refine (hLocal i point).trans ?_
  apply (fold_shared_lanes_eq_local config config.oracles[i] (smalls i) later hLaterSize
    (hLater i) ((hLift i).trans (Nat.le_add_right _ _)) ?_ point).symm
  have hSize := size_of_encodeInterleaved (hSmall i)
  rwa [show config.logDimension + config.logInvRate - config.oracles[i].logLift =
    config.logDimension - config.oracles[i].logLift + config.logInvRate from by
      have := hLift i
      omega]

end Binius.Binius64.Batched
