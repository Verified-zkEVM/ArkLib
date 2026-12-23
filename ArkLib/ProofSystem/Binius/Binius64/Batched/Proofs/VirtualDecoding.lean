/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Encoding.LaneSoundness
public import ArkLib.ProofSystem.Binius.Binius64.Encoding.LiftDistance
public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri.Batch.VirtualInterleaving
import ArkLib.ProofSystem.Binius.Binius64.Encoding.LiftCode
import ArkLib.ProofSystem.Binius.Binius64.Encoding.WitnessRecovery

/-!
# Factoring a compatible virtual codeword

Unique decoding preserves the repeated lanes and the zero padding of the virtual
input. Each local column also inherits constancy on its point-domain lift fibers.
Projecting along these fibers gives a local Reed–Solomon codeword within the
local decoding radius, which the inverse encoder turns into a buffer.

## Main definitions

* `packLane`
* `projectCoordinate`
* `localLaneOfParts`
* `localColumns`

## Main statements

* `exists_packLane`
* `virtualColumns_packLane`
* `virtualColumns_packLane_padding`
* `exists_encoded_virtual_decoding`
* `eq_of_virtualColumns_eq`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Batched

open Encoding AdditiveFri.Batch
open scoped Binius.Binius64

/-- Pack early, oracle, and later indices into one virtual lane index. -/
def packLane (config : Config) (early : Fin (2 ^ config.maxEarly))
    (oracle : Fin (2 ^ config.logOracleCount)) (later : Fin (2 ^ config.maxLater)) :
    Fin (2 ^ config.firstChallengeCount) :=
  ⟨2 ^ config.maxEarly * (2 ^ config.logOracleCount * later.val + oracle.val) + early.val, by
    have hOuter : 2 ^ config.logOracleCount * later.val + oracle.val <
        2 ^ config.logOracleCount * 2 ^ config.maxLater := by
      calc
        _ < 2 ^ config.logOracleCount * later.val + 2 ^ config.logOracleCount :=
          Nat.add_lt_add_left oracle.isLt _
        _ = 2 ^ config.logOracleCount * (later.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ _ := Nat.mul_le_mul_left _ later.isLt
    calc
      _ < 2 ^ config.maxEarly * (2 ^ config.logOracleCount * later.val + oracle.val) +
          2 ^ config.maxEarly := Nat.add_lt_add_left early.isLt _
      _ = 2 ^ config.maxEarly * ((2 ^ config.logOracleCount * later.val + oracle.val) + 1) := by
        simp only [Nat.mul_add, Nat.mul_one]
      _ ≤ 2 ^ config.maxEarly * (2 ^ config.logOracleCount * 2 ^ config.maxLater) :=
        Nat.mul_le_mul_left _ hOuter
      _ = _ := by rw [← Nat.mul_assoc, ← pow_add, ← pow_add, Config.firstChallengeCount]⟩

/-- Decompose any virtual lane index into early, oracle, and later coordinates. -/
theorem exists_packLane (config : Config) (lane : Fin (2 ^ config.firstChallengeCount)) :
    ∃ early oracle later, lane = packLane config early oracle later := by
  let early : Fin (2 ^ config.maxEarly) := ⟨lane.val % 2 ^ config.maxEarly,
    Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  let outer := lane.val / 2 ^ config.maxEarly
  let oracle : Fin (2 ^ config.logOracleCount) := ⟨outer % 2 ^ config.logOracleCount,
    Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  let later : Fin (2 ^ config.maxLater) := ⟨outer / 2 ^ config.logOracleCount, by
    dsimp [outer]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    convert lane.isLt using 1
    rw [Nat.mul_comm (2 ^ config.maxLater) (2 ^ config.logOracleCount),
      Nat.mul_comm _ (2 ^ config.maxEarly), ← Nat.mul_assoc, ← pow_add, ← pow_add,
      Config.firstChallengeCount]⟩
  refine ⟨early, oracle, later, Fin.ext ?_⟩
  simp only [early, oracle, later, packLane]
  rw [Nat.add_comm (2 ^ config.logOracleCount * _) _, Nat.mod_add_div,
    Nat.add_comm (2 ^ config.maxEarly * _) _]
  exact (Nat.mod_add_div _ _).symm

private def liftCoordinate {localLog commonLog : ℕ} (h : localLog ≤ commonLog)
    (a : Fin (2 ^ localLog)) : Fin (2 ^ commonLog) :=
  ⟨2 ^ (commonLog - localLog) * a.val, by
    have hProd : 2 ^ (commonLog - localLog) * 2 ^ localLog = 2 ^ commonLog := by
      rw [← pow_add, Nat.sub_add_cancel h]
    rw [← hProd]
    exact Nat.mul_lt_mul_of_pos_left a.isLt (Nat.two_pow_pos _)⟩

private theorem liftCoordinate_divide {localLog commonLog : ℕ} (h : localLog ≤ commonLog)
    (a : Fin (2 ^ localLog)) :
    (liftCoordinate h a).val / 2 ^ (commonLog - localLog) = a.val := by
  simp [liftCoordinate]

private def splitLocalLane {a b : ℕ} (j : Fin (2 ^ (a + b))) :
    Fin (2 ^ a) × Fin (2 ^ b) :=
  ⟨⟨j.val % 2 ^ a, Nat.mod_lt _ (Nat.two_pow_pos _)⟩, ⟨j.val / 2 ^ a, by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← pow_add]
    exact j.isLt⟩⟩

private theorem splitLocalLane_combine {a b : ℕ} (j : Fin (2 ^ (a + b))) :
    (splitLocalLane j).1.val + 2 ^ a * (splitLocalLane j).2.val = j.val := Nat.mod_add_div _ _

private def laneRepresentative (config : Config) (o : Fin config.oracles.size)
    (j : Fin (2 ^ config.oracles[o].logBatchSize)) : Fin (2 ^ config.firstChallengeCount) :=
  let parts := splitLocalLane (a := config.oracles[o].logEarlyBatchSize)
    (b := config.oracles[o].logLaterBatchSize) j
  packLane config (liftCoordinate (config.logEarlyBatchSize_le_maxEarly o) parts.1)
    ⟨o.val, o.isLt.trans_le config.oracle_count_le_pow⟩
    (liftCoordinate (config.logLaterBatchSize_le_maxLater o) parts.2)

/-- Project a common high-coordinate index down to a local oracle coordinate. -/
def projectCoordinate {localLog commonLog : ℕ} (h : localLog ≤ commonLog)
    (a : Fin (2 ^ commonLog)) : Fin (2 ^ localLog) :=
  Fin.cast (by rw [Nat.sub_sub_self h]) (dropLowOfLe (Nat.sub_le commonLog localLog) a)

@[simp] private theorem projectCoordinate_val {localLog commonLog : ℕ}
    (h : localLog ≤ commonLog) (a : Fin (2 ^ commonLog)) :
    (projectCoordinate h a).val = a.val / 2 ^ (commonLog - localLog) :=
  rfl

/-- Combine projected early and later coordinates into an oracle's local lane index. -/
def localLaneOfParts (config : Config) (o : Fin config.oracles.size)
    (early : Fin (2 ^ config.maxEarly)) (later : Fin (2 ^ config.maxLater)) :
    Fin (2 ^ config.oracles[o].logBatchSize) :=
  let a := projectCoordinate (config.logEarlyBatchSize_le_maxEarly o) early
  let b := projectCoordinate (config.logLaterBatchSize_le_maxLater o) later
  ⟨a.val + 2 ^ config.oracles[o].logEarlyBatchSize * b.val, by
    calc
      _ < 2 ^ config.oracles[o].logEarlyBatchSize +
          2 ^ config.oracles[o].logEarlyBatchSize * b.val := Nat.add_lt_add_right a.isLt _
      _ = 2 ^ config.oracles[o].logEarlyBatchSize * (b.val + 1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ 2 ^ config.oracles[o].logEarlyBatchSize * 2 ^ config.oracles[o].logLaterBatchSize :=
        Nat.mul_le_mul_left _ b.isLt
      _ = _ := by rw [← pow_add, OracleLayout.logBatchSize]⟩

/-- Read a local input by its original, unlifted point and lane indices. -/
def localColumns (config : Config) (inputs : Array (Array Ghash))
    (o : Fin config.oracles.size) :
    Fin (2 ^ (config.toFri.logLength - config.oracles[o].logLift)) →
      Fin (2 ^ config.oracles[o].logBatchSize) → Ghash :=
  fun i j => (inputs[o.val]?.getD #[]).getD
    (i.val * 2 ^ config.oracles[o].logBatchSize + j.val) 0

/-- Reading virtual columns at a packed lane agrees with the local oracle's unlifted columns. -/
theorem virtualColumns_packLane (config : Config) (inputs : Array (Array Ghash))
    (o : Fin config.oracles.size) (hLift : config.oracles[o].logLift ≤ config.toFri.logLength)
    (early : Fin (2 ^ config.maxEarly)) (later : Fin (2 ^ config.maxLater))
    (i : Fin (2 ^ config.toFri.logLength)) :
    virtualColumns config inputs i
        (packLane config early ⟨o.val, o.isLt.trans_le config.oracle_count_le_pow⟩ later) =
      localColumns config inputs o (dropLowOfLe hLift i)
        (localLaneOfParts config o early later) := by
  unfold virtualColumns
  change virtualInterleavedSymbol config inputs i.val
    (2 ^ config.maxEarly * (2 ^ config.logOracleCount * later.val + o.val) + early.val) = _
  rw [virtualInterleavedSymbol_parts config inputs i.val early
    ⟨o.val, o.isLt.trans_le config.oracle_count_le_pow⟩]
  simp [virtualSlotSymbol, virtualInputSymbol, localLaneOfParts, localColumns,
    OracleLayout.lowerIndex]

private theorem virtualColumns_laneRepresentative (config : Config) (inputs : Array (Array Ghash))
    (o : Fin config.oracles.size) (hLift : config.oracles[o].logLift ≤ config.toFri.logLength)
    (i : Fin (2 ^ config.toFri.logLength)) (j : Fin (2 ^ config.oracles[o].logBatchSize)) :
    virtualColumns config inputs i (laneRepresentative config o j) =
      localColumns config inputs o (dropLowOfLe hLift i) j := by
  unfold laneRepresentative
  rw [virtualColumns_packLane config inputs o hLift]
  congr 1
  apply Fin.ext
  simp only [localLaneOfParts, projectCoordinate_val, liftCoordinate_divide]
  exact splitLocalLane_combine (a := config.oracles[o].logEarlyBatchSize)
    (b := config.oracles[o].logLaterBatchSize) j

private theorem coded_packLane_eq_representative (config : Config) (inputs : Array (Array Ghash))
    {domain : Fin (2 ^ config.toFri.logLength) ↪ Ghash} {k : ℕ}
    {coded : Fin (2 ^ config.toFri.logLength) → Fin (2 ^ config.firstChallengeCount) → Ghash}
    (hNear : LaneCompatible domain k (virtualColumns config inputs) coded)
    (hk : 0 < k) (hLength : k ≤ Fintype.card (Fin (2 ^ config.toFri.logLength)))
    (o : Fin config.oracles.size) (hLift : config.oracles[o].logLift ≤ config.toFri.logLength)
    (early : Fin (2 ^ config.maxEarly)) (later : Fin (2 ^ config.maxLater)) :
    (fun i => coded i
      (packLane config early ⟨o.val, o.isLt.trans_le config.oracle_count_le_pow⟩ later)) =
      fun i => coded i (laneRepresentative config o (localLaneOfParts config o early later)) := by
  apply hNear.column_eq_of_received_eq hk hLength
  intro i
  exact (virtualColumns_packLane config inputs o hLift early later i).trans
    (virtualColumns_laneRepresentative config inputs o hLift i
      (localLaneOfParts config o early later)).symm

/-- Virtual columns vanish on packed lanes corresponding to padding oracle slots. -/
theorem virtualColumns_packLane_padding (config : Config) (inputs : Array (Array Ghash))
    (early : Fin (2 ^ config.maxEarly)) (o : Fin (2 ^ config.logOracleCount))
    (later : Fin (2 ^ config.maxLater)) (hPad : ¬ o.val < config.oracles.size)
    (i : Fin (2 ^ config.toFri.logLength)) : virtualColumns config inputs i
        (packLane config early o later) = 0 :=
  (virtualInterleavedSymbol_parts config inputs i.val early o later.val).trans
    (by simp only [virtualSlotSymbol, getElem?_neg config.oracles o.val hPad])

private theorem coded_packLane_eq_zero (config : Config) (inputs : Array (Array Ghash))
    {domain : Fin (2 ^ config.toFri.logLength) ↪ Ghash} {k : ℕ}
    {coded : Fin (2 ^ config.toFri.logLength) → Fin (2 ^ config.firstChallengeCount) → Ghash}
    (hNear : LaneCompatible domain k (virtualColumns config inputs) coded)
    (hk : 0 < k) (hLength : k ≤ Fintype.card (Fin (2 ^ config.toFri.logLength)))
    (early : Fin (2 ^ config.maxEarly)) (o : Fin (2 ^ config.logOracleCount))
    (later : Fin (2 ^ config.maxLater)) (hPad : ¬ o.val < config.oracles.size) :
    (fun i => coded i (packLane config early o later)) = 0 := by
  exact hNear.column_eq_zero_of_received_eq_zero hk hLength
    (virtualColumns_packLane_padding config inputs early o later hPad)

private def localLaneDomain (config : Config) [NeZero config.logInvRate]
    (hWidth : config.toFri.logLength < 128) (o : Fin config.oracles.size)
    (hLift : config.oracles[o].logLift ≤ config.logDimension) :
    Fin (2 ^ (config.toFri.logLength - config.oracles[o].logLift)) ↪ Ghash :=
  ⟨fun i => gaoMateerPoint _ i.val, gaoMateerPoint_injective_on_fin _
    ((Nat.sub_le _ _).trans_lt hWidth) (by
      have hInv := NeZero.pos config.logInvRate
      change 0 < config.logDimension + config.logInvRate - config.oracles[o].logLift
      omega)⟩

private abbrev LocalColumns (config : Config) := (o : Fin config.oracles.size) →
  Fin (2 ^ (config.toFri.logLength - config.oracles[o].logLift)) →
    Fin (2 ^ config.oracles[o].logBatchSize) → Ghash

private theorem exists_local_decodings (config : Config) [NeZero config.logInvRate]
    (inputs : Array (Array Ghash)) (hWidth : config.toFri.logLength < 128)
    (hLift : ∀ o : Fin config.oracles.size, config.oracles[o].logLift ≤ config.logDimension)
    (wide : Fin (2 ^ config.toFri.logLength) ↪ Ghash)
    (hWide : ∀ i, wide i = gaoMateerPoint config.toFri.logLength i.val)
    {coded : Fin (2 ^ config.toFri.logLength) → Fin (2 ^ config.firstChallengeCount) → Ghash}
    (hNear : LaneCompatible wide (2 ^ config.logDimension) (virtualColumns config inputs) coded) :
    ∃ components : LocalColumns config,
      (∀ o j, (fun i => components o i j) ∈
        ReedSolomon.code (localLaneDomain config hWidth o (hLift o))
        (2 ^ (config.logDimension - config.oracles[o].logLift))) ∧
      (∀ o, 2 * hammingDist (localColumns config inputs o) (components o) <
        2 ^ (config.logDimension - config.oracles[o].logLift + config.logInvRate) -
        2 ^ (config.logDimension - config.oracles[o].logLift) + 1) ∧
      (∀ o i j, coded i (laneRepresentative config o j) =
        components o (dropLowOfLe ((hLift o).trans (Nat.le_add_right _ _)) i) j) := by
  classical
  have hLen : 2 ^ config.logDimension ≤ Fintype.card (Fin (2 ^ config.toFri.logLength)) := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hMin : Code.dist (ReedSolomon.code wide (2 ^ config.logDimension) :
      Set (Fin (2 ^ config.toFri.logLength) → Ghash)) =
      Fintype.card (Fin (2 ^ config.toFri.logLength)) - 2 ^ config.logDimension + 1 :=
    (Code.dist_eq_minDist _).trans (ReedSolomon.minDist_of_le hLen)
  have hLiftWide (o : Fin config.oracles.size) :
      config.oracles[o].logLift ≤ config.toFri.logLength :=
    (hLift o).trans (Nat.le_add_right _ _)
  have hProjection (o : Fin config.oracles.size) (j : Fin (2 ^ config.oracles[o].logBatchSize)) :
      ∃ projected : Fin (2 ^ (config.toFri.logLength - config.oracles[o].logLift)) → Ghash,
        (fun i => coded i (laneRepresentative config o j)) =
          projected ∘ dropLowOfLe (hLiftWide o) ∧
        projected ∈ ReedSolomon.code (localLaneDomain config hWidth o (hLift o))
          (2 ^ (config.logDimension - config.oracles[o].logLift)) := by
    apply exists_reedSolomon_projection_of_near_lift (dim := config.logDimension)
      (invRate := config.logInvRate) hWidth (hLift o) wide
      (localLaneDomain config hWidth o (hLift o)) hWide (fun _ => rfl)
      (fun i => localColumns config inputs o i j) (fun i => coded i (laneRepresentative config o j))
      (hNear.1 _)
    have hReceived : (fun i => virtualColumns config inputs i (laneRepresentative config o j)) =
        (fun i => localColumns config inputs o i j) ∘ dropLowOfLe (hLiftWide o) :=
      funext fun i => virtualColumns_laneRepresentative config inputs o (hLiftWide o) i j
    have hClose := hNear.column_close (laneRepresentative config o j)
    rw [hReceived] at hClose
    exact hMin.symm ▸ hClose
  choose projected hEq hCode using hProjection
  let components : LocalColumns config := fun o i j => projected o j i
  have hEq' (o) (i) (j) : coded i (laneRepresentative config o j) =
      components o (dropLowOfLe (hLiftWide o) i) j := congrFun (hEq o j) i
  refine ⟨components, hCode, ?_, hEq'⟩
  intro o
  refine local_half_hammingDist_lt_of_common (hLift o) (localColumns config inputs o) (components o)
    (virtualColumns config inputs) coded (fun _ row j => row (laneRepresentative config o j))
    (fun i => funext fun j => virtualColumns_laneRepresentative config inputs o (hLiftWide o) i j)
    (fun i => funext fun j => hEq' o i j) ?_
  have h := hNear.2
  rw [Fintype.card_fin] at h
  exact h
/-! ### Flattened components and decoding -/

private def flattenComponents (config : Config) (components : LocalColumns config) :
    Array (Array Ghash) := Array.ofFn fun o =>
  Array.ofFn fun q : Fin (config.inputLength config.oracles[o]) =>
    let parts := splitLocalLane (a := config.oracles[o].logBatchSize)
      (b := config.toFri.logLength - config.oracles[o].logLift)
      (Fin.cast (by simp only [Config.inputLength, Nat.add_comm]) q)
    components o parts.2 parts.1

private theorem localColumns_flattenComponents (config : Config) (components : LocalColumns config)
    (o : Fin config.oracles.size) :
    localColumns config (flattenComponents config components) o = components o := by
  funext i j
  let width := 2 ^ config.oracles[o].logBatchSize
  let idx := i.val * width + j.val
  have hIdx : idx < config.inputLength config.oracles[o] := by
    change i.val * width + j.val < _
    rw [Config.inputLength, pow_add]
    calc
      _ < i.val * width + width := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * width := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ i.isLt
  have hDiv : idx / width = i.val := by
    dsimp only [idx]
    rw [Nat.mul_comm i.val width, Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hMod : idx % width = j.val := by
    dsimp only [idx]
    rw [Nat.mul_comm i.val width, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  unfold localColumns flattenComponents
  simp only [Array.getElem?_ofFn, dite_eq_left o.isLt, Option.getD_some]
  change (Array.ofFn _).getD idx 0 = _
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hIdx, Option.getD_some]
  congr 1
  · apply Fin.ext
    exact hDiv
  · apply Fin.ext
    exact hMod

private theorem factor_virtual_decoding (config : Config) [NeZero config.logInvRate]
    (inputs : Array (Array Ghash)) (hWidth : config.toFri.logLength < 128)
    (hLift : ∀ o : Fin config.oracles.size, config.oracles[o].logLift ≤ config.logDimension)
    (wide : Fin (2 ^ config.toFri.logLength) ↪ Ghash)
    (hWide : ∀ i, wide i = gaoMateerPoint config.toFri.logLength i.val)
    {coded : Fin (2 ^ config.toFri.logLength) → Fin (2 ^ config.firstChallengeCount) → Ghash}
    (hNear : LaneCompatible wide (2 ^ config.logDimension) (virtualColumns config inputs) coded) :
    ∃ components : LocalColumns config,
      (∀ o j, (fun i => components o i j) ∈
        ReedSolomon.code (localLaneDomain config hWidth o (hLift o))
          (2 ^ (config.logDimension - config.oracles[o].logLift))) ∧
      (∀ o, 2 * hammingDist (localColumns config inputs o) (components o) <
        2 ^ (config.logDimension - config.oracles[o].logLift + config.logInvRate) -
        2 ^ (config.logDimension - config.oracles[o].logLift) + 1) ∧
      coded = virtualColumns config (flattenComponents config components) := by
  obtain ⟨components, hComponents, hClose, hRepresentative⟩ :=
    exists_local_decodings config inputs hWidth hLift wide hWide hNear
  refine ⟨components, hComponents, hClose, ?_⟩
  funext i j
  obtain ⟨early, z, later, rfl⟩ := exists_packLane config j
  have hLength : 2 ^ config.logDimension ≤ Fintype.card (Fin (2 ^ config.toFri.logLength)) := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  by_cases hz : z.val < config.oracles.size
  · let o : Fin config.oracles.size := ⟨z.val, hz⟩
    let hO : config.oracles[o].logLift ≤ config.toFri.logLength :=
      (hLift o).trans (Nat.le_add_right _ _)
    have hPacked := congrFun (coded_packLane_eq_representative config inputs hNear
      (Nat.two_pow_pos _) hLength o hO early later) i
    have hCols := virtualColumns_packLane config (flattenComponents config components) o
      hO early later i
    rw [localColumns_flattenComponents] at hCols
    exact hPacked.trans
      ((hRepresentative o i (localLaneOfParts config o early later)).trans hCols.symm)
  · exact (congrFun (coded_packLane_eq_zero config inputs hNear (Nat.two_pow_pos _) hLength
      early z later hz) i).trans
      (virtualColumns_packLane_padding config (flattenComponents config components)
        early z later hz i).symm

private theorem exists_encoding_buffer (config : Config) [NeZero config.logInvRate]
    (hWidth : config.toFri.logLength < 128) (o : Fin config.oracles.size)
    (hLift : config.oracles[o].logLift ≤ config.logDimension) (components : LocalColumns config)
    (hCode : ∀ j, (fun i => components o i j) ∈
      ReedSolomon.code (localLaneDomain config hWidth o hLift)
        (2 ^ (config.logDimension - config.oracles[o].logLift))) :
    ∃ buffer : Array Ghash,
      buffer.size = 2 ^ (config.logDimension - config.oracles[o].logLift +
        config.oracles[o].logBatchSize) ∧
      encodeInterleaved (config.logDimension - config.oracles[o].logLift) config.logInvRate
        config.oracles[o].logBatchSize buffer =
        some (flattenComponents config components)[o.val]! := by
  let oracleCfg : AdditiveFri.Config := ⟨config.logDimension - config.oracles[o].logLift,
    config.logInvRate, config.oracles[o].logBatchSize, [], config.queryCount⟩
  have hLog : oracleCfg.logLength = config.toFri.logLength - config.oracles[o].logLift := by
    change config.logDimension - config.oracles[o].logLift + config.logInvRate =
      config.logDimension + config.logInvRate - config.oracles[o].logLift
    omega
  let reindex : Fin (2 ^ oracleCfg.logLength) ≃
      Fin (2 ^ (config.toFri.logLength - config.oracles[o].logLift)) :=
    finCongr (congrArg (2 ^ ·) hLog)
  let domain := reindex.toEmbedding.trans (localLaneDomain config hWidth o hLift)
  have hDom : ∀ i, domain i = gaoMateerPoint oracleCfg.logLength i.val := by
    intro i
    change gaoMateerPoint (config.toFri.logLength - config.oracles[o].logLift) i.val = _
    exact congrArg (fun n => gaoMateerPoint n i.val) hLog.symm
  let cw : Encoding.ColumnWord oracleCfg := fun i j => components o (reindex i) j
  have hCW : cw ∈ Encoding.interleavedCode oracleCfg domain := by
    intro j
    obtain ⟨p, hDegree, hEval⟩ := ReedSolomon.mem_code_iff_eval.mp (hCode j)
    exact ReedSolomon.mem_code_iff_eval.mpr ⟨p, hDegree, fun i => hEval (reindex i)⟩
  have hNonempty : 0 < oracleCfg.logLength := Nat.add_pos_right _ (NeZero.pos config.logInvRate)
  have hSize : oracleCfg.logLength < 128 := hLog ▸ (Nat.sub_le _ _).trans_lt hWidth
  obtain ⟨word, hEncode, hColumns⟩ :=
    Encoding.exists_encodeWitness_recoverPackedWitness oracleCfg hSize hNonempty
      domain hDom cw hCW
  obtain ⟨out, hOut, hSymbol⟩ := Encoding.encodeWitness_getD oracleCfg
    (Encoding.recoverPackedWitness oracleCfg cw) hEncode
  refine ⟨Array.ofFn (Encoding.recoverPackedWitness oracleCfg cw ∘
    finFunctionFinEquiv.symm), ?_, ?_⟩
  · rw [Array.size_ofFn]
    exact congrArg (2 ^ ·) (Nat.add_comm oracleCfg.logBatchSize oracleCfg.logDimension)
  · refine hOut.trans (congrArg some ?_)
    have hOutSize := Encoding.size_of_encodeInterleaved hOut
    have hConfigSize : 2 ^ oracleCfg.logInputLength = config.inputLength config.oracles[o] := by
      change 2 ^ (oracleCfg.logLength + oracleCfg.logBatchSize) = _
      rw [hLog, Config.inputLength]
    have hSlot : o.val < (flattenComponents config components).size := by
      simpa only [flattenComponents, Array.size_ofFn] using o.isLt
    rw [getElem!_pos (flattenComponents config components) o.val hSlot]
    simp only [flattenComponents, Array.getElem_ofFn]
    apply Array.ext
    · rw [Array.size_ofFn]
      exact hOutSize.trans hConfigSize
    · intro k hK hOther
      let inputIdx : Fin (2 ^ oracleCfg.logInputLength) := ⟨k, hOutSize ▸ hK⟩
      let pairInput : Fin (2 ^ (oracleCfg.logBatchSize + oracleCfg.logLength)) :=
        Fin.cast (by rw [AdditiveFri.Config.logInputLength, Nat.add_comm]) inputIdx
      let pair := splitLocalLane pairInput
      have hActual :
          Encoding.columns oracleCfg word pair.2 pair.1 = word inputIdx := by
        unfold Encoding.columns
        congr 1
        apply Fin.ext
        change pair.2.val * 2 ^ oracleCfg.logBatchSize + pair.1.val = inputIdx.val
        rw [Nat.mul_comm, Nat.add_comm]
        exact splitLocalLane_combine pairInput
      have hValue := congrFun (congrFun hColumns pair.2) pair.1
      rw [hActual, hSymbol inputIdx, Array.getD_eq_getD_getElem?, getElem?_pos out k hK,
        Option.getD_some] at hValue
      rw [Array.getElem_ofFn]
      refine hValue.trans ?_
      rfl

/-- A compatible codeword of the virtual input factors into exact encodings of local
buffers. Each component is within the unique-decoding radius of its own input word.
The buffers are obtained by inverting the encoding of the known local codewords. -/
theorem exists_encoded_virtual_decoding (config : Config) [NeZero config.logInvRate]
    (inputs : Array (Array Ghash)) (hWidth : config.toFri.logLength < 128)
    (hLift : ∀ o : Fin config.oracles.size, config.oracles[o].logLift ≤ config.logDimension)
    (wide : Fin (2 ^ config.toFri.logLength) ↪ Ghash)
    (hWide : ∀ i, wide i = gaoMateerPoint config.toFri.logLength i.val)
    {coded : Fin (2 ^ config.toFri.logLength) → Fin (2 ^ config.firstChallengeCount) → Ghash}
    (hNear : LaneCompatible wide (2 ^ config.logDimension) (virtualColumns config inputs) coded) :
    ∃ codewords : Array (Array Ghash), ∃ buffers : Fin config.oracles.size → Array Ghash,
      inputSizesMatch config codewords = true ∧
      (∀ o, (buffers o).size = 2 ^ (config.logDimension - config.oracles[o].logLift +
          config.oracles[o].logBatchSize) ∧
        encodeInterleaved (config.logDimension - config.oracles[o].logLift) config.logInvRate
          config.oracles[o].logBatchSize (buffers o) = codewords[o.val]?) ∧
      (∀ o, 2 * hammingDist (localColumns config inputs o) (localColumns config codewords o) <
        2 ^ (config.logDimension - config.oracles[o].logLift + config.logInvRate) -
        2 ^ (config.logDimension - config.oracles[o].logLift) + 1) ∧
      coded = virtualColumns config codewords := by
  obtain ⟨components, hComponents, hClose, hEq⟩ :=
    factor_virtual_decoding config inputs hWidth hLift wide hWide hNear
  choose buffers hSizes hCode using fun o =>
    exists_encoding_buffer config hWidth o (hLift o) components (hComponents o)
  refine ⟨flattenComponents config components, buffers, ?_, ?_, ?_, hEq⟩
  · simp only [inputSizesMatch, flattenComponents, Array.size_ofFn, beq_self_eq_true,
      Bool.true_and]
    apply Array.all_eq_true_iff_forall_mem.mpr
    intro entry hEntry
    obtain ⟨o, ho, rfl⟩ := Array.mem_iff_getElem.mp hEntry
    simp only [Array.getElem_zip, Array.getElem_ofFn, Array.size_ofFn, Fin.getElem_fin,
      beq_self_eq_true]
  · intro o
    refine ⟨hSizes o, ?_⟩
    have hOut : o.val < (flattenComponents config components).size := by
      simpa only [flattenComponents, Array.size_ofFn] using o.isLt
    simpa only [getElem!_pos (flattenComponents config components) o.val hOut,
      getElem?_pos (flattenComponents config components) o.val hOut] using hCode o
  · intro o
    rw [localColumns_flattenComponents]
    exact hClose o

private theorem flattenComponents_input (config : Config) (inputs : Array (Array Ghash))
    (hInputs : inputSizesMatch config inputs = true) :
    flattenComponents config (localColumns config inputs) = inputs := by
  have hCount : inputs.size = config.oracles.size :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp hInputs).1
  apply Array.ext
  · simp only [flattenComponents, Array.size_ofFn, hCount]
  · intro o ho hi
    let j : Fin config.oracles.size := ⟨o, hCount ▸ hi⟩
    have hSize := input_slot_size config inputs hInputs j
    have hIndex := getElem?_pos inputs o hi
    rw [hIndex, Option.getD_some] at hSize
    simp only [flattenComponents, Array.getElem_ofFn]
    apply Array.ext
    · rw [Array.size_ofFn]
      exact hSize.symm
    · intro k hk hk'
      rw [Array.getElem_ofFn]
      let q : Fin (config.inputLength config.oracles[j]) := ⟨k, hSize ▸ hk'⟩
      let pairInput : Fin (2 ^ (config.oracles[j].logBatchSize +
          (config.toFri.logLength - config.oracles[j].logLift))) :=
        Fin.cast (by simp only [Config.inputLength, Nat.add_comm]) q
      let pair := splitLocalLane pairInput
      change localColumns config inputs j pair.2 pair.1 = _
      have hIdx : pair.2.val * 2 ^ config.oracles[j].logBatchSize + pair.1.val = k := by
        rw [Nat.mul_comm, Nat.add_comm]
        exact splitLocalLane_combine pairInput
      change (inputs[o]?.getD #[]).getD _ 0 = _
      rw [hIndex, Option.getD_some, hIdx, Array.getD_eq_getD_getElem?,
        getElem?_pos inputs[o] k hk', Option.getD_some]

/-- The common virtual oracle retains every point of each original, well-shaped
input word: every local coordinate has a representative in the virtual word. -/
theorem eq_of_virtualColumns_eq (config : Config) {a b : Array (Array Ghash)}
    (ha : inputSizesMatch config a = true) (hb : inputSizesMatch config b = true)
    (hLift : ∀ o : Fin config.oracles.size, config.oracles[o].logLift ≤ config.toFri.logLength)
    (hEq : virtualColumns config a = virtualColumns config b) : a = b := by
  have hLocal : localColumns config a = localColumns config b := by
    funext o i j
    let point := liftCoordinate (Nat.sub_le config.toFri.logLength config.oracles[o].logLift) i
    have hPoint : dropLowOfLe (hLift o) point = i := by
      apply Fin.ext
      simpa only [point, dropLowOfLe_val, Nat.sub_sub_self (hLift o)] using
        liftCoordinate_divide (Nat.sub_le config.toFri.logLength config.oracles[o].logLift) i
    have h := congrFun (congrFun hEq point) (laneRepresentative config o j)
    rw [virtualColumns_laneRepresentative config a o (hLift o),
      virtualColumns_laneRepresentative config b o (hLift o), hPoint] at h
    exact h
  rw [← flattenComponents_input config a ha, ← flattenComponents_input config b hb, hLocal]

end Binius.Binius64.Batched
