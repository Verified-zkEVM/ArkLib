/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Fri.FirstClaims
import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Fri.Weights

/-!
# The virtual interleaved word of a batch

The first batch fold is a lane contraction of one word on the shared domain.
Its lane index consists of early lane bits, the oracle index, and later lane
bits, from low to high. A local oracle ignores the unused low bits of each
window and repeats positions according to its domain lift. Padding oracle
indices read zero.

This is a representation for the proof. The verifier still queries the
original words, and the identities do not assume those words are encodings.

## Main definitions

* `virtualInputSymbol`
* `virtualSlotSymbol`
* `virtualInterleavedSymbol`
* `virtualColumns`
* `virtualInterleavedInput`

## Main statements

* `size_virtualInterleavedWord`
* `getD_virtualInterleavedWord`
* `virtualInterleavedSymbol_parts`
* `fold_virtualInput_eq`
* `input_slot_size`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.AdditiveFri.Batch

open scoped BigOperators

variable {F : Type} [CommRing F]

/-- Read one local oracle at its lifted domain point and its shared lane coordinates. -/
def virtualInputSymbol (config : Config) (layout : OracleLayout) (word : Array F)
    (point early later : ℕ) : F :=
  let localEarly := early / 2 ^ (config.maxEarly - layout.logEarlyBatchSize)
  let localLater := later / 2 ^ (config.maxLater - layout.logLaterBatchSize)
  word.getD (layout.lowerIndex point * 2 ^ layout.logBatchSize +
    (localEarly + 2 ^ layout.logEarlyBatchSize * localLater)) 0

/-- Read the virtual interleaving with its three lane coordinates already separated. -/
def virtualSlotSymbol (config : Config) (inputs : Array (Array F))
    (point early oracle later : ℕ) : F :=
  match config.oracles[oracle]? with
  | none => 0
  | some layout => virtualInputSymbol config layout (inputs[oracle]?.getD #[]) point early later

/-- Read a common interleaved symbol, decoding the early, oracle-index and later bits
of its little-endian lane index. -/
def virtualInterleavedSymbol (config : Config) (inputs : Array (Array F))
    (point lane : ℕ) : F :=
  let earlyWidth := 2 ^ config.maxEarly
  let combined := lane / earlyWidth
  let oracleCount := 2 ^ config.logOracleCount
  virtualSlotSymbol config inputs point (lane % earlyWidth) (combined % oracleCount)
    (combined / oracleCount)

/-- The virtual word indexed by point and lane, in the form used for column distance. -/
def virtualColumns (config : Config) (inputs : Array (Array F)) :
    Fin (2 ^ config.toFri.logLength) → Fin (2 ^ config.firstChallengeCount) → F :=
  fun i j => virtualInterleavedSymbol config inputs i.val j.val

/-- The virtual input oracle, with the lane occupying the low bits of each index. -/
def virtualInterleavedInput (config : Config) (inputs : Array (Array F)) :
    Fin (2 ^ config.toFri.logInputLength) → F :=
  fun i =>
    virtualInterleavedSymbol config inputs (i.val / 2 ^ config.firstChallengeCount)
      (i.val % 2 ^ config.firstChallengeCount)

/-- The array supplied to the common interleaving fold. -/
def virtualInterleavedWord (config : Config) (inputs : Array (Array F)) : Array F :=
  Array.ofFn (virtualInterleavedInput config inputs)

/-- The virtual word has the input length of the common FRI configuration. -/
@[simp]
theorem size_virtualInterleavedWord (config : Config) (inputs : Array (Array F)) :
    (virtualInterleavedWord config inputs).size = 2 ^ config.toFri.logInputLength := by
  simp only [virtualInterleavedWord, Array.size_ofFn]

/-- The virtual word introduces only a representation change of its columns. -/
theorem getD_virtualInterleavedWord (config : Config) (inputs : Array (Array F))
    (i : Fin (2 ^ config.toFri.logLength)) (j : Fin (2 ^ config.firstChallengeCount)) :
    (virtualInterleavedWord config inputs).getD
      (i.val * 2 ^ config.firstChallengeCount + j.val) 0 = virtualColumns config inputs i j := by
  let width := 2 ^ config.firstChallengeCount
  have h : i.val * width + j.val < 2 ^ config.toFri.logInputLength := by
    rw [AdditiveFri.Config.logInputLength, pow_add]
    calc
      _ < i.val * width + width := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * width := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_right width i.isLt
  have hDiv : (i.val * width + j.val) / width = i.val := by
    rw [Nat.mul_comm i.val width, Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hMod : (i.val * width + j.val) % width = j.val := by
    rw [Nat.mul_comm i.val width, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  dsimp only [width] at h hDiv hMod
  simp only [virtualInterleavedWord, virtualInterleavedInput, virtualColumns,
    Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left h, Option.getD_some, hDiv, hMod]

/-- Packing the lane indices recovers the virtual slot symbol. -/
theorem virtualInterleavedSymbol_parts (config : Config) (inputs : Array (Array F))
    (point : ℕ) (early : Fin (2 ^ config.maxEarly)) (oracle : Fin (2 ^ config.logOracleCount))
    (later : ℕ) :
    virtualInterleavedSymbol config inputs point
      (2 ^ config.maxEarly * (2 ^ config.logOracleCount * later + oracle.val) + early.val) =
      virtualSlotSymbol config inputs point early.val oracle.val later := by
  simp only [virtualInterleavedSymbol, Nat.mul_add_mod, Nat.mod_eq_of_lt early.isLt,
    Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt early.isLt, Nat.add_zero,
    Nat.mod_eq_of_lt oracle.isLt, Nat.div_eq_of_lt oracle.isLt]

/-- The full early within-oracle challenge window. -/
def earlyWindow (config : Config) (challenges : Array F) : Array F :=
  challenges.extract 0 config.maxEarly

/-- The full later within-oracle challenge window. -/
def laterWindow (config : Config) (challenges : Array F) : Array F :=
  challenges.extract (config.maxEarly + config.logOracleCount) config.firstChallengeCount

omit [CommRing F] in
private theorem split_windows (config : Config) (challenges : Array F)
    (hCount : challenges.size = config.firstChallengeCount) :
    earlyWindow config challenges ++ (oracleWindow config challenges ++
      laterWindow config challenges) = challenges := by
  have hEarly : config.maxEarly ≤ config.maxEarly + config.logOracleCount :=
    Nat.le_add_right _ _
  have hLater : config.maxEarly + config.logOracleCount ≤ challenges.size := by
    rw [hCount]
    exact Nat.le_add_right _ _
  simp only [earlyWindow, oracleWindow, laterWindow, Array.extract_append_extract,
    min_eq_left hEarly, Nat.zero_min, ← hCount, max_eq_right hLater,
    max_eq_right (hEarly.trans hLater)]
  exact Array.extract_eq_self_of_le le_rfl

omit [CommRing F] in
private theorem size_windows (config : Config) (challenges : Array F)
    (hCount : challenges.size = config.firstChallengeCount) :
    (earlyWindow config challenges).size = config.maxEarly ∧
    (oracleWindow config challenges).size = config.logOracleCount ∧
    (laterWindow config challenges).size = config.maxLater := by
  simp only [earlyWindow, oracleWindow, laterWindow, Array.size_extract, hCount,
    Config.firstChallengeCount]
  omega

private theorem two_windows_sum (low high : Array F) (table : ℕ → ℕ → F) :
    (∑ i : Fin (2 ^ (low ++ high).size),
      table (i.val % 2 ^ low.size) (i.val / 2 ^ low.size) * oracleWeight (low ++ high) i.val) =
      ∑ a : Fin (2 ^ low.size), ∑ b : Fin (2 ^ high.size),
        table a.val b.val * (oracleWeight low a.val * oracleWeight high b.val) := by
  rw [weighted_sum_append low high
    (fun i => table (i % 2 ^ low.size) (i / 2 ^ low.size))]
  simp only [Nat.mul_add_mod, Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (Fin.isLt _), Nat.mod_eq_of_lt (Fin.isLt _), Nat.add_zero]

private theorem sum_drop_unused_low (low high : Array F) (table : ℕ → F) :
    (∑ i : Fin (2 ^ (low ++ high).size),
      table (i.val / 2 ^ low.size) * oracleWeight (low ++ high) i.val) =
    ∑ i : Fin (2 ^ high.size), table i.val * oracleWeight high i.val := by
  simpa only [foldLanes_ofFn_eq_sum] using ignored_low_bits_fold low high table

private theorem three_windows_sum (early outer later : Array F) (table : ℕ → ℕ → ℕ → F) :
    (∑ i : Fin (2 ^ (early ++ (outer ++ later)).size),
      table (i.val % 2 ^ early.size) (i.val / 2 ^ early.size % 2 ^ outer.size)
        (i.val / 2 ^ early.size / 2 ^ outer.size) *
          oracleWeight (early ++ (outer ++ later)) i.val) =
    ∑ o : Fin (2 ^ outer.size), oracleWeight outer o.val *
      ∑ a : Fin (2 ^ early.size), ∑ b : Fin (2 ^ later.size),
        table a.val o.val b.val * (oracleWeight early a.val * oracleWeight later b.val) := by
  rw [two_windows_sum early (outer ++ later) (fun a j =>
    table a (j % 2 ^ outer.size) (j / 2 ^ outer.size))]
  calc
    _ = ∑ a : Fin (2 ^ early.size), oracleWeight early a.val *
        ∑ k : Fin (2 ^ (outer ++ later).size),
          table a.val (k.val % 2 ^ outer.size) (k.val / 2 ^ outer.size) *
            oracleWeight (outer ++ later) k.val := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a : Fin (2 ^ early.size), ∑ o : Fin (2 ^ outer.size), ∑ b : Fin (2 ^ later.size),
        oracleWeight outer o.val *
          (table a.val o.val b.val * (oracleWeight early a.val * oracleWeight later b.val)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [two_windows_sum outer later (fun o b => table a.val o b), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]

private theorem restrict_two_windows (earlySkip earlyKeep laterSkip laterKeep : Array F)
    (table : ℕ → ℕ → F) :
    (∑ a : Fin (2 ^ (earlySkip ++ earlyKeep).size),
      ∑ b : Fin (2 ^ (laterSkip ++ laterKeep).size),
        table (a.val / 2 ^ earlySkip.size) (b.val / 2 ^ laterSkip.size) *
          (oracleWeight (earlySkip ++ earlyKeep) a.val *
            oracleWeight (laterSkip ++ laterKeep) b.val)) =
    ∑ a : Fin (2 ^ earlyKeep.size), ∑ b : Fin (2 ^ laterKeep.size),
      table a.val b.val * (oracleWeight earlyKeep a.val * oracleWeight laterKeep b.val) := by
  calc
    _ = ∑ a : Fin (2 ^ (earlySkip ++ earlyKeep).size),
        (∑ b : Fin (2 ^ (laterSkip ++ laterKeep).size),
          table (a.val / 2 ^ earlySkip.size) (b.val / 2 ^ laterSkip.size) *
            oracleWeight (laterSkip ++ laterKeep) b.val) *
              oracleWeight (earlySkip ++ earlyKeep) a.val := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a : Fin (2 ^ (earlySkip ++ earlyKeep).size),
        (∑ b : Fin (2 ^ laterKeep.size), table (a.val / 2 ^ earlySkip.size) b.val *
          oracleWeight laterKeep b.val) * oracleWeight (earlySkip ++ earlyKeep) a.val := by
      simp_rw [sum_drop_unused_low laterSkip laterKeep (table _)]
    _ = ∑ a : Fin (2 ^ earlyKeep.size),
        (∑ b : Fin (2 ^ laterKeep.size), table a.val b.val * oracleWeight laterKeep b.val) *
            oracleWeight earlyKeep a.val :=
      sum_drop_unused_low earlySkip earlyKeep (fun a => ∑ b : Fin (2 ^ laterKeep.size),
        table a b.val * oracleWeight laterKeep b.val)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring

/-! ### Virtual input folding -/
/-- Summing the common early and later lanes of one lifted input gives exactly the
local lane fold at the routed domain point, without any code membership hypothesis. -/
theorem fold_virtualInput_eq (config : Config) (layout : OracleLayout)
    (word challenges : Array F) (hCount : challenges.size = config.firstChallengeCount)
    (hEarly : layout.logEarlyBatchSize ≤ config.maxEarly)
    (hLater : layout.logLaterBatchSize ≤ config.maxLater)
    (hLift : layout.logLift ≤ config.toFri.logLength)
    (hWord : word.size = config.inputLength layout) (q : Fin (2 ^ config.toFri.logLength)) :
    (∑ a : Fin (2 ^ (earlyWindow config challenges).size),
      ∑ b : Fin (2 ^ (laterWindow config challenges).size),
        virtualInputSymbol config layout word q.val a.val b.val *
          (oracleWeight (earlyWindow config challenges) a.val *
            oracleWeight (laterWindow config challenges) b.val)) =
    let start := layout.lowerIndex q.val * 2 ^ layout.logBatchSize
    AdditiveFri.foldLanes (word.extract start (start + 2 ^ layout.logBatchSize))
      (laneChallenges config layout challenges) := by
  let eCut := config.maxEarly - layout.logEarlyBatchSize
  let lStart := config.maxEarly + config.logOracleCount
  let lCut := config.firstChallengeCount - layout.logLaterBatchSize
  let eSkip := challenges.extract 0 eCut
  let eKeep := challenges.extract eCut config.maxEarly
  let lSkip := challenges.extract lStart lCut
  let lKeep := challenges.extract lCut config.firstChallengeCount
  have hE : eSkip ++ eKeep = earlyWindow config challenges := by
    have hCut : eCut ≤ config.maxEarly := Nat.sub_le _ _
    simp only [eSkip, eKeep, earlyWindow, Array.extract_append_extract, Nat.zero_min,
      max_eq_right hCut]
  have hL : lSkip ++ lKeep = laterWindow config challenges := by
    have hStart : lStart ≤ lCut := by dsimp [lStart, lCut, Config.firstChallengeCount]; omega
    have hEnd : lCut ≤ config.firstChallengeCount := Nat.sub_le _ _
    simp only [lSkip, lKeep, laterWindow, Array.extract_append_extract, min_eq_left hStart,
      max_eq_right hEnd, lStart]
  have heSkip : eSkip.size = eCut := by
    simp only [eSkip, Array.size_extract, hCount, Nat.sub_zero]
    dsimp [eCut, Config.firstChallengeCount]
    omega
  have hlSkip : lSkip.size = config.maxLater - layout.logLaterBatchSize := by
    simp only [lSkip, Array.size_extract, hCount]
    dsimp [lStart, lCut, Config.firstChallengeCount]
    omega
  have heKeep : eKeep.size = layout.logEarlyBatchSize := by
    simp only [eKeep, Array.size_extract, hCount]
    dsimp [eCut, Config.firstChallengeCount]
    omega
  have hlKeep : lKeep.size = layout.logLaterBatchSize := by
    simp only [lKeep, Array.size_extract, hCount, min_self]
    dsimp [lCut, Config.firstChallengeCount]
    omega
  let start := layout.lowerIndex q.val * 2 ^ layout.logBatchSize
  let cell := fun i => word.getD (start + i) 0
  have hDrop := restrict_two_windows eSkip eKeep lSkip lKeep
    (fun a b => cell (a + 2 ^ layout.logEarlyBatchSize * b))
  rw [hE, hL, heSkip, hlSkip] at hDrop
  refine hDrop.trans ?_
  have hPairs := weighted_sum_append eKeep lKeep cell
  simp only [heKeep, Nat.add_comm (_ * _) _] at hPairs
  rw [← hPairs]
  let width := 2 ^ layout.logBatchSize
  let block := word.extract start (start + width)
  let localChallenges := eKeep ++ lKeep
  have hLocal : localChallenges.size = layout.logBatchSize := by
    simp only [localChallenges, Array.size_append, heKeep, hlKeep, OracleLayout.logBatchSize]
  have hEnd : start + width ≤ word.size := by
    have hFull : word.size = 2 ^ (config.toFri.logLength - layout.logLift) * width := by
      rw [hWord, Config.inputLength, pow_add]
    rw [hFull]
    unfold start
    change layout.lowerIndex q.val * width + width ≤ _
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (layout.lowerIndex_lt hLift q.isLt)
  have hBlock : block.size = 2 ^ localChallenges.size := by
    rw [hLocal]
    simp only [block, Array.size_extract_of_le hEnd, Nat.add_sub_cancel_left, width]
  change _ = AdditiveFri.foldLanes block localChallenges
  rw [foldLanes_eq_sum localChallenges block hBlock]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hCell : start + j.val < word.size := by
    have hj : j.val < width := by
      change j.val < 2 ^ layout.logBatchSize
      rw [← hLocal]
      exact j.isLt
    omega
  rw [Array.getElem_extract]
  simp only [cell, localChallenges, Array.getD_eq_getD_getElem?,
    getElem?_pos word (start + j.val) hCell, Option.getD_some]

omit [CommRing F] in
/-- A matching input has the prescribed length at each oracle slot. -/
theorem input_slot_size (config : Config) (inputs : Array (Array F))
    (hInputs : inputSizesMatch config inputs = true) (i : Fin config.oracles.size) :
    (inputs[i.val]?.getD #[]).size = config.inputLength config.oracles[i] := by
  simp only [inputSizesMatch, Bool.and_eq_true, beq_iff_eq] at hInputs
  have hIn : i.val < inputs.size := hInputs.1.symm ▸ i.isLt
  have hZip : i.val < (inputs.zip config.oracles).size := by
    simpa only [Array.size_zip, hInputs.1, min_self] using i.isLt
  have hShape := Array.all_eq_true_iff_forall_mem.mp hInputs.2 _ (Array.getElem_mem hZip)
  simp only [getElem?_pos inputs i.val hIn, Option.getD_some]
  simpa only [Array.getElem_zip, beq_iff_eq, Fin.getElem_fin] using hShape

private theorem slot_logLift_le_logLength (config : Config) (hConfig : config.isValid = true)
    (i : Fin config.oracles.size) : config.oracles[i].logLift ≤ config.toFri.logLength := by
  simp only [Config.isValid, Bool.and_eq_true] at hConfig
  have hLift := Array.all_eq_true_iff_forall_mem.mp hConfig.2 _ (Array.getElem_mem i.isLt)
  exact (of_decide_eq_true hLift).trans (Nat.le_add_right _ _)

/-- A pointwise claim of the array verifier is the lane fold of the virtual word
at the same point. This holds for arbitrary words of the prescribed sizes. -/
theorem pointwiseClaim_eq_fold_virtual_lanes (config : Config) (inputs : Array (Array F))
    (challenges : Array F) (hConfig : config.isValid = true)
    (hInputs : inputSizesMatch config inputs = true)
    (hCount : challenges.size = config.firstChallengeCount) (q : Fin (2 ^ config.toFri.logLength)) :
    pointwiseClaim config inputs challenges q.val =
      AdditiveFri.foldLanes (Array.ofFn fun j : Fin (2 ^ challenges.size) =>
        virtualInterleavedSymbol config inputs q.val j.val) challenges := by
  let early := earlyWindow config challenges
  let outer := oracleWindow config challenges
  let later := laterWindow config challenges
  obtain ⟨hEarly, hOuter, _⟩ := size_windows config challenges hCount
  have hSplit := split_windows config challenges hCount
  let contribution (o : ℕ) := oracleWeight outer o *
    ∑ a : Fin (2 ^ early.size), ∑ b : Fin (2 ^ later.size),
      virtualSlotSymbol config inputs q.val a.val o b.val *
        (oracleWeight early a.val * oracleWeight later b.val)
  have hFold : AdditiveFri.foldLanes (Array.ofFn fun j : Fin (2 ^ challenges.size) =>
      virtualInterleavedSymbol config inputs q.val j.val) challenges =
      ∑ o : Fin (2 ^ outer.size), contribution o.val := by
    rw [foldLanes_ofFn_eq_sum]
    have hSplit' : early ++ (outer ++ later) = challenges := hSplit
    have hEarly' : early.size = config.maxEarly := hEarly
    have hOuter' : outer.size = config.logOracleCount := hOuter
    let term (j : ℕ) := virtualInterleavedSymbol config inputs q.val j * oracleWeight challenges j
    change (∑ j : Fin (2 ^ challenges.size), term j.val) = _
    calc
      _ = ∑ j : Fin (2 ^ (early ++ (outer ++ later)).size), term j.val := by rw [hSplit']
      _ = _ := by
        refine Eq.trans ?_
          (three_windows_sum early outer later (virtualSlotSymbol config inputs q.val))
        apply Finset.sum_congr rfl
        intro j _
        have hWeight := congrArg (fun cs : Array F => oracleWeight cs j.val) hSplit'.symm
        simp only [term, virtualInterleavedSymbol, hEarly', hOuter']
        rw [hWeight]
  have hCountOracles : config.oracles.size ≤ 2 ^ outer.size := by
    change config.oracles.size ≤ 2 ^ (oracleWindow config challenges).size
    rw [hOuter]
    exact config.oracle_count_le_pow
  symm
  rw [pointwiseClaim_eq_sum, hFold]
  calc
    (∑ o : Fin (2 ^ outer.size), contribution o.val) =
        ∑ o : Fin config.oracles.size, contribution o.val := by
      rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
      symm
      apply Finset.sum_subset (Finset.range_mono hCountOracles)
      intro o _ ho
      have hOut : ¬ o < config.oracles.size := fun h => ho (Finset.mem_range.mpr h)
      simp only [contribution, virtualSlotSymbol, getElem?_neg config.oracles o hOut,
        zero_mul, Finset.sum_const_zero, mul_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [contribution, virtualSlotSymbol, getElem?_pos config.oracles i.val i.isLt,
        oracleContribution]
      apply congrArg (oracleWeight outer i.val * ·)
      exact fold_virtualInput_eq config config.oracles[i] (inputs[i.val]?.getD #[]) challenges
        hCount (config.logEarlyBatchSize_le_maxEarly i) (config.logLaterBatchSize_le_maxLater i)
        (slot_logLift_le_logLength config hConfig i) (input_slot_size config inputs hInputs i) q

/-- The first query reads the scalar lane contraction of the virtual interleaved word. -/
theorem pointwiseClaim_eq_foldInterleaved_virtual (config : Config) (inputs : Array (Array F))
    (challenges : Array F) (hConfig : config.isValid = true)
    (hInputs : inputSizesMatch config inputs = true)
    (hCount : challenges.size = config.firstChallengeCount) (q : Fin (2 ^ config.toFri.logLength)) :
    pointwiseClaim config inputs challenges q.val =
      (AdditiveFri.foldInterleaved config.toFri.logLength (virtualInterleavedWord config inputs)
        challenges).getD q.val 0 := by
  let word := virtualInterleavedWord config inputs
  let width := 2 ^ challenges.size
  have hFull : word.size = 2 ^ config.toFri.logLength * width := by
    have hBatch : config.toFri.logBatchSize = config.firstChallengeCount := rfl
    dsimp only [word, width]
    rw [size_virtualInterleavedWord, AdditiveFri.Config.logInputLength, hBatch, hCount, pow_add]
  have hEnd : (q.val + 1) * width ≤ word.size :=
    hFull ▸ Nat.mul_le_mul_right width q.isLt
  have hExtract : word.extract (q.val * width) ((q.val + 1) * width) =
      Array.ofFn fun j : Fin width => virtualInterleavedSymbol config inputs q.val j.val := by
    rw [Nat.add_mul, Nat.one_mul] at hEnd ⊢
    apply Array.ext
    · simp only [Array.size_extract_of_le hEnd, Nat.add_sub_cancel_left, Array.size_ofFn]
    · intro j _ hJ
      have hj : j < width := by simpa only [Array.size_ofFn] using hJ
      have hRead : q.val * width + j < word.size := by omega
      let lane : Fin (2 ^ config.firstChallengeCount) := ⟨j, by
        simpa only [width, hCount] using hj⟩
      have hSymbol :
          word.getD (q.val * width + j) 0 = virtualInterleavedSymbol config inputs q.val j := by
        have h := getD_virtualInterleavedWord config inputs q lane
        simpa only [word, width, hCount, virtualColumns, lane] using h
      rw [Array.getElem_extract, Array.getElem_ofFn]
      simpa only [Array.getD_eq_getD_getElem?, getElem?_pos word (q.val * width + j) hRead,
        Option.getD_some] using hSymbol
  rw [AdditiveFri.foldInterleaved, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    dite_eq_left q.isLt, Option.getD_some]
  change _ = AdditiveFri.foldLanes (word.extract (q.val * width) ((q.val + 1) * width)) challenges
  rw [hExtract]
  exact pointwiseClaim_eq_fold_virtual_lanes config inputs challenges hConfig hInputs hCount q

/-- The batched reader computes the same claims as querying one virtually interleaved
word and folding its lanes. The original batch reader remains unchanged. -/
theorem firstClaimsM_eq_map_virtual {m : Type → Type*} [Monad m] [LawfulMonad m]
    (config : Config) (inputs : Array (Array F)) (read : ℕ → ℕ → OptionT m F)
    (hRead : ∀ oracle i, read oracle i = OptionT.mk (pure (inputs[oracle]?.bind (·[i]?))))
    (challenges : Array F) (queries : Array ℕ)
    (hConfig : config.isValid = true) (hInputs : inputSizesMatch config inputs = true)
    (hCount : challenges.size = config.firstChallengeCount)
    (hQueries : ∀ q ∈ queries, q < 2 ^ config.toFri.logLength) :
    firstClaimsM config read challenges queries =
      pure (queries.map fun q => (q, (AdditiveFri.foldInterleaved config.toFri.logLength
        (virtualInterleavedWord config inputs) challenges).getD q 0)) := by
  rw [firstClaimsM_eq_map_pointwiseClaim config inputs read hRead challenges queries hConfig
    hInputs hCount hQueries]
  congr 1
  apply Array.map_congr_left
  intro q hq
  exact congrArg (q, ·)
    (pointwiseClaim_eq_foldInterleaved_virtual config inputs challenges hConfig hInputs hCount
      ⟨q, hQueries q hq⟩)

/-- The full first word of the batch is the lane fold of the common virtual word. -/
theorem firstWord_eq_some_foldInterleaved_virtual (config : Config) (inputs : Array (Array F))
    (challenges : Array F) (hConfig : config.isValid = true)
    (hInputs : inputSizesMatch config inputs = true)
    (hCount : challenges.size = config.firstChallengeCount) :
    firstWord config inputs challenges = some (AdditiveFri.foldInterleaved config.toFri.logLength
      (virtualInterleavedWord config inputs) challenges) := by
  rw [firstWord_eq_map_pointwiseClaim config inputs challenges hConfig hInputs hCount]
  congr 1
  apply Array.ext
  · simp only [Array.size_map, Array.size_range, AdditiveFri.foldInterleaved, Array.size_ofFn]
  · intro j hLeft hRight
    let q : Fin (2 ^ config.toFri.logLength) := ⟨j, by
      simpa only [Array.size_map, Array.size_range] using hLeft⟩
    have h := pointwiseClaim_eq_foldInterleaved_virtual config inputs challenges hConfig
      hInputs hCount q
    rw [Array.getElem_map, Array.getElem_range]
    have hRead := getElem?_pos (AdditiveFri.foldInterleaved config.toFri.logLength
      (virtualInterleavedWord config inputs) challenges) j hRight
    simpa only [q, Array.getD_eq_getD_getElem?, hRead, Option.getD_some] using h

end Binius.Binius64.AdditiveFri.Batch
