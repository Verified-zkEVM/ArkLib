/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Suffix.SumcheckState
public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Suffix.FieldSchedule
public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Lift.LaneSoundness
public import ArkLib.ProofSystem.Binius.Binius64.Domain.TypedFold
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Soundness.Incremental
import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Suffix.FriTrace

/-!
# Folding transitions in the Binius64 knowledge tree

At a lane challenge, the number of remaining lanes drops without changing the
evaluation domain. At a Reed–Solomon challenge, the block's source word was already
sent and only the block's challenge prefix changes.

## Main definitions

* `laneDomain`
* `laneNear`
* `laneBad`
* `ScalarFoldBlock`
* `ScalarFoldBlock.ofPrefix`

## Main statements

* `laneNear_empty_iff`
* `laneNear_full_iff`
* `laneBad_empty`
* `laneBad_push_of_batch_finished`
* `prob_laneBad_fresh_le`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.LiftedMultiOpening.Suffix

open AdditiveNTT BinaryBasefold Encoding OracleComp OracleSpec
open scoped Binius.Binius64 ENNReal

local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
local instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
local instance : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
  ⟨linearIndependent_gaoMateerBasis⟩
local instance : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩

variable {config : AdditiveFri.Config}

/-- The Gao–Mateer domain of the interleaved input, in the verifier's index order. -/
def laneDomain [NeZero config.logInvRate] (hDomain : config.logLength < 128) :
    Fin (2 ^ config.logLength) ↪ Ghash :=
  ⟨fun i => gaoMateerPoint config.logLength i.val,
    gaoMateerPoint_injective_on_fin _ hDomain (by
      have := NeZero.pos config.logInvRate
      simpa [AdditiveFri.Config.logLength] using Nat.add_pos_right config.logDimension this)⟩

private def laneNearOfLaneChallenges [NeZero config.logInvRate] (hDomain : config.logLength < 128)
    (input : Word Ghash config.logInputLength) (lanes : Array Ghash) : Prop :=
  ∃ cw, LaneCompatible (laneDomain hDomain) (2 ^ config.logDimension)
    (residualLaneWord config (Array.ofFn input) lanes (config.logBatchSize - lanes.size)) cw

/-- Proximity of the residual lane word after the lane challenges in the prefix. -/
@[no_expose]
def laneNear [NeZero config.logInvRate] (hDomain : config.logLength < 128)
    (input : Word Ghash config.logInputLength) (challenges : Array Ghash) : Prop :=
  laneNearOfLaneChallenges hDomain input (challenges.extract 0 config.logBatchSize)

/-- The lane event starts with proximity of the original interleaved input word. -/
theorem laneNear_empty_iff [NeZero config.logInvRate] (hDomain : config.logLength < 128)
    (input : Word Ghash config.logInputLength) :
    laneNear hDomain input #[] ↔ ∃ cw,
      LaneCompatible (laneDomain hDomain) (2 ^ config.logDimension)
        (residualLaneWord config (Array.ofFn input) #[] config.logBatchSize) cw := by
  rw [laneNear, Array.extract_eq_self_of_le (by simp)]
  unfold laneNearOfLaneChallenges
  rw [Array.size_empty, Nat.sub_zero]

/-- Once all lane challenges are available, proximity is measured on the scalar
word left by the lane fold. -/
theorem laneNear_full_iff [NeZero config.logInvRate] (hDomain : config.logLength < 128)
    (input : Word Ghash config.logInputLength) (challenges : Array Ghash)
    (hDone : config.logBatchSize ≤ challenges.size) :
    laneNear hDomain input challenges ↔ ∃ cw,
      LaneCompatible (laneDomain hDomain) (2 ^ config.logDimension)
        (residualLaneWord config (Array.ofFn input)
          (challenges.extract 0 config.logBatchSize) 0) cw := by
  unfold laneNear laneNearOfLaneChallenges
  rw [Array.size_extract_of_le hDone, Nat.sub_zero, Nat.sub_self]

/-- The lane phase reaches proximity from an input outside the decoding radius. -/
def laneBad [NeZero config.logInvRate] (hDomain : config.logLength < 128)
    (input : Word Ghash config.logInputLength) (challenges : Array Ghash) : Prop :=
  ¬ laneNear hDomain input #[] ∧ laneNear hDomain input challenges

/-- No lane bad event can occur before any challenge is drawn. -/
theorem laneBad_empty [NeZero config.logInvRate] (hDomain : config.logLength < 128)
    (input : Word Ghash config.logInputLength) : ¬ laneBad hDomain input #[] :=
  fun h => h.1 h.2

/-- Reed–Solomon and query challenges cannot change the completed lane event. -/
theorem laneBad_push_of_batch_finished [NeZero config.logInvRate]
    (hDomain : config.logLength < 128) (input : Word Ghash config.logInputLength)
    (challenges : Array Ghash) (c : Ghash) (hDone : config.logBatchSize ≤ challenges.size) :
    laneBad hDomain input (challenges.push c) ↔ laneBad hDomain input challenges := by
  simp only [laneBad, laneNear, Array.extract_push_of_le hDone]

/-- The fresh lane bad-event probability at a fixed prefix is at most the input's
number of domain points divided by the field size. -/
theorem prob_laneBad_fresh_le [NeZero config.logInvRate] (sample : SampleableType Ghash)
    (hDomain : config.logLength < 128) (input : Word Ghash config.logInputLength)
    (challenges : Array Ghash) (hLane : challenges.size < config.logBatchSize) :
    Pr{let c ← @uniformSample Ghash sample}[
      ¬ laneBad hDomain input challenges ∧ laneBad hDomain input (challenges.push c)] ≤
      (2 : ℝ≥0∞) ^ config.logLength / 2 ^ 128 := by
  classical
  let n := config.logBatchSize - (challenges.size + 1)
  have hBefore : config.logBatchSize - challenges.size = n + 1 := by dsimp [n]; omega
  have hExtract : challenges.extract 0 config.logBatchSize = challenges :=
    Array.extract_eq_self_of_le hLane.le
  have hExtractAfter (c : Ghash) :
      (challenges.push c).extract 0 config.logBatchSize = challenges.push c :=
    Array.extract_eq_self_of_le (by rw [Array.size_push]; omega)
  by_cases hFar : ¬ laneNear hDomain input challenges
  · have hFar' : ¬ ∃ d, LaneCompatible (laneDomain hDomain) (2 ^ config.logDimension)
        (residualLaneWord config (Array.ofFn input) challenges (n + 1)) d := by
      unfold laneNear at hFar
      rw [hExtract] at hFar
      unfold laneNearOfLaneChallenges at hFar
      rw [hBefore] at hFar
      exact hFar
    refine (prEvent_mono _ _ _ ?_).trans
      (prob_residual_lane_creates_compatibility_le sample config (laneDomain hDomain)
        (Array.ofFn input) challenges hFar')
    rintro c ⟨_, _, hNew⟩
    unfold laneNear at hNew
    rw [hExtractAfter c] at hNew
    unfold laneNearOfLaneChallenges at hNew
    rw [Array.size_push] at hNew
    exact hNew
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ ?_) zero_le
    intro c
    rintro ⟨hBeforeBad, hInitialFar, _⟩
    exact hBeforeBad ⟨hInitialFar, not_not.mp hFar⟩

/-- A word fixed before a scheduled Reed–Solomon block and the block's levels.
The source word is indexed as it is read by the array verifier. -/
structure ScalarFoldBlock (config : AdditiveFri.Config) where
  start : ℕ
  width : ℕ
  end_le : start + width ≤ config.logDimension
  word : Word Ghash (config.logLength - start)

/-- The block's source word as sent in the prefix. The length equality is supplied by
the commitment schedule. -/
def ScalarFoldBlock.ofPrefix (p : SuffixPrefix Ghash) (j : Fin p.words.size)
    (start width : ℕ) (hEnd : start + width ≤ config.logDimension)
    (hLength : p.words[j.val].1 = config.logLength - start) : ScalarFoldBlock config :=
  ⟨start, width, hEnd, fun i => p.words[j.val].2 (Fin.cast (congrArg (2 ^ ·) hLength.symm) i)⟩

/-- Lift the source word to its typed `sDomain` using the same ordering. -/
noncomputable def ScalarFoldBlock.typedWord [NeZero config.logInvRate]
    (block : ScalarFoldBlock config) (hDomain : config.logLength < 128) :
    let level : Fin 128 := ⟨block.start, by
      have := block.end_le
      unfold AdditiveFri.Config.logLength at hDomain
      omega⟩
    sDomain (ZMod 2) gaoMateerBasis hDomain level → Ghash :=
  fun x => block.word (sDomainFinEquiv (ZMod 2) gaoMateerBasis hDomain _
    (lt_rounds_add_rate_of_le_rounds (Nat.le_trans (Nat.le_add_right _ _) block.end_le)) x)

/-- The challenge prefix for this block, cut off at its destination. -/
def ScalarFoldBlock.challenges (block : ScalarFoldBlock config) (earlier : Array Ghash) :
    Array Ghash :=
  earlier.extract (config.logBatchSize + block.start)
    (config.logBatchSize + block.start + block.width)

/-- The incremental `BinaryBasefold` folding bad event measured on one fixed source word. -/
noncomputable def ScalarFoldBlock.badAt [NeZero config.logInvRate]
    (block : ScalarFoldBlock config) (hDomain : config.logLength < 128) (k : ℕ)
    (hWidth : k ≤ block.width) (rs : Fin k → Ghash) : Prop :=
  have hLevels : block.start + block.width < 128 := by
    have := block.end_le
    unfold AdditiveFri.Config.logLength at hDomain
    omega
  IncrementalFoldingBadEvent (ZMod 2) gaoMateerBasis
    (h_ℓ_add_R_rate := hDomain) (block_start_idx := ⟨block.start, by omega⟩)
    (ϑ := block.width) (midIdx := ⟨block.start + k, by omega⟩)
    (destIdx := ⟨block.start + block.width, hLevels⟩)
    k hWidth rfl rfl block.end_le (block.typedWord hDomain) rs

/-- Read the block challenges from the executable array. -/
noncomputable def ScalarFoldBlock.badOfChallenges [NeZero config.logInvRate]
    (block : ScalarFoldBlock config) (hDomain : config.logLength < 128) (rs : Array Ghash)
    (hWidth : rs.size ≤ block.width) : Prop :=
  block.badAt hDomain rs.size hWidth (fun j => rs.getD j.val 0)

/-- The event measured on the actual opening challenge prefix. -/
noncomputable def ScalarFoldBlock.bad [NeZero config.logInvRate] (block : ScalarFoldBlock config)
    (hDomain : config.logLength < 128) (earlier : Array Ghash) : Prop :=
  block.badOfChallenges hDomain (block.challenges earlier) (by
    simp only [ScalarFoldBlock.challenges, Array.size_extract]
    omega)

/-- A block's event is false as soon as its source word is sent and before any
challenges for that block are sampled. -/
theorem ScalarFoldBlock.not_bad_of_before_start [NeZero config.logInvRate]
    (block : ScalarFoldBlock config) (hDomain : config.logLength < 128) (earlier : Array Ghash)
    (hStart : earlier.size ≤ config.logBatchSize + block.start) :
    ¬ block.bad hDomain earlier := by
  have hEmpty : (block.challenges earlier).size = 0 := by
    simp only [ScalarFoldBlock.challenges, Array.size_extract]
    omega
  unfold ScalarFoldBlock.bad ScalarFoldBlock.badOfChallenges ScalarFoldBlock.badAt
  exact not_incrementalFoldingBadEvent_zero (ZMod 2) gaoMateerBasis _ _
    hEmpty (show block.start + (block.challenges earlier).size = block.start by omega)
    rfl block.end_le _ _

/-- After every challenge of the block, the incremental event is the completed
`BinaryBasefold` folding bad event for the same committed word. -/
theorem ScalarFoldBlock.badAt_full_iff [NeZero config.logInvRate]
    (block : ScalarFoldBlock config) (hDomain : config.logLength < 128)
    (rs : Fin block.width → Ghash) :
    let level : Fin 128 := ⟨block.start, by
      have := block.end_le
      unfold AdditiveFri.Config.logLength at hDomain
      omega⟩
    let dest : Fin 128 := ⟨block.start + block.width, by
      have := block.end_le
      unfold AdditiveFri.Config.logLength at hDomain
      omega⟩
    block.badAt hDomain block.width le_rfl rs ↔
      FoldingBadEvent (ZMod 2) gaoMateerBasis level block.width
        (destIdx := dest) rfl block.end_le (block.typedWord hDomain) rs := by
  exact incrementalFoldingBadEvent_full_iff (ZMod 2) gaoMateerBasis _ rfl rfl block.end_le _ _

private theorem ScalarFoldBlock.badOfChallenges_push_iff [NeZero config.logInvRate]
    (block : ScalarFoldBlock config) (hDomain : config.logLength < 128) (rs : Array Ghash)
    (hLt : rs.size < block.width) (c : Ghash)
    (hWidth : (rs.push c).size ≤ block.width) :
    block.badOfChallenges hDomain (rs.push c) hWidth ↔
      block.badAt hDomain (rs.size + 1) hLt (Fin.snoc (fun j => rs.getD j.val 0) c) := by
  have hRep (k : ℕ) (hk : k = rs.size + 1) (hLe : k ≤ block.width) :
      block.badAt hDomain k hLe (fun j => (rs.push c).getD j.val 0) ↔
        block.badAt hDomain (rs.size + 1) hLt (Fin.snoc (fun j => rs.getD j.val 0) c) := by
    subst k
    rw [challenge_values_push_eq_snoc]
  exact hRep _ (Array.size_push c) hWidth

private theorem ScalarFoldBlock.prob_badOfChallenges_fresh_le [NeZero config.logInvRate]
    (sample : SampleableType Ghash) (block : ScalarFoldBlock config)
    (hDomain : config.logLength < 128) (rs : Array Ghash) (hLt : rs.size < block.width) :
    Pr{let c ← @uniformSample Ghash sample}[
      ¬ block.badOfChallenges hDomain rs hLt.le ∧
        block.badOfChallenges hDomain (rs.push c) (by rw [Array.size_push]; exact hLt)] ≤
      (2 : ℝ≥0∞) ^ (config.logLength - (block.start + block.width)) / 2 ^ 128 := by
  let := sample
  have hEnd := block.end_le
  have hLength := hDomain
  unfold AdditiveFri.Config.logLength at hLength
  let : NeZero config.logDimension := ⟨by omega⟩
  let dest : Fin 128 := ⟨block.start + block.width, by omega⟩
  have hBound := prob_incrementalFoldingBadEvent_fresh_le (ZMod 2) gaoMateerBasis
    (h_ℓ_add_R_rate := hDomain) (ϑ := block.width) ⟨block.start, by omega⟩
    (midIdx_i := ⟨block.start + rs.size, by omega⟩)
    (midIdx_i_succ := ⟨block.start + (rs.size + 1), by omega⟩) (destIdx := dest)
    rs.size hLt rfl rfl rfl hEnd (block.typedWord hDomain) (fun j => rs.getD j.val 0)
  rw [sDomain_card (ZMod 2) gaoMateerBasis hDomain dest
    (lt_rounds_add_rate_of_le_rounds hEnd), ZMod.card,
    Fintype.card_congr BF128Ghash.equivBitVec, Fintype.card_bitVec] at hBound
  have hCompare := prEvent_mono (@uniformSample Ghash sample)
    (fun c => ¬ block.badOfChallenges hDomain rs hLt.le ∧
      block.badOfChallenges hDomain (rs.push c) (by rw [Array.size_push]; exact hLt))
    (fun c => ¬ block.badOfChallenges hDomain rs hLt.le ∧
      block.badAt hDomain (rs.size + 1) hLt (Fin.snoc (fun j => rs.getD j.val 0) c))
    (fun c ⟨hOld, hNew⟩ =>
      ⟨hOld, (block.badOfChallenges_push_iff hDomain rs hLt c _).mp hNew⟩)
  exact hCompare.trans (by simpa only [dest, AdditiveFri.Config.logLength, Nat.cast_pow,
    Nat.cast_ofNat,
    ScalarFoldBlock.badOfChallenges, ScalarFoldBlock.badAt] using hBound)

/-! ### Active scalar fold blocks -/
/-- When the prefix has reached the block, but has not yet finished it, appending one
field challenge extends its block slice by that challenge. -/
theorem ScalarFoldBlock.challenges_push_of_active (block : ScalarFoldBlock config)
    (earlier : Array Ghash) (c : Ghash)
    (hStart : config.logBatchSize + block.start ≤ earlier.size)
    (hEnd : earlier.size < config.logBatchSize + block.start + block.width) :
    block.challenges (earlier.push c) = (block.challenges earlier).push c := by
  rw [ScalarFoldBlock.challenges, ScalarFoldBlock.challenges, Array.extract_push,
    ite_eq_right (Nat.not_le.mpr hEnd), ite_eq_left hStart, Array.extract_of_size_lt hEnd]

/-- A fresh field challenge in a scheduled scalar folding block changes its bad event
from false to true with probability at most the destination-domain size over the field size.
The word and challenges in the prefix are fixed before sampling. -/
theorem ScalarFoldBlock.prob_bad_fresh_le [NeZero config.logInvRate]
    (sample : SampleableType Ghash) (block : ScalarFoldBlock config)
    (hDomain : config.logLength < 128) (earlier : Array Ghash)
    (hStart : config.logBatchSize + block.start ≤ earlier.size)
    (hEnd : earlier.size < config.logBatchSize + block.start + block.width) :
    Pr{let c ← @uniformSample Ghash sample}[
      ¬ block.bad hDomain earlier ∧ block.bad hDomain (earlier.push c)] ≤
      (2 : ℝ≥0∞) ^ (config.logLength - (block.start + block.width)) / 2 ^ 128 := by
  let rs := block.challenges earlier
  have hLt : rs.size < block.width := by
    simp only [rs, ScalarFoldBlock.challenges, Array.size_extract]
    omega
  refine (prEvent_mono _ _ _ ?_).trans (block.prob_badOfChallenges_fresh_le sample hDomain rs hLt)
  intro c
  rintro ⟨hOld, hNew⟩
  refine ⟨hOld, ?_⟩
  simpa only [ScalarFoldBlock.bad, block.challenges_push_of_active earlier c hStart hEnd] using hNew

/-- Later samples do not change the event of a completed block. -/
theorem ScalarFoldBlock.bad_push_of_finished [NeZero config.logInvRate]
    (block : ScalarFoldBlock config) (hDomain : config.logLength < 128) (earlier : Array Ghash)
    (c : Ghash) (hEnd : config.logBatchSize + block.start + block.width ≤ earlier.size) :
    block.bad hDomain (earlier.push c) ↔ block.bad hDomain earlier := by
  have hSame : block.challenges (earlier.push c) = block.challenges earlier := by
    apply Array.extract_push_of_le hEnd
  have hTransport (a b : Array Ghash) (ha : a.size ≤ block.width) (hb : b.size ≤ block.width)
      (he : a = b) : block.badOfChallenges hDomain a ha ↔ block.badOfChallenges hDomain b hb := by
    subst b
    rfl
  exact hTransport _ _ _ _ hSame

/-- Read a committed block source from a prefix. A source is available only at its
scheduled length and level. -/
def SuffixPrefix.scalarBlockAt (p : SuffixPrefix Ghash) (hValid : config.isValid = true)
    (j : ℕ) : Option (ScalarFoldBlock config) := do
  let ⟨length, word⟩ ← p.words[j]?
  if hj : j ≤ config.foldArities.length then
    if hLength : length = config.logLength - commitLevel config j then
      some ⟨commitLevel config j, blockWidthAt config j,
        commitLevel_add_width_le_dimension config hValid j hj,
        fun i => word (Fin.cast (congrArg (2 ^ ·) hLength.symm) i)⟩
    else none
  else none

/-- At a known valid word slot, the optional lookup is the typed source already present in
the prefix. -/
theorem SuffixPrefix.scalarBlockAt_eq_ofPrefix (p : SuffixPrefix Ghash)
    (hValid : config.isValid = true) (j : Fin p.words.size)
    (hj : j.val ≤ config.foldArities.length)
    (hLength : p.words[j.val].1 = config.logLength - commitLevel config j.val) :
    p.scalarBlockAt hValid j.val = some (ScalarFoldBlock.ofPrefix p j
      (commitLevel config j.val) (blockWidthAt config j.val)
      (commitLevel_add_width_le_dimension config hValid j.val hj) hLength) := by
  simp only [scalarBlockAt, getElem?_pos p.words j.val j.isLt, Option.bind_eq_bind,
    Option.bind_some]
  rw [dite_eq_left hj]
  exact dite_eq_left hLength

private theorem SuffixPrefix.scalarBlockAt_levels (p : SuffixPrefix Ghash)
    (hValid : config.isValid = true) {j : ℕ} {block : ScalarFoldBlock config}
    (h : p.scalarBlockAt hValid j = some block) :
    block.start = commitLevel config j ∧ block.width = blockWidthAt config j := by
  unfold scalarBlockAt at h
  cases hWord : p.words[j]? with
  | none => simp [hWord] at h
  | some word =>
    obtain ⟨length, word⟩ := word
    simp only [hWord, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · split at h
      · cases h
        exact ⟨rfl, rfl⟩
      · cases h
    · cases h

/-- There is a bad event if the lane contraction creates proximity, or any sent
scalar block incurs its incremental event at the challenges sampled so far. -/
noncomputable def SuffixPrefix.foldingBad [NeZero config.logInvRate] (p : SuffixPrefix Ghash)
    (hValid : config.isValid = true) (hDomain : config.logLength < 128)
    (input : Word Ghash config.logInputLength) : Prop :=
  laneBad hDomain input p.challenges ∨ ∃ j : Fin p.words.size, ∃ block,
    p.scalarBlockAt hValid j.val = some block ∧ block.bad hDomain p.challenges

/-- No folding bad event can occur before any challenge is drawn. -/
theorem foldingBad_empty [NeZero config.logInvRate] (hValid : config.isValid = true)
    (hDomain : config.logLength < 128) (input : Word Ghash config.logInputLength) :
    ¬ (SuffixPrefix.empty Ghash).foldingBad hValid hDomain input := by
  rintro (h | ⟨j, _⟩)
  · exact laneBad_empty hDomain input h
  · exact j.elim0

private theorem SuffixPrefix.scalarBlockAt_push_word_lt (p : SuffixPrefix Ghash)
    (hValid : config.isValid = true) {n j : ℕ} (word : Word Ghash n) (hj : j < p.words.size) :
    (p.push (.word n) word).scalarBlockAt hValid j = p.scalarBlockAt hValid j := by
  have hLt : j < (p.words.push (⟨n, word⟩ : Σ n, Word Ghash n)).size :=
    hj.trans_le (by simp)
  let extended := p.words.push (⟨n, word⟩ : Σ n, Word Ghash n)
  have hGet : extended[j]? = p.words[j]? := by
    rw [getElem?_pos extended j hLt, getElem?_pos p.words j hj]
    exact congrArg some (Array.getElem_push_lt hj)
  unfold scalarBlockAt
  rw [show (p.push (.word n) word).words = extended from rfl, hGet]

/-- A prover commitment cannot create a folding bad event. Its block has no
challenges yet, and the already sent blocks and the lane phase are unchanged. -/
theorem SuffixPrefix.Reachable.foldingBad_word_back [NeZero config.logInvRate]
    {moves : List Move} {p : SuffixPrefix Ghash} {n : ℕ}
    (hp : Reachable Ghash config (.word n :: moves) p)
    (hValid : config.isValid = true) (hDomain : config.logLength < 128)
    (input : Word Ghash config.logInputLength) (word : Word Ghash n)
    (hBad : (p.push (.word n) word).foldingBad hValid hDomain input) :
    p.foldingBad hValid hDomain input := by
  obtain hLane | ⟨j, block, hBlock, hBlockBad⟩ := hBad
  · exact Or.inl hLane
  · by_cases hj : j.val < p.words.size
    · exact Or.inr ⟨⟨j.val, hj⟩, block,
        (p.scalarBlockAt_push_word_lt hValid word hj).symm.trans hBlock, hBlockBad⟩
    · have hjBound : j.val < (p.words.push (⟨n, word⟩ : Σ n, Word Ghash n)).size := j.isLt
      rw [Array.size_push] at hjBound
      have hjEq : j.val = p.words.size := by omega
      have hDepth := (hp.next_commit_depth hValid).1
      have hjIndex : p.words.size ≤ config.foldArities.length := by
        have hLt := (List.getElem?_eq_some_iff.mp hDepth).1
        simpa [committedAfter, List.length_scanl, Nat.lt_succ_iff] using hLt
      have hLevels := (p.push (.word n) word).scalarBlockAt_levels hValid hBlock
      have hStart : p.challenges.size ≤ config.logBatchSize + block.start := by
        rw [hLevels.1, hjEq, hp.next_block_starts hValid hjIndex]
      exact (block.not_bad_of_before_start hDomain p.challenges hStart hBlockBad).elim

/-- At every reachable field draw, a fresh folding bad event has probability at most
the initial domain size divided by the field size. At a scalar draw, the only
exposed block is the last sent word; the other block prefixes are already complete. -/
theorem SuffixPrefix.Reachable.prob_foldingBad_fresh_le [NeZero config.logInvRate]
    {moves : List Move} {p : SuffixPrefix Ghash}
    (hp : Reachable Ghash config (.fieldChallenge :: moves) p)
    (sample : SampleableType Ghash) (hValid : config.isValid = true)
    (hDomain : config.logLength < 128) (input : Word Ghash config.logInputLength) :
    Pr{let c ← @uniformSample Ghash sample}[
      ¬ p.foldingBad hValid hDomain input ∧
        (p.push .fieldChallenge c).foldingBad hValid hDomain input] ≤
        (2 : ℝ≥0∞) ^ config.logLength / 2 ^ 128 := by
  by_cases hLane : p.challenges.size < config.logBatchSize
  · have hNoWords := hp.no_words_during_lanes hValid hLane
    refine (prEvent_mono _ _ _ ?_).trans
      (prob_laneBad_fresh_le sample hDomain input p.challenges hLane)
    intro c
    rintro ⟨hOld, hNew | ⟨j, _⟩⟩
    · exact ⟨fun h => hOld (Or.inl h), hNew⟩
    · have h := j.isLt
      change j.val < p.words.size at h
      omega
  · have hLaneDone := Nat.le_of_not_gt hLane
    have hPos := hp.words_pos_after_lanes hValid hLaneDone
    have hWords := hp.words_size_le hValid
    let j : Fin p.words.size := ⟨p.words.size - 1, by omega⟩
    have hj : j.val ≤ config.foldArities.length := by dsimp [j]; omega
    have hLen := hp.wordLogLength_at hValid j
    let block := ScalarFoldBlock.ofPrefix p j (commitLevel config j.val) (blockWidthAt config j.val)
      (commitLevel_add_width_le_dimension config hValid j.val hj) hLen
    have hBlock := p.scalarBlockAt_eq_ofPrefix hValid j hj hLen
    obtain ⟨hStart, hEnd⟩ := hp.last_block_active hValid hLaneDone hWords
    have hLocal := block.prob_bad_fresh_le sample hDomain p.challenges hStart hEnd
    refine (prEvent_mono _ _ _ ?_).trans (hLocal.trans ?_)
    · intro c
      rintro ⟨hOld, hNew | ⟨k, source, hSource, hSourceBad⟩⟩
      · exact (hOld (Or.inl ((laneBad_push_of_batch_finished hDomain input _ c hLaneDone).mp
          hNew))).elim
      · change p.scalarBlockAt hValid k.val = some source at hSource
        change source.bad hDomain (p.challenges.push c) at hSourceBad
        by_cases hk : k.val = j.val
        · have hEq : source = block :=
            Option.some.inj (hSource.symm.trans (hk ▸ hBlock))
          subst source
          exact ⟨fun h => hOld (Or.inr ⟨j, _, hBlock, h⟩), hSourceBad⟩
        · have hkLt : k.val + 1 < p.words.size := by
            have := k.isLt
            change k.val < p.words.size at this
            dsimp [j] at hk
            omega
          have hDone := hp.earlier_block_done hValid hWords hkLt
          have hLevels := p.scalarBlockAt_levels hValid hSource
          rw [← hLevels.1, ← hLevels.2] at hDone
          have hBadBefore := (source.bad_push_of_finished hDomain p.challenges c hDone).mp
            hSourceBad
          exact (hOld (Or.inr ⟨⟨k.val, by exact k.isLt⟩, source, hSource, hBadBefore⟩)).elim
    · gcongr <;> norm_num

/-- A compressed polynomial message does not alter the folding state. -/
theorem SuffixPrefix.foldingBad_polynomial_iff [NeZero config.logInvRate]
    (p : SuffixPrefix Ghash) (hValid : config.isValid = true) (hDomain : config.logLength < 128)
    (input : Word Ghash config.logInputLength) (msg : CompressedSumcheck.RoundMessage Ghash) :
    (p.push .polynomial msg).foldingBad hValid hDomain input ↔
      p.foldingBad hValid hDomain input :=
  Iff.rfl

/-- With no tracked folding bad event, every committed block is outside its incremental
bad event. -/
theorem SuffixPrefix.not_scalar_bad_of_not_foldingBad [NeZero config.logInvRate]
    {p : SuffixPrefix Ghash} (hValid : config.isValid = true) (hDomain : config.logLength < 128)
    {input : Word Ghash config.logInputLength} (hGood : ¬ p.foldingBad hValid hDomain input)
    (j : Fin p.words.size) {block : ScalarFoldBlock config}
    (hBlock : p.scalarBlockAt hValid j.val = some block) :
    ¬ block.bad hDomain p.challenges :=
  fun hBad => hGood (Or.inr ⟨j, block, hBlock, hBad⟩)

open scoped NNReal

/-- A field draw can create a folding bad event or a degree-two sumcheck collision. -/
noncomputable def openingFieldError (config : AdditiveFri.Config) : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ config.logLength / 2 ^ 128 +
    (((2 : ℝ≥0) / Fintype.card Ghash : ℝ≥0) : ℝ≥0∞)

/-- The actual field step of the opening can gain knowledge only through a fresh
folding bad event or the collision of two degree-two sumcheck polynomials. -/
theorem SuffixPrefix.Reachable.prob_opening_field_transition_le [NeZero config.logInvRate]
    {moves : List Move} {p : SuffixPrefix Ghash}
    (hp : Reachable Ghash config (.fieldChallenge :: moves) p)
    (sample : SampleableType Ghash) (hValid : config.isValid = true)
    (hDomain : config.logLength < 128)
    (stmt : Opening.Statement Ghash config.challengeCount)
    (input : Word Ghash config.logInputLength) (compatible : SuffixWitness Ghash config → Prop)
    (unique : ∀ ⦃a b⦄, compatible a → compatible b → a = b) :
    Pr{let c ← @uniformSample Ghash sample}[
      ∃ w, ¬ (p.foldingBad hValid hDomain input ∨ compatible w ∧ p.sumcheckState stmt w) ∧
        ((p.push .fieldChallenge c).foldingBad hValid hDomain input ∨
          compatible w ∧ (p.push .fieldChallenge c).sumcheckState stmt w)] ≤
      openingFieldError config := by
  let := sample
  simpa only [true_and, openingFieldError] using
    (hp.field_joint_bound stmt compatible (fun _ => True) (fun _ _ => True)
      (p.foldingBad hValid hDomain input)
      (fun c => (p.push .fieldChallenge c).foldingBad hValid hDomain input)
      unique (fun _ _ _ _ _ => trivial)).trans
        (add_le_add (hp.prob_foldingBad_fresh_le sample hValid hDomain input) le_rfl)

end Binius.Binius64.LiftedMultiOpening.Suffix
