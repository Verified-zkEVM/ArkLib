/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao, Alexander Hicks
-/
module

public import ArkLib.ProofSystem.Binius.BinaryBasefold.Completeness
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Scheduled.Protocol

/-!
# Completeness of generalized Binary Basefold

This module proves that `Binius.BinaryBasefold.Scheduled.scheduledBasefold` is perfectly complete
for every folding schedule `s : FoldSchedule` and every multiplier table `A : ℕ → L`: whenever
`claim = tableInnerProduct s.totalRounds A t`, the initial interleaved oracle equals
`encodeInterleaved β s t`, `CharP L 2`, and `Wⱼ(βⱼ) ≠ 0` for every `j < s.logDimension`, every
honest run accepts with error `0` (`scheduledBasefold_completeness`).

## Main definitions

* `Binius.BinaryBasefold.Scheduled.scheduledHonestHistory`: the `b + 1` honest folded words
  `f⁽⁰⁾, …, f⁽prefixWidth b⁾` after the challenges so far.
* `Binius.BinaryBasefold.Scheduled.laneClaimRel`, `scheduledClaimRel`, `scheduledFinalRel`,
  `scheduledInputRel`: stage relations for `laneFoldBlock`, `scheduledCommitBlock`,
  `terminalBlock`, and `scheduledClosingSteps`.

## Main statements

* `Binius.BinaryBasefold.Scheduled.laneFoldBlock_perfectlyComplete`,
  `Binius.BinaryBasefold.Scheduled.scheduledCommitBlock_perfectlyComplete`,
  `Binius.BinaryBasefold.Scheduled.terminalBlock_perfectlyComplete`,
  `Binius.BinaryBasefold.Scheduled.scheduledClosingSteps_perfectlyComplete`: stage completeness.
* `Binius.BinaryBasefold.Scheduled.scheduledBasefold_perfectlyComplete`: every honest run accepts.
* `Binius.BinaryBasefold.Scheduled.scheduledBasefold_completeness`: `completenessWithOracle` with
  error `0` for every challenge oracle.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Section 4.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.BinaryBasefold.Scheduled

open Interactive Interactive.Choreo OracleComp
open Binius.BinaryBasefold
open Sumcheck (Input)
open Sumcheck.Impl.Representation (evaluate)
open scoped Interactive.Choreo.ProtocolNotation

variable {L : Type} [Field L] [DecidableEq L]

/-! ### Challenge-splitting and honest-history helpers -/

omit [DecidableEq L] in
/-- Folding coefficients by `a + b` challenges splits into folding by the first `a` challenges
followed by the remaining `b` challenges. -/
theorem foldCoeffs_add :
    ∀ (a b : ℕ) (r : Fin (a + b) → L) (c : ℕ → L),
      foldCoeffs (a + b) r c =
        foldCoeffs b (fun j : Fin b => r ⟨a + j, by omega⟩)
          (foldCoeffs a (fun j : Fin a => r ⟨j, by omega⟩) c)
  | _, 0, r, c => by
    simp only [Nat.add_zero, foldCoeffs_zero]
    congr 1
  | a, b + 1, r, c => by
    have hsplit : r = Fin.snoc (fun j : Fin (a + b) => r ⟨j, by omega⟩) (r ⟨a + b, by omega⟩) := by
      funext j
      induction j using Fin.lastCases with
      | last =>
        exact (Fin.snoc_last (α := fun _ => L) (p := fun j : Fin (a + b) => r ⟨j, by omega⟩)
          (r ⟨a + b, by omega⟩)).symm
      | cast j =>
        exact (Fin.snoc_castSucc (α := fun _ => L) (p := fun j : Fin (a + b) => r ⟨j, by omega⟩)
          (r ⟨a + b, by omega⟩) j).symm
    have htail : (fun j : Fin (b + 1) => r ⟨a + j, by omega⟩) =
        Fin.snoc (fun j : Fin b => r ⟨a + j, by omega⟩) (r ⟨a + b, by omega⟩) := by
      funext j
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        rfl
      | cast j =>
        rw [Fin.snoc_castSucc]
        rfl
    conv_lhs => rw [hsplit]
    rw [show foldCoeffs (a + (b + 1)) (Fin.snoc (fun j : Fin (a + b) => r ⟨j, by omega⟩)
        (r ⟨a + b, by omega⟩)) c =
      foldStep (r ⟨a + b, by omega⟩)
        (foldCoeffs (a + b) (fun j : Fin (a + b) => r ⟨j, by omega⟩) c) from
      foldCoeffs_snoc (fun j : Fin (a + b) => r ⟨j, by omega⟩) (r ⟨a + b, by omega⟩) c]
    rw [htail, foldCoeffs_snoc, foldCoeffs_add a b (fun j => r ⟨j, by omega⟩) c]

variable (β : ℕ → L) (s : FoldSchedule)

/-- **The honest history of `b + 1` folded words** after challenges `r' : Fin m → L`: word `j` is
`scheduledHonestWord` at FRI depth `s.prefixWidth j` using the first `s.logBatchSize +
s.prefixWidth j` challenges of `padChallenges r'`. -/
def scheduledHonestHistory {m : ℕ} (t : Input L 1 s.totalRounds) (r' : Fin m → L) (b : ℕ) :
    Fin (b + 1) → L → L :=
  fun j => scheduledHonestWord β s t (i := s.prefixWidth j)
    (fun idx : Fin (s.logBatchSize + s.prefixWidth j) => padChallenges r' idx)

omit [DecidableEq L] in
/-- Appending a challenge past `s.logBatchSize + s.prefixWidth b` leaves the honest history of the
first `b + 1` words unchanged. -/
theorem scheduledHonestHistory_snoc {m : ℕ} (t : Input L 1 s.totalRounds) (r' : Fin m → L) (x : L)
    {b : ℕ} (hb : s.logBatchSize + s.prefixWidth b ≤ m) :
    scheduledHonestHistory β s t (Fin.snoc r' x : Fin (m + 1) → L) b =
      scheduledHonestHistory β s t r' b := by
  funext j
  simp only [scheduledHonestHistory]
  congr 2
  funext idx
  have hle : s.prefixWidth j ≤ s.prefixWidth b := s.prefixWidth_mono (Nat.le_of_lt_succ j.isLt)
  exact padChallenges_snoc r' x (by omega)

omit [DecidableEq L] in
/-- Appending the honest folded word after block `b` extends `scheduledHonestHistory` by one. -/
theorem snoc_scheduledHonestHistory (t : Input L 1 s.totalRounds) {b : ℕ}
    (r' : Fin (s.logBatchSize + s.prefixWidth (b + 1)) → L) :
    Fin.snoc (α := fun _ => L → L) (scheduledHonestHistory β s t r' b)
        (scheduledHonestWord β s t (i := s.prefixWidth (b + 1)) r') =
      scheduledHonestHistory β s t r' (b + 1) := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    simp only [scheduledHonestHistory, Fin.val_last, padChallenges_fin]
  | cast j =>
    rw [Fin.snoc_castSucc]
    rfl

/-! ### Stage relations -/

/-- Relation during the `s.logBatchSize` initial lane-folding Sum-check rounds. -/
def laneClaimRel (A : ℕ → L) (j : ℕ) :
    Set (((L × (Fin j → L)) × (L → Fin (2 ^ s.logBatchSize) → L)) × Input L 1 s.totalRounds) :=
  {(((claim, r'), w₀), t) | claim = tableHonestClaim A t r' ∧ w₀ = encodeInterleaved β s t}

/-- Relation during block `b` after `m` total Sum-check challenges. -/
def scheduledClaimRel (A : ℕ → L) (m b : ℕ) :
    Set (((L × (Fin m → L)) ×
        ((L → Fin (2 ^ s.logBatchSize) → L) × (Fin (b + 1) → L → L))) ×
      Input L 1 s.totalRounds) :=
  {(((claim, r'), (w₀, w)), t) |
    claim = tableHonestClaim A t r' ∧
    w₀ = encodeInterleaved β s t ∧
    w = scheduledHonestHistory β s t r' b}

/-- Relation after `terminalBlock` and before `scheduledClosingSteps`. -/
def scheduledFinalRel (A : ℕ → L) :
    Set (((L × (Fin s.totalRounds → L) × L) ×
        ((L → Fin (2 ^ s.logBatchSize) → L) × (Fin (s.numBlocks + 1) → L → L))) ×
      Input L 1 s.totalRounds) :=
  {(((claim, r', c), (w₀, w)), t) |
    claim = foldCoeffs s.totalRounds r' A 0 * c ∧
    c = foldCoeffs s.totalRounds r' (lagrangeCoeffs t) 0 ∧
    w₀ = encodeInterleaved β s t ∧
    w = scheduledHonestHistory β s t r' s.numBlocks}

/-- **Input relation of `scheduledBasefold`**: the product-sum claim `claim = tableInnerProduct
s.totalRounds A t` holds and the input oracle is `encodeInterleaved β s t`. -/
def scheduledInputRel :
    Set (((L × (ℕ → L)) × (L → Fin (2 ^ s.logBatchSize) → L)) × Input L 1 s.totalRounds) :=
  {(((claim, A), w₀), t) |
    claim = tableInnerProduct s.totalRounds A t ∧ w₀ = encodeInterleaved β s t}

/-! ### Stage completeness -/

/-- A Sum-check round on `interleavedSlot` preserves `laneClaimRel`. -/
theorem sumcheckRoundTable_lane_perfectlyComplete (A : ℕ → L) {j : ℕ} (hj : j < s.totalRounds) :
    PerfectlyComplete
      (sumcheckRoundTable (ℓ := s.totalRounds) A j (B := (interleavedSlot L s.logBatchSize).bundle))
      (laneClaimRel β s A j) (laneClaimRel β s A (j + 1)) := by
  rintro ⟨⟨claim, r'⟩, w₀⟩ t ⟨hclaim, hw₀⟩ obs hobs
  simp only [Choreo.jointRun, sumcheckRoundTable, withInputOracles] at hobs
  rw [Choreo.jointRunAux_send, Choreo.liftUnif_pure, pure_bind] at hobs
  dsimp only at hobs
  rw [Choreo.jointRunAux_check, Choreo.jointRunAux_challenge] at hobs
  simp only [Choreo.jointRunAux_finish, simulateQ_bind, simulateQ_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left,
    VerifierComp.eval_monadPure] at hobs
  obtain ⟨_, ⟨x, -, rfl⟩, rfl⟩ := hobs
  dsimp only [OracleMap.weaken, PrefixOf.map, OracleMap.comp, OracleMap.id, Function.comp_apply]
  simp only [evaluate_tableHonestMessage_zero_add_one A t r' hj, ← hclaim, decide_true,
    List.all_nil, Bool.and_true, ↓reduceIte]
  exact ⟨trivial, evaluate_tableHonestMessage A t r' x, hw₀⟩

/-- **Perfect completeness of `laneFoldBlock`**: takes `laneClaimRel 0` to
`scheduledClaimRel s.logBatchSize 0`. -/
theorem laneFoldBlock_perfectlyComplete (A : ℕ → L) :
    PerfectlyComplete (laneFoldBlock β s A)
      (laneClaimRel β s A 0) (scheduledClaimRel β s A s.logBatchSize 0) := by
  rw [laneFoldBlock_eq_repeatUp]
  refine PerfectlyComplete.repeatUp (m := .oracle) (T := fun j => L × (Fin j → L))
    (B := fun _ => (interleavedSlot L s.logBatchSize).bundle)
    (W := fun _ => Input L 1 s.totalRounds) (p := fun _ => roundProtocolSpec L)
    s.logBatchSize (body := fun j y => sumcheckRoundTable (ℓ := s.totalRounds) A j y)
    (laneClaimRel β s A)
    (fun j => sumcheckRoundTable_lane_perfectlyComplete β s A
      (by unfold FoldSchedule.totalRounds; omega)) ?_
  rintro ⟨⟨claim, r'⟩, w₀⟩ t ⟨hclaim, hw₀⟩ obs hobs
  simp only [Choreo.jointRun, laneFoldTail, withInputOracles] at hobs
  rw [Choreo.jointRunAux_sendOracle, Choreo.liftUnif_pure, pure_bind] at hobs
  dsimp only at hobs
  simp only [Choreo.jointRunAux_finish, simulateQ_pure, support_pure, pure_bind,
    Set.mem_singleton_iff, VerifierComp.eval_monadPure] at hobs
  subst hobs
  refine ⟨rfl, hclaim, hw₀, ?_⟩
  funext j
  rw [Fin.fin_one_eq_zero j]
  simp only [scheduledHonestHistory, Fin.val_zero, FoldSchedule.prefixWidth, Nat.add_zero,
    padChallenges_fin]
  rfl

/-- A Sum-check round on `scheduledHistorySlot` preserves `scheduledClaimRel`. -/
theorem sumcheckRoundTable_scheduled_perfectlyComplete (A : ℕ → L) {m b : ℕ}
    (hm : m < s.totalRounds) (hb : s.logBatchSize + s.prefixWidth b ≤ m) :
    PerfectlyComplete
      (sumcheckRoundTable (ℓ := s.totalRounds) A m
        (B := (scheduledHistorySlot L s.logBatchSize b).bundle))
      (scheduledClaimRel β s A m b) (scheduledClaimRel β s A (m + 1) b) := by
  rintro ⟨⟨claim, r'⟩, ⟨w₀, w⟩⟩ t ⟨hclaim, hw₀, hw⟩ obs hobs
  simp only [Choreo.jointRun, sumcheckRoundTable, withInputOracles] at hobs
  rw [Choreo.jointRunAux_send, Choreo.liftUnif_pure, pure_bind] at hobs
  dsimp only at hobs
  rw [Choreo.jointRunAux_check, Choreo.jointRunAux_challenge] at hobs
  simp only [Choreo.jointRunAux_finish, simulateQ_bind, simulateQ_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left,
    VerifierComp.eval_monadPure] at hobs
  obtain ⟨_, ⟨x, -, rfl⟩, rfl⟩ := hobs
  dsimp only [OracleMap.weaken, PrefixOf.map, OracleMap.comp, OracleMap.id, Function.comp_apply]
  simp only [evaluate_tableHonestMessage_zero_add_one A t r' hm, ← hclaim, decide_true,
    List.all_nil, Bool.and_true, ↓reduceIte]
  exact ⟨trivial, evaluate_tableHonestMessage A t r' x, hw₀,
    by rw [hw, scheduledHonestHistory_snoc β s t r' x hb]⟩

omit [DecidableEq L] in
/-- Casting the challenge-vector index preserves `padChallenges`. -/
theorem padChallenges_comp_cast {m₁ m₂ : ℕ} (h : m₂ = m₁) (r' : Fin m₁ → L) :
    padChallenges (r' ∘ Fin.cast h) = padChallenges r' := by
  subst h
  rfl

omit [DecidableEq L] in
/-- Casting the challenge-vector index preserves `tableHonestClaim`. -/
theorem tableHonestClaim_comp_cast {ℓ m₁ m₂ : ℕ} (h : m₂ = m₁) (A : ℕ → L)
    (t : Input L 1 ℓ) (r' : Fin m₁ → L) :
    tableHonestClaim A t (r' ∘ Fin.cast h) = tableHonestClaim A t r' := by
  subst h
  rfl

omit [DecidableEq L] in
/-- Casting the challenge-vector index preserves `scheduledHonestHistory`. -/
theorem scheduledHonestHistory_comp_cast {m₁ m₂ : ℕ} (h : m₂ = m₁)
    (t : Input L 1 s.totalRounds) (r' : Fin m₁ → L) (b : ℕ) :
    scheduledHonestHistory β s t (r' ∘ Fin.cast h) b = scheduledHonestHistory β s t r' b := by
  subst h
  rfl

/-- **Perfect completeness of `scheduledCommitBlock b`** for `b < s.numBlocks`. -/
theorem scheduledCommitBlock_perfectlyComplete (A : ℕ → L) {b : ℕ} (hb : b < s.numBlocks) :
    PerfectlyComplete (scheduledCommitBlock β s A b)
      (scheduledClaimRel β s A (s.logBatchSize + s.prefixWidth b) b)
      (scheduledClaimRel β s A (s.logBatchSize + s.prefixWidth (b + 1)) (b + 1)) := by
  have hle := s.prefixWidth_succ_le_logDimension hb
  dsimp only [FoldSchedule.prefixWidth] at hle
  rw [scheduledCommitBlock_eq_repeatUp]
  refine PerfectlyComplete.repeatUp (m := .oracle)
    (T := fun j => L × (Fin (s.logBatchSize + s.prefixWidth b + j) → L))
    (B := fun _ => (scheduledHistorySlot L s.logBatchSize b).bundle)
    (W := fun _ => Input L 1 s.totalRounds) (p := fun _ => roundProtocolSpec L)
    (s.blockWidth b)
    (body := fun j y =>
      sumcheckRoundTable (ℓ := s.totalRounds) A (s.logBatchSize + s.prefixWidth b + j) y)
    (fun j => scheduledClaimRel β s A (s.logBatchSize + s.prefixWidth b + j) b)
    (fun j => sumcheckRoundTable_scheduled_perfectlyComplete β s A
      (by unfold FoldSchedule.totalRounds; have := j.isLt; omega) (Nat.le_add_right _ _)) ?_
  rintro ⟨⟨claim, r'⟩, ⟨w₀, w⟩⟩ t ⟨hclaim, hw₀, hw⟩ obs hobs
  simp only [Choreo.jointRun, scheduledCommitTail, withInputOracles] at hobs
  rw [Choreo.jointRunAux_sendOracle, Choreo.liftUnif_pure, pure_bind] at hobs
  dsimp only at hobs
  simp only [Choreo.jointRunAux_finish, simulateQ_pure, support_pure, pure_bind,
    Set.mem_singleton_iff, VerifierComp.eval_monadPure] at hobs
  subst hobs
  refine ⟨rfl, ?_, hw₀, ?_⟩
  · exact hclaim.trans (tableHonestClaim_comp_cast (Nat.add_assoc _ _ _).symm A t r').symm
  · change Fin.snoc (α := fun _ => L → L) w _ = _
    rw [hw]
    exact (congrArg (fun h => Fin.snoc (α := fun _ => L → L) h _)
      (scheduledHonestHistory_comp_cast β s (Nat.add_assoc _ _ _).symm t r' b).symm).trans
      (snoc_scheduledHonestHistory β s t _)

/-- **Perfect completeness of `terminalBlock`**. -/
theorem terminalBlock_perfectlyComplete (A : ℕ → L) :
    PerfectlyComplete (terminalBlock β s A)
      (scheduledClaimRel β s A (s.logBatchSize + s.prefixWidth s.numBlocks) s.numBlocks)
      (scheduledFinalRel β s A) := by
  rw [terminalBlock_eq_repeatUp]
  refine PerfectlyComplete.repeatUp (m := .oracle)
    (T := fun j => L × (Fin (s.logBatchSize + s.prefixWidth s.numBlocks + j) → L))
    (B := fun _ => (scheduledHistorySlot L s.logBatchSize s.numBlocks).bundle)
    (W := fun _ => Input L 1 s.totalRounds) (p := fun _ => roundProtocolSpec L)
    s.logTerm
    (body := fun j y =>
      sumcheckRoundTable (ℓ := s.totalRounds) A (s.logBatchSize + s.prefixWidth s.numBlocks + j) y)
    (fun j => scheduledClaimRel β s A (s.logBatchSize + s.prefixWidth s.numBlocks + j) s.numBlocks)
    (fun j => sumcheckRoundTable_scheduled_perfectlyComplete β s A
      (by unfold FoldSchedule.totalRounds FoldSchedule.logDimension; have := j.isLt; omega)
      (Nat.le_add_right _ _)) ?_
  rintro ⟨⟨claim, r'⟩, ⟨w₀, w⟩⟩ t ⟨hclaim, hw₀, hw⟩ obs hobs
  simp only [Choreo.jointRun, terminalTail, withInputOracles] at hobs
  rw [Choreo.jointRunAux_send, Choreo.liftUnif_pure, pure_bind] at hobs
  dsimp only at hobs
  simp only [Choreo.jointRunAux_finish, simulateQ_pure, support_pure, pure_bind,
    Set.mem_singleton_iff, VerifierComp.eval_monadPure] at hobs
  subst hobs
  refine ⟨rfl, ?_, scheduledHonestWord_last β s t _ 0, hw₀, ?_⟩
  · refine (hclaim.trans
      (tableHonestClaim_comp_cast (Nat.add_assoc _ _ _).symm A t r').symm).trans ?_
    exact (tableHonestClaim_last (t := t) A _).trans
      (congrArg (foldCoeffs s.totalRounds _ A 0 * ·) (scheduledHonestWord_last β s t _ 0).symm)
  · exact hw.trans (scheduledHonestHistory_comp_cast β s (Nat.add_assoc _ _ _).symm t r' _).symm

/-! ### Terminal repetition and query completeness -/

section Closing

variable [CharP L 2]

omit [DecidableEq L] in
/-- Folding an honest word `scheduledHonestWord` at depth `i` across `m` levels by the
corresponding challenges yields `scheduledHonestWord` at depth `i + m`. -/
theorem iteratedFoldFiber_scheduledHonestWord
    (hβ : ∀ j < s.logDimension, subspaceVanishing β j (β j) ≠ 0)
    (t : Input L 1 s.totalRounds) (r' : Fin s.totalRounds → L) {i m : ℕ}
    (him : i + m ≤ s.logDimension) (v : Fin s.logDomain → Fin 2) :
    iteratedFoldFiber β v i
        (fun j : Fin m => r' ⟨s.logBatchSize + i + j, by
          unfold FoldSchedule.totalRounds; omega⟩)
        (fun u => scheduledHonestWord β s t (i := i)
          (fun idx : Fin (s.logBatchSize + i) => padChallenges r' idx)
          (fiberPoint β v i m u)) =
      scheduledHonestWord β s t (i := i + m)
        (fun idx : Fin (s.logBatchSize + (i + m)) => padChallenges r' idx)
        (domainPoint β (i + m) v) := by
  let a := foldCoeffs s.logBatchSize (laneChallenges s r') (lagrangeCoeffs t)
  let ρ : ℕ → L := fun j => padChallenges r' (s.logBatchSize + j)
  have hρ : (fun j : Fin m => r' ⟨s.logBatchSize + i + j, by
        unfold FoldSchedule.totalRounds; omega⟩) = fun j : Fin m => ρ (i + j) := by
    funext j
    simp only [ρ, padChallenges, show s.logBatchSize + (i + j) < s.totalRounds by
      unfold FoldSchedule.totalRounds; omega, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp only; omega
  have hfold : ∀ (k : ℕ) (hk : k ≤ s.logDimension),
      foldCoeffs (s.logBatchSize + k)
        (fun idx : Fin (s.logBatchSize + k) => padChallenges r' idx) (lagrangeCoeffs t) =
      foldCoeffs k (fun j : Fin k => ρ j) a := by
    intro k hk
    rw [foldCoeffs_add s.logBatchSize k]
    have ha : foldCoeffs s.logBatchSize
        (fun j : Fin s.logBatchSize => padChallenges r' j) (lagrangeCoeffs t) = a := by
      congr 1
      funext j
      simp only [laneChallenges, padChallenges,
        show (j : ℕ) < s.totalRounds by unfold FoldSchedule.totalRounds; omega, ↓reduceDIte]
    rw [ha]
  simp only [scheduledHonestWord, hρ, hfold i (by omega), hfold (i + m) him]
  rw [show s.logDimension - i = (s.logDimension - (i + m)) + m by omega]
  exact iteratedFoldFiber_novelEval β v ρ a (s.logDimension - (i + m)) m i
    (by unfold FoldSchedule.logDomain; omega)
    fun j _ hj => hβ j (by omega)

/-- Honest words pass every check of `terminalChecks`. -/
theorem all_terminalChecks_honest
    (hβ : ∀ j < s.logDimension, subspaceVanishing β j (β j) ≠ 0)
    (t : Input L 1 s.totalRounds) (r' : Fin s.totalRounds → L) {c : L}
    (hc : c = foldCoeffs s.totalRounds r' (lagrangeCoeffs t) 0) :
    (terminalChecks β s (scheduledHonestHistory β s t r' s.numBlocks) r' c).all
      VerifierCheck.holds = true := by
  simp only [terminalChecks, List.all_map, List.all_eq_true, List.mem_finRange, true_implies,
    Function.comp_apply, beq_iff_eq]
  intro u
  have him : s.prefixWidth s.numBlocks + s.logTerm ≤ s.logDimension := le_rfl
  have hfold := iteratedFoldFiber_scheduledHonestWord β s hβ t r' him (terminalPointCoords s u)
  simp only [scheduledHonestHistory, Fin.val_last] at hfold ⊢
  refine hfold.trans ?_
  have heq : s.prefixWidth s.numBlocks + s.logTerm = s.logDimension := rfl
  rw [hc]
  refine (scheduledHonestWord_last β s t
    (fun idx : Fin s.totalRounds => padChallenges r' idx) _).trans ?_
  rw [padChallenges_fin]

/-- Honest words pass every check of `scheduledQueryChecks`. -/
theorem all_scheduledQueryChecks_honest
    (hβ : ∀ j < s.logDimension, subspaceVanishing β j (β j) ≠ 0)
    (t : Input L 1 s.totalRounds) (r' : Fin s.totalRounds → L) (v : Fin s.logDomain → Fin 2) :
    (scheduledQueryChecks β s (encodeInterleaved β s t)
      (scheduledHonestHistory β s t r' s.numBlocks) r' v).all VerifierCheck.holds = true := by
  simp only [scheduledQueryChecks, List.all_cons, List.all_map, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, true_implies, Function.comp_apply, beq_iff_eq]
  refine ⟨?_, fun b => ?_⟩
  · rw [foldLanes_encodeInterleaved]
    simp only [scheduledHonestHistory, Fin.val_zero, FoldSchedule.prefixWidth]
    congr 2
    funext idx
    simp only [laneChallenges, padChallenges,
      show (idx : ℕ) < s.totalRounds by unfold FoldSchedule.totalRounds; omega, ↓reduceDIte]
  · have him : s.prefixWidth b + s.blockWidth b ≤ s.logDimension :=
      s.prefixWidth_succ_le_logDimension b.isLt
    have hfold := iteratedFoldFiber_scheduledHonestWord β s hβ t r' him v
    simp only [scheduledHonestHistory, Fin.val_castSucc, Fin.val_succ] at hfold ⊢
    exact hfold

/-- **Perfect completeness of `scheduledClosingSteps`**. -/
theorem scheduledClosingSteps_perfectlyComplete
    (hβ : ∀ j < s.logDimension, subspaceVanishing β j (β j) ≠ 0) (A : ℕ → L) :
    PerfectlyComplete (scheduledClosingSteps β s A) (scheduledFinalRel β s A) Set.univ := by
  rintro ⟨⟨claim, r', c⟩, ⟨w₀, w⟩⟩ t ⟨hclaim, hc, hw₀, hw⟩ obs hobs
  simp only [Choreo.jointRun, scheduledClosingSteps, withInputOracles, Choreo.jointRunAux_check,
    Choreo.jointRunAux_challenge, Choreo.jointRunAux_finish, simulateQ_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hobs
  obtain ⟨vs, -, _, rfl, rfl⟩ := hobs
  refine ⟨?_, trivial⟩
  simp only [VerifierComp.eval_monadBind, eval_terminalPhase, eval_scheduledQueryPhase,
    VerifierComp.eval_monadPure, List.append_nil]
  dsimp only [PrefixOf.map, OracleMap.id, OracleMap.comp, Function.comp_apply]
  subst hw₀ hw
  simp only [hclaim, decide_true, Bool.true_and, List.all_append, List.all_flatMap,
    all_terminalChecks_honest β s hβ t r' hc, all_scheduledQueryChecks_honest β s hβ t r',
    List.all_eq_true, implies_true, Bool.and_self, ↓reduceIte]

/-- **Perfect completeness of `scheduledBasefold`**: from a true product-sum claim
`claim = tableInnerProduct s.totalRounds A t` on `encodeInterleaved β s t`, every honest run
accepts. -/
theorem scheduledBasefold_perfectlyComplete
    (hβ : ∀ j < s.logDimension, subspaceVanishing β j (β j) ≠ 0) :
    PerfectlyComplete (scheduledBasefold β s) (scheduledInputRel β s) Set.univ := by
  rintro ⟨⟨claim, A⟩, w₀⟩ t ⟨hclaim, hw₀⟩ obs hobs
  have hblocks : PerfectlyComplete
      (Choreo.repeatUp (m := .oracle)
        (T := fun b => L × (Fin (s.logBatchSize + s.prefixWidth b) → L))
        (B := fun b => (scheduledHistorySlot L s.logBatchSize b).bundle)
        (W := fun _ => Input L 1 s.totalRounds)
        (p := fun b => blockProtocolSpec L (s.blockWidth b))
        s.numBlocks (fun b y => scheduledCommitBlock β s A b y)
        (fun y => (terminalBlock β s A y).bind (scheduledClosingSteps β s A)))
      (scheduledClaimRel β s A s.logBatchSize 0) Set.univ :=
    PerfectlyComplete.repeatUp (m := .oracle)
      (T := fun b => L × (Fin (s.logBatchSize + s.prefixWidth b) → L))
      (B := fun b => (scheduledHistorySlot L s.logBatchSize b).bundle)
      (W := fun _ => Input L 1 s.totalRounds)
      (p := fun b => blockProtocolSpec L (s.blockWidth b))
      s.numBlocks (body := fun b y => scheduledCommitBlock β s A b y)
      (fun b => scheduledClaimRel β s A (s.logBatchSize + s.prefixWidth b) b)
      (fun b => scheduledCommitBlock_perfectlyComplete β s A b.isLt)
      ((terminalBlock_perfectlyComplete β s A).bind
        (scheduledClosingSteps_perfectlyComplete β s hβ A))
  have hall := (laneFoldBlock_perfectlyComplete β s A).bind hblocks
  exact hall ((claim, ![]), w₀) t ⟨hclaim, hw₀⟩ obs hobs

/-- **Completeness of `scheduledBasefold`**: for every challenge oracle, the oracle reduction of
`scheduledBasefold` is complete with error `0` from `scheduledInputRel β s`. -/
theorem scheduledBasefold_completeness
    (hβ : ∀ j < s.logDimension, subspaceVanishing β j (β j) ≠ 0)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (scheduledProtocolSpec L s))) :
    (Choreo.oracleReduction (scheduledBasefold β s)).completenessWithOracle oracle
      (scheduledInputRel β s) Set.univ 0 :=
  (scheduledBasefold_perfectlyComplete β s hβ).completeness oracle

end Closing

end Binius.BinaryBasefold.Scheduled
