/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao, Alexander Hicks
-/
module

public import ArkLib.Data.Probability.Instances
public import ArkLib.Interactive.Choreo.Knowledge
public import ArkLib.Interactive.Security.Implications.BadEvents
public import ArkLib.ProofSystem.Binius.BinaryBasefold.BridgeQuery
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Knowledge.Query
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Soundness.FoldDistance
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Soundness.Terminal
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Scheduled.LaneSoundness

/-!
# Variable-width terminal and query-phase soundness for generalized Binary Basefold

This module proves round-by-round soundness and knowledge soundness of `scheduledClosingSteps`
for an arbitrary variable-width folding schedule `s : FoldSchedule` with positive block widths
`hwidths : ∀ b < s.numBlocks, 0 < s.blockWidth b`, without any uniform-divisibility assumption
`ϑ ∣ ℓ`.

Outside the folding bad events:

1. Passing all `"terminal"` checks forces the terminal committed word `w (Fin.last s.numBlocks)`
   to fold to the constant word `c` everywhere on `S⁽logDimension⁾`. By
   `Binius.BinaryBasefold.mem_code_of_iteratedFold_eq_const_of_not_badEvent` (or directly when
   `s.logTerm = 0`), the terminal word is an exact codeword in `code (s.prefixWidth s.numBlocks)`
   that is compliant with `c` (`terminal_mem_code_of_all_terminalChecks`).
2. Whenever all blocks `b > b*` are compliant and no folding bad event occurred, backward
   induction from `Fin.last s.numBlocks` down to `b* + 1` shows that at every query vector `v`
   passing all consistency checks above `b*`, word `w (b* + 1)` agrees with its unique decoded
   codeword at `sDomainPoint (s.prefixWidth (b* + 1)) v`.
3. Consequently, if either some FRI block `b* < s.numBlocks` is noncompliant (using
   `not_pairUniqueDecodingClose_iteratedFold_of_not_isCompliant`) or the lane-folded initial word
   fails `LaneWordConsistent` at level `0`, then a single uniform query repetition accepts with
   probability at most `1 / 2 + 1 / (2 * 2 ^ s.logInvRate)` (`prob_all_scheduledQueryChecks_le`).
4. Across `s.queryCount` independent uniform queries, `scheduledClosingSteps` is round-by-round
   knowledge sound with error `(1 / 2 + 1 / (2 * 2 ^ s.logInvRate)) ^ s.queryCount`
   (`scheduledClosingSteps_rbrKnowledgeSoundness`).

## Main definitions

* `Binius.BinaryBasefold.Scheduled.ScheduledBlockBadEvent`,
  `Binius.BinaryBasefold.Scheduled.ScheduledBlockCompliant`,
  `Binius.BinaryBasefold.Scheduled.TerminalBlockBadEvent`,
  `Binius.BinaryBasefold.Scheduled.TerminalBlockCompliant`: block-local bad events and compliance.
* `Binius.BinaryBasefold.Scheduled.ScheduledHasFoldingBadEvent`,
  `Binius.BinaryBasefold.Scheduled.TerminalHasFoldingBadEvent`,
  `Binius.BinaryBasefold.Scheduled.ScheduledFoldingConsistent`,
  `Binius.BinaryBasefold.Scheduled.LaneWordConsistent`: schedule-wide invariants.
* `Binius.BinaryBasefold.Scheduled.scheduledFinalLanguage`,
  `Binius.BinaryBasefold.Scheduled.scheduledFinalKnowledgeRel`: post-terminal soundness relation.

## Main statements

* `Binius.BinaryBasefold.Scheduled.terminal_mem_code_of_all_terminalChecks`: exact code
  membership and compliance of the terminal word after passing `terminalChecks`.
* `Binius.BinaryBasefold.Scheduled.prob_all_scheduledQueryChecks_le`: single-query rejection
  bound `≤ 1 / 2 + 1 / (2 * 2 ^ s.logInvRate)`.
* `Binius.BinaryBasefold.Scheduled.scheduledClosingSteps_rbrSoundness`,
  `Binius.BinaryBasefold.Scheduled.scheduledClosingSteps_rbrKnowledgeSoundness`: closing-stage
  round-by-round soundness and knowledge soundness.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Section 4.3.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.BinaryBasefold.Scheduled

open AdditiveNTT Code Finset Interactive Interactive.Choreo OracleComp
open Binius.BinaryBasefold
open Sumcheck (Input)
open scoped ENNReal NNReal

noncomputable section

variable {L : Type} [Field L] [Fintype L] [DecidableEq L]
variable (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q] [hF₂ : Fact (Fintype.card 𝔽q = 2)] [Algebra 𝔽q L]
variable {d : ℕ} [NeZero d] (β' : Fin d → L) [Fact (LinearIndependent 𝔽q β')]
variable [Fact (β' 0 = 1)]

omit [Fintype 𝔽q] hF₂ in
local instance instFactPrimeRingCharSchedQuery [Finite 𝔽q] : Fact (Nat.Prime (ringChar 𝔽q)) :=
  ⟨CharP.prime_ringChar 𝔽q⟩

variable (s : FoldSchedule) [NeZero s.logDimension] [NeZero s.logInvRate]
variable (hrate : s.logDimension + s.logInvRate < d)

/-! ### Schedule index helpers and variable-width block predicates -/

omit [NeZero s.logDimension] [NeZero s.logInvRate] in
/-- Prefix width of `c < b` plus `blockWidth c` fits inside `s.prefixWidth b`. -/
theorem prefixWidth_succ_le_of_lt {c b : ℕ} (h : c < b) :
    s.prefixWidth c + s.blockWidth c ≤ s.prefixWidth b :=
  s.prefixWidth_mono h

omit [NeZero s.logDimension] [NeZero s.logInvRate] in
/-- Prefix width of `m ≤ s.numBlocks` is at most `s.logDimension`. -/
theorem prefixWidth_le_logDimension {m : ℕ} (hm : m ≤ s.numBlocks) :
    s.prefixWidth m ≤ s.logDimension :=
  (s.prefixWidth_mono hm).trans (Nat.le_add_right _ s.logTerm)

omit [NeZero d] [NeZero s.logDimension] [NeZero s.logInvRate] in
include hrate in
/-- Prefix width of `m ≤ s.numBlocks` fits strictly below `d`. -/
theorem prefixWidth_lt_d {m : ℕ} (hm : m ≤ s.numBlocks) :
    s.prefixWidth m < d := by
  have := prefixWidth_le_logDimension s hm
  omega

/-- The incremental folding bad event of committed block `c < s.numBlocks` after its first
`m ≤ s.blockWidth c` challenges `rc`. -/
def ScheduledBlockBadEvent (c : ℕ) {m : ℕ} (f : L → L) (rc : Fin m → L) : Prop :=
  ∃ (hc : c < s.numBlocks) (hm : m ≤ s.blockWidth c),
    IncrementalFoldingBadEvent 𝔽q β' (h_ℓ_add_R_rate := hrate)
      (block_start_idx := ⟨s.prefixWidth c, prefixWidth_lt_d s hrate hc.le⟩)
      (midIdx := ⟨s.prefixWidth c + m, by
        have := s.prefixWidth_succ_le_logDimension hc
        dsimp [FoldSchedule.prefixWidth] at this; omega⟩)
      (destIdx := ⟨s.prefixWidth (c + 1), prefixWidth_lt_d s hrate hc⟩)
      m hm rfl rfl (s.prefixWidth_succ_le_logDimension hc) (fun y => f y) rc

/-- Compliance of committed block `c < s.numBlocks` with next word `g` and challenges `rc`. -/
def ScheduledBlockCompliant (c : ℕ) (f g : L → L) (rc : Fin (s.blockWidth c) → L) : Prop :=
  ∃ hc : c < s.numBlocks,
    IsCompliant 𝔽q β' (h_ℓ_add_R_rate := hrate)
      ⟨s.prefixWidth c, prefixWidth_lt_d s hrate hc.le⟩
      (destIdx := ⟨s.prefixWidth (c + 1), prefixWidth_lt_d s hrate hc⟩)
      (s.blockWidth c) rfl (s.prefixWidth_succ_le_logDimension hc) (fun y => f y) (fun y => g y) rc

/-- Incremental folding bad event of the terminal block (width `s.logTerm`) after `m ≤ s.logTerm`
challenges `rc`. -/
def TerminalBlockBadEvent {m : ℕ} (f : L → L) (rc : Fin m → L) : Prop :=
  ∃ hm : m ≤ s.logTerm,
    IncrementalFoldingBadEvent 𝔽q β' (h_ℓ_add_R_rate := hrate)
      (block_start_idx := ⟨s.prefixWidth s.numBlocks, prefixWidth_lt_d s hrate le_rfl⟩)
      (midIdx := ⟨s.prefixWidth s.numBlocks + m, by
        unfold FoldSchedule.logDimension at hrate; omega⟩)
      (destIdx := ⟨s.logDimension, by omega⟩)
      m hm rfl rfl le_rfl (fun y => f y) rc

/-- Compliance of the terminal committed word `f` with constant `c` under
`rc : Fin s.logTerm → L`. -/
def TerminalBlockCompliant (f : L → L) (c : L) (rc : Fin s.logTerm → L) : Prop :=
  IsCompliant 𝔽q β' (h_ℓ_add_R_rate := hrate)
    ⟨s.prefixWidth s.numBlocks, prefixWidth_lt_d s hrate le_rfl⟩
    (destIdx := ⟨s.logDimension, by omega⟩)
    s.logTerm rfl le_rfl (fun y => f y) (fun _ => c) rc

omit [NeZero s.logDimension] in
/-- No block bad event holds before challenge `0`. -/
theorem not_scheduledBlockBadEvent_zero (c : ℕ) (f : L → L) (rc : Fin 0 → L) :
    ¬ ScheduledBlockBadEvent 𝔽q β' s hrate c f rc := by
  rintro ⟨hc, hm, hbad⟩
  exact not_incrementalFoldingBadEvent_zero 𝔽q β' _ 0 rfl rfl rfl _ _ _ hbad

omit [NeZero s.logDimension] in
/-- No terminal block bad event holds before challenge `0`. -/
theorem not_terminalBlockBadEvent_zero (f : L → L) (rc : Fin 0 → L) :
    ¬ TerminalBlockBadEvent 𝔽q β' s hrate f rc := by
  rintro ⟨hm, hbad⟩
  exact not_incrementalFoldingBadEvent_zero 𝔽q β' _ 0 rfl rfl rfl _ _ _ hbad

/-- Cumulative folding bad event before round `j` of committed block `b ≤ s.numBlocks`. -/
def ScheduledHasFoldingBadEvent (b j : ℕ)
    (r' : Fin (s.logBatchSize + s.prefixWidth b + j) → L) (w : Fin (b + 1) → L → L) : Prop :=
  (∃ c : Fin b, ScheduledBlockBadEvent 𝔽q β' s hrate c (w c.castSucc)
      (challengeSlice r' (s.logBatchSize + s.prefixWidth c) (s.blockWidth c)
        (by have := prefixWidth_succ_le_of_lt s c.isLt; omega))) ∨
    ScheduledBlockBadEvent 𝔽q β' s hrate b (w (Fin.last b))
      (challengeSlice r' (s.logBatchSize + s.prefixWidth b) j le_rfl)

/-- Cumulative folding bad event during the terminal block after `j ≤ s.logTerm` challenges. -/
def TerminalHasFoldingBadEvent (j : ℕ)
    (r' : Fin (s.logBatchSize + s.prefixWidth s.numBlocks + j) → L)
    (w : Fin (s.numBlocks + 1) → L → L) : Prop :=
  (∃ c : Fin s.numBlocks, ScheduledBlockBadEvent 𝔽q β' s hrate c (w c.castSucc)
      (challengeSlice r' (s.logBatchSize + s.prefixWidth c) (s.blockWidth c)
        (by have := prefixWidth_succ_le_of_lt s c.isLt; omega))) ∨
    TerminalBlockBadEvent 𝔽q β' s hrate (w (Fin.last s.numBlocks))
      (challengeSlice r' (s.logBatchSize + s.prefixWidth s.numBlocks) j le_rfl)

/-- All completed committed blocks `c < b` are compliant. -/
def ScheduledFoldingConsistent (b j : ℕ)
    (r' : Fin (s.logBatchSize + s.prefixWidth b + j) → L) (w : Fin (b + 1) → L → L) : Prop :=
  ∀ c : Fin b, ScheduledBlockCompliant 𝔽q β' s hrate c (w c.castSucc) (w c.succ)
    (challengeSlice r' (s.logBatchSize + s.prefixWidth c) (s.blockWidth c)
      (by have := prefixWidth_succ_le_of_lt s c.isLt; omega))

/-- Level-`0` word `f₀` is within unique-decoding radius of `code 0` and its decoded codeword is
within unique-decoding radius of `foldLanes s.logBatchSize r_lane w₀`. -/
def LaneWordConsistent (w₀ : L → Fin (2 ^ s.logBatchSize) → L) (f₀ : L → L)
    (r_lane : Fin s.logBatchSize → L) : Prop :=
  ∃ hclose : UniqueDecodingClose 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 (fun y => f₀ y),
    PairUniqueDecodingClose 𝔽q β' (h_ℓ_add_R_rate := hrate) 0
      (fun y => foldLanes s.logBatchSize r_lane (w₀ y))
      (uniqueDecodingCodeword 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 (Nat.zero_le _)
        (fun y => f₀ y) hclose)

/-- **Language after `terminalBlock` and before `scheduledClosingSteps`**. -/
def scheduledFinalLanguage (A : ℕ → L) :
    Set ((L × (Fin s.totalRounds → L) × L) ×
      ((L → Fin (2 ^ s.logBatchSize) → L) × (Fin (s.numBlocks + 1) → L → L))) :=
  {((claim, r', c), (w₀, w)) |
    HasLaneBadEvent 𝔽q β' s hrate s.logBatchSize (laneChallenges s r') w₀ ∨
    TerminalHasFoldingBadEvent 𝔽q β' s hrate s.logTerm
      (r' ∘ Fin.cast (Nat.add_assoc _ _ _)) w ∨
    (claim = foldCoeffs s.totalRounds r' A 0 * c ∧
      ScheduledFoldingConsistent 𝔽q β' s hrate s.numBlocks s.logTerm
        (r' ∘ Fin.cast (Nat.add_assoc _ _ _)) w ∧
      TerminalBlockCompliant 𝔽q β' s hrate (w (Fin.last s.numBlocks)) c
        (terminalChallenges s r') ∧
      LaneWordConsistent 𝔽q β' s hrate w₀ (w 0) (laneChallenges s r'))}

/-- **Post-terminal knowledge relation** (with `Unit` witness). -/
def scheduledFinalKnowledgeRel (A : ℕ → L) :
    Set (((L × (Fin s.totalRounds → L) × L) ×
      ((L → Fin (2 ^ s.logBatchSize) → L) × (Fin (s.numBlocks + 1) → L → L))) × Unit) :=
  (scheduledFinalLanguage 𝔽q β' s hrate A).unitRelation

/-! ### Exact terminal check and backward codeword propagation -/

omit hF₂ [Fact (β' 0 = 1)] [NeZero s.logDimension] in
/-- A 0-step iterated fold is the identity on the domain (casting between equal indices). -/
private theorem iteratedFold_eq_self_of_steps_zero {i dest : Fin d} {steps : ℕ} (h0 : steps = 0)
    (hd : (dest : ℕ) = i + steps) (hle : (dest : ℕ) ≤ s.logDimension)
    (f : sDomain 𝔽q β' hrate i → L) (ch : Fin steps → L)
    (y : sDomain 𝔽q β' hrate i) :
    iteratedFold 𝔽q β' (h_ℓ_add_R_rate := hrate) i steps hd hle f ch
      (cast (congrArg (fun k => ↥(sDomain 𝔽q β' hrate k)) (Fin.ext (by omega))) y) = f y := by
  subst h0
  obtain rfl : dest = i := Fin.ext (by omega)
  rw [iteratedFold_zero_steps 𝔽q β' (h_ℓ_add_R_rate := hrate) dest hd hle f ch]
  rfl

omit [Fact (β' 0 = 1)] [NeZero s.logDimension] in
/-- An exact codeword decodes to itself. -/
private theorem uniqueDecodingCodeword_of_mem_code {i : Fin d} (hi : (i : ℕ) ≤ s.logDimension)
    (f : sDomain 𝔽q β' hrate i → L) (hf : f ∈ code 𝔽q β' (h_ℓ_add_R_rate := hrate) i)
    (hc : UniqueDecodingClose 𝔽q β' (h_ℓ_add_R_rate := hrate) i f) :
    uniqueDecodingCodeword 𝔽q β' (h_ℓ_add_R_rate := hrate) i hi f hc = f := by
  have hspec := (uniqueDecodingCodeword_spec 𝔽q β' (h_ℓ_add_R_rate := hrate) i hi f hc).2.2
    f hf (by rw [hammingDist_self]; exact Nat.zero_le _)
  exact hspec.symm

variable (β : ℕ → L)

omit [Fact (β' 0 = 1)] [NeZero s.logDimension] in
/-- Every point of `S⁽logDimension⁾` is realized by `terminalPointCoords s u` for some
`u : Fin (2 ^ s.logInvRate)`. -/
theorem exists_terminalPointCoords (hbasis : ∀ j : Fin d, β j = β' j)
    (y : sDomain 𝔽q β' hrate ⟨s.logDimension, by omega⟩) :
    ∃ u : Fin (2 ^ s.logInvRate),
      sDomainPoint 𝔽q hbasis hrate ⟨s.logDimension, by omega⟩ (terminalPointCoords s u) = y := by
  have hbij := sDomainPoint_prependZeros_bijective 𝔽q hbasis hrate
    (i := ⟨s.logDimension, by omega⟩) (by dsimp only; have hR := NeZero.pos s.logInvRate; omega)
  obtain ⟨v, hv⟩ := hbij.surjective y
  let v' : Fin s.logInvRate → Fin 2 := fun j =>
    v ⟨j.val, by dsimp only; have := j.isLt; omega⟩
  let u : Fin (2 ^ s.logInvRate) := finFunctionFinEquiv v'
  refine ⟨u, ?_⟩
  rw [← hv]
  apply Subtype.ext
  change domainPoint β s.logDimension (terminalPointCoords s u) =
    domainPoint β s.logDimension (prependZeros s.logDimension v)
  refine domainPoint_congr β fun k hk => ?_
  simp only [terminalPointCoords, hk, ↓reduceIte, prependZeros]
  have hidx : k.val - s.logDimension < s.logInvRate := by
    have := k.isLt; unfold FoldSchedule.logDomain at this; omega
  have hbit : u.val.testBit (k.val - s.logDimension) =
      decide (v' ⟨k.val - s.logDimension, hidx⟩ = 1) := by
    have h1 := finFunctionFinEquiv_symm_apply_val u ⟨k.val - s.logDimension, hidx⟩
    rw [Equiv.symm_apply_apply] at h1
    rw [Nat.testBit_eq_decide_div_mod_eq, ← h1]
    cases hv' : v' ⟨k.val - s.logDimension, hidx⟩ using Fin.cases with
    | zero => simp
    | succ a => fin_cases a; simp
  rw [hbit]
  cases hv' : v' ⟨k.val - s.logDimension, hidx⟩ using Fin.cases with
  | zero => simp [v', hv']
  | succ a => fin_cases a; simp [v', hv']

omit [NeZero s.logDimension] in
/-- Passing all `terminalChecks` outside `TerminalBlockBadEvent` forces the terminal committed word
`w (Fin.last s.numBlocks)` to be an exact codeword in `code (s.prefixWidth s.numBlocks)` that is
compliant with `c`. -/
theorem terminal_mem_code_of_all_terminalChecks (hbasis : ∀ j : Fin d, β j = β' j)
    (w : Fin (s.numBlocks + 1) → L → L) (r' : Fin s.totalRounds → L) (c : L)
    (hterm : (terminalChecks β s w r' c).all VerifierCheck.holds = true)
    (hnoBad : ¬ TerminalBlockBadEvent 𝔽q β' s hrate
      (w (Fin.last s.numBlocks)) (terminalChallenges s r')) :
    (fun y : sDomain 𝔽q β' hrate ⟨s.prefixWidth s.numBlocks, prefixWidth_lt_d s hrate le_rfl⟩ =>
      w (Fin.last s.numBlocks) y) ∈
      code 𝔽q β' (h_ℓ_add_R_rate := hrate)
        ⟨s.prefixWidth s.numBlocks, prefixWidth_lt_d s hrate le_rfl⟩ ∧
    TerminalBlockCompliant 𝔽q β' s hrate (w (Fin.last s.numBlocks)) c
      (terminalChallenges s r') := by
  have hfold_eq :
      iteratedFold 𝔽q β' (h_ℓ_add_R_rate := hrate)
        ⟨s.prefixWidth s.numBlocks, prefixWidth_lt_d s hrate le_rfl⟩
        s.logTerm (destIdx := ⟨s.logDimension, by omega⟩) rfl le_rfl
        (fun y => w (Fin.last s.numBlocks) y) (terminalChallenges s r') = fun _ => c := by
    funext y
    obtain ⟨u, rfl⟩ := exists_terminalPointCoords 𝔽q β' s hrate β hbasis y
    have hu := (List.all_eq_true.mp hterm) _
      (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)
    simp only [beq_iff_eq] at hu
    rw [← iteratedFoldFiber_sDomainPoint 𝔽q hbasis hrate (terminalPointCoords s u) s.logTerm
      ⟨s.prefixWidth s.numBlocks, prefixWidth_lt_d s hrate le_rfl⟩
      ⟨s.logDimension, by omega⟩ rfl le_rfl (fun z => w (Fin.last s.numBlocks) z)
      (terminalChallenges s r')]
    exact hu
  have hmem : (fun y : sDomain 𝔽q β' hrate
      ⟨s.prefixWidth s.numBlocks, prefixWidth_lt_d s hrate le_rfl⟩ =>
    w (Fin.last s.numBlocks) y) ∈
      code 𝔽q β' (h_ℓ_add_R_rate := hrate)
        ⟨s.prefixWidth s.numBlocks, prefixWidth_lt_d s hrate le_rfl⟩ := by
    rcases Nat.eq_zero_or_pos s.logTerm with h0 | hpos
    · have hconst : (fun y : sDomain 𝔽q β' hrate
          ⟨s.prefixWidth s.numBlocks, prefixWidth_lt_d s hrate le_rfl⟩ =>
        w (Fin.last s.numBlocks) y) = fun _ => c := by
        funext y
        have hself := iteratedFold_eq_self_of_steps_zero 𝔽q β' s hrate h0
          (i := ⟨s.prefixWidth s.numBlocks, prefixWidth_lt_d s hrate le_rfl⟩)
          (dest := ⟨s.logDimension, by omega⟩) rfl le_rfl
          (fun z => w (Fin.last s.numBlocks) z) (terminalChallenges s r') y
        exact hself.symm.trans (congrFun hfold_eq _)
      rw [hconst]
      exact const_mem_code 𝔽q β' (h_ℓ_add_R_rate := hrate) c
    · have hlt : s.prefixWidth s.numBlocks < s.logDimension := by
        unfold FoldSchedule.logDimension; omega
      apply mem_code_of_iteratedFold_eq_const_of_not_badEvent 𝔽q β'
        ⟨s.prefixWidth s.numBlocks, hlt⟩ s.logTerm rfl le_rfl
        (fun y => w (Fin.last s.numBlocks) y) (terminalChallenges s r') c hfold_eq
      intro hbad
      apply hnoBad
      refine ⟨le_rfl, ?_⟩
      exact (incrementalFoldingBadEvent_full_iff 𝔽q β' (h_ℓ_add_R_rate := hrate)
        (ϑ := s.logTerm) ⟨s.prefixWidth s.numBlocks, prefixWidth_lt_d s hrate le_rfl⟩
        (midIdx := ⟨s.logDimension, by omega⟩) (destIdx := ⟨s.logDimension, by omega⟩)
        rfl rfl le_rfl (fun y => w (Fin.last s.numBlocks) y) (terminalChallenges s r')).mpr hbad
  refine ⟨hmem, ?_⟩
  have hfw : FiberwiseClose 𝔽q β' (h_ℓ_add_R_rate := hrate)
      ⟨s.prefixWidth s.numBlocks, prefixWidth_lt_d s hrate le_rfl⟩
      s.logTerm (destIdx := ⟨s.logDimension, by omega⟩) rfl le_rfl
      (fun y => w (Fin.last s.numBlocks) y) := by
    unfold FiberwiseClose
    have hz : fiberwiseDistance 𝔽q β' (h_ℓ_add_R_rate := hrate)
        ⟨s.prefixWidth s.numBlocks, prefixWidth_lt_d s hrate le_rfl⟩
        s.logTerm (destIdx := ⟨s.logDimension, by omega⟩) rfl le_rfl
        (fun y => w (Fin.last s.numBlocks) y) = 0 :=
      le_antisymm (Nat.sInf_le ⟨⟨_, hmem⟩, Set.mem_univ _, by
        simp [pairFiberwiseDistance, fiberwiseDisagreementSet]⟩) (Nat.zero_le _)
    rw [hz]
    simp only [Nat.cast_zero, mul_zero]
    exact_mod_cast codeDistance_pos 𝔽q β' (h_ℓ_add_R_rate := hrate) ⟨s.logDimension, by omega⟩
  have hnext : UniqueDecodingClose 𝔽q β' (h_ℓ_add_R_rate := hrate) ⟨s.logDimension, by omega⟩
      (fun _ => c) := by
    unfold UniqueDecodingClose
    rw [Code.distFromCode_of_mem _ (const_mem_code 𝔽q β' (h_ℓ_add_R_rate := hrate) c), mul_zero]
    exact_mod_cast codeDistance_pos 𝔽q β' (h_ℓ_add_R_rate := hrate) ⟨s.logDimension, by omega⟩
  refine ⟨hfw, hnext, ?_⟩
  dsimp only
  rw [uniqueDecodingCodeword_of_mem_code 𝔽q β' s hrate _ _ hmem,
    uniqueDecodingCodeword_of_mem_code 𝔽q β' s hrate _ _
      (const_mem_code 𝔽q β' (h_ℓ_add_R_rate := hrate) c),
    hfold_eq]

omit [Fact (β' 0 = 1)] [NeZero s.logDimension] in
/-- **Single-level disagreement bound**: if two functions `f, g : S⁽ⁱ⁾ → L` are not within
unique-decoding distance (`¬ PairUniqueDecodingClose i f g`), then they agree at the image of a
uniform query vector `v : Fin s.logDomain → Fin 2` with probability at most
`1 / 2 + 1 / (2 * 2 ^ s.logInvRate)`. -/
theorem prob_eq_sDomainPoint_le_of_not_pairUniqueDecodingClose (hbasis : ∀ j : Fin d, β j = β' j)
    {i : Fin d} (hi : (i : ℕ) ≤ s.logDimension)
    (f g : sDomain 𝔽q β' hrate i → L)
    (hfar : ¬ PairUniqueDecodingClose 𝔽q β' (h_ℓ_add_R_rate := hrate) i f g) :
    Pr{let v ← $ᵗ (Fin s.logDomain → Fin 2)}[
      f (sDomainPoint 𝔽q hbasis hrate i v) = g (sDomainPoint 𝔽q hbasis hrate i v)] ≤
      1 / 2 + 1 / (2 * 2 ^ s.logInvRate) := by
  classical
  have hR := NeZero.pos s.logInvRate
  have hcard : Fintype.card (sDomain 𝔽q β' hrate i) = 2 ^ (s.logDomain - i.val) := by
    have hsc := sDomain_card 𝔽q β' hrate i (by omega)
    rw [hF₂.out] at hsc
    simpa [FoldSchedule.logDomain] using hsc
  have hdist_eq : codeDistance 𝔽q β' (h_ℓ_add_R_rate := hrate) i =
      2 ^ (s.logDomain - i.val) - 2 ^ (s.logDimension - i.val) + 1 := by
    have h := codeDistance_eq 𝔽q β' (h_ℓ_add_R_rate := hrate) (i := i) hi
    simpa [FoldSchedule.logDomain] using h
  let eSplit : (Fin s.logDomain → Fin 2) ≃
      (Fin i.val → Fin 2) × (Fin (s.logDimension + s.logInvRate - i.val) → Fin 2) :=
    { toFun := fun v =>
        (fun j => v ⟨j.val, by unfold FoldSchedule.logDomain; omega⟩,
         fun j => v ⟨i.val + j.val, by unfold FoldSchedule.logDomain; omega⟩)
      invFun := fun ⟨p, q⟩ k =>
        if hk : k.val < i.val then p ⟨k.val, hk⟩
        else q ⟨k.val - i.val, by have := k.isLt; unfold FoldSchedule.logDomain at this; omega⟩
      left_inv := fun v => by
        funext k; dsimp only; split_ifs with hk
        · rfl
        · congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨p, q⟩ => by
        ext j
        · simp [j.isLt]
        · simp [show ¬ (i.val + j.val < i.val) by omega] }
  have hdep : ∀ v : Fin s.logDomain → Fin 2,
      sDomainPoint 𝔽q hbasis hrate i v =
        sDomainPoint 𝔽q hbasis hrate i (prependZeros i.val (eSplit v).2) := by
    intro v
    apply Subtype.ext
    refine domainPoint_congr β fun k hk => ?_
    simp only [prependZeros, eSplit, Equiv.coe_fn_mk, hk, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp only; omega
  have hbij := sDomainPoint_prependZeros_bijective 𝔽q hbasis hrate (i := i) (by omega)
  let eDom : (Fin (s.logDimension + s.logInvRate - i.val) → Fin 2) ≃ sDomain 𝔽q β' hrate i :=
    Equiv.ofBijective _ hbij
  let eAll : (Fin s.logDomain → Fin 2) ≃ (Fin i.val → Fin 2) × sDomain 𝔽q β' hrate i :=
    eSplit.trans (Equiv.prodCongr (Equiv.refl _) eDom)
  have hpr : Pr{let v ← $ᵗ (Fin s.logDomain → Fin 2)}[
      f (sDomainPoint 𝔽q hbasis hrate i v) = g (sDomainPoint 𝔽q hbasis hrate i v)] =
      ((Finset.univ.filter fun y : sDomain 𝔽q β' hrate i => f y = g y).card : ℝ≥0∞) /
        (Fintype.card (sDomain 𝔽q β' hrate i) : ℝ≥0∞) := by
    rw [SampleableType.prEvent_uniformSample]
    have hcard_eq : (Finset.univ.filter fun v : Fin s.logDomain → Fin 2 =>
        f (sDomainPoint 𝔽q hbasis hrate i v) = g (sDomainPoint 𝔽q hbasis hrate i v)).card =
        2 ^ i.val * (Finset.univ.filter fun y : sDomain 𝔽q β' hrate i => f y = g y).card := by
      have hfilt : (Finset.univ.filter fun v : Fin s.logDomain → Fin 2 =>
          f (sDomainPoint 𝔽q hbasis hrate i v) = g (sDomainPoint 𝔽q hbasis hrate i v)).card =
          (Finset.univ.filter fun p : (Fin i.val → Fin 2) × sDomain 𝔽q β' hrate i =>
            f p.2 = g p.2).card := by
        refine Finset.card_bij (fun v _ => eAll v) ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          rw [hdep v] at hv
          exact hv
        · intro v₁ _ v₂ _ h; exact eAll.injective h
        · intro p hp
          refine ⟨eAll.symm p, ?_, eAll.apply_symm_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rw [hdep (eAll.symm p)]
          have h2 : sDomainPoint 𝔽q hbasis hrate i (prependZeros i.val (eSplit (eAll.symm p)).2) =
              p.2 := congrArg Prod.snd (eAll.apply_symm_apply p)
          rw [h2]
          exact hp
      rw [hfilt]
      have hprod : (Finset.univ.filter fun p : (Fin i.val → Fin 2) × sDomain 𝔽q β' hrate i =>
          f p.2 = g p.2) =
          (Finset.univ : Finset (Fin i.val → Fin 2)) ×ˢ
            (Finset.univ.filter fun y : sDomain 𝔽q β' hrate i => f y = g y) := by
        ext ⟨a, b⟩; simp
      rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin]
    have htot : Fintype.card (Fin s.logDomain → Fin 2) =
        2 ^ i.val * Fintype.card (sDomain 𝔽q β' hrate i) := by
      rw [hcard, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_add,
        Nat.add_sub_of_le (by unfold FoldSchedule.logDomain; omega)]
    rw [hcard_eq, htot]
    push_cast
    rw [ENNReal.mul_div_mul_left _ _ (by positivity) (by simp)]
  rw [hpr]
  have hagree_sum : (Finset.univ.filter fun y : sDomain 𝔽q β' hrate i => f y = g y).card +
      hammingDist f g = 2 ^ (s.logDomain - i.val) := by
    rw [← hcard, hammingDist, ← Finset.card_union_of_disjoint]
    · convert Finset.card_univ; ext y; simp [em]
    · rw [Finset.disjoint_filter]; intro y _ h1 h2; exact h2 h1
  unfold PairUniqueDecodingClose at hfar
  rw [not_lt, hdist_eq] at hfar
  have hbound_nat :
      2 * (Finset.univ.filter fun y : sDomain 𝔽q β' hrate i => f y = g y).card ≤
        2 ^ (s.logDomain - i.val) + 2 ^ (s.logDimension - i.val) := by omega
  have hpow : 2 ^ (s.logDomain - i.val) = 2 ^ (s.logDimension - i.val) * 2 ^ s.logInvRate := by
    rw [← pow_add]
    congr 1
    unfold FoldSchedule.logDomain
    omega
  rw [hcard]
  have hpos2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have htop2 : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hpowE : ((2 ^ (s.logDomain - i.val) : ℕ) : ℝ≥0∞) =
      (2 : ℝ≥0∞) ^ (s.logDimension - i.val) * (2 : ℝ≥0∞) ^ s.logInvRate := by
    rw [hpow]; push_cast; rfl
  have hpow_ne0 : ((2 ^ (s.logDomain - i.val) : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by positivity)
  have hrhs : (1 / 2 : ℝ≥0∞) + 1 / (2 * 2 ^ s.logInvRate) =
      ((2 ^ (s.logDomain - i.val) + 2 ^ (s.logDimension - i.val) : ℕ) : ℝ≥0∞) /
        (2 * ((2 ^ (s.logDomain - i.val) : ℕ) : ℝ≥0∞)) := by
    rw [Nat.cast_add, ENNReal.add_div]
    congr 1
    · exact (ENNReal.mul_div_mul_right (1 : ℝ≥0∞) 2 hpow_ne0 (by simp)).symm.trans
        (by rw [one_mul, mul_comm])
    · rw [hpowE, show (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (s.logDimension - i.val) * 2 ^ s.logInvRate) =
        (2 * (2 : ℝ≥0∞) ^ s.logInvRate) * (2 : ℝ≥0∞) ^ (s.logDimension - i.val) by ring,
        show ((2 ^ (s.logDimension - i.val) : ℕ) : ℝ≥0∞) =
          1 * (2 : ℝ≥0∞) ^ (s.logDimension - i.val) by simp,
        ENNReal.mul_div_mul_right _ _ (by positivity) (by simp)]
  rw [hrhs]
  calc
    ((Finset.univ.filter fun y : sDomain 𝔽q β' hrate i => f y = g y).card : ℝ≥0∞) /
        ((2 ^ (s.logDomain - i.val) : ℕ) : ℝ≥0∞)
      = (2 * ((Finset.univ.filter fun y : sDomain 𝔽q β' hrate i => f y = g y).card : ℝ≥0∞)) /
          (2 * ((2 ^ (s.logDomain - i.val) : ℕ) : ℝ≥0∞)) :=
        (ENNReal.mul_div_mul_left _ _ hpos2 htop2).symm
    _ ≤ ((2 ^ (s.logDomain - i.val) + 2 ^ (s.logDimension - i.val) : ℕ) : ℝ≥0∞) /
          (2 * ((2 ^ (s.logDomain - i.val) : ℕ) : ℝ≥0∞)) := by
        gcongr
        exact_mod_cast hbound_nat

omit [NeZero s.logDimension] in
/-- Backward codeword agreement along compliant blocks: if the terminal word is an exact codeword,
no committed block incurred `FoldingBadEvent`, and every block `j ≥ m` is compliant, then `w m` is
unique-decoding close and agrees with its decoded codeword at every query point passing all
consistency checks. -/
private theorem word_eq_decoded_of_all_consistencyChecks (hbasis : ∀ j : Fin d, β j = β' j)
    (w₀ : L → Fin (2 ^ s.logBatchSize) → L) (w : Fin (s.numBlocks + 1) → L → L)
    (r' : Fin s.totalRounds → L)
    (hterm_mem : (fun y : sDomain 𝔽q β' hrate
        ⟨s.prefixWidth s.numBlocks, prefixWidth_lt_d s hrate le_rfl⟩ =>
      w (Fin.last s.numBlocks) y) ∈
      code 𝔽q β' (h_ℓ_add_R_rate := hrate)
        ⟨s.prefixWidth s.numBlocks, prefixWidth_lt_d s hrate le_rfl⟩)
    (hnoBlockBad : ∀ b : Fin s.numBlocks,
      ¬ FoldingBadEvent 𝔽q β' (h_ℓ_add_R_rate := hrate)
        ⟨s.prefixWidth b, prefixWidth_lt_d s hrate b.isLt.le⟩
        (s.blockWidth b) (destIdx := ⟨s.prefixWidth (b + 1), prefixWidth_lt_d s hrate b.isLt⟩)
        rfl (s.prefixWidth_succ_le_logDimension b.isLt)
        (fun y => w b.castSucc y) (scheduledBlockChallenges s r' b))
    {m : ℕ} (hm : m ≤ s.numBlocks)
    (hcomp : ∀ j : Fin s.numBlocks, m ≤ j.val →
      ScheduledBlockCompliant 𝔽q β' s hrate j (w j.castSucc) (w j.succ)
        (scheduledBlockChallenges s r' j)) :
    ∃ hclose : UniqueDecodingClose 𝔽q β' (h_ℓ_add_R_rate := hrate)
        ⟨s.prefixWidth m, prefixWidth_lt_d s hrate hm⟩
        (fun y => w ⟨m, by omega⟩ y),
      ∀ v : Fin s.logDomain → Fin 2,
        (scheduledQueryChecks β s w₀ w r' v).all VerifierCheck.holds = true →
        w ⟨m, by omega⟩ (sDomainPoint 𝔽q hbasis hrate
          ⟨s.prefixWidth m, prefixWidth_lt_d s hrate hm⟩ v) =
        uniqueDecodingCodeword 𝔽q β' (h_ℓ_add_R_rate := hrate)
          ⟨s.prefixWidth m, prefixWidth_lt_d s hrate hm⟩
          (prefixWidth_le_logDimension s hm)
          (fun y => w ⟨m, by omega⟩ y) hclose
          (sDomainPoint 𝔽q hbasis hrate
            ⟨s.prefixWidth m, prefixWidth_lt_d s hrate hm⟩ v) := by
  generalize hk : s.numBlocks - m = dist
  induction dist generalizing m with
  | zero =>
    have hmeq : m = s.numBlocks := by omega
    subst hmeq
    have hclose : UniqueDecodingClose 𝔽q β' (h_ℓ_add_R_rate := hrate)
        ⟨s.prefixWidth s.numBlocks, prefixWidth_lt_d s hrate le_rfl⟩
        (fun y => w (Fin.last s.numBlocks) y) := by
      unfold UniqueDecodingClose
      rw [Code.distFromCode_of_mem _ hterm_mem, mul_zero]
      exact_mod_cast codeDistance_pos 𝔽q β' (h_ℓ_add_R_rate := hrate) _
    refine ⟨hclose, fun v _ => ?_⟩
    change w (Fin.last s.numBlocks) _ =
      uniqueDecodingCodeword 𝔽q β' (h_ℓ_add_R_rate := hrate)
        ⟨s.prefixWidth s.numBlocks, prefixWidth_lt_d s hrate le_rfl⟩
        (prefixWidth_le_logDimension s le_rfl)
        (fun y => w (Fin.last s.numBlocks) y) hclose _
    rw [uniqueDecodingCodeword_of_mem_code 𝔽q β' s hrate _ _ hterm_mem]
  | succ dist ih =>
    have hmlt : m < s.numBlocks := by omega
    obtain ⟨hclose_next, hagree_next⟩ := ih hmlt (fun j hj => hcomp j (by omega)) (by omega)
    obtain ⟨_, hfw_m, _, hfold_m⟩ := hcomp ⟨m, hmlt⟩ le_rfl
    have hclose_m : UniqueDecodingClose 𝔽q β' (h_ℓ_add_R_rate := hrate)
        ⟨s.prefixWidth m, prefixWidth_lt_d s hrate hm⟩
        (fun y => w ⟨m, by omega⟩ y) :=
      uniqueDecodingClose_of_fiberwiseClose 𝔽q β' _ _ rfl
        (s.prefixWidth_succ_le_logDimension hmlt) _ hfw_m
    refine ⟨hclose_m, fun v hv => ?_⟩
    by_contra hdiff
    let y_m := sDomainPoint 𝔽q hbasis hrate
      ⟨s.prefixWidth m, prefixWidth_lt_d s hrate hm⟩ v
    let y_next := sDomainPoint 𝔽q hbasis hrate
      ⟨s.prefixWidth (m + 1), prefixWidth_lt_d s hrate hmlt⟩ v
    have hqmap : iteratedQuotientMap 𝔽q β' hrate
        (i := ⟨s.prefixWidth m, prefixWidth_lt_d s hrate hm⟩)
        (destIdx := ⟨s.prefixWidth (m + 1), prefixWidth_lt_d s hrate hmlt⟩)
        (k := s.blockWidth m) rfl (s.prefixWidth_succ_le_logDimension hmlt) y_m = y_next := by
      apply (sDomain_basis 𝔽q β' hrate
        ⟨s.prefixWidth (m + 1), prefixWidth_lt_d s hrate hmlt⟩
        (by dsimp only; have hR := NeZero.pos s.logInvRate
            have hdim := s.prefixWidth_succ_le_logDimension hmlt; omega)).repr.injective
      ext j
      have e := getSDomainBasisCoeff_of_iteratedQuotientMap 𝔽q β' hrate
        ⟨s.prefixWidth m, prefixWidth_lt_d s hrate hm⟩ (k := s.blockWidth m)
        (destIdx := ⟨s.prefixWidth (m + 1), prefixWidth_lt_d s hrate hmlt⟩)
        rfl (s.prefixWidth_succ_le_logDimension hmlt) y_m j
      rw [e, repr_sDomainPoint, repr_sDomainPoint]
      congr 2; apply Fin.ext; dsimp [FoldSchedule.prefixWidth]; omega
    have hmem_fw : y_next ∈ fiberwiseDisagreementSet 𝔽q β' (h_ℓ_add_R_rate := hrate)
        ⟨s.prefixWidth m, prefixWidth_lt_d s hrate hm⟩
        (s.blockWidth m) (destIdx := ⟨s.prefixWidth (m + 1), prefixWidth_lt_d s hrate hmlt⟩)
        rfl (s.prefixWidth_succ_le_logDimension hmlt)
        (fun y => w ⟨m, by omega⟩ y)
        (uniqueDecodingCodeword 𝔽q β' (h_ℓ_add_R_rate := hrate)
          ⟨s.prefixWidth m, prefixWidth_lt_d s hrate hm⟩
          (prefixWidth_le_logDimension s hm)
          (fun y => w ⟨m, by omega⟩ y) hclose_m) :=
      (mem_fiberwiseDisagreementSet_iff 𝔽q β' _ _ rfl _ _ _ y_next).2 ⟨y_m, hqmap, hdiff⟩
    have hpres := hnoBlockBad ⟨m, hmlt⟩
    unfold FoldingBadEvent at hpres
    simp only [hfw_m, ↓reduceDIte, not_not] at hpres
    have hmem_dis := hpres hmem_fw
    simp only [disagreementSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem_dis
    have hchk := (List.all_eq_true.mp hv) _
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨m, hmlt⟩, List.mem_finRange _, rfl⟩))
    simp only [beq_iff_eq] at hchk
    change iteratedFoldFiber β v (s.prefixWidth m) (scheduledBlockChallenges s r' ⟨m, hmlt⟩)
        (fun idx => (fun y : sDomain 𝔽q β' hrate
          ⟨s.prefixWidth m, prefixWidth_lt_d s hrate hm⟩ => w ⟨m, by omega⟩ y)
          (sDomainPoint 𝔽q hbasis hrate
            ⟨s.prefixWidth m, prefixWidth_lt_d s hrate hm⟩
            (setBlock v (s.prefixWidth m) (s.blockWidth m) idx))) =
      w ⟨m + 1, by omega⟩ y_next at hchk
    rw [iteratedFoldFiber_sDomainPoint 𝔽q hbasis hrate v (s.blockWidth m)
      ⟨s.prefixWidth m, prefixWidth_lt_d s hrate hm⟩
      ⟨s.prefixWidth (m + 1), prefixWidth_lt_d s hrate hmlt⟩
      rfl (s.prefixWidth_succ_le_logDimension hmlt) (fun y => w ⟨m, by omega⟩ y)
      (scheduledBlockChallenges s r' ⟨m, hmlt⟩)] at hchk
    have hnext_eq := hagree_next v hv
    apply hmem_dis
    exact hchk.trans (hnext_eq.trans (congrFun hfold_m.symm y_next))

omit [NeZero s.logDimension] in
/-- **Single-query rejection bound for variable-width interleaved schedules**: under positive block
widths `hwidths`, if all terminal checks pass, no folding bad event occurred, and either some FRI
block is noncompliant or `LaneWordConsistent` fails, then all query checks at a uniform point `v`
pass with probability at most `1 / 2 + 1 / (2 * 2 ^ s.logInvRate)`. -/
theorem prob_all_scheduledQueryChecks_le (hbasis : ∀ j : Fin d, β j = β' j)
    (hwidths : ∀ b < s.numBlocks, 0 < s.blockWidth b)
    (w₀ : L → Fin (2 ^ s.logBatchSize) → L) (w : Fin (s.numBlocks + 1) → L → L)
    (r' : Fin s.totalRounds → L) (c : L)
    (hterm : (terminalChecks β s w r' c).all VerifierCheck.holds = true)
    (hnoBad : ¬ TerminalHasFoldingBadEvent 𝔽q β' s hrate s.logTerm
      (r' ∘ Fin.cast (Nat.add_assoc _ _ _)) w)
    (hfail : ¬ (ScheduledFoldingConsistent 𝔽q β' s hrate s.numBlocks s.logTerm
        (r' ∘ Fin.cast (Nat.add_assoc _ _ _)) w ∧
      LaneWordConsistent 𝔽q β' s hrate w₀ (w 0) (laneChallenges s r'))) :
    Pr{let v ← $ᵗ (Fin s.logDomain → Fin 2)}[
      (scheduledQueryChecks β s w₀ w r' v).all VerifierCheck.holds = true] ≤
      1 / 2 + 1 / (2 * 2 ^ s.logInvRate) := by
  have hnoTermBad : ¬ TerminalBlockBadEvent 𝔽q β' s hrate
      (w (Fin.last s.numBlocks)) (terminalChallenges s r') := fun h => by
    apply hnoBad; right
    exact h
  have hnoBlockBad : ∀ b : Fin s.numBlocks,
      ¬ FoldingBadEvent 𝔽q β' (h_ℓ_add_R_rate := hrate)
        ⟨s.prefixWidth b, prefixWidth_lt_d s hrate b.isLt.le⟩
        (s.blockWidth b) (destIdx := ⟨s.prefixWidth (b + 1), prefixWidth_lt_d s hrate b.isLt⟩)
        rfl (s.prefixWidth_succ_le_logDimension b.isLt)
        (fun y => w b.castSucc y) (scheduledBlockChallenges s r' b) := by
    intro b hbad
    apply hnoBad; left
    refine ⟨b, b.isLt, le_rfl, ?_⟩
    have hch : challengeSlice (r' ∘ Fin.cast (Nat.add_assoc _ _ _))
        (s.logBatchSize + s.prefixWidth b) (s.blockWidth b)
        (by have := prefixWidth_succ_le_of_lt s b.isLt; omega) =
        scheduledBlockChallenges s r' b := rfl
    rw [hch]
    exact (incrementalFoldingBadEvent_full_iff 𝔽q β'
      ⟨s.prefixWidth b, prefixWidth_lt_d s hrate b.isLt.le⟩
      rfl rfl (s.prefixWidth_succ_le_logDimension b.isLt) _ _).mpr hbad
  have ⟨hterm_mem, _⟩ :=
    terminal_mem_code_of_all_terminalChecks 𝔽q β' s hrate β hbasis w r' c hterm hnoTermBad
  classical
  by_cases hall : ∀ b : Fin s.numBlocks,
      ScheduledBlockCompliant 𝔽q β' s hrate b (w b.castSucc) (w b.succ)
        (scheduledBlockChallenges s r' b)
  · obtain ⟨hclose₀, hagree₀⟩ := word_eq_decoded_of_all_consistencyChecks 𝔽q β' s hrate β hbasis
      w₀ w r' hterm_mem hnoBlockBad (Nat.zero_le _) (fun j _ => hall j)
    have hnot_lane : ¬ PairUniqueDecodingClose 𝔽q β' (h_ℓ_add_R_rate := hrate) 0
        (fun y => foldLanes s.logBatchSize (laneChallenges s r') (w₀ y))
        (uniqueDecodingCodeword 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 (Nat.zero_le _)
          (fun y => w 0 y) hclose₀) := by
      intro hlane
      exact hfail ⟨fun b => hall b, ⟨hclose₀, hlane⟩⟩
    refine (prEvent_mono _ _ _ fun v hv => ?_).trans
      (prob_eq_sDomainPoint_le_of_not_pairUniqueDecodingClose 𝔽q β' s hrate β hbasis
        (i := 0) (Nat.zero_le _)
        (fun y => foldLanes s.logBatchSize (laneChallenges s r') (w₀ y))
        (uniqueDecodingCodeword 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 (Nat.zero_le _)
          (fun y => w 0 y) hclose₀) hnot_lane)
    have hlane_chk := (List.all_eq_true.mp hv) _ List.mem_cons_self
    simp only [beq_iff_eq] at hlane_chk
    exact hlane_chk.trans (hagree₀ v hv)
  · push Not at hall
    let badFin : Finset (Fin s.numBlocks) := Finset.univ.filter fun b =>
      ¬ ScheduledBlockCompliant 𝔽q β' s hrate b (w b.castSucc) (w b.succ)
        (scheduledBlockChallenges s r' b)
    have hne : badFin.Nonempty := by
      obtain ⟨b, hb⟩ := hall
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
    let bStar : Fin s.numBlocks := badFin.max' hne
    have hbStar_bad : ¬ ScheduledBlockCompliant 𝔽q β' s hrate bStar (w bStar.castSucc)
        (w bStar.succ) (scheduledBlockChallenges s r' bStar) :=
      (Finset.mem_filter.mp (Finset.max'_mem badFin hne)).2
    have hgt_good : ∀ j : Fin s.numBlocks, bStar.val + 1 ≤ j.val →
        ScheduledBlockCompliant 𝔽q β' s hrate j (w j.castSucc) (w j.succ)
          (scheduledBlockChallenges s r' j) := by
      intro j hj
      by_contra hbad
      have hle := Finset.le_max' badFin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbad⟩)
      change j.val ≤ bStar.val at hle
      omega
    obtain ⟨hclose_next, hagree_next⟩ := word_eq_decoded_of_all_consistencyChecks 𝔽q β' s hrate β
      hbasis w₀ w r' hterm_mem hnoBlockBad bStar.isLt hgt_good
    have hlt_dim : s.prefixWidth bStar.val < s.logDimension := by
      have h1 := s.prefixWidth_succ_le_logDimension bStar.isLt
      have h2 := hwidths bStar.val bStar.isLt
      dsimp [FoldSchedule.prefixWidth] at h1
      omega
    have hfar := not_pairUniqueDecodingClose_iteratedFold_of_not_isCompliant 𝔽q β'
      (h_ℓ_add_R_rate := hrate) ⟨s.prefixWidth bStar.val, hlt_dim⟩ (s.blockWidth bStar.val)
      (destIdx := ⟨s.prefixWidth (bStar.val + 1), prefixWidth_lt_d s hrate bStar.isLt⟩)
      rfl (s.prefixWidth_succ_le_logDimension bStar.isLt)
      (fun y => w bStar.castSucc y) (fun y => w bStar.succ y)
      (scheduledBlockChallenges s r' bStar)
      (fun hc => hbStar_bad ⟨bStar.isLt, hc⟩)
      (hnoBlockBad bStar) hclose_next
    refine (prEvent_mono _ _ _ fun v hv => ?_).trans
      (prob_eq_sDomainPoint_le_of_not_pairUniqueDecodingClose 𝔽q β' s hrate β hbasis
        (i := ⟨s.prefixWidth (bStar.val + 1), prefixWidth_lt_d s hrate bStar.isLt⟩)
        (s.prefixWidth_succ_le_logDimension bStar.isLt) _ _ hfar)
    have hchk := (List.all_eq_true.mp hv) _
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨bStar, List.mem_finRange bStar, rfl⟩))
    simp only [beq_iff_eq] at hchk
    change iteratedFoldFiber β v (s.prefixWidth bStar.val) (scheduledBlockChallenges s r' bStar)
        (fun idx => (fun y : sDomain 𝔽q β' hrate
          ⟨s.prefixWidth bStar.val, prefixWidth_lt_d s hrate bStar.isLt.le⟩ => w bStar.castSucc y)
          (sDomainPoint 𝔽q hbasis hrate
            ⟨s.prefixWidth bStar.val, prefixWidth_lt_d s hrate bStar.isLt.le⟩
            (setBlock v (s.prefixWidth bStar.val) (s.blockWidth bStar.val) idx))) =
      w bStar.succ (sDomainPoint 𝔽q hbasis hrate
        ⟨s.prefixWidth (bStar.val + 1), prefixWidth_lt_d s hrate bStar.isLt⟩ v) at hchk
    rw [iteratedFoldFiber_sDomainPoint 𝔽q hbasis hrate v (s.blockWidth bStar.val)
      ⟨s.prefixWidth bStar.val, prefixWidth_lt_d s hrate bStar.isLt.le⟩
      ⟨s.prefixWidth (bStar.val + 1), prefixWidth_lt_d s hrate bStar.isLt⟩
      rfl (s.prefixWidth_succ_le_logDimension bStar.isLt)
      (fun y => w bStar.castSucc y) (scheduledBlockChallenges s r' bStar)] at hchk
    exact hchk.trans (hagree_next v hv)

/-! ### Round-by-round soundness and knowledge soundness of `scheduledClosingSteps` -/

/-- Bad event at the query challenge of `scheduledClosingSteps`: claim check, all terminal checks,
and all `s.queryCount` query checks pass. -/
def ScheduledClosingBadEvent (A : ℕ → L)
    (x : (L × (Fin s.totalRounds → L) × L) ×
      ((L → Fin (2 ^ s.logBatchSize) → L) × (Fin (s.numBlocks + 1) → L → L)))
    (vs : Fin s.queryCount → Fin s.logDomain → Fin 2) : Prop :=
  x.1.1 = foldCoeffs s.totalRounds x.1.2.1 A 0 * x.1.2.2 ∧
    (terminalChecks β s x.2.2 x.1.2.1 x.1.2.2).all VerifierCheck.holds = true ∧
    ∀ m, (scheduledQueryChecks β s x.2.1 x.2.2 x.1.2.1 (vs m)).all VerifierCheck.holds = true

/-- Bad-event tree of `scheduledClosingSteps`. -/
def scheduledClosingBadEvents (A : ℕ → L)
    (x : (L × (Fin s.totalRounds → L) × L) ×
      ((L → Fin (2 ^ s.logBatchSize) → L) × (Fin (s.numBlocks + 1) → L → L))) :
    BadEventTree oracleRoles (queryProtocolSpec s.logDomain s.queryCount) :=
  .oracleChallenge (ScheduledClosingBadEvent s β A x) fun _ => .done

omit [NeZero s.logDimension] in
/-- **Probability bound on `ScheduledClosingBadEvent`** outside `scheduledFinalKnowledgeRel`. -/
theorem prob_scheduledClosingBadEvent_le (hbasis : ∀ j : Fin d, β j = β' j)
    (hwidths : ∀ b < s.numBlocks, 0 < s.blockWidth b) (A : ℕ → L)
    (x : (L × (Fin s.totalRounds → L) × L) ×
      ((L → Fin (2 ^ s.logBatchSize) → L) × (Fin (s.numBlocks + 1) → L → L)))
    (hx : (x, ()) ∉ scheduledFinalKnowledgeRel 𝔽q β' s hrate A) :
    Pr{let vs ← $ᵗ (Fin s.queryCount → Fin s.logDomain → Fin 2)}[
      ScheduledClosingBadEvent s β A x vs] ≤
      closingError s.logInvRate s.queryCount := by
  classical
  obtain ⟨⟨claim, r', c⟩, ⟨w₀, w⟩⟩ := x
  by_cases hpre : claim = foldCoeffs s.totalRounds r' A 0 * c ∧
      (terminalChecks β s w r' c).all VerifierCheck.holds = true
  · have hnoBad : ¬ TerminalHasFoldingBadEvent 𝔽q β' s hrate s.logTerm
        (r' ∘ Fin.cast (Nat.add_assoc _ _ _)) w := fun h => hx (.inr (.inl h))
    have hnoTermBad : ¬ TerminalBlockBadEvent 𝔽q β' s hrate
        (w (Fin.last s.numBlocks)) (terminalChallenges s r') := fun h => by
      apply hnoBad; right; exact h
    have hterm_comp := (terminal_mem_code_of_all_terminalChecks 𝔽q β' s hrate β hbasis w r' c
      hpre.2 hnoTermBad).2
    have hfail : ¬ (ScheduledFoldingConsistent 𝔽q β' s hrate s.numBlocks s.logTerm
        (r' ∘ Fin.cast (Nat.add_assoc _ _ _)) w ∧
      LaneWordConsistent 𝔽q β' s hrate w₀ (w 0) (laneChallenges s r')) := fun ⟨hc, hl⟩ =>
      hx (.inr (.inr ⟨hpre.1, hc, hterm_comp, hl⟩))
    have hone := prob_all_scheduledQueryChecks_le 𝔽q β' s hrate β hbasis hwidths w₀ w r' c
      hpre.2 hnoBad hfail
    let goodSet := Finset.univ.filter fun v : Fin s.logDomain → Fin 2 =>
      (scheduledQueryChecks β s w₀ w r' v).all VerifierCheck.holds = true
    rw [prEvent_congr _ _ (fun vs => ∀ m, vs m ∈ goodSet) fun vs => by
      simp only [ScheduledClosingBadEvent, hpre.1, hpre.2, true_and, goodSet,
        Finset.mem_filter, Finset.mem_univ]]
    rw [Probability.prob_uniform_pi_mem_finset_eq, closingError]
    refine pow_le_pow_left ?_ s.queryCount
    rw [← SampleableType.prEvent_uniformSample]
    exact hone
  · rw [prEvent_congr _ _ (fun _ => False) fun _ => by
        simp only [ScheduledClosingBadEvent]; tauto,
      prEvent_const_of_not _ not_false]
    exact zero_le

omit [NeZero s.logDimension] in
/-- **Round-by-round soundness of `scheduledClosingSteps`**. -/
theorem scheduledClosingSteps_rbrSoundness (hbasis : ∀ j : Fin d, β j = β' j)
    (hwidths : ∀ b < s.numBlocks, 0 < s.blockWidth b) (A : ℕ → L) :
    (oracleVerifier (scheduledClosingSteps β s A)).rbrSoundness
      (scheduledFinalLanguage 𝔽q β' s hrate A) Set.univ
      (fun _ => closingError s.logInvRate s.queryCount) := by
  refine oracleVerifier_rbrSoundnessUsing_of_badEvents _ _ _ _ _
    (scheduledClosingBadEvents s β A)
    (fun x hx => ⟨prob_scheduledClosingBadEvent_le 𝔽q β' s hrate β hbasis hwidths A x hx,
      fun _ _ => trivial⟩)
    fun x _ tr hchecks _ => ?_
  obtain ⟨⟨claim, r', c⟩, ⟨w₀, w⟩⟩ := x
  obtain ⟨vs, ⟨⟩⟩ := tr
  rw [eval_scheduledClosingSteps] at hchecks
  refine Or.inl ⟨of_decide_eq_true (hchecks _ List.mem_cons_self), ?_, fun m => ?_⟩
  · rw [List.all_eq_true]
    exact fun chk hchk => hchecks _ (List.mem_cons_of_mem _ (List.mem_append_left _ hchk))
  · rw [List.all_eq_true]
    exact fun chk hchk => hchecks _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, hchk⟩)))

omit [NeZero s.logDimension] in
/-- **Round-by-round knowledge soundness of `scheduledClosingSteps`**. -/
theorem scheduledClosingSteps_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j)
    (hwidths : ∀ b < s.numBlocks, 0 < s.blockWidth b) (A : ℕ → L) :
    (oracleVerifier (scheduledClosingSteps β s A)).rbrKnowledgeSoundness
      (scheduledFinalKnowledgeRel 𝔽q β' s hrate A) Set.univ.unitRelation
      (fun _ => closingError s.logInvRate s.queryCount) :=
  Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing
    (scheduledClosingSteps_rbrSoundness 𝔽q β' s hrate β hbasis hwidths A)

end

end Binius.BinaryBasefold.Scheduled
