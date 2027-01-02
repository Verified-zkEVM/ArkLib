/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao, Alexander Hicks
-/
module

public import ArkLib.ProofSystem.Binius.BinaryBasefold.Knowledge.SumcheckRound
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Scheduled.QuerySoundness
public import ArkLib.ProofSystem.Sumcheck.Loop

/-!
# Round-by-round knowledge soundness of generalized Binary Basefold

This module proves round-by-round knowledge soundness of
`Binius.BinaryBasefold.Scheduled.scheduledBasefold` for an arbitrary variable-width, interleaved
folding schedule `s : FoldSchedule` with positive block widths
`hwidths : ∀ b < s.numBlocks, 0 < s.blockWidth b`, and bounds the sum of round-by-round errors
along every transcript path:

  `s.totalRounds · 2 / |L|`
  `+ s.logBatchSize · 2 ^ s.logDomain / |L|`
  `+ ∑ b : Fin s.numBlocks, s.blockWidth b · 2 ^ (s.logDomain - s.prefixWidth (b + 1)) / |L|`
  `+ s.logTerm · 2 ^ s.logInvRate / |L|`
  `+ (1 / 2 + 1 / (2 · 2 ^ s.logInvRate)) ^ s.queryCount`.

Specializing `s = FoldSchedule.uniform ϑ k R γ` recovers the exact uniform [DP24] Construction
4.12 error bound; general schedules cover single-oracle Binius64 openings directly.

## Main definitions

* `Binius.BinaryBasefold.Scheduled.scheduledKnowledgeError`: per-challenge-node RBR knowledge
  error of `scheduledBasefold`.
* `Binius.BinaryBasefold.Scheduled.scheduledKnowledgeRel`: input knowledge relation
  (`claim = tableInnerProduct s.totalRounds A t ∧ CloseToInterleaved w₀ t`).

## Main statements

* `Binius.BinaryBasefold.Scheduled.sum_challengeNodesOn_scheduledKnowledgeError_le`: explicit
  sum of errors along every transcript path of `scheduledProtocolSpec`.
* `Binius.BinaryBasefold.Scheduled.scheduledBasefold_rbrKnowledgeSoundness`: headline
  `OracleVerifier.rbrKnowledgeSoundness` for `scheduledBasefold`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Section 4.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.BinaryBasefold.Scheduled

open AdditiveNTT Code Finset Interactive Interactive.Choreo OracleComp PFunctor FreeM
open Binius.BinaryBasefold
open Sumcheck (Input)
open Sumcheck.Impl.Representation (Message evaluate)
open scoped ENNReal NNReal

noncomputable section

variable {L : Type} [Field L] [Fintype L]

/-! ### Per-challenge knowledge errors and path sums -/

section Errors

variable (L)

/-- Round-by-round knowledge error of one lane-folding Sum-check round:
`2 / |L| + 2 ^ s.logDomain / |L|`. -/
def laneRoundError (s : FoldSchedule) (_ : ChallengeNode oracleRoles (roundProtocolSpec L)) :
    ℝ≥0∞ :=
  2 / Fintype.card L + 2 ^ s.logDomain / Fintype.card L

/-- Errors of `laneFoldBlock`: `laneRoundError` at each of its `s.logBatchSize` challenges. -/
def laneFoldBlockError (s : FoldSchedule) :
    ChallengeNode oracleRoles (laneFoldProtocolSpec L s) → ℝ≥0∞ :=
  repeatNodes (M := fun _ => ℝ≥0∞) s.logBatchSize _ (fun _ => laneRoundError L s) fun _ => 0

/-- Round-by-round knowledge error of one Sum-check round inside committed block `b`:
`2 / |L| + 2 ^ (s.logDomain - s.prefixWidth (b + 1)) / |L|`. -/
def scheduledBlockRoundError (s : FoldSchedule) (b : ℕ)
    (_ : ChallengeNode oracleRoles (roundProtocolSpec L)) : ℝ≥0∞ :=
  2 / Fintype.card L + 2 ^ (s.logDomain - s.prefixWidth (b + 1)) / Fintype.card L

/-- Errors of `scheduledCommitBlock b`. -/
def scheduledCommitBlockError (s : FoldSchedule) (b : ℕ) :
    ChallengeNode oracleRoles (blockProtocolSpec L (s.blockWidth b)) → ℝ≥0∞ :=
  repeatNodes (M := fun _ => ℝ≥0∞) (s.blockWidth b) _
    (fun _ => scheduledBlockRoundError L s b) fun _ => 0

/-- Round-by-round knowledge error of one terminal Sum-check round:
`2 / |L| + 2 ^ s.logInvRate / |L|`. -/
def terminalRoundError (s : FoldSchedule) (_ : ChallengeNode oracleRoles (roundProtocolSpec L)) :
    ℝ≥0∞ :=
  2 / Fintype.card L + 2 ^ s.logInvRate / Fintype.card L

/-- Errors of `terminalBlock`. -/
def terminalBlockError (s : FoldSchedule) :
    ChallengeNode oracleRoles (finalProtocolSpec L s.logTerm) → ℝ≥0∞ :=
  repeatNodes (M := fun _ => ℝ≥0∞) s.logTerm _ (fun _ => terminalRoundError L s) fun _ => 0

/-- Errors of `terminalBlock` followed by `scheduledClosingSteps`. -/
def terminalClosingError (s : FoldSchedule) :
    ChallengeNode oracleRoles
      (FreeM.append (finalProtocolSpec L s.logTerm) fun _ =>
        queryProtocolSpec s.logDomain s.queryCount) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (finalProtocolSpec L s.logTerm)
    (fun _ => queryProtocolSpec s.logDomain s.queryCount)
    (terminalBlockError L s) fun _ _ => closingError s.logInvRate s.queryCount

/-- Errors of the committed blocks followed by `terminalBlock` and `scheduledClosingSteps`. -/
def blocksClosingError (s : FoldSchedule) :
    ChallengeNode oracleRoles
      (repeatProtocolSpec (fun b => blockProtocolSpec L (s.blockWidth b)) s.numBlocks
        (FreeM.append (finalProtocolSpec L s.logTerm) fun _ =>
          queryProtocolSpec s.logDomain s.queryCount)) → ℝ≥0∞ :=
  repeatNodes (M := fun _ => ℝ≥0∞) s.numBlocks _ (fun b => scheduledCommitBlockError L s b)
    (terminalClosingError L s)

/-- **Per-challenge-node RBR knowledge error of `scheduledBasefold`**. -/
def scheduledKnowledgeError (s : FoldSchedule) :
    ChallengeNode oracleRoles (scheduledProtocolSpec L s) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (laneFoldProtocolSpec L s) _
    (laneFoldBlockError L s) fun _ => blocksClosingError L s

variable {L}

/-- Sum of block widths `∑ b < n, s.blockWidth b` equals `s.prefixWidth n`. -/
theorem sum_blockWidth_eq_prefixWidth (s : FoldSchedule) :
    ∀ n : ℕ, ∑ b : Fin n, s.blockWidth b = s.prefixWidth n
  | 0 => by simp [FoldSchedule.prefixWidth]
  | n + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_blockWidth_eq_prefixWidth s n]
    rfl

private theorem sum_challengeNodesOn_queryProtocolSpec_le (n γ : ℕ) (e : ℝ≥0∞)
    (path : Path (queryProtocolSpec n γ)) :
    ∑ c ∈ challengeNodesOn oracleRoles (queryProtocolSpec n γ) path, (fun _ => e) c ≤ e := by
  rcases path with ⟨_, ⟨⟩⟩
  rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty, add_zero]

/-- **Path sum of `scheduledKnowledgeError`**: along every transcript path of
`scheduledProtocolSpec L s`, the round-by-round knowledge errors sum to at most the sum of
Sum-check, lane-folding, per-block FRI folding, terminal folding, and query errors. -/
theorem sum_challengeNodesOn_scheduledKnowledgeError_le (s : FoldSchedule)
    (path : Path (scheduledProtocolSpec L s)) :
    ∑ c ∈ challengeNodesOn oracleRoles (scheduledProtocolSpec L s) path,
        scheduledKnowledgeError L s c ≤
      (s.totalRounds : ℝ≥0∞) * (2 / Fintype.card L) +
      (s.logBatchSize : ℝ≥0∞) * (2 ^ s.logDomain / Fintype.card L) +
      (∑ b : Fin s.numBlocks,
        (s.blockWidth b : ℝ≥0∞) *
          (2 ^ (s.logDomain - s.prefixWidth (b + 1)) / Fintype.card L)) +
      (s.logTerm : ℝ≥0∞) * (2 ^ s.logInvRate / Fintype.card L) +
      ((1 / 2 : ℝ≥0∞) + 1 / (2 * 2 ^ s.logInvRate)) ^ s.queryCount := by
  rw [scheduledKnowledgeError, sum_challengeNodesOn_combineDraw]
  have hlane : ∀ p, ∑ c ∈ challengeNodesOn oracleRoles (laneFoldProtocolSpec L s) p,
      laneFoldBlockError L s c ≤
      s.logBatchSize * (2 / Fintype.card L + 2 ^ s.logDomain / Fintype.card L) := fun p => by
    refine (sum_challengeNodesOn_repeatNodes_le s.logBatchSize _ _ _
      (fun _ => 2 / Fintype.card L + 2 ^ s.logDomain / Fintype.card L) 0
      (fun _ => Sumcheck.sum_challengeNodesOn_roundProtocolSpec_le L 2 _)
      (fun _ => by simp) p).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero]
  have hblk : ∀ (b : Fin s.numBlocks) p,
      ∑ c ∈ challengeNodesOn oracleRoles (blockProtocolSpec L (s.blockWidth b)) p,
        scheduledCommitBlockError L s b c ≤
      s.blockWidth b *
        (2 / Fintype.card L + 2 ^ (s.logDomain - s.prefixWidth (b + 1)) / Fintype.card L) :=
    fun b p => by
      refine (sum_challengeNodesOn_repeatNodes_le (s.blockWidth b) _ _ _
        (fun _ => 2 / Fintype.card L + 2 ^ (s.logDomain - s.prefixWidth (b + 1)) / Fintype.card L)
        0 (fun _ => Sumcheck.sum_challengeNodesOn_roundProtocolSpec_le L 2 _)
        (fun _ => by simp) p).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero]
  have hterm : ∀ p, ∑ c ∈ challengeNodesOn oracleRoles _ p, terminalClosingError L s c ≤
      s.logTerm * (2 / Fintype.card L + 2 ^ s.logInvRate / Fintype.card L) +
        closingError s.logInvRate s.queryCount := fun p => by
    rw [terminalClosingError, sum_challengeNodesOn_combineDraw]
    refine add_le_add ?_ (sum_challengeNodesOn_queryProtocolSpec_le _ _ _ _)
    refine (sum_challengeNodesOn_repeatNodes_le s.logTerm _ _ _
      (fun _ => 2 / Fintype.card L + 2 ^ s.logInvRate / Fintype.card L) 0
      (fun _ => Sumcheck.sum_challengeNodesOn_roundProtocolSpec_le L 2 _)
      (fun _ => by simp) _).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero]
  have htail := sum_challengeNodesOn_repeatNodes_le
    (p := fun b => blockProtocolSpec L (s.blockWidth b)) s.numBlocks
    (FreeM.append (finalProtocolSpec L s.logTerm) fun _ =>
      queryProtocolSpec s.logDomain s.queryCount)
    (fun b => scheduledCommitBlockError L s b)
    (terminalClosingError L s)
    (fun b : Fin s.numBlocks => (s.blockWidth b : ℝ≥0∞) *
      (2 / Fintype.card L + 2 ^ (s.logDomain - s.prefixWidth (b + 1)) / Fintype.card L))
    ((s.logTerm : ℝ≥0∞) * (2 / Fintype.card L + 2 ^ s.logInvRate / Fintype.card L) +
      closingError s.logInvRate s.queryCount)
    (fun b => hblk b) hterm
  refine (add_le_add (hlane _) (htail _)).trans_eq ?_
  have htot : (s.totalRounds : ℝ≥0∞) =
      (s.logBatchSize : ℝ≥0∞) + (∑ b : Fin s.numBlocks, (s.blockWidth b : ℝ≥0∞)) +
        (s.logTerm : ℝ≥0∞) := by
    have hnat : s.totalRounds = s.logBatchSize + (∑ b : Fin s.numBlocks, s.blockWidth b) +
        s.logTerm := by
      rw [sum_blockWidth_eq_prefixWidth]
      unfold FoldSchedule.totalRounds FoldSchedule.logDimension
      omega
    rw [hnat]
    push_cast
    rfl
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, closingError]
  rw [htot]
  ring

end Errors

/-! ### Knowledge relations and stage RBR knowledge soundness -/

section Soundness

variable [DecidableEq L] [SampleableType L]
variable (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q] [hF₂ : Fact (Fintype.card 𝔽q = 2)] [Algebra 𝔽q L]
variable {d : ℕ} [NeZero d] (β' : Fin d → L) [Fact (LinearIndependent 𝔽q β')]
variable [Fact (β' 0 = 1)]

omit [Fintype 𝔽q] hF₂ in
local instance instFactPrimeRingCharSchedSound [Finite 𝔽q] : Fact (Nat.Prime (ringChar 𝔽q)) :=
  ⟨CharP.prime_ringChar 𝔽q⟩

variable (s : FoldSchedule) [NeZero s.logDimension] [NeZero s.logInvRate]
variable (hrate : s.logDimension + s.logInvRate < d) (β : ℕ → L)

/-- **Input knowledge relation of `scheduledBasefold`**: the product-sum claim
`claim = tableInnerProduct s.totalRounds A t` holds and `w₀` is within unique-decoding radius of
`encodeInterleaved β s t` on `S⁽⁰⁾`. -/
def scheduledKnowledgeRel :
    Set (((L × (ℕ → L)) × (L → Fin (2 ^ s.logBatchSize) → L)) × Input L 1 s.totalRounds) :=
  {(((claim, A), w₀), t) |
    claim = tableInnerProduct s.totalRounds A t ∧ CloseToInterleaved 𝔽q β' s hrate β w₀ t}

/-- Knowledge relation during `laneFoldBlock` after `j ≤ s.logBatchSize` challenges. -/
def laneRoundKnowledgeRel (A : ℕ → L) (j : ℕ) :
    Set (((L × (Fin j → L)) × (L → Fin (2 ^ s.logBatchSize) → L)) × Input L 1 s.totalRounds) :=
  {(((claim, r_lane), w₀), t) |
    HasLaneBadEvent 𝔽q β' s hrate j r_lane w₀ ∨
      (claim = tableHonestClaim A t r_lane ∧ CloseToInterleaved 𝔽q β' s hrate β w₀ t)}

/-- Knowledge relation during committed block `b` after `j` challenges of block `b`. -/
def scheduledRoundKnowledgeRel (A : ℕ → L) (b j : ℕ) :
    Set (((L × (Fin (s.logBatchSize + s.prefixWidth b + j) → L)) ×
        ((L → Fin (2 ^ s.logBatchSize) → L) × (Fin (b + 1) → L → L))) ×
      Input L 1 s.totalRounds) :=
  {(((claim, r'), (w₀, w)), t) |
    HasLaneBadEvent 𝔽q β' s hrate s.logBatchSize
      (challengeSlice r' 0 s.logBatchSize (by omega)) w₀ ∨
    ScheduledHasFoldingBadEvent 𝔽q β' s hrate b j r' w ∨
    (claim = tableHonestClaim A t r' ∧ CloseToInterleaved 𝔽q β' s hrate β w₀ t ∧
      ScheduledFoldingConsistent 𝔽q β' s hrate b j r' w)}

/-- Knowledge relation during `terminalBlock` after `j ≤ s.logTerm` terminal challenges. -/
def terminalRoundKnowledgeRel (A : ℕ → L) (j : ℕ) :
    Set (((L × (Fin (s.logBatchSize + s.prefixWidth s.numBlocks + j) → L)) ×
        ((L → Fin (2 ^ s.logBatchSize) → L) × (Fin (s.numBlocks + 1) → L → L))) ×
      Input L 1 s.totalRounds) :=
  {(((claim, r'), (w₀, w)), t) |
    HasLaneBadEvent 𝔽q β' s hrate s.logBatchSize
      (challengeSlice r' 0 s.logBatchSize (by omega)) w₀ ∨
    TerminalHasFoldingBadEvent 𝔽q β' s hrate j r' w ∨
    (claim = tableHonestClaim A t r' ∧ CloseToInterleaved 𝔽q β' s hrate β w₀ t ∧
      ScheduledFoldingConsistent 𝔽q β' s hrate s.numBlocks j r' w)}

/-! ### Stage 1: Lane-folding block -/

/-- Round-by-round knowledge soundness of one Sum-check round in `laneFoldBlock`. -/
theorem laneRound_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j) (A : ℕ → L)
    {j : ℕ} (hj : j < s.logBatchSize) :
    (oracleVerifier (sumcheckRoundTable (ℓ := s.totalRounds) A j
        (B := (interleavedSlot L s.logBatchSize).bundle)))
      |>.rbrKnowledgeSoundness
        (laneRoundKnowledgeRel 𝔽q β' s hrate β A j)
        (laneRoundKnowledgeRel 𝔽q β' s hrate β A (j + 1))
        (laneRoundError L s) := by
  have htot : j < s.totalRounds := by unfold FoldSchedule.totalRounds; omega
  refine RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _ fun x => ?_
  obtain ⟨⟨claim, r_lane⟩, w₀⟩ := x
  let stateMsg (h : Message L 2) (t : Input L 1 s.totalRounds) : Prop :=
    HasLaneBadEvent 𝔽q β' s hrate j r_lane w₀ ∨
      (evaluate L 2 h 0 + evaluate L 2 h 1 = claim ∧ h = tableHonestMessage A t r_lane ∧
        CloseToInterleaved 𝔽q β' s hrate β w₀ t)
  let stateCh (h : Message L 2) (y : L) (t : Input L 1 s.totalRounds) : Prop :=
    evaluate L 2 h 0 + evaluate L 2 h 1 = claim ∧
      (((evaluate L 2 h y, Fin.snoc r_lane y), w₀), t) ∈
        laneRoundKnowledgeRel 𝔽q β' s hrate β A (j + 1)
  refine .ofTree <| .message (fun _ => Input L 1 s.totalRounds) stateMsg (fun _ t => t) ?_
    fun h => .oracleChallenge (fun _ => Input L 1 s.totalRounds) (stateCh h) (fun _ t => t) ?_
      fun y => .done id ?_
  · rintro h t (hbad | ⟨hsum, rfl, hclose⟩)
    · exact .inl hbad
    · exact .inr
        ⟨hsum.symm.trans (evaluate_tableHonestMessage_zero_add_one A t r_lane htot), hclose⟩
  · change Pr{let y ← $ᵗ L}[∃ t, ¬ stateMsg h t ∧ stateCh h y t] ≤ laneRoundError L s _
    have hbad : ∀ y t, ¬ stateMsg h t → stateCh h y t →
        ¬ LaneStepBadEvent 𝔽q β' s hrate j hj r_lane w₀ y →
        CloseToInterleaved 𝔽q β' s hrate β w₀ t ∧ h ≠ tableHonestMessage A t r_lane ∧
          evaluate L 2 h y = evaluate L 2 (tableHonestMessage A t r_lane) y := by
      intro y t hbef ⟨hsum, hrel⟩ hnfresh
      simp only [stateMsg, not_or] at hbef
      rcases hrel with hlb | ⟨hy, hclose⟩
      · exfalso
        rcases (hasLaneBadEvent_snoc_iff 𝔽q β' s hrate hj r_lane y w₀).mp hlb with hp | hf
        · exact hbef.1 hp
        · exact hnfresh hf
      · refine ⟨hclose, fun heq => hbef.2 ⟨hsum, heq, hclose⟩, ?_⟩
        rw [evaluate_tableHonestMessage]
        exact hy
    refine (prEvent_le_prEvent_add_prEvent_of_imp ($ᵗ L)
      (q := LaneStepBadEvent 𝔽q β' s hrate j hj r_lane w₀)
      (r := fun y => ∃ t, CloseToInterleaved 𝔽q β' s hrate β w₀ t ∧
        (¬ LaneStepBadEvent 𝔽q β' s hrate j hj r_lane w₀ y ∧
          (¬ stateMsg h t ∧ stateCh h y t)))
      fun y ⟨t, ht⟩ hr => by_contra fun hf => hr ⟨t, (hbad y t ht.1 ht.2 hf).1, hf, ht⟩).trans
      ((add_le_add le_rfl (prEvent_exists_and_le_of_subsingleton ($ᵗ L)
        (CloseToInterleaved 𝔽q β' s hrate β w₀) _ (ε := 2 / Fintype.card L) (fun t₀ _ => ?_)
        fun _ h₁ _ h₂ => closeToInterleaved_unique 𝔽q β' s hrate β hbasis h₁ h₂)).trans ?_)
    · by_cases hne : h = tableHonestMessage A t₀ r_lane
      · exact (prEvent_eq_zero_of_forall_not _ _ fun y hy =>
          (hbad y t₀ hy.2.1 hy.2.2 hy.1).2.1 hne).trans_le bot_le
      · exact (prEvent_mono _ _ _ fun y hy => (hbad y t₀ hy.2.1 hy.2.2 hy.1).2.2).trans
          (prob_evaluate_eq_le hne)
    · exact (add_comm _ _).trans_le
        (add_le_add le_rfl (prob_laneStepBadEvent_le 𝔽q β' s hrate hj r_lane w₀))
  · intro t ht
    have ht := (oracleVerifier_validAcceptance_iff _ _ _ _ _).mp ht
    rw [eval_sumcheckRoundTable] at ht
    exact ⟨of_decide_eq_true (ht.1 _ List.mem_cons_self), ht.2⟩

omit [SampleableType L] [NeZero s.logDimension] in
/-- Round-by-round knowledge soundness of `laneFoldTail` (committing `f⁽⁰⁾`, error `0`). -/
theorem laneFoldTail_rbrKnowledgeSoundness (A : ℕ → L) :
    (oracleVerifier (laneFoldTail β s))
      |>.rbrKnowledgeSoundness
        (laneRoundKnowledgeRel 𝔽q β' s hrate β A s.logBatchSize)
        (scheduledRoundKnowledgeRel 𝔽q β' s hrate β A 0 0)
        0 := by
  refine RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _ fun x => ?_
  obtain ⟨⟨claim, r_lane⟩, w₀⟩ := x
  refine .ofTree <| .oracle (fun _ => Input L 1 s.totalRounds)
    (fun g t => (((claim, r_lane), (w₀, fun _ => g)), t) ∈
      scheduledRoundKnowledgeRel 𝔽q β' s hrate β A 0 0) (fun _ t => t) ?_ fun g => .done id ?_
  · intro g t ht
    rcases ht with hlb | hfb | ⟨hclaim, hclose, _⟩
    · left
      convert hlb using 1
      funext k
      exact congrArg r_lane (Fin.ext (by simp))
    · exfalso
      rcases hfb with ⟨c, -⟩ | hcur
      · exact c.elim0
      · exact not_scheduledBlockBadEvent_zero 𝔽q β' s hrate 0 _ _ hcur
    · exact .inr ⟨hclaim, hclose⟩
  · intro t ht
    exact ((oracleVerifier_validAcceptance_iff _ _ _ _ _).mp ht).2

/-- Round-by-round knowledge soundness of `laneFoldBlock`. -/
theorem laneFoldBlock_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j) (A : ℕ → L) :
    (oracleVerifier (laneFoldBlock β s A))
      |>.rbrKnowledgeSoundness
        (laneRoundKnowledgeRel 𝔽q β' s hrate β A 0)
        (scheduledRoundKnowledgeRel 𝔽q β' s hrate β A 0 0)
        (laneFoldBlockError L s) := by
  rw [laneFoldBlock_eq_repeatUp]
  exact rbrKnowledgeSoundness_repeatUp (T := fun j => L × (Fin j → L))
    (B := fun _ => (interleavedSlot L s.logBatchSize).bundle)
    (W := fun _ => Input L 1 s.totalRounds) (p := fun _ => roundProtocolSpec L)
    (Wit := fun _ => Input L 1 s.totalRounds) s.logBatchSize
    (fun j y => sumcheckRoundTable (ℓ := s.totalRounds) A j y) (laneFoldTail β s)
    (laneRoundKnowledgeRel 𝔽q β' s hrate β A) (fun _ => laneRoundError L s)
    (fun j => laneRound_rbrKnowledgeSoundness 𝔽q β' s hrate β hbasis A j.isLt)
    (laneFoldTail_rbrKnowledgeSoundness 𝔽q β' s hrate β A)

/-! ### Stage 2: Variable-width committed blocks -/

/-- Round-by-round knowledge soundness of one Sum-check round inside committed block `b`. -/
theorem scheduledSumcheckRound_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j)
    (A : ℕ → L) {b j : ℕ} (hb : b < s.numBlocks) (hj : j < s.blockWidth b) :
    (oracleVerifier (sumcheckRoundTable (ℓ := s.totalRounds) A
        (s.logBatchSize + s.prefixWidth b + j)
        (B := (scheduledHistorySlot L s.logBatchSize b).bundle)))
      |>.rbrKnowledgeSoundness
        (scheduledRoundKnowledgeRel 𝔽q β' s hrate β A b j)
        (scheduledRoundKnowledgeRel 𝔽q β' s hrate β A b (j + 1))
        (scheduledBlockRoundError L s b) := by
  have hle_dim := s.prefixWidth_succ_le_logDimension hb
  have htot : s.logBatchSize + s.prefixWidth b + j < s.totalRounds := by
    dsimp [FoldSchedule.prefixWidth] at hle_dim
    unfold FoldSchedule.totalRounds; omega
  refine RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _ fun x => ?_
  obtain ⟨⟨claim, r'⟩, ⟨w₀, w⟩⟩ := x
  let freshBad (y : L) : Prop :=
    ¬ ScheduledBlockBadEvent 𝔽q β' s hrate b (w (Fin.last b))
        (challengeSlice r' (s.logBatchSize + s.prefixWidth b) j le_rfl) ∧
      ScheduledBlockBadEvent 𝔽q β' s hrate b (w (Fin.last b))
        (Fin.snoc (challengeSlice r' (s.logBatchSize + s.prefixWidth b) j le_rfl) y)
  let stateMsg (h : Message L 2) (t : Input L 1 s.totalRounds) : Prop :=
    HasLaneBadEvent 𝔽q β' s hrate s.logBatchSize
      (challengeSlice r' 0 s.logBatchSize (by omega)) w₀ ∨
    ScheduledHasFoldingBadEvent 𝔽q β' s hrate b j r' w ∨
    (evaluate L 2 h 0 + evaluate L 2 h 1 = claim ∧ h = tableHonestMessage A t r' ∧
      CloseToInterleaved 𝔽q β' s hrate β w₀ t ∧
      ScheduledFoldingConsistent 𝔽q β' s hrate b j r' w)
  let stateCh (h : Message L 2) (y : L) (t : Input L 1 s.totalRounds) : Prop :=
    evaluate L 2 h 0 + evaluate L 2 h 1 = claim ∧
      (((evaluate L 2 h y, Fin.snoc r' y), (w₀, w)), t) ∈
        scheduledRoundKnowledgeRel 𝔽q β' s hrate β A b (j + 1)
  refine .ofTree <| .message (fun _ => Input L 1 s.totalRounds) stateMsg (fun _ t => t) ?_
    fun h => .oracleChallenge (fun _ => Input L 1 s.totalRounds) (stateCh h) (fun _ t => t) ?_
      fun y => .done id ?_
  · rintro h t (hlb | hfb | ⟨hsum, rfl, hclose, hcons⟩)
    · exact .inl hlb
    · exact .inr (.inl hfb)
    · exact .inr (.inr ⟨hsum.symm.trans (evaluate_tableHonestMessage_zero_add_one A t r' htot),
        hclose, hcons⟩)
  · change Pr{let y ← $ᵗ L}[∃ t, ¬ stateMsg h t ∧ stateCh h y t] ≤
      scheduledBlockRoundError L s b _
    have hbad : ∀ y t, ¬ stateMsg h t → stateCh h y t → ¬ freshBad y →
        CloseToInterleaved 𝔽q β' s hrate β w₀ t ∧ h ≠ tableHonestMessage A t r' ∧
          evaluate L 2 h y = evaluate L 2 (tableHonestMessage A t r') y := by
      intro y t hbef ⟨hsum, hrel⟩ hnfresh
      simp only [stateMsg, not_or] at hbef
      rcases hrel with hlb | hfb | ⟨hy, hclose, hcons⟩
      · exfalso
        rw [challengeSlice_snoc_of_le r' y 0 s.logBatchSize (by omega)] at hlb
        exact hbef.1 hlb
      · exfalso
        rcases hfb with ⟨c, hc⟩ | hcur
        · rw [challengeSlice_snoc_of_le r' y _ _
            (by have := prefixWidth_succ_le_of_lt s c.isLt; omega)] at hc
          exact hbef.2.1 (.inl ⟨c, hc⟩)
        · rw [challengeSlice_snoc_last r' y (s.logBatchSize + s.prefixWidth b) j rfl] at hcur
          exact hnfresh ⟨fun h0 => hbef.2.1 (.inr h0), hcur⟩
      · refine ⟨hclose, fun heq => hbef.2.2 ⟨hsum, heq, hclose, fun c => ?_⟩, ?_⟩
        · have hc := hcons c
          rwa [challengeSlice_snoc_of_le r' y _ _
            (by have := prefixWidth_succ_le_of_lt s c.isLt; omega)] at hc
        · rw [evaluate_tableHonestMessage]
          exact hy
    have hfresh_le : Pr{let y ← $ᵗ L}[freshBad y] ≤
        2 ^ (s.logDomain - s.prefixWidth (b + 1)) / Fintype.card L := by
      have hpr := prob_incrementalFoldingBadEvent_fresh_le 𝔽q β' (h_ℓ_add_R_rate := hrate)
        (ϑ := s.blockWidth b) ⟨s.prefixWidth b, prefixWidth_lt_d s hrate hb.le⟩
        (midIdx_i := ⟨s.prefixWidth b + j, by dsimp [FoldSchedule.prefixWidth] at hle_dim; omega⟩)
        (midIdx_i_succ := ⟨s.prefixWidth b + j + 1, by
          dsimp [FoldSchedule.prefixWidth] at hle_dim; omega⟩)
        (destIdx := ⟨s.prefixWidth (b + 1), prefixWidth_lt_d s hrate hb⟩) j hj rfl rfl rfl hle_dim
        (fun y => w (Fin.last b) y)
        (challengeSlice r' (s.logBatchSize + s.prefixWidth b) j le_rfl)
      refine (prEvent_mono _ _ _ fun y ⟨hnot, ⟨_, _, hb'⟩⟩ =>
        ⟨fun h0 => hnot ⟨hb, hj.le, h0⟩, hb'⟩).trans (hpr.trans_eq ?_)
      have hR := NeZero.pos s.logInvRate
      have hsc := sDomain_card 𝔽q β' hrate ⟨s.prefixWidth (b + 1), prefixWidth_lt_d s hrate hb⟩
        (by dsimp only; omega)
      rw [hF₂.out] at hsc
      rw [hsc]
      push_cast
      rfl
    refine (prEvent_le_prEvent_add_prEvent_of_imp ($ᵗ L)
      (q := freshBad)
      (r := fun y => ∃ t, CloseToInterleaved 𝔽q β' s hrate β w₀ t ∧
        (¬ freshBad y ∧ (¬ stateMsg h t ∧ stateCh h y t)))
      fun y ⟨t, ht⟩ hr => by_contra fun hf => hr ⟨t, (hbad y t ht.1 ht.2 hf).1, hf, ht⟩).trans
      ((add_le_add le_rfl (prEvent_exists_and_le_of_subsingleton ($ᵗ L)
        (CloseToInterleaved 𝔽q β' s hrate β w₀) _ (ε := 2 / Fintype.card L) (fun t₀ _ => ?_)
        fun _ h₁ _ h₂ => closeToInterleaved_unique 𝔽q β' s hrate β hbasis h₁ h₂)).trans ?_)
    · by_cases hne : h = tableHonestMessage A t₀ r'
      · exact (prEvent_eq_zero_of_forall_not _ _ fun y hy =>
          (hbad y t₀ hy.2.1 hy.2.2 hy.1).2.1 hne).trans_le bot_le
      · exact (prEvent_mono _ _ _ fun y hy => (hbad y t₀ hy.2.1 hy.2.2 hy.1).2.2).trans
          (prob_evaluate_eq_le hne)
    · exact (add_comm _ _).trans_le (add_le_add le_rfl hfresh_le)
  · intro t ht
    have ht := (oracleVerifier_validAcceptance_iff _ _ _ _ _).mp ht
    rw [eval_sumcheckRoundTable] at ht
    exact ⟨of_decide_eq_true (ht.1 _ List.mem_cons_self), ht.2⟩

omit [SampleableType L] [NeZero s.logDimension] in
/-- Round-by-round knowledge soundness of `scheduledCommitTail b` (error `0`). -/
theorem scheduledCommitTail_rbrKnowledgeSoundness (A : ℕ → L) (b : ℕ) :
    (oracleVerifier (scheduledCommitTail β s b))
      |>.rbrKnowledgeSoundness
        (scheduledRoundKnowledgeRel 𝔽q β' s hrate β A b (s.blockWidth b))
        (scheduledRoundKnowledgeRel 𝔽q β' s hrate β A (b + 1) 0)
        0 := by
  refine RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _ fun x => ?_
  obtain ⟨⟨claim, r'⟩, ⟨w₀, w⟩⟩ := x
  refine .ofTree <| .oracle (fun _ => Input L 1 s.totalRounds)
    (fun g t => (((claim, r' ∘ Fin.cast (Nat.add_assoc _ _ _).symm),
        (w₀, Fin.snoc (α := fun _ => L → L) w g)), t) ∈
      scheduledRoundKnowledgeRel 𝔽q β' s hrate β A (b + 1) 0) (fun _ t => t) ?_ fun g => .done id ?_
  · intro g t ht
    rcases ht with hlb | hfb | ⟨hclaim, hclose, hcons⟩
    · left
      convert hlb using 1
      funext k; exact congrArg r' (Fin.ext rfl)
    · right; left
      rcases hfb with ⟨c, hc⟩ | hcur
      · refine Fin.lastCases (fun hc => .inr ?_) (fun c hc => .inl ⟨c, ?_⟩) c hc
        · simp only [Fin.snoc_castSucc, Fin.val_last] at hc
          convert hc using 1
          funext k; exact congrArg r' (Fin.ext rfl)
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc] at hc
          convert hc using 1
          funext k; exact congrArg r' (Fin.ext rfl)
      · exact False.elim (not_scheduledBlockBadEvent_zero 𝔽q β' s hrate (b + 1) _ _ hcur)
    · right; right
      refine ⟨hclaim.trans (tableHonestClaim_comp_cast _ A t r'), hclose, fun c => ?_⟩
      have hc := hcons c.castSucc
      simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.succ_castSucc] at hc
      convert hc using 1
      funext k; exact congrArg r' (Fin.ext rfl)
  · intro t ht
    exact ((oracleVerifier_validAcceptance_iff _ _ _ _ _).mp ht).2

/-- Round-by-round knowledge soundness of `scheduledCommitBlock b` for `b < s.numBlocks`. -/
theorem scheduledCommitBlock_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j)
    (A : ℕ → L) {b : ℕ} (hb : b < s.numBlocks) :
    (oracleVerifier (scheduledCommitBlock β s A b))
      |>.rbrKnowledgeSoundness
        (scheduledRoundKnowledgeRel 𝔽q β' s hrate β A b 0)
        (scheduledRoundKnowledgeRel 𝔽q β' s hrate β A (b + 1) 0)
        (scheduledCommitBlockError L s b) := by
  rw [scheduledCommitBlock_eq_repeatUp]
  exact rbrKnowledgeSoundness_repeatUp
    (T := fun j => L × (Fin (s.logBatchSize + s.prefixWidth b + j) → L))
    (B := fun _ => (scheduledHistorySlot L s.logBatchSize b).bundle)
    (W := fun _ => Input L 1 s.totalRounds) (p := fun _ => roundProtocolSpec L)
    (Wit := fun _ => Input L 1 s.totalRounds) (s.blockWidth b)
    (fun j y => sumcheckRoundTable (ℓ := s.totalRounds) A (s.logBatchSize + s.prefixWidth b + j) y)
    (scheduledCommitTail β s b)
    (scheduledRoundKnowledgeRel 𝔽q β' s hrate β A b)
    (fun _ => scheduledBlockRoundError L s b)
    (fun j => scheduledSumcheckRound_rbrKnowledgeSoundness 𝔽q β' s hrate β hbasis A hb j.isLt)
    (scheduledCommitTail_rbrKnowledgeSoundness 𝔽q β' s hrate β A b)

/-! ### Stage 3: Terminal block and witness extraction -/

/-- Round-by-round knowledge soundness of one Sum-check round in `terminalBlock`. -/
theorem terminalRound_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j)
    (A : ℕ → L) {j : ℕ} (hj : j < s.logTerm) :
    (oracleVerifier (sumcheckRoundTable (ℓ := s.totalRounds) A
        (s.logBatchSize + s.prefixWidth s.numBlocks + j)
        (B := (scheduledHistorySlot L s.logBatchSize s.numBlocks).bundle)))
      |>.rbrKnowledgeSoundness
        (terminalRoundKnowledgeRel 𝔽q β' s hrate β A j)
        (terminalRoundKnowledgeRel 𝔽q β' s hrate β A (j + 1))
        (terminalRoundError L s) := by
  have htot : s.logBatchSize + s.prefixWidth s.numBlocks + j < s.totalRounds := by
    unfold FoldSchedule.totalRounds FoldSchedule.logDimension; omega
  refine RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _ fun x => ?_
  obtain ⟨⟨claim, r'⟩, ⟨w₀, w⟩⟩ := x
  let freshBad (y : L) : Prop :=
    ¬ TerminalBlockBadEvent 𝔽q β' s hrate (w (Fin.last s.numBlocks))
        (challengeSlice r' (s.logBatchSize + s.prefixWidth s.numBlocks) j le_rfl) ∧
      TerminalBlockBadEvent 𝔽q β' s hrate (w (Fin.last s.numBlocks))
        (Fin.snoc (challengeSlice r' (s.logBatchSize + s.prefixWidth s.numBlocks) j le_rfl) y)
  let stateMsg (h : Message L 2) (t : Input L 1 s.totalRounds) : Prop :=
    HasLaneBadEvent 𝔽q β' s hrate s.logBatchSize
      (challengeSlice r' 0 s.logBatchSize (by omega)) w₀ ∨
    TerminalHasFoldingBadEvent 𝔽q β' s hrate j r' w ∨
    (evaluate L 2 h 0 + evaluate L 2 h 1 = claim ∧ h = tableHonestMessage A t r' ∧
      CloseToInterleaved 𝔽q β' s hrate β w₀ t ∧
      ScheduledFoldingConsistent 𝔽q β' s hrate s.numBlocks j r' w)
  let stateCh (h : Message L 2) (y : L) (t : Input L 1 s.totalRounds) : Prop :=
    evaluate L 2 h 0 + evaluate L 2 h 1 = claim ∧
      (((evaluate L 2 h y, Fin.snoc r' y), (w₀, w)), t) ∈
        terminalRoundKnowledgeRel 𝔽q β' s hrate β A (j + 1)
  refine .ofTree <| .message (fun _ => Input L 1 s.totalRounds) stateMsg (fun _ t => t) ?_
    fun h => .oracleChallenge (fun _ => Input L 1 s.totalRounds) (stateCh h) (fun _ t => t) ?_
      fun y => .done id ?_
  · rintro h t (hlb | hfb | ⟨hsum, rfl, hclose, hcons⟩)
    · exact .inl hlb
    · exact .inr (.inl hfb)
    · exact .inr (.inr ⟨hsum.symm.trans (evaluate_tableHonestMessage_zero_add_one A t r' htot),
        hclose, hcons⟩)
  · change Pr{let y ← $ᵗ L}[∃ t, ¬ stateMsg h t ∧ stateCh h y t] ≤ terminalRoundError L s _
    have hbad : ∀ y t, ¬ stateMsg h t → stateCh h y t → ¬ freshBad y →
        CloseToInterleaved 𝔽q β' s hrate β w₀ t ∧ h ≠ tableHonestMessage A t r' ∧
          evaluate L 2 h y = evaluate L 2 (tableHonestMessage A t r') y := by
      intro y t hbef ⟨hsum, hrel⟩ hnfresh
      simp only [stateMsg, not_or] at hbef
      rcases hrel with hlb | hfb | ⟨hy, hclose, hcons⟩
      · exfalso
        rw [challengeSlice_snoc_of_le r' y 0 s.logBatchSize (by omega)] at hlb
        exact hbef.1 hlb
      · exfalso
        rcases hfb with ⟨c, hc⟩ | hcur
        · rw [challengeSlice_snoc_of_le r' y _ _
            (by have := prefixWidth_succ_le_of_lt s c.isLt; omega)] at hc
          exact hbef.2.1 (.inl ⟨c, hc⟩)
        · rw [challengeSlice_snoc_last r' y (s.logBatchSize + s.prefixWidth s.numBlocks) j rfl]
            at hcur
          exact hnfresh ⟨fun h0 => hbef.2.1 (.inr h0), hcur⟩
      · refine ⟨hclose, fun heq => hbef.2.2 ⟨hsum, heq, hclose, fun c => ?_⟩, ?_⟩
        · have hc := hcons c
          rwa [challengeSlice_snoc_of_le r' y _ _
            (by have := prefixWidth_succ_le_of_lt s c.isLt; omega)] at hc
        · rw [evaluate_tableHonestMessage]
          exact hy
    have hfresh_le : Pr{let y ← $ᵗ L}[freshBad y] ≤ 2 ^ s.logInvRate / Fintype.card L := by
      have hpr := prob_incrementalFoldingBadEvent_fresh_le 𝔽q β' (h_ℓ_add_R_rate := hrate)
        (ϑ := s.logTerm) ⟨s.prefixWidth s.numBlocks, prefixWidth_lt_d s hrate le_rfl⟩
        (midIdx_i := ⟨s.prefixWidth s.numBlocks + j, by
          unfold FoldSchedule.logDimension at hrate; omega⟩)
        (midIdx_i_succ := ⟨s.prefixWidth s.numBlocks + j + 1, by
          unfold FoldSchedule.logDimension at hrate; omega⟩)
        (destIdx := ⟨s.logDimension, by omega⟩) j hj rfl rfl rfl le_rfl
        (fun y => w (Fin.last s.numBlocks) y)
        (challengeSlice r' (s.logBatchSize + s.prefixWidth s.numBlocks) j le_rfl)
      refine (prEvent_mono _ _ _ fun y ⟨hnot, ⟨_, hb'⟩⟩ =>
        ⟨fun h0 => hnot ⟨hj.le, h0⟩, hb'⟩).trans (hpr.trans_eq ?_)
      have hR := NeZero.pos s.logInvRate
      have hsc := sDomain_card 𝔽q β' hrate ⟨s.logDimension, by omega⟩ (by dsimp only; omega)
      rw [hF₂.out] at hsc
      rw [hsc]
      have hsub : s.logDimension + s.logInvRate - s.logDimension = s.logInvRate := by omega
      rw [hsub]
      push_cast
      rfl
    refine (prEvent_le_prEvent_add_prEvent_of_imp ($ᵗ L)
      (q := freshBad)
      (r := fun y => ∃ t, CloseToInterleaved 𝔽q β' s hrate β w₀ t ∧
        (¬ freshBad y ∧ (¬ stateMsg h t ∧ stateCh h y t)))
      fun y ⟨t, ht⟩ hr => by_contra fun hf => hr ⟨t, (hbad y t ht.1 ht.2 hf).1, hf, ht⟩).trans
      ((add_le_add le_rfl (prEvent_exists_and_le_of_subsingleton ($ᵗ L)
        (CloseToInterleaved 𝔽q β' s hrate β w₀) _ (ε := 2 / Fintype.card L) (fun t₀ _ => ?_)
        fun _ h₁ _ h₂ => closeToInterleaved_unique 𝔽q β' s hrate β hbasis h₁ h₂)).trans ?_)
    · by_cases hne : h = tableHonestMessage A t₀ r'
      · exact (prEvent_eq_zero_of_forall_not _ _ fun y hy =>
          (hbad y t₀ hy.2.1 hy.2.2 hy.1).2.1 hne).trans_le bot_le
      · exact (prEvent_mono _ _ _ fun y hy => (hbad y t₀ hy.2.1 hy.2.2 hy.1).2.2).trans
          (prob_evaluate_eq_le hne)
    · exact (add_comm _ _).trans_le (add_le_add le_rfl hfresh_le)
  · intro t ht
    have ht := (oracleVerifier_validAcceptance_iff _ _ _ _ _).mp ht
    rw [eval_sumcheckRoundTable] at ht
    exact ⟨of_decide_eq_true (ht.1 _ List.mem_cons_self), ht.2⟩

/-- Noncomputable witness decoder for an interleaved initial oracle `w₀`: returns the unique
witness `t` satisfying `CloseToInterleaved w₀ t` when one exists, and `0` otherwise. -/
def decodeInterleaved (w₀ : L → Fin (2 ^ s.logBatchSize) → L) : Input L 1 s.totalRounds := by
  classical
  exact if h : ∃ t, CloseToInterleaved 𝔽q β' s hrate β w₀ t then h.choose else ofMultilinearPoly 0

omit [SampleableType L] [NeZero s.logDimension] in
/-- Forward compliance chain: if `decoded (w 0)` equals `scheduledHonestWord β s t (i := 0) r_lane`
on `S⁽⁰⁾`, every committed block is compliant, and the terminal word is compliant with `c`, then
`c = foldCoeffs s.totalRounds r' (lagrangeCoeffs t) 0`. -/
private theorem final_const_eq_of_compliant_chain (hbasis : ∀ j : Fin d, β j = β' j)
    (w : Fin (s.numBlocks + 1) → L → L) (r' : Fin s.totalRounds → L) (c : L)
    (t : Input L 1 s.totalRounds)
    (hclose₀ : UniqueDecodingClose 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 (fun y => w 0 y))
    (hg₀ : ∀ y : sDomain 𝔽q β' hrate 0,
      uniqueDecodingCodeword 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 (Nat.zero_le _)
        (fun z => w 0 z) hclose₀ y =
      scheduledHonestWord β s t (i := 0) (laneChallenges s r') y)
    (hcons : ScheduledFoldingConsistent 𝔽q β' s hrate s.numBlocks s.logTerm
      (r' ∘ Fin.cast (Nat.add_assoc _ _ _)) w)
    (hterm : TerminalBlockCompliant 𝔽q β' s hrate (w (Fin.last s.numBlocks)) c
      (terminalChallenges s r')) :
    c = foldCoeffs s.totalRounds r' (lagrangeCoeffs t) 0 := by
  have : CharP L 2 := (Algebra.charP_iff 𝔽q L 2).mp (charP_of_card_eq_prime hF₂.out)
  have hβ : ∀ j < s.logDimension, subspaceVanishing β j (β j) ≠ 0 :=
    fun j hj => subspaceVanishing_self_ne_zero 𝔽q hbasis (by omega)
  have hstep : ∀ (m : ℕ) (hm : m ≤ s.numBlocks),
      ∃ hc : UniqueDecodingClose 𝔽q β' (h_ℓ_add_R_rate := hrate)
          ⟨s.prefixWidth m, prefixWidth_lt_d s hrate hm⟩ (fun y => w ⟨m, by omega⟩ y),
        ∀ y : sDomain 𝔽q β' hrate ⟨s.prefixWidth m, prefixWidth_lt_d s hrate hm⟩,
          uniqueDecodingCodeword 𝔽q β' (h_ℓ_add_R_rate := hrate)
            ⟨s.prefixWidth m, prefixWidth_lt_d s hrate hm⟩ (prefixWidth_le_logDimension s hm)
            (fun z => w ⟨m, by omega⟩ z) hc y =
          scheduledHonestWord β s t (i := s.prefixWidth m)
            (fun idx : Fin (s.logBatchSize + s.prefixWidth m) => padChallenges r' idx) y := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨hclose₀, fun y => (hg₀ y).trans ?_⟩
      congr 2
      funext idx
      simp only [laneChallenges, padChallenges,
        show (idx : ℕ) < s.totalRounds by unfold FoldSchedule.totalRounds; omega, ↓reduceDIte]
    | succ m ih =>
      intro hm
      obtain ⟨hc_m, hdec_m⟩ := ih (by omega)
      obtain ⟨_, hfw_m, hc_next, hfold_m⟩ := hcons ⟨m, hm⟩
      dsimp only [Fin.succ, Fin.castSucc] at hfw_m hc_next hfold_m
      refine ⟨hc_next, fun y => ?_⟩
      have hbij := sDomainPoint_prependZeros_bijective 𝔽q hbasis hrate
        (i := ⟨s.prefixWidth (m + 1), prefixWidth_lt_d s hrate hm⟩)
        (by dsimp only; have hR := NeZero.pos s.logInvRate
            have hdim := s.prefixWidth_succ_le_logDimension hm; omega)
      obtain ⟨v, rfl⟩ := hbij.surjective y
      have heq_prev : uniqueDecodingCodeword 𝔽q β' (h_ℓ_add_R_rate := hrate)
          ⟨s.prefixWidth m, prefixWidth_lt_d s hrate (by omega)⟩
          (prefixWidth_le_logDimension s (by omega)) (fun z => w (Fin.castAdd 1 ⟨m, hm⟩) z)
          (uniqueDecodingClose_of_fiberwiseClose 𝔽q β' _ _ rfl
            (s.prefixWidth_succ_le_logDimension hm) _ hfw_m) =
          uniqueDecodingCodeword 𝔽q β' (h_ℓ_add_R_rate := hrate)
            ⟨s.prefixWidth m, prefixWidth_lt_d s hrate (by omega)⟩
            (prefixWidth_le_logDimension s (by omega)) (fun z => w ⟨m, by omega⟩ z) hc_m := rfl
      rw [← congrFun hfold_m, heq_prev]
      change iteratedFold 𝔽q β' (h_ℓ_add_R_rate := hrate)
        ⟨s.prefixWidth m, prefixWidth_lt_d s hrate (by omega)⟩ (s.blockWidth m)
        (destIdx := ⟨s.prefixWidth (m + 1), prefixWidth_lt_d s hrate hm⟩)
        rfl (s.prefixWidth_succ_le_logDimension hm) _ _ _ = _
      rw [← iteratedFoldFiber_sDomainPoint 𝔽q hbasis hrate
        (prependZeros (s.prefixWidth (m + 1)) v) (s.blockWidth m)
        ⟨s.prefixWidth m, prefixWidth_lt_d s hrate (by omega)⟩
        ⟨s.prefixWidth (m + 1), prefixWidth_lt_d s hrate hm⟩
        rfl (s.prefixWidth_succ_le_logDimension hm)]
      have hfun : (fun u => uniqueDecodingCodeword 𝔽q β' (h_ℓ_add_R_rate := hrate)
          ⟨s.prefixWidth m, prefixWidth_lt_d s hrate (by omega)⟩
          (prefixWidth_le_logDimension s (by omega)) (fun z => w ⟨m, by omega⟩ z) hc_m
          (sDomainPoint 𝔽q hbasis hrate ⟨s.prefixWidth m, prefixWidth_lt_d s hrate (by omega)⟩
            (setBlock (prependZeros (s.prefixWidth (m + 1)) v)
              (s.prefixWidth m) (s.blockWidth m) u))) =
          fun u => scheduledHonestWord β s t (i := s.prefixWidth m)
            (fun idx => padChallenges r' idx)
            (fiberPoint β (prependZeros (s.prefixWidth (m + 1)) v) (s.prefixWidth m)
              (s.blockWidth m) u) := funext fun u => hdec_m _
      rw [hfun]
      exact iteratedFoldFiber_scheduledHonestWord β s hβ t r'
        (s.prefixWidth_succ_le_logDimension hm) (prependZeros (s.prefixWidth (m + 1)) v)
  obtain ⟨hc_last, hdec_last⟩ := hstep s.numBlocks le_rfl
  obtain ⟨hfw_term, hc_const, hfold_term⟩ := hterm
  have hconst_dec : uniqueDecodingCodeword 𝔽q β' (h_ℓ_add_R_rate := hrate)
      ⟨s.logDimension, by omega⟩ le_rfl (fun _ => c) hc_const = fun _ => c := by
    have hspec := (uniqueDecodingCodeword_spec 𝔽q β' (h_ℓ_add_R_rate := hrate)
      ⟨s.logDimension, by omega⟩ le_rfl (fun _ => c) hc_const).2.2
      (fun _ => c) (const_mem_code 𝔽q β' (h_ℓ_add_R_rate := hrate) c)
      (by rw [hammingDist_self]; exact Nat.zero_le _)
    exact hspec.symm
  let v0 : Fin s.logDomain → Fin 2 := fun _ => 0
  let y0 := sDomainPoint 𝔽q hbasis hrate ⟨s.logDimension, by omega⟩ v0
  have hc_eval : c = iteratedFold 𝔽q β' (h_ℓ_add_R_rate := hrate)
      ⟨s.prefixWidth s.numBlocks, prefixWidth_lt_d s hrate le_rfl⟩ s.logTerm
      (destIdx := ⟨s.logDimension, by omega⟩) rfl le_rfl
      (uniqueDecodingCodeword 𝔽q β' (h_ℓ_add_R_rate := hrate)
        ⟨s.prefixWidth s.numBlocks, prefixWidth_lt_d s hrate le_rfl⟩
        (prefixWidth_le_logDimension s le_rfl) (fun z => w (Fin.last s.numBlocks) z) hc_last)
      (terminalChallenges s r') y0 := by
    have h1 := congrFun hfold_term y0
    rw [hconst_dec] at h1
    exact h1.symm
  rw [hc_eval, ← iteratedFoldFiber_sDomainPoint 𝔽q hbasis hrate v0 s.logTerm
    ⟨s.prefixWidth s.numBlocks, prefixWidth_lt_d s hrate le_rfl⟩
    ⟨s.logDimension, by omega⟩ rfl le_rfl]
  have hfun : (fun u => uniqueDecodingCodeword 𝔽q β' (h_ℓ_add_R_rate := hrate)
      ⟨s.prefixWidth s.numBlocks, prefixWidth_lt_d s hrate le_rfl⟩
      (prefixWidth_le_logDimension s le_rfl) (fun z => w (Fin.last s.numBlocks) z) hc_last
      (sDomainPoint 𝔽q hbasis hrate ⟨s.prefixWidth s.numBlocks, prefixWidth_lt_d s hrate le_rfl⟩
        (setBlock v0 (s.prefixWidth s.numBlocks) s.logTerm u))) =
      fun u => scheduledHonestWord β s t (i := s.prefixWidth s.numBlocks)
        (fun idx => padChallenges r' idx)
        (fiberPoint β v0 (s.prefixWidth s.numBlocks) s.logTerm u) := funext fun u => hdec_last _
  rw [hfun]
  have hres := iteratedFoldFiber_scheduledHonestWord β s hβ t r' (i := s.prefixWidth s.numBlocks)
    (m := s.logTerm) le_rfl v0
  refine hres.trans ?_
  refine (scheduledHonestWord_last β s t (fun idx : Fin s.totalRounds => padChallenges r' idx)
    _).trans ?_
  rw [padChallenges_fin]

omit [SampleableType L] in
/-- Round-by-round knowledge soundness of `terminalTail` (witness extraction, error `0`). -/
theorem terminalTail_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j) (A : ℕ → L) :
    (oracleVerifier (terminalTail β s))
      |>.rbrKnowledgeSoundness
        (terminalRoundKnowledgeRel 𝔽q β' s hrate β A s.logTerm)
        (scheduledFinalKnowledgeRel 𝔽q β' s hrate A)
        0 := by
  refine RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _ fun x => ?_
  obtain ⟨⟨claim, r'⟩, ⟨w₀, w⟩⟩ := x
  let rFull : Fin s.totalRounds → L := r' ∘ Fin.cast (Nat.add_assoc _ _ _).symm
  refine .ofTree <| .message (fun _ => Unit)
    (fun c _ => (((claim, rFull, c), (w₀, w)), ()) ∈ scheduledFinalKnowledgeRel 𝔽q β' s hrate A)
    (fun _ _ => decodeInterleaved 𝔽q β' s hrate β w₀) ?_ fun c => .done id ?_
  · intro c _ hfin
    have hcast_back : rFull ∘ Fin.cast (Nat.add_assoc _ _ _) = r' := by
      funext k; rfl
    have hslice_lane : challengeSlice r' 0 s.logBatchSize (by omega) = laneChallenges s rFull := by
      funext k
      exact congrArg r' (Fin.ext (Nat.zero_add _))
    rcases hfin with hlb | hfb | ⟨hclaim, hcons, hterm, ⟨hclose₀, hlane⟩⟩
    · left
      rwa [hslice_lane]
    · right; left
      rwa [hcast_back] at hfb
    · by_cases hlb : HasLaneBadEvent 𝔽q β' s hrate s.logBatchSize (laneChallenges s rFull) w₀
      · left; rwa [hslice_lane]
      · right; right
        have hg₀_mem := uniqueDecodingCodeword_mem_code 𝔽q β' (h_ℓ_add_R_rate := hrate) 0
          (Nat.zero_le _) (fun y => w 0 y) hclose₀
        obtain ⟨t, hclose_t, hg₀_eq⟩ := exists_closeToInterleaved_of_close_folded 𝔽q β' s hrate β
          hbasis w₀ (laneChallenges s rFull) _ hg₀_mem hlane hlb
        have hdec_eq : decodeInterleaved 𝔽q β' s hrate β w₀ = t := by
          classical
          unfold decodeInterleaved
          have hex : ∃ t', CloseToInterleaved 𝔽q β' s hrate β w₀ t' := ⟨t, hclose_t⟩
          rw [dite_eq_left hex]
          exact closeToInterleaved_unique 𝔽q β' s hrate β hbasis hex.choose_spec hclose_t
        rw [hdec_eq]
        have hc_eq := final_const_eq_of_compliant_chain 𝔽q β' s hrate β hbasis w rFull c t
          hclose₀ hg₀_eq hcons hterm
        refine ⟨?_, hclose_t, ?_⟩
        · rw [hclaim, hc_eq, ← tableHonestClaim_last]
          exact tableHonestClaim_comp_cast _ A t r'
        · rwa [hcast_back] at hcons
  · intro u hu
    exact ((oracleVerifier_validAcceptance_iff _ _ _ _ _).mp hu).2

/-- Round-by-round knowledge soundness of `terminalBlock`. -/
theorem terminalBlock_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j) (A : ℕ → L) :
    (oracleVerifier (terminalBlock β s A))
      |>.rbrKnowledgeSoundness
        (terminalRoundKnowledgeRel 𝔽q β' s hrate β A 0)
        (scheduledFinalKnowledgeRel 𝔽q β' s hrate A)
        (terminalBlockError L s) := by
  rw [terminalBlock_eq_repeatUp]
  exact rbrKnowledgeSoundness_repeatUp
    (T := fun j => L × (Fin (s.logBatchSize + s.prefixWidth s.numBlocks + j) → L))
    (B := fun _ => (scheduledHistorySlot L s.logBatchSize s.numBlocks).bundle)
    (W := fun _ => Input L 1 s.totalRounds) (p := fun _ => roundProtocolSpec L)
    (Wit := fun _ => Input L 1 s.totalRounds) s.logTerm
    (fun j y => sumcheckRoundTable (ℓ := s.totalRounds) A
      (s.logBatchSize + s.prefixWidth s.numBlocks + j) y)
    (terminalTail β s)
    (terminalRoundKnowledgeRel 𝔽q β' s hrate β A)
    (fun _ => terminalRoundError L s)
    (fun j => terminalRound_rbrKnowledgeSoundness 𝔽q β' s hrate β hbasis A j.isLt)
    (terminalTail_rbrKnowledgeSoundness 𝔽q β' s hrate β hbasis A)

/-! ### Headline RBR knowledge soundness of `scheduledBasefold` -/

/-- Uniform challenge evidence for `scheduledProtocolSpec L s`. -/
instance instHasUniformChallengesScheduled (L : Type) [Field L] [SampleableType L]
    (s : FoldSchedule) : HasUniformChallenges (scheduledProtocolSpec L s) :=
  let _ : HasUniformChallenges (laneFoldProtocolSpec L s) := inferInstance
  let _ : HasUniformChallenges
      (repeatProtocolSpec (fun b => blockProtocolSpec L (s.blockWidth b)) s.numBlocks
        (FreeM.append (finalProtocolSpec L s.logTerm) fun _ =>
          queryProtocolSpec s.logDomain s.queryCount)) := inferInstance
  inferInstance

/-- **Round-by-round knowledge soundness of generalized Binary Basefold** (`scheduledBasefold`)
for an arbitrary variable-width, interleaved folding schedule `s : FoldSchedule` with positive
block widths `hwidths : ∀ b < s.numBlocks, 0 < s.blockWidth b`. -/
theorem scheduledBasefold_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j)
    (hwidths : ∀ b < s.numBlocks, 0 < s.blockWidth b) :
    (oracleVerifier (scheduledBasefold β s)).rbrKnowledgeSoundness
      (scheduledKnowledgeRel 𝔽q β' s hrate β) Set.univ.unitRelation
      (scheduledKnowledgeError L s) := by
  have hrel_bridge (A : ℕ → L) :
      scheduledRoundKnowledgeRel 𝔽q β' s hrate β A s.numBlocks 0 =
        terminalRoundKnowledgeRel 𝔽q β' s hrate β A 0 := by
    apply Set.ext
    rintro ⟨⟨⟨claim, r'⟩, ⟨w₀, w⟩⟩, t⟩
    simp only [scheduledRoundKnowledgeRel, terminalRoundKnowledgeRel, Set.mem_ofPred_eq]
    refine or_congr_right (or_congr_left ?_)
    unfold ScheduledHasFoldingBadEvent TerminalHasFoldingBadEvent
    rw [or_iff_left (not_scheduledBlockBadEvent_zero 𝔽q β' s hrate _ _ _),
      or_iff_left (not_terminalBlockBadEvent_zero 𝔽q β' s hrate _ _)]
  have htermClosing (A : ℕ → L) :
      (oracleVerifier fun y => (terminalBlock β s A y).bind (scheduledClosingSteps β s A))
        |>.rbrKnowledgeSoundness
          (scheduledRoundKnowledgeRel 𝔽q β' s hrate β A s.numBlocks 0)
          Set.univ.unitRelation
          (terminalClosingError L s) := by
    rw [hrel_bridge A, Choreo.rbrKnowledgeSoundness_iff_uniformDraw, uniformDraw_append]
    exact rbrKnowledgeSoundnessUsing_bind (terminalBlock β s A) (scheduledClosingSteps β s A)
      (terminalBlock_rbrKnowledgeSoundness 𝔽q β' s hrate β hbasis A)
      (scheduledClosingSteps_rbrKnowledgeSoundness 𝔽q β' s hrate β hbasis hwidths A)
  have hblocks (A : ℕ → L) :
      (oracleVerifier (Choreo.repeatUp (m := .oracle)
          (T := fun b => L × (Fin (s.logBatchSize + s.prefixWidth b) → L))
          (B := fun b => (scheduledHistorySlot L s.logBatchSize b).bundle)
          (W := fun _ => Input L 1 s.totalRounds)
          (p := fun b => blockProtocolSpec L (s.blockWidth b))
          s.numBlocks (fun b y => scheduledCommitBlock β s A b y)
          (fun y => (terminalBlock β s A y).bind (scheduledClosingSteps β s A))))
        |>.rbrKnowledgeSoundness
          (scheduledRoundKnowledgeRel 𝔽q β' s hrate β A 0 0)
          Set.univ.unitRelation
          (blocksClosingError L s) :=
    rbrKnowledgeSoundness_repeatUp
      (T := fun b => L × (Fin (s.logBatchSize + s.prefixWidth b) → L))
      (B := fun b => (scheduledHistorySlot L s.logBatchSize b).bundle)
      (W := fun _ => Input L 1 s.totalRounds)
      (p := fun b => blockProtocolSpec L (s.blockWidth b))
      (Wit := fun _ => Input L 1 s.totalRounds) s.numBlocks
      (fun b y => scheduledCommitBlock β s A b y)
      (fun y => (terminalBlock β s A y).bind (scheduledClosingSteps β s A))
      (fun b => scheduledRoundKnowledgeRel 𝔽q β' s hrate β A b 0)
      (fun b => scheduledCommitBlockError L s b)
      (fun b => scheduledCommitBlock_rbrKnowledgeSoundness 𝔽q β' s hrate β hbasis A b.isLt)
      (htermClosing A)
  have hfull (A : ℕ → L) :
      (oracleVerifier fun x =>
          (laneFoldBlock β s A x).bind
            (Choreo.repeatUp (m := .oracle)
              (T := fun b => L × (Fin (s.logBatchSize + s.prefixWidth b) → L))
              (B := fun b => (scheduledHistorySlot L s.logBatchSize b).bundle)
              (W := fun _ => Input L 1 s.totalRounds)
              (p := fun b => blockProtocolSpec L (s.blockWidth b))
              s.numBlocks (fun b y => scheduledCommitBlock β s A b y)
              (fun y => (terminalBlock β s A y).bind (scheduledClosingSteps β s A))))
        |>.rbrKnowledgeSoundness
          (laneRoundKnowledgeRel 𝔽q β' s hrate β A 0)
          Set.univ.unitRelation
          (scheduledKnowledgeError L s) := by
    rw [Choreo.rbrKnowledgeSoundness_iff_uniformDraw, uniformDraw_append]
    exact rbrKnowledgeSoundnessUsing_bind (laneFoldBlock β s A) _
      (laneFoldBlock_rbrKnowledgeSoundness 𝔽q β' s hrate β hbasis A)
      (hblocks A)
  have hfix (A : ℕ → L) := Choreo.rbrKnowledgeSoundnessUsing_comap _
    (fun x : L × (ℕ → L) => ((x.1, ![]) : L × (Fin 0 → L))) (hfull A)
  have h := Choreo.rbrKnowledgeSoundnessUsing_param _ Prod.snd hfix
  have hin : scheduledKnowledgeRel 𝔽q β' s hrate β =
      {(((claim, A), w₀), t) |
        (((claim, ![]), w₀), t) ∈ laneRoundKnowledgeRel 𝔽q β' s hrate β A 0} := by
    apply Set.ext
    rintro ⟨⟨⟨claim, A⟩, w₀⟩, t⟩
    simp only [scheduledKnowledgeRel, laneRoundKnowledgeRel, Set.mem_ofPred_eq,
      tableHonestClaim_zero]
    exact (or_iff_right (not_hasLaneBadEvent_zero 𝔽q β' s hrate ![] w₀)).symm
  rw [hin, scheduledBasefold_eq_repeatUp]
  exact h

end Soundness

end

end Binius.BinaryBasefold.Scheduled
