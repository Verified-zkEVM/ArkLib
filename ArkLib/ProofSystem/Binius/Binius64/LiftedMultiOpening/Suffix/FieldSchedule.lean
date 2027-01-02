/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Suffix.KnowledgeTree
public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Suffix.CommitDepths

/-!
# Commitment timing at Binius64 field challenges

The remaining scheduled commitments are a suffix of the configured commitment depths.
The last sent word, when present, is the source of the block folding at a field draw.

## Main definitions

* `commitLevel`
* `blockWidthAt`

## Main statements

* `SuffixPrefix.Reachable.remaining_commit_depths`
* `SuffixPrefix.Reachable.next_commit_depth`
* `SuffixPrefix.Reachable.sent_depth_le`
* `SuffixPrefix.Reachable.field_lt_unsent_depth`
* `committedAfter_getElem`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.LiftedMultiOpening.Suffix

private theorem commitDepths_append_query (moves : List Move) (depth : ℕ) (config :
  AdditiveFri.Config) :
    commitDepthsFrom depth (moves ++ [queryMove config]) = commitDepthsFrom depth moves := by
  induction moves generalizing depth with
  | nil => rfl
  | cons move moves ih => cases move <;> simp [commitDepthsFrom, ih]

/-- The commitments not yet sent, including the challenge count and word length at
each, are the corresponding suffix of the configured commitment sequence. -/
theorem SuffixPrefix.Reachable.remaining_commit_depths {F : Type} {config : AdditiveFri.Config}
    {moves : List Move} {p : SuffixPrefix F} (hp : Reachable F config moves p)
    (hConfig : config.isValid = true) :
    commitDepthsFrom p.challenges.size moves =
      ((committedAfter config).drop p.words.size).map
        (fun n => (n, config.logInputLength - n)) := by
  induction hp with
  | root =>
    simpa only [schedule_eq_preQuerySchedule, commitDepths_append_query, SuffixPrefix.empty,
      Array.size_empty, List.drop_zero] using schedule_commit_depths config hConfig
  | @step p move moves hp value ih =>
    cases move with
    | polynomial => exact ih
    | word n =>
      change commitDepthsFrom p.challenges.size moves =
        ((committedAfter config).drop
          (p.words.push (⟨n, value⟩ : Σ n, Word F n)).size).map _
      erw [Array.size_push]
      simpa only [commitDepthsFrom, List.drop_succ_cons, List.drop_zero, ← List.map_drop,
        List.drop_drop, Nat.add_comm] using congrArg (List.drop 1) ih
    | fieldChallenge =>
      change commitDepthsFrom (p.challenges.push (show F from value)).size moves = _
      erw [Array.size_push]
      exact ih
    | queryChallenge _ _ => exact ih

/-- A word-sending node has exactly the prescribed depth and length at the next oracle index. -/
theorem SuffixPrefix.Reachable.next_commit_depth {F : Type} {config : AdditiveFri.Config}
    {moves : List Move} {p : SuffixPrefix F} {n : ℕ}
    (hp : Reachable F config (.word n :: moves) p)
    (hConfig : config.isValid = true) :
    (committedAfter config)[p.words.size]? = some p.challenges.size ∧
      n = config.logInputLength - p.challenges.size := by
  have hHead := congrArg List.head? (hp.remaining_commit_depths hConfig)
  simp only [commitDepthsFrom, List.head?_cons, List.head?_map, List.head?_drop] at hHead
  obtain ⟨depth, hDepth, heq⟩ := Option.map_eq_some_iff.mp hHead.symm
  obtain ⟨rfl, hLen⟩ := Prod.mk.inj heq
  exact ⟨hDepth, hLen.symm⟩

/-- Every already sent commitment is at or before the current field depth. -/
theorem SuffixPrefix.Reachable.sent_depth_le {F : Type} {config : AdditiveFri.Config}
    {moves : List Move} {p : SuffixPrefix F} (hp : Reachable F config moves p)
    (hConfig : config.isValid = true) {j d : ℕ}
    (hj : j < p.words.size) (hDepth : (committedAfter config)[j]? = some d) :
    d ≤ p.challenges.size := by
  induction hp generalizing j d with
  | root => simp [SuffixPrefix.empty] at hj
  | @step p move moves hp value ih =>
    cases move with
    | polynomial => exact ih hj hDepth
    | fieldChallenge =>
      change d ≤ (p.challenges.push (show F from value)).size
      erw [Array.size_push]
      exact (ih hj hDepth).trans (Nat.le_succ _)
    | word n =>
      change j < (p.words.push (⟨n, value⟩ : Σ n, Word F n)).size at hj
      erw [Array.size_push] at hj
      by_cases hEarlier : j < p.words.size
      · exact ih hEarlier hDepth
      · have hj' : j = p.words.size := by omega
        subst j
        have hNext := SuffixPrefix.Reachable.next_commit_depth hp hConfig
        have := Option.some.inj (hDepth.symm.trans hNext.1)
        exact this.le
    | queryChallenge _ _ => exact ih hj hDepth

private theorem le_of_mem_commitDepthsFrom (depth : ℕ) (moves : List Move)
    {d n : ℕ} (h : (d, n) ∈ commitDepthsFrom depth moves) : depth ≤ d := by
  induction moves generalizing depth with
  | nil => cases h
  | cons move moves ih =>
    cases move with
    | polynomial => exact ih depth h
    | word n =>
      rcases List.mem_cons.mp h with he | hh
      · exact (Prod.mk.inj he).1.ge
      · exact ih depth hh
    | fieldChallenge => exact (Nat.le_succ depth).trans (ih (depth + 1) h)
    | queryChallenge _ _ => exact ih depth h

/-- The remaining commitments follow the next field challenge strictly. -/
theorem SuffixPrefix.Reachable.field_lt_unsent_depth {F : Type} {config : AdditiveFri.Config}
    {moves : List Move} {p : SuffixPrefix F} (hp : Reachable F config (.fieldChallenge :: moves) p)
    (hConfig : config.isValid = true) {j d : ℕ} (hj : p.words.size ≤ j)
    (hDepth : (committedAfter config)[j]? = some d) : p.challenges.size < d := by
  have hDrop : ((committedAfter config).drop p.words.size)[j - p.words.size]? =
      some d := by
    rw [List.getElem?_drop, Nat.add_sub_of_le hj]
    exact hDepth
  have hMem : d ∈ (committedAfter config).drop p.words.size :=
    List.mem_of_getElem? hDrop
  have hCommit : (d, config.logInputLength - d) ∈
      commitDepthsFrom (p.challenges.size + 1) moves := by
    rw [← show commitDepthsFrom p.challenges.size (.fieldChallenge :: moves) =
      commitDepthsFrom (p.challenges.size + 1) moves from rfl,
      hp.remaining_commit_depths hConfig]
    exact List.mem_map.mpr ⟨d, hMem, rfl⟩
  exact le_of_mem_commitDepthsFrom _ _ hCommit
/-! ### Schedule sums and commitment bounds -/

private theorem foldl_add_eq_add_sum (xs : List ℕ) (a : ℕ) :
    xs.foldl (· + ·) a = a + xs.sum := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [ih, Nat.add_assoc]

/-- The Reed–Solomon level of the word at this oracle position. -/
def commitLevel (config : AdditiveFri.Config) (i : ℕ) : ℕ :=
  (config.foldArities.take i).sum

/-- The width of the folding block starting at the given oracle. The last oracle
uses all remaining Reed–Solomon challenges. -/
def blockWidthAt (config : AdditiveFri.Config) (i : ℕ) : ℕ :=
  config.foldArities[i]?.getD (config.logDimension - config.foldArities.sum)

/-- The `i`-th entry of `committedAfter` matches the shifted entry of `committedWords`. -/
theorem committedAfter_getElem?_eq (config : AdditiveFri.Config) (i : ℕ)
    (hi : i ≤ config.foldArities.length) :
    (committedAfter config)[i]? = some (config.logBatchSize + commitLevel config i) := by
  rw [committedAfter, List.getElem?_scanl, ite_eq_left hi, foldl_add_eq_add_sum]
  rfl

private theorem take_sum_le_sum (xs : List ℕ) (i : ℕ) : (xs.take i).sum ≤ xs.sum := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i => simpa using Nat.add_le_add_left (ih i) x

private theorem commitLevel_add_width (config : AdditiveFri.Config) (i : ℕ)
    (hi : i < config.foldArities.length) :
    commitLevel config i + blockWidthAt config i = commitLevel config (i + 1) := by
  simp only [commitLevel, blockWidthAt, getElem?_pos config.foldArities i hi, Option.getD_some,
    List.take_succ_eq_append_getElem hi, List.sum_append, List.sum_singleton]

/-- Each commitment level plus its fold width stays within the message dimension. -/
theorem commitLevel_add_width_le_dimension (config : AdditiveFri.Config)
    (hValid : config.isValid = true)
    (i : ℕ) (hi : i ≤ config.foldArities.length) :
    commitLevel config i + blockWidthAt config i ≤ config.logDimension := by
  have hSum : config.foldArities.sum ≤ config.logDimension :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hValid).2
  rcases lt_or_eq_of_le hi with hi | rfl
  · rw [commitLevel_add_width config i hi]
    exact (take_sum_le_sum _ _).trans hSum
  · simp [commitLevel, blockWidthAt, Nat.add_sub_of_le hSum]

/-- A lane challenge precedes the first scalar-oracle commitment. -/
theorem SuffixPrefix.Reachable.no_words_during_lanes {F : Type} {config : AdditiveFri.Config}
    {moves : List Move} {p : SuffixPrefix F} (hp : Reachable F config moves p)
    (hValid : config.isValid = true) (hLane : p.challenges.size < config.logBatchSize) :
    p.words.size = 0 := by
  by_contra hWords
  have hFirst : (committedAfter config)[0]? = some config.logBatchSize := by
    simp [committedAfter]
  have := hp.sent_depth_le hValid (Nat.zero_lt_of_ne_zero hWords) hFirst
  omega

/-- At a scalar field node at least the first collapsed word has been sent. -/
theorem SuffixPrefix.Reachable.words_pos_after_lanes {F : Type} {config : AdditiveFri.Config}
    {moves : List Move} {p : SuffixPrefix F} (hp : Reachable F config (.fieldChallenge :: moves) p)
    (hValid : config.isValid = true) (hLane : config.logBatchSize ≤ p.challenges.size) :
    0 < p.words.size := by
  by_contra hWords
  have hFirst : (committedAfter config)[0]? = some config.logBatchSize := by
    simp [committedAfter]
  have := hp.field_lt_unsent_depth hValid (j := 0) (by omega) hFirst
  omega

/-- At a scalar field draw, the depth is in the block that starts at the last sent
word. This includes the terminal folding block. -/
theorem SuffixPrefix.Reachable.last_block_active {F : Type} {config : AdditiveFri.Config}
    {moves : List Move} {p : SuffixPrefix F} (hp : Reachable F config (.fieldChallenge :: moves) p)
    (hValid : config.isValid = true) (hLane : config.logBatchSize ≤ p.challenges.size)
    (hWords : p.words.size ≤ config.foldArities.length + 1) :
    let j := p.words.size - 1
    config.logBatchSize + commitLevel config j ≤ p.challenges.size ∧
      p.challenges.size < config.logBatchSize + commitLevel config j + blockWidthAt config j := by
  let j := p.words.size - 1
  have hPos := hp.words_pos_after_lanes hValid hLane
  have hj : j ≤ config.foldArities.length := by dsimp [j]; omega
  have hjSent : j < p.words.size := by dsimp [j]; omega
  refine ⟨hp.sent_depth_le hValid hjSent (committedAfter_getElem?_eq config j hj), ?_⟩
  rcases lt_or_eq_of_le hj with hj | hLast
  · have hNext : j + 1 ≤ config.foldArities.length := hj
    have hx := hp.field_lt_unsent_depth hValid (j := j + 1) (by dsimp [j]; omega)
      (committedAfter_getElem?_eq config (j + 1) hNext)
    rw [← commitLevel_add_width config j hj, ← Nat.add_assoc] at hx
    exact hx
  · have hSum : config.foldArities.sum ≤ config.logDimension :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp hValid).2
    have hEnd : config.logBatchSize + commitLevel config j + blockWidthAt config j =
        config.challengeCount := by
      rw [hLast]
      simp [commitLevel, blockWidthAt, AdditiveFri.Config.challengeCount, Nat.add_assoc,
        Nat.add_sub_of_le hSum]
    rw [hEnd]
    exact hp.field_sizes.2

/-- A completed scalar block lies entirely before the next draw whenever the next
source oracle has already been sent. -/
theorem SuffixPrefix.Reachable.earlier_block_done {F : Type} {config : AdditiveFri.Config}
    {moves : List Move} {p : SuffixPrefix F} (hp : Reachable F config moves p)
    (hValid : config.isValid = true) (hWords : p.words.size ≤ config.foldArities.length + 1)
    {j : ℕ} (hj : j + 1 < p.words.size) :
    config.logBatchSize + commitLevel config j + blockWidthAt config j ≤ p.challenges.size := by
  have hj' : j + 1 ≤ config.foldArities.length := by omega
  rw [Nat.add_assoc, commitLevel_add_width config j hj']
  exact hp.sent_depth_le hValid hj (committedAfter_getElem?_eq config (j + 1) hj')

/-- The word slot itself occurs at the start of that scalar folding block. -/
theorem SuffixPrefix.Reachable.next_block_starts {F : Type} {config : AdditiveFri.Config}
    {moves : List Move} {p : SuffixPrefix F} {n : ℕ}
    (hp : Reachable F config (.word n :: moves) p)
    (hValid : config.isValid = true) (hj : p.words.size ≤ config.foldArities.length) :
    config.logBatchSize + commitLevel config p.words.size = p.challenges.size :=
  Option.some.inj ((committedAfter_getElem?_eq config p.words.size hj).symm.trans
    (hp.next_commit_depth hValid).1)

end Binius.Binius64.LiftedMultiOpening.Suffix
