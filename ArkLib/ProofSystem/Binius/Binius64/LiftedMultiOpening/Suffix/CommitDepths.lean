/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Suffix.Schedule

/-!
# Commitment positions in the Binius64 opening

For a valid fold schedule, the oracle interaction sends an oracle after each
partial sum of the scheduled fold arities, including the initial lane fold.

## Main definitions

* `commitDepthsFrom`

## Main statements

* `schedule_commit_depths`
* `map_sub_scanl_add`
* `preQuerySchedule_wordLengths`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.LiftedMultiOpening.Suffix

/-- Record the field challenges preceding each word message and the word's log length. -/
def commitDepthsFrom (depth : ℕ) : List Move → List (ℕ × ℕ)
  | [] => []
  | .word n :: moves => (depth, n) :: commitDepthsFrom depth moves
  | .fieldChallenge :: moves => commitDepthsFrom (depth + 1) moves
  | _ :: moves => commitDepthsFrom depth moves

private theorem scanl_add_bounds (arities : List ℕ) (start : ℕ) :
    ∀ n ∈ arities.scanl (· + ·) start, start ≤ n ∧ n ≤ start + arities.sum := by
  induction arities generalizing start with
  | nil =>
    intro n hn
    obtain rfl : n = start := by simpa using hn
    simp
  | cons a as ih =>
    intro n hn
    rw [List.scanl_cons, List.mem_cons] at hn
    rcases hn with rfl | hn
    · exact ⟨le_rfl, Nat.le_add_right _ _⟩
    · have := ih (start + a) n hn
      simp only [List.sum_cons]
      omega

private theorem scanl_add_pairwise (arities : List ℕ) (start : ℕ)
    (hPos : ∀ a ∈ arities, 0 < a) : (arities.scanl (· + ·) start).Pairwise (· < ·) := by
  induction arities generalizing start with
  | nil => simp
  | cons a as ih =>
    rw [List.scanl_cons, List.pairwise_cons]
    refine ⟨?_, ih (start + a) (fun b hb => hPos b (by simp [hb]))⟩
    intro n hn
    have ha := hPos a (by simp)
    have := (scanl_add_bounds as (start + a) n hn).1
    omega

private theorem flatten_filterMap_depths {α : Type} (f : ℕ → α)
    (depths : List ℕ) (start count : ℕ) (hSorted : depths.Pairwise (· < ·))
    (hBounds : ∀ n ∈ depths, start ≤ n ∧ n < start + count) :
    (List.range' start count).flatMap (fun k =>
      depths.filterMap (fun n => if n = k then some (f n) else none)) = depths.map f := by
  induction count generalizing start depths with
  | zero =>
    have hEmpty : depths = [] := by
      cases depths with
      | nil => rfl
      | cons d ds =>
        have := hBounds d (by simp)
        omega
    simp [hEmpty]
  | succ count ih =>
    cases depths with
    | nil => simp
    | cons d ds =>
      obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hSorted
      have hD := hBounds d (by simp)
      by_cases h : d = start
      · have hRest : ∀ n ∈ ds, n ≠ start := fun n hn => by have := hHead n hn; omega
        have hFilter : ds.filterMap (fun n => if n = start then some (f n) else none) = [] := by
          apply List.filterMap_eq_nil_iff.mpr
          intro n hn
          simp [hRest n hn]
        have hLower : ∀ n ∈ ds, start + 1 ≤ n ∧ n < start + 1 + count := by
          intro n hn
          have := hHead n hn
          have := hBounds n (by simp [hn])
          omega
        have hShift (k : ℕ) (hk : k ∈ List.range' (start + 1) count) :
            (d :: ds).filterMap (fun n => if n = k then some (f n) else none) =
              ds.filterMap (fun n => if n = k then some (f n) else none) := by
          obtain ⟨j, _, hj⟩ := List.mem_range'.mp hk
          have hNe : d ≠ k := by omega
          simp [hNe]
        rw [List.range'_succ, List.flatMap_cons, List.filterMap_cons, ite_eq_left h, hFilter]
        rw [List.flatMap_congr hShift, ih ds (start + 1) hTail hLower]
        rfl
      · have hLower : ∀ n ∈ d :: ds, start + 1 ≤ n ∧ n < start + 1 + count := by
          intro n hn
          have hBound := hBounds n hn
          rw [List.mem_cons] at hn
          rcases hn with rfl | hn
          · omega
          · have := hHead n hn
            omega
        have hFilter : (d :: ds).filterMap (fun n => if n = start then some (f n) else none) =
            [] := by
          apply List.filterMap_eq_nil_iff.mpr
          intro n hn
          have hNe : n ≠ start := by have := hLower n hn; omega
          simp [hNe]
        rw [List.range'_succ, List.flatMap_cons, hFilter, List.nil_append]
        exact ih (d :: ds) (start + 1) hSorted hLower

private theorem commitDepthsFrom_wordsAt (config : AdditiveFri.Config) (depth : ℕ)
    (moves : List Move) :
    commitDepthsFrom depth (wordMovesAt config depth ++ moves) =
      ((committedAfter config).filterMap fun n =>
        if n = depth then some (n, config.logInputLength - n) else none) ++
      commitDepthsFrom depth moves := by
  simp only [wordMovesAt]
  induction committedAfter config with
  | nil => rfl
  | cons n ns ih =>
    by_cases h : n = depth
    · subst n
      simp only [List.filterMap_cons, ite_true, List.cons_append, commitDepthsFrom, ih]
    · simp only [List.filterMap_cons, ite_eq_right h, ih]

private theorem commitDepthsFrom_range (config : AdditiveFri.Config) (start count : ℕ) :
    commitDepthsFrom start
        (((List.range' start count).flatMap
          (fun i => [Move.polynomial] ++ wordMovesAt config i ++ [Move.fieldChallenge])) ++
          wordMovesAt config (start + count) ++
          [Move.queryChallenge config.logLength config.queryCount]) =
      (List.range' start (count + 1)).flatMap (fun k =>
        (committedAfter config).filterMap (fun n =>
          if n = k then some (n, config.logInputLength - n) else none)) := by
  induction count generalizing start with
  | zero =>
    simp only [List.range'_zero, List.flatMap_nil, List.nil_append, Nat.add_zero]
    rw [commitDepthsFrom_wordsAt]
    simp [List.range', commitDepthsFrom]
  | succ count ih =>
    rw [List.range'_succ, List.flatMap_cons, List.range'_succ (n := count + 1), List.flatMap_cons]
    simp only [List.cons_append, List.nil_append, List.append_assoc, commitDepthsFrom]
    rw [commitDepthsFrom_wordsAt]
    simp only [commitDepthsFrom]
    rw [show start + (count + 1) = start + 1 + count by omega]
    rw [← List.append_assoc]
    exact congrArg (_ ++ ·) (ih (start + 1))

/-- A valid fold schedule sends one oracle at each successive partial sum of the fold arities,
starting at the lane fold's depth. -/
theorem schedule_commit_depths (config : AdditiveFri.Config) (hValid : config.isValid = true) :
    commitDepthsFrom 0 (schedule config) =
      (committedAfter config).map (fun n => (n, config.logInputLength - n)) := by
  have hAr := Bool.and_eq_true_iff.mp hValid
  have hPositive : ∀ n ∈ config.foldArities, 0 < n := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using hAr.1
  have hSum : config.foldArities.sum ≤ config.logDimension := by simpa using hAr.2
  change commitDepthsFrom 0
      (((List.range config.challengeCount).flatMap
          (fun i => [Move.polynomial] ++ wordMovesAt config i ++ [Move.fieldChallenge])) ++
        wordMovesAt config config.challengeCount ++
        [Move.queryChallenge config.logLength config.queryCount])
     = _
  rw [List.range_eq_range']
  have hScan := commitDepthsFrom_range config 0 config.challengeCount
  rw [Nat.zero_add] at hScan
  rw [hScan]
  refine flatten_filterMap_depths _ _ _ _ (scanl_add_pairwise _ _ hPositive) ?_
  intro depth hDepth
  have := scanl_add_bounds config.foldArities config.logBatchSize depth hDepth
  simp only [AdditiveFri.Config.challengeCount]
  omega

private theorem map_snd_commitDepthsFrom (moves : List Move) (depth : ℕ) :
    (commitDepthsFrom depth moves).map Prod.snd = moves.filterMap Move.wordLength := by
  induction moves generalizing depth with
  | nil => rfl
  | cons move moves ih =>
    cases move <;> simp [commitDepthsFrom, List.filterMap_cons, Move.wordLength, ih]

/-- Subtracting a running sum from `total` agrees with subtracting each step. -/
theorem map_sub_scanl_add (steps : List ℕ) (start total : ℕ) :
    (steps.scanl (· + ·) start).map (total - ·) =
      steps.scanl (· - ·) (total - start) := by
  induction steps generalizing start with
  | nil => simp
  | cons step steps ih =>
    rw [List.scanl_cons, List.map_cons, ih, List.scanl_cons, Nat.sub_sub]

/-- Before the query tuple, the scheduled words have the configured oracle lengths. -/
theorem preQuerySchedule_wordLengths (config : AdditiveFri.Config)
    (hValid : config.isValid = true) :
    (preQuerySchedule config).filterMap Move.wordLength = config.foldedLogLengths := by
  have hDepths := congrArg (List.map Prod.snd) (schedule_commit_depths config hValid)
  rw [map_snd_commitDepthsFrom, schedule_eq_preQuerySchedule] at hDepths
  simp only [List.filterMap_append, List.filterMap_cons, queryMove, Move.wordLength,
    List.filterMap_nil, List.append_nil, List.map_map] at hDepths
  change (preQuerySchedule config).filterMap Move.wordLength =
    (committedAfter config).map (config.logInputLength - ·) at hDepths
  rw [hDepths, committedAfter, map_sub_scanl_add, AdditiveFri.Config.foldedLogLengths]
  simp [AdditiveFri.Config.logInputLength]

end Binius.Binius64.LiftedMultiOpening.Suffix
