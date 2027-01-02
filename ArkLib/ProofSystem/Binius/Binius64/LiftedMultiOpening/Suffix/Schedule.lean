/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Interactive.Oracle.ProtocolSpec
public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri
public import ArkLib.ProofSystem.Binius.Binius64.CompressedSumcheck

/-!
# Binius64 opening schedule

Each sumcheck polynomial precedes the field challenge for its round. Oracle words are sent
at the configured folding depths. The last challenge samples all query indices at once.

## Main definitions

* `Word`
* `Move`
* `committedAfter`
* `wordMovesAt`
* `Move.isPolynomial`

## Main statements

* `schedule_eq_preQuerySchedule`
* `wordMovesAt_is_word`
* `not_query_in_preQuerySchedule`
* `schedule_counts`
* `preQuerySchedule_fieldCount`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.LiftedMultiOpening.Suffix

open Interactive

/-- A word that is accessible by point queries. -/
abbrev Word (F : Type) (logLength : ℕ) := Fin (2 ^ logLength) → F

/-- One move of the single-oracle opening. -/
inductive Move where
  /-- The prover sends a compressed sumcheck polynomial. -/
  | polynomial
  /-- The prover sends a folded oracle word of the specified log length. -/
  | word (logLength : ℕ)
  /-- The verifier draws a field challenge shared by sumcheck and FRI. -/
  | fieldChallenge
  /-- The verifier draws the tuple of indices in the first Reed–Solomon domain. -/
  | queryChallenge (logLength count : ℕ)
  deriving DecidableEq, Repr

/-- The challenge counts at which the prover sends folded oracles, including the terminal word. -/
def committedAfter (config : AdditiveFri.Config) : List ℕ :=
  config.foldArities.scanl (· + ·) config.logBatchSize

/-- The prover's oracle moves after it has received the given number of field challenges. -/
def wordMovesAt (config : AdditiveFri.Config) (count : ℕ) : List Move :=
  (committedAfter config).filterMap fun i =>
    if i = count then some (Move.word (config.logInputLength - count)) else none

/-- Test whether a move sends a compressed sumcheck polynomial. -/
def Move.isPolynomial : Move → Bool
  | .polynomial => true
  | _ => false

/-- Test whether the move samples the field challenge used for sumcheck and folding. -/
def Move.isFieldChallenge : Move → Bool
  | .fieldChallenge => true
  | _ => false

/-- Count the query indices sampled by a move. -/
def Move.queryCount : Move → ℕ
  | .queryChallenge _ count => count
  | _ => 0

/-- The log length of an oracle word if the move sends one. -/
def Move.wordLength : Move → Option ℕ
  | .word n => some n
  | _ => none

/-- The last move samples the tuple of query indices. -/
abbrev queryMove (config : AdditiveFri.Config) : Move :=
  .queryChallenge config.logLength config.queryCount

/-- The moves preceding the query tuple. -/
def preQuerySchedule (config : AdditiveFri.Config) : List Move :=
  ((List.range config.challengeCount).flatMap
    (fun i => [.polynomial] ++ wordMovesAt config i ++ [.fieldChallenge])) ++
      wordMovesAt config config.challengeCount

/-- The full schedule appends the query tuple to the preceding moves. -/
def schedule (config : AdditiveFri.Config) : List Move :=
  preQuerySchedule config ++ [queryMove config]

/-- The full schedule appends the query tuple to the preceding moves. -/
theorem schedule_eq_preQuerySchedule (config : AdditiveFri.Config) :
    schedule config = preQuerySchedule config ++ [queryMove config] :=
  rfl

/-- Interpret a fixed schedule as an oracle protocol. -/
def protocolSpecOf (F : Type) : List Move → OracleProtocolSpec
  | [] => .done
  | .polynomial :: moves => .message (CompressedSumcheck.RoundMessage F) fun _ =>
    protocolSpecOf F moves
  | .word n :: moves => .oracle (Word F n) inferInstance (protocolSpecOf F moves)
  | .fieldChallenge :: moves => .challenge F (protocolSpecOf F moves)
  | .queryChallenge n count :: moves =>
    .challenge (Fin count → Fin (2 ^ n)) (protocolSpecOf F moves)

/-- The opening protocol for a configuration. The input word is supplied as an input oracle. -/
def protocolSpec (F : Type) (config : AdditiveFri.Config) : OracleProtocolSpec :=
  protocolSpecOf F (schedule config)

/-- A query tuple has one independent index per repetition. -/
abbrev QueryTuple (config : AdditiveFri.Config) :=
  Fin config.queryCount → Fin (2 ^ config.logLength)

/-- Each commitment at a field depth sends a word of a prescribed log length. -/
theorem wordMovesAt_is_word (config : AdditiveFri.Config) (i : ℕ) :
    ∀ move ∈ wordMovesAt config i, ∃ d, move = Move.word d := by
  intro move h
  simp only [wordMovesAt, List.mem_filterMap] at h
  obtain ⟨j, _, hj⟩ := h
  split at hj
  · exact ⟨_, (Option.some.inj hj).symm⟩
  · contradiction

private theorem not_query_in_wordMovesAt (config : AdditiveFri.Config) (i n q : ℕ) :
    .queryChallenge n q ∉ wordMovesAt config i := by
  intro h
  obtain ⟨_, hWord⟩ := wordMovesAt_is_word config i _ h
  cases hWord

/-- The final query tuple is the only query challenge. -/
theorem not_query_in_preQuerySchedule (config : AdditiveFri.Config) (n q : ℕ) :
    .queryChallenge n q ∉ preQuerySchedule config := by
  simp [preQuerySchedule, List.mem_flatMap, not_query_in_wordMovesAt]

private theorem count_word_moves (config : AdditiveFri.Config) (i : ℕ) :
    (wordMovesAt config i).countP Move.isPolynomial = 0 ∧
    (wordMovesAt config i).countP Move.isFieldChallenge = 0 ∧
    ((wordMovesAt config i).map Move.queryCount).sum = 0 := by
  suffices ∀ (moves : List Move), (∀ move ∈ moves, ∃ d, move = Move.word d) →
      moves.countP Move.isPolynomial = 0 ∧ moves.countP Move.isFieldChallenge = 0 ∧
        (moves.map Move.queryCount).sum = 0 from this _ (wordMovesAt_is_word config i)
  intro moves
  induction moves with
  | nil => simp
  | cons move moves ih =>
    intro hw
    obtain ⟨d, rfl⟩ := hw move (by simp)
    obtain ⟨hr, hc, hq⟩ := ih (fun m hm => hw m (by simp [hm]))
    simp [Move.isPolynomial, Move.isFieldChallenge, Move.queryCount, hr, hc, hq]

/-- The configured field challenges and query repetitions determine the move counts. -/
theorem schedule_counts (config : AdditiveFri.Config) :
    (schedule config).countP Move.isPolynomial = config.challengeCount ∧
    (schedule config).countP Move.isFieldChallenge = config.challengeCount ∧
    ((schedule config).map Move.queryCount).sum = config.queryCount := by
  let chunk := fun i => [Move.polynomial] ++ wordMovesAt config i ++ [Move.fieldChallenge]
  have hchunk (i : ℕ) : (chunk i).countP Move.isPolynomial = 1 ∧
      (chunk i).countP Move.isFieldChallenge = 1 ∧ ((chunk i).map Move.queryCount).sum = 0 := by
    obtain ⟨wr, wc, wq⟩ := count_word_moves config i
    refine ⟨?_, ?_, ?_⟩
    · change ([Move.polynomial] ++ wordMovesAt config i ++ [Move.fieldChallenge]).countP
        Move.isPolynomial = _
      simp only [List.countP_append, wr]
      decide
    · change ([Move.polynomial] ++ wordMovesAt config i ++ [Move.fieldChallenge]).countP
        Move.isFieldChallenge = _
      simp only [List.countP_append, wc]
      decide
    · change (([Move.polynomial] ++ wordMovesAt config i ++ [Move.fieldChallenge]).map
        Move.queryCount).sum = _
      simp only [List.map_append, List.sum_append, wq]
      decide
  have hc (is : List ℕ) :
      (is.flatMap chunk).countP Move.isPolynomial = is.length ∧
      (is.flatMap chunk).countP Move.isFieldChallenge = is.length ∧
      ((is.flatMap chunk).map Move.queryCount).sum = 0 := by
    induction is with
    | nil => simp
    | cons i is ih =>
      obtain ⟨hr, hc, hq⟩ := ih
      obtain ⟨cr, cc, cq⟩ := hchunk i
      simp only [List.flatMap_cons, List.countP_append, List.map_append, List.sum_append,
        List.length_cons, cr, cc, cq, hr, hc, hq, Nat.add_comm, Nat.add_zero, and_self]
  let moves := (List.range config.challengeCount).flatMap chunk ++
    wordMovesAt config config.challengeCount ++
    [queryMove config]
  change moves.countP Move.isPolynomial = _ ∧ moves.countP Move.isFieldChallenge = _ ∧
    (moves.map Move.queryCount).sum = _
  obtain ⟨hr, hc, hq⟩ := hc (List.range config.challengeCount)
  obtain ⟨wr, wc, wq⟩ := count_word_moves config config.challengeCount
  dsimp only [moves]
  simp only [List.countP_append, List.map_append, List.sum_append, hr, hc, hq, wr, wc, wq,
    List.length_range, List.countP_cons, Move.isPolynomial, Move.isFieldChallenge, Move.queryCount,
    queryMove, List.map_singleton, List.countP_nil, List.sum_singleton, Bool.false_eq_true,
    ite_false, Nat.add_zero, Nat.zero_add, and_self]

/-! ### Pre-query schedule counts and structure -/
/-- The verifier draws the configured number of field challenges before the query tuple. -/
theorem preQuerySchedule_fieldCount (config : AdditiveFri.Config) :
    (preQuerySchedule config).countP Move.isFieldChallenge = config.challengeCount := by
  have h := (schedule_counts config).2.1
  rw [schedule_eq_preQuerySchedule, List.countP_append] at h
  simpa [queryMove, Move.isFieldChallenge] using h

/-- The public messages and challenges used by the final decision. -/
structure ViewData (F : Type) where
  rounds : List (CompressedSumcheck.RoundMessage F)
  challenges : List F
  queries : List ℕ

/-- Collect public messages and challenges from the view, in their original order. -/
def viewData {F : Type} : (moves : List Move) → ViewTranscript (protocolSpecOf F moves) → ViewData F
  | [], _ => ⟨[], [], []⟩
  | .polynomial :: moves, ⟨msg, view⟩ =>
    let rest := viewData moves view
    { rest with rounds := msg :: rest.rounds }
  | .word _ :: moves, ⟨_, view⟩ => viewData moves view
  | .fieldChallenge :: moves, ⟨challenge, view⟩ =>
    let rest := viewData moves view
    { rest with challenges := challenge :: rest.challenges }
  | .queryChallenge _ _ :: moves, ⟨queries, view⟩ =>
    let rest := viewData moves view
    { rest with queries := (List.ofFn fun i => (queries i).val) ++ rest.queries }

/-- The view records the messages and challenges specified by the move sequence. -/
theorem viewData_lengths {F : Type} :
    ∀ (moves : List Move) (view : ViewTranscript (protocolSpecOf F moves)),
      (viewData moves view).rounds.length = moves.countP Move.isPolynomial ∧
      (viewData moves view).challenges.length = moves.countP Move.isFieldChallenge ∧
      (viewData moves view).queries.length = (moves.map Move.queryCount).sum := by
  intro moves
  induction moves with
  | nil =>
    intro view
    simp [viewData]
  | cons move moves ih =>
    intro view
    cases move
    all_goals
      obtain ⟨entry, tail⟩ := view
      rcases ih tail with ⟨hr, hc, hq⟩
      simp [viewData, List.countP_cons, Move.isPolynomial, Move.isFieldChallenge,
        Move.queryCount, hr, hc, hq]

/-- The actual schedule sends one round polynomial per field challenge and exactly the configured
number of query indices, irrespective of the prover messages. -/
theorem schedule_view_lengths {F : Type} (config : AdditiveFri.Config)
    (view : ViewTranscript (protocolSpec F config)) :
    (viewData (schedule config) view).rounds.length = config.challengeCount ∧
    (viewData (schedule config) view).challenges.length = config.challengeCount ∧
    (viewData (schedule config) view).queries.length = config.queryCount := by
  obtain ⟨rar, rac, raq⟩ := viewData_lengths (schedule config) view
  obtain ⟨scR, scC, scQ⟩ := schedule_counts config
  exact ⟨rar.trans scR, rac.trans scC, raq.trans scQ⟩

/-- Every query in a view stays below the largest permitted query domain. -/
theorem viewData_query_bounds {F : Type} (bound : ℕ) :
    ∀ (moves : List Move) (view : ViewTranscript (protocolSpecOf F moves)),
      (∀ n c, Move.queryChallenge n c ∈ moves → n ≤ bound) →
        ∀ q ∈ (viewData moves view).queries, q < 2 ^ bound := by
  intro moves
  induction moves with
  | nil => simp [viewData]
  | cons move moves ih =>
    intro view h q hq
    have ht : ∀ n c, Move.queryChallenge n c ∈ moves → n ≤ bound :=
      fun n c hmem => h n c (List.mem_cons_of_mem _ hmem)
    cases move with
    | polynomial =>
      obtain ⟨_, tail⟩ := view
      exact ih tail ht q hq
    | word n =>
      obtain ⟨_, tail⟩ := view
      exact ih tail ht q hq
    | fieldChallenge =>
      obtain ⟨_, tail⟩ := view
      exact ih tail ht q hq
    | queryChallenge n count =>
      obtain ⟨indices, tail⟩ := view
      change q ∈ (List.ofFn (fun i => (indices i).val)) ++ (viewData moves tail).queries at hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
        exact (indices j).isLt.trans_le (Nat.pow_le_pow_right (by decide) (h n count (by simp)))
      · exact ih tail ht q hq

/-- Every query in the verifier's view is an index in the initial evaluation domain. -/
theorem schedule_view_query_bounds {F : Type} (config : AdditiveFri.Config)
    (view : ViewTranscript (protocolSpec F config)) :
    ∀ q ∈ (viewData (schedule config) view).queries, q < 2 ^ config.logLength := by
  apply viewData_query_bounds
  intro n c h
  rw [schedule_eq_preQuerySchedule, List.mem_append, List.mem_singleton] at h
  rcases h with h | h
  · exact (not_query_in_preQuerySchedule config n c h).elim
  · cases h
    exact le_rfl

/-- The prover's oracle words in transcript order, as arrays of their symbols. -/
def committedWords {F : Type} : (moves : List Move) →
    OracleTranscript (protocolSpecOf F moves) → List (Array F)
  | [], _ => []
  | .polynomial :: moves, ⟨_, tr⟩ => committedWords moves tr
  | .fieldChallenge :: moves, ⟨_, tr⟩ => committedWords moves tr
  | .queryChallenge _ _ :: moves, ⟨_, tr⟩ => committedWords moves tr
  | .word _ :: moves, ⟨word, tr⟩ => Array.ofFn word :: committedWords moves tr

/-- The transcript's word arrays have the lengths specified by the oracle moves. -/
theorem committedWords_sizes {F : Type} (moves : List Move)
    (tr : OracleTranscript (protocolSpecOf F moves)) :
    (committedWords moves tr).map Array.size =
      (moves.filterMap Move.wordLength).map (2 ^ ·) := by
  induction moves with
  | nil => rfl
  | cons move moves ih =>
    cases move <;> rcases tr with ⟨message, tr⟩ <;>
      simp [committedWords, List.filterMap_cons, Move.wordLength, ih tr]

/-- Immediately before every round polynomial, equally many polynomials and field challenges
precede it. Oracle words and the final query tuple affect neither count. -/
def Balanced : List Move → ℕ → ℕ → Prop
  | [], _, _ => True
  | .polynomial :: moves, r, c => r = c ∧ Balanced moves (r + 1) c
  | .fieldChallenge :: moves, r, c => Balanced moves r (c + 1)
  | .word _ :: moves, r, c | .queryChallenge _ _ :: moves, r, c => Balanced moves r c

/-- Removing the same initial offset from both counters preserves balance. -/
theorem balanced_add_iff (moves : List Move) (r c offset : ℕ) :
    Balanced moves (r + offset) (c + offset) ↔ Balanced moves r c := by
  induction moves generalizing r c with
  | nil => rfl
  | cons move moves ih =>
    cases move with
    | polynomial =>
      change (r + offset = c + offset ∧ Balanced moves (r + offset + 1) (c + offset)) ↔
        (r = c ∧ Balanced moves (r + 1) c)
      rw [Nat.add_right_comm r offset 1, ih]
      simp
    | fieldChallenge =>
      change Balanced moves (r + offset) (c + offset + 1) ↔ Balanced moves r (c + 1)
      rw [Nat.add_right_comm c offset 1, ih]
    | word _ | queryChallenge _ _ => exact ih r c

private theorem balanced_words_append (words moves : List Move) (r c : ℕ)
    (hw : ∀ move ∈ words, ∃ d, move = Move.word d) :
    Balanced (words ++ moves) r c ↔ Balanced moves r c := by
  induction words with
  | nil => rfl
  | cons move words ih =>
    obtain ⟨d, rfl⟩ := hw move (by simp)
    exact ih (fun m hm => hw m (by simp [hm]))

/-- The shared sumcheck/FRI schedule starts with both counters at zero. -/
theorem schedule_balanced (config : AdditiveFri.Config) : Balanced (schedule config) 0 0 := by
  let chunk := fun i => [Move.polynomial] ++ wordMovesAt config i ++ [Move.fieldChallenge]
  have prepend (indices tail : List _) (r : ℕ) (h : Balanced tail (r + indices.length)
      (r + indices.length)) : Balanced (indices.flatMap chunk ++ tail) r r := by
    induction indices generalizing r with
    | nil => exact h
    | cons i indices ih =>
      rw [List.flatMap_cons]
      change Balanced (([Move.polynomial] ++ wordMovesAt config i ++ [Move.fieldChallenge]) ++
        indices.flatMap chunk ++ tail) r r
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      change r = r ∧ Balanced (wordMovesAt config i ++
        Move.fieldChallenge :: (indices.flatMap chunk ++ tail)) (r + 1) r
      refine ⟨rfl, (balanced_words_append _ _ _ _ (wordMovesAt_is_word config i)).mpr ?_⟩
      change Balanced (indices.flatMap chunk ++ tail) (r + 1) (r + 1)
      apply ih
      have ha : (r + 1) + indices.length = r + (i :: indices).length := by simp; omega
      simpa only [ha] using h
  change Balanced ((List.range config.challengeCount).flatMap chunk ++
    wordMovesAt config config.challengeCount ++
    [Move.queryChallenge config.logLength config.queryCount])
    0 0
  rw [List.append_assoc]
  apply prepend
  apply (balanced_words_append _ _ _ _ (wordMovesAt_is_word config config.challengeCount)).mpr
  trivial

end Binius.Binius64.LiftedMultiOpening.Suffix
