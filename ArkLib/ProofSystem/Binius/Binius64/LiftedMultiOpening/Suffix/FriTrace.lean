/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Suffix.CommitDepths
public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Suffix.KnowledgeTree
import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri.Correctness

/-!
# The committed FRI words at the query challenge

A reachable prefix has one word of the prescribed length at each scheduled FRI
level, even when the prover is dishonest. The query reader addresses these words
in their commitment order, and the verifier's full terminal read returns the last
word already fixed before the query tuple.

## Main definitions

* `SuffixPrefix.wordArrays`

## Main statements

* `SuffixPrefix.Reachable.foldedWordsMatch`
* `SuffixPrefix.reader_zero`
* `SuffixPrefix.reader_succ`
* `SuffixPrefix.Reachable.wordArrays_size`
* `SuffixPrefix.Reachable.words_size_le`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.LiftedMultiOpening.Suffix

variable {F : Type} {config : AdditiveFri.Config}

/-- The committed words in order, with their symbols in the verifier's index order. -/
def SuffixPrefix.wordArrays (p : SuffixPrefix F) : Array (Array F) :=
  p.words.map (fun word => Array.ofFn word.2)

private theorem SuffixPrefix.Reachable.wordLengths_append {moves : List Move} {p : SuffixPrefix F}
    (h : Reachable F config moves p) (hValid : config.isValid = true) :
    p.words.toList.map Sigma.fst ++ moves.filterMap Move.wordLength = config.foldedLogLengths := by
  induction h with
  | root => simpa [SuffixPrefix.empty] using preQuerySchedule_wordLengths config hValid
  | @step p move rest hp value ih =>
    cases move with
    | word n =>
      simpa [SuffixPrefix.push, List.map_append, List.append_assoc, List.filterMap_cons,
        Move.wordLength] using ih
    | polynomial => simpa [SuffixPrefix.push, List.filterMap_cons, Move.wordLength] using ih
    | fieldChallenge => simpa [SuffixPrefix.push, List.filterMap_cons, Move.wordLength] using ih
    | queryChallenge => simpa [SuffixPrefix.push, List.filterMap_cons, Move.wordLength] using ih

/-- At the query draw, the committed arrays have the lengths required at every FRI level. -/
theorem SuffixPrefix.Reachable.foldedWordsMatch {p : SuffixPrefix F}
    (h : Reachable F config [] p) (hValid : config.isValid = true) :
    config.foldedWordsMatch p.wordArrays = true := by
  have hLengths : p.words.toList.map Sigma.fst = config.foldedLogLengths := by
    simpa using h.wordLengths_append hValid
  apply beq_iff_eq.mpr
  apply Array.toList_inj.mp
  change (p.wordArrays.map Array.size).toList =
    (config.foldedLogLengths.map (2 ^ ·)).toArray.toList
  simp only [SuffixPrefix.wordArrays, Array.toList_map, List.map_map]
  rw [← hLengths, List.map_map]
  apply List.map_congr_left
  intro word _
  exact Array.size_ofFn

/-- Oracle round zero is a read of the input word. -/
theorem SuffixPrefix.reader_zero (p : SuffixPrefix F) (input : Word F config.logInputLength)
    (index : ℕ) :
    p.reader input 0 index = (Array.ofFn input)[index]? :=
  rfl

/-- Oracle round `round + 1` reads the `round`-th committed word, if present. -/
theorem SuffixPrefix.reader_succ (p : SuffixPrefix F) (input : Word F config.logInputLength)
    (round index : ℕ) :
    p.reader input (round + 1) index = (p.wordArrays[round]?).bind (fun word => word[index]?) := by
  unfold SuffixPrefix.reader SuffixPrefix.wordArrays
  simp only [List.getElem?_cons_succ, List.getElem?_map, Array.getElem?_toList, Array.getElem?_map]

private theorem foldl_add_eq_add_sum (steps : List ℕ) (start : ℕ) :
    steps.foldl (· + ·) start = start + steps.sum := by
  induction steps generalizing start with
  | nil => simp
  | cons step steps ih => simp [ih, Nat.add_assoc]

private theorem foldedLogLengths_getElem? (config : AdditiveFri.Config) (i : ℕ)
    (hi : i ≤ config.foldArities.length) :
    config.foldedLogLengths[i]? = some (config.logLength - (config.foldArities.take i).sum) := by
  have hScan : config.foldedLogLengths =
      (config.foldArities.scanl (· + ·) 0).map (config.logLength - ·) := by
    simpa [AdditiveFri.Config.foldedLogLengths] using
      (map_sub_scanl_add config.foldArities 0 config.logLength).symm
  rw [hScan, List.getElem?_map, List.getElem?_scanl, ite_eq_left hi, Option.map_some,
    foldl_add_eq_add_sum, Nat.zero_add]

/-- There is one committed word for the lane fold and one for each scheduled RS fold. -/
theorem SuffixPrefix.Reachable.wordArrays_size {p : SuffixPrefix F} (h : Reachable F config [] p)
    (hValid : config.isValid = true) : p.wordArrays.size = config.foldArities.length + 1 := by
  simpa [List.size_toArray] using congrArg Array.size (beq_iff_eq.mp (h.foldedWordsMatch hValid))

/-- Any reachable prefix has at most the scheduled number of word commitments. -/
theorem SuffixPrefix.Reachable.words_size_le {moves : List Move} {p : SuffixPrefix F}
    (h : Reachable F config moves p) (hValid : config.isValid = true) :
    p.words.size ≤ config.foldArities.length + 1 := by
  have hCount := congrArg List.length (h.wordLengths_append hValid)
  simp only [List.length_append, List.length_map, Array.length_toList,
    AdditiveFri.Config.length_foldedLogLengths] at hCount
  omega

/-- A word already sent at position `i` has the log length after the first `i` RS folds. -/
theorem SuffixPrefix.Reachable.wordLogLength_at {moves : List Move} {p : SuffixPrefix F}
    (h : Reachable F config moves p) (hValid : config.isValid = true) (i : Fin p.words.size) :
    p.words[i.val].1 = config.logLength - (config.foldArities.take i.val).sum := by
  have hCount := h.words_size_le hValid
  have hi : i.val ≤ config.foldArities.length := by have := i.isLt; omega
  have hAt := congrArg (fun sizes : List ℕ => sizes[i.val]?) (h.wordLengths_append hValid)
  have hiMap : i.val < (p.words.toList.map Sigma.fst).length := by simp
  rw [List.getElem?_append_left hiMap] at hAt
  simpa [getElem?_pos p.words i.val i.isLt, foldedLogLengths_getElem? config i.val hi]
    using hAt

/-- At commitment index `i`, the array has one symbol per domain point after `i` RS folds. -/
theorem SuffixPrefix.Reachable.wordArray_size_at {p : SuffixPrefix F}
    (h : Reachable F config [] p) (hValid : config.isValid = true)
    (i : ℕ) (hi : i ≤ config.foldArities.length) :
    ∃ word, p.wordArrays[i]? = some word ∧
      word.size = 2 ^ (config.logLength - (config.foldArities.take i).sum) := by
  have hShape := beq_iff_eq.mp (h.foldedWordsMatch hValid)
  have hBound : i < p.wordArrays.size := by rw [h.wordArrays_size hValid]; omega
  let word := p.wordArrays[i]'hBound
  have hGet : p.wordArrays[i]? = some word := getElem?_pos p.wordArrays i hBound
  refine ⟨word, hGet, ?_⟩
  have hIndex := congrArg (fun sizes : Array ℕ => sizes[i]?) hShape
  simpa [hGet, foldedLogLengths_getElem? config i hi] using hIndex

/-- At a scheduled commitment, the verifier reads the array of the prescribed size. -/
theorem SuffixPrefix.Reachable.word_at {p : SuffixPrefix F} (h : Reachable F config [] p)
    (hValid : config.isValid = true) (input : Word F config.logInputLength)
    (i : ℕ) (hi : i ≤ config.foldArities.length) :
    ∃ word, p.wordArrays[i]? = some word ∧
      word.size = 2 ^ (config.logLength - (config.foldArities.take i).sum) ∧
      ∀ j, p.reader input (i + 1) j = word[j]? := by
  obtain ⟨word, hGet, hSize⟩ := h.wordArray_size_at hValid i hi
  refine ⟨word, hGet, hSize, fun j => ?_⟩
  rw [SuffixPrefix.reader_succ, hGet]
  rfl

/-- The full terminal read returns the last committed word, whose symbols and length
are already fixed before the query tuple. -/
theorem SuffixPrefix.Reachable.read_terminal [CommRing F] {p : SuffixPrefix F}
    (h : Reachable F config [] p) (hValid : config.isValid = true)
    (input : Word F config.logInputLength) :
    ∃ terminal, p.wordArrays.back? = some terminal ∧
      terminal.size = 2 ^ config.logTerminalLength ∧
      AdditiveFri.readBlockM (m := Id) (p.reader input) (config.foldArities.length + 1) 0
        (2 ^ config.logTerminalLength) = pure terminal := by
  obtain ⟨terminal, hTerminal, hTerminalSize, hRead⟩ :=
    h.word_at hValid input config.foldArities.length le_rfl
  have hLast : p.wordArrays.back? = some terminal := by
    rw [Array.back?_eq_getElem?, h.wordArrays_size hValid]
    simpa using hTerminal
  have hSize : terminal.size = 2 ^ config.logTerminalLength := by
    simpa [AdditiveFri.Config.logTerminalLength] using hTerminalSize
  refine ⟨terminal, hLast, hSize, ?_⟩
  rw [AdditiveFri.read_blockM_eq_extract _ _ _ _ terminal (by simp [hSize])]
  · rw [Nat.zero_add, ← hSize, Array.extract_size]
  · exact hRead

/-- After collecting the scheduled prefix the oracle-verifier decision can be expressed with the
already committed terminal array and the sampled query tuple. -/
theorem SuffixPrefix.Reachable.verify_eq_verifyWithFri [CommRing F] [DecidableEq F]
    {p : SuffixPrefix F} (h : Reachable F config [] p) (hValid : config.isValid = true)
    (twiddle : ℕ → ℕ → F) (stmt : Opening.Statement F config.challengeCount)
    (input : Word F config.logInputLength) (qs : QueryTuple config) (terminal : Array F)
    (hTerminal : p.wordArrays.back? = some terminal) :
    p.verify twiddle stmt input qs =
      (Opening.verifyWithFri (m := Id) stmt.target
        (fun cs => stmt.evaluateMultiplier fun i => cs[i.val]?.getD 0)
        p.rounds p.challenges fun _ =>
          AdditiveFri.verifyQueries config twiddle (p.reader input) terminal p.challenges
            (Array.ofFn fun j => (qs j).val)).run := by
  obtain ⟨last, hLast, _, hRead⟩ := h.read_terminal hValid input
  have hEq := Option.some.inj (hLast.symm.trans hTerminal)
  subst last
  unfold SuffixPrefix.verify Opening.verifyQueries Opening.verifyQueriesM
  simp only [hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hRead]
  rfl

end Binius.Binius64.LiftedMultiOpening.Suffix
