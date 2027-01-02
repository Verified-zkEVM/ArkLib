/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri.IndexedFold

/-!
# Composition of scheduled FRI folds

Folding across consecutive challenge blocks gives the same word as folding once
across their combined challenge interval. This identifies the fully folded word
after checking the terminal oracle, independently of where the preceding oracles
were sent.

## Main statements

* `foldWord_extract_append`
* `foldTrace_terminal`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.AdditiveFri

variable {F : Type} [CommRing F]

private theorem foldAt_congr (twiddle : Nat → Nat → F) (depth : Nat)
    (left right first second : Nat → F) (steps : Nat) (hSteps : steps ≤ depth)
    (hWord : ∀ j < 2 ^ depth, left j = right j)
    (hChallenges : ∀ j < steps, first j = second j)
    (i : Nat) (hi : i < 2 ^ (depth - steps)) :
    foldAt twiddle depth left first steps i = foldAt twiddle depth right second steps i := by
  induction steps generalizing i with
  | zero => exact hWord i (by simpa using hi)
  | succ s ih =>
    have hPow : 2 ^ (depth - s) = 2 ^ (depth - (s + 1)) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    have hEven : 2 * i < 2 ^ (depth - s) := by rw [hPow]; omega
    have hOdd : 2 * i + 1 < 2 ^ (depth - s) := by rw [hPow]; omega
    conv_lhs => unfold foldAt
    conv_rhs => unfold foldAt
    dsimp only
    rw [hChallenges s (by omega),
      ih (by omega) (fun j hj => hChallenges j (by omega)) _ hEven,
      ih (by omega) (fun j hj => hChallenges j (by omega)) _ hOdd]

private theorem foldAt_add_steps (twiddle : Nat → Nat → F) (depth : Nat)
    (word challenge : Nat → F) (first rest i : Nat) :
    foldAt twiddle depth word challenge (first + rest) i =
      foldAt twiddle (depth - first) (foldAt twiddle depth word challenge first)
        (fun j => challenge (first + j)) rest i := by
  induction rest generalizing i with
  | zero => simp [foldAt]
  | succ n ih =>
    rw [Nat.add_succ]
    conv_lhs => unfold foldAt
    conv_rhs => unfold foldAt
    dsimp only
    rw [ih, ih, Nat.sub_sub, Nat.add_assoc]

private theorem getD_extract_of_lt (challenges : Array F) {start stop j : Nat}
    (hStop : stop ≤ challenges.size) (hj : j < stop - start) :
    (challenges.extract start stop).getD j 0 = challenges.getD (start + j) 0 := by
  have hRead : start + j < challenges.size := by omega
  simp [Array.getD_eq_getD_getElem?, Nat.min_eq_left hStop, hj, hRead]

/-- Two consecutive executable folds agree with the fold across their combined
challenge interval. The intervals stay within the challenge array and the word's log length. -/
theorem foldWord_extract_append (twiddle : Nat → Nat → F) (depth : Nat)
    (word challenges : Array F) (start middle stop : Nat)
    (hStart : start ≤ middle) (hMiddle : middle ≤ stop) (hStop : stop ≤ challenges.size)
    (hBudget : stop - start ≤ depth) :
    foldWord twiddle (depth - (middle - start))
        (foldWord twiddle depth word (challenges.extract start middle))
        (challenges.extract middle stop) =
      foldWord twiddle depth word (challenges.extract start stop) := by
  let initial := challenges.extract start middle
  let suffix := challenges.extract middle stop
  let whole := challenges.extract start stop
  have hp : initial.size = middle - start := Array.size_extract_of_le (by omega)
  have hs : suffix.size = stop - middle := Array.size_extract_of_le hStop
  have hw : whole.size = stop - start := Array.size_extract_of_le hStop
  have hSum : whole.size = initial.size + suffix.size := by omega
  have hDepth : whole.size ≤ depth := by omega
  have hPrefixDepth : initial.size ≤ depth := by omega
  have hSuffixDepth : suffix.size ≤ depth - initial.size := by omega
  let folded := foldWord twiddle depth word initial
  let challenge : Nat → F := fun i => whole.getD i 0
  have hBefore (i : Nat) (hi : i < initial.size) : initial.getD i 0 = challenge i := by
    rw [show initial.getD i 0 = challenges.getD (start + i) 0 from
      getD_extract_of_lt challenges (by omega) (by omega)]
    exact (getD_extract_of_lt challenges hStop (by omega)).symm
  have hAfter (i : Nat) (hi : i < suffix.size) :
      suffix.getD i 0 = challenge (initial.size + i) := by
    rw [show suffix.getD i 0 = challenges.getD (middle + i) 0 from
      getD_extract_of_lt challenges hStop (by omega)]
    change challenges.getD (middle + i) 0 = whole.getD (initial.size + i) 0
    rw [show whole.getD (initial.size + i) 0 =
      challenges.getD (start + (initial.size + i)) 0 from
        getD_extract_of_lt challenges hStop (by omega)]
    congr 1
    omega
  change foldWord twiddle (depth - (middle - start)) folded suffix =
    foldWord twiddle depth word whole
  rw [← hp]
  have hFold (i : Nat) (hi : i < 2 ^ (depth - initial.size)) :
      folded.getD i 0 =
        foldAt twiddle depth (fun j => word.getD j 0) challenge initial.size i := by
    rw [getD_foldWord_eq_foldAt _ _ _ _ _ hi]
    exact foldAt_congr twiddle depth _ _ _ _ initial.size hPrefixDepth (fun _ _ => rfl)
      hBefore i hi
  apply Array.ext
  · simp [hSum, Nat.sub_sub]
  · intro i hi hj
    simp only [size_foldWord] at hi hj
    have hIndex (output : Array F) (h : i < output.size) : output.getD i 0 = output[i] := by
      simp [Array.getD_eq_getD_getElem?, getElem?_pos output i h]
    rw [← hIndex _ (by simpa only [size_foldWord] using hi),
      ← hIndex _ (by simpa only [size_foldWord] using hj),
      getD_foldWord_eq_foldAt _ _ _ _ _ hi,
      getD_foldWord_eq_foldAt _ _ _ _ _ hj]
    have hSecond := foldAt_congr twiddle (depth - initial.size)
      (fun j => folded.getD j 0)
      (foldAt twiddle depth (fun j => word.getD j 0) challenge initial.size)
      (fun j => suffix.getD j 0) (fun j => challenge (initial.size + j))
      suffix.size hSuffixDepth hFold hAfter i hi
    rw [hSecond, ← foldAt_add_steps]
    exact congrArg (fun n => foldAt twiddle depth (fun j => word.getD j 0) challenge n i)
      hSum.symm

/-- Folding the last word of a scheduled trace with the remaining challenges gives the
same word as folding its starting word over the entire challenge interval. -/
theorem foldTrace_terminal (twiddle : Nat → Nat → F) (challenges : Array F)
    (arities : List Nat) (start stop depth : Nat) (word : Array F)
    (hSchedule : start + arities.sum ≤ stop) (hStop : stop ≤ challenges.size)
    (hBudget : stop - start ≤ depth) :
    ((foldTrace twiddle challenges arities start depth word).getLast?).map
        (fun terminal => foldWord twiddle (depth - arities.sum) terminal
          (challenges.extract (start + arities.sum) stop)) =
      some (foldWord twiddle depth word (challenges.extract start stop)) := by
  induction arities generalizing start depth word with
  | nil => simp [foldTrace]
  | cons arity arities ih =>
    let next := foldWord twiddle depth word (challenges.extract start (start + arity))
    have hNext :
        foldTrace twiddle challenges arities (start + arity) (depth - arity) next ≠ [] := by
      cases arities <;> simp [foldTrace]
    rw [foldTrace, List.getLast?_cons_of_ne_nil hNext]
    simp only [List.sum_cons] at hSchedule ⊢
    rw [← Nat.add_assoc start arity arities.sum, ← Nat.sub_sub]
    rw [ih (start + arity) (depth - arity) next (by omega) (by omega)]
    have hWidth : start + arity - start = arity := by omega
    exact congrArg some (by
      simpa only [hWidth] using foldWord_extract_append twiddle depth word challenges start
        (start + arity) stop (by omega) (by omega) hStop hBudget)

end Binius.Binius64.AdditiveFri
