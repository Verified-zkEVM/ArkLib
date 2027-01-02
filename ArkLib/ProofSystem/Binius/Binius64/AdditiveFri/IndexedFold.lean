/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri

/-!
# Index semantics of executable FRI folding

A folded symbol can be computed recursively from the two symbols at the neighboring
indices in the preceding word. This recurrence agrees with the array implementation,
which evaluates the recurrence one layer at a time within each coset.

## Main definitions

* `foldAt`

## Main statements

* `foldAt_succ_first`
* `getD_foldWord_eq_foldAt`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.AdditiveFri

/-- Fold an indexed word `steps` times, at one requested index. -/
def foldAt {F : Type} [CommRing F] (twiddle : Nat → Nat → F)
    (logLength : Nat) (word challenges : Nat → F) : Nat → Nat → F
  | 0, index => word index
  | steps + 1, index =>
    let previous := foldAt twiddle logLength word challenges steps
    foldPair (twiddle (logLength - (steps + 1)) index) (challenges steps)
      (previous (2 * index)) (previous (2 * index + 1))

/-- The first challenge can be factored out of a nonempty indexed fold. -/
theorem foldAt_succ_first {F : Type} [CommRing F] (twiddle : Nat → Nat → F)
    (depth : Nat) (word challengeAt : Nat → F) (steps index : Nat) :
    foldAt twiddle (depth + 1) word challengeAt (steps + 1) index =
      foldAt twiddle depth
        (fun j => foldPair (twiddle depth j) (challengeAt 0) (word (2 * j)) (word (2 * j + 1)))
        (fun j => challengeAt (j + 1)) steps index := by
  induction steps generalizing index with
  | zero => simp [foldAt]
  | succ steps ih =>
    conv_lhs => unfold foldAt
    conv_rhs => unfold foldAt
    dsimp only
    rw [ih, ih]
    have hDepth : depth + 1 - (steps + 1 + 1) = depth - (steps + 1) := by omega
    rw [hDepth]

private def foldCosetPrefix {F : Type} [CommRing F] (twiddle : Nat → Nat → F)
    (logLength index steps : Nat) (values : Array F) (challengeAt : Nat → F)
    (count : Nat) : Array F :=
  (List.range count).foldl (fun rem i =>
    foldCosetStep twiddle (logLength - (i + 1)) index (steps - (i + 1)) rem (challengeAt i))
    values

private theorem getD_foldCosetStep {F : Type} [CommRing F] (twiddle : Nat → Nat → F)
    (layer index logPairCount : Nat) (values : Array F) (challenge : F)
    (j : Nat) (hj : j < 2 ^ logPairCount) :
    (foldCosetStep twiddle layer index logPairCount values challenge).getD j 0 =
      foldPair (twiddle layer (index * 2 ^ logPairCount + j)) challenge
        (values.getD (2 * j) 0) (values.getD (2 * j + 1) 0) := by
  simp only [foldCosetStep, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    hj, dite_true, Option.getD_some]

private theorem foldCosetPrefix_getD_eq_foldAt {F : Type} [CommRing F] (twiddle : Nat → Nat → F)
    (logLength index steps : Nat) (values : Array F) (word challengeAt : Nat → F)
    (hStart : ∀ j < 2 ^ steps, values.getD j 0 = word (index * 2 ^ steps + j))
    (count : Nat) (hc : count ≤ steps) (j : Nat) (hj : j < 2 ^ (steps - count)) :
    (foldCosetPrefix twiddle logLength index steps values challengeAt count).getD j 0 =
      foldAt twiddle logLength word challengeAt count (index * 2 ^ (steps - count) + j) := by
  induction count generalizing j with
  | zero => simpa [foldCosetPrefix, foldAt] using hStart j (by simpa using hj)
  | succ count ih =>
    have hPow : 2 ^ (steps - count) = 2 ^ (steps - (count + 1)) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    have hEven : 2 * j < 2 ^ (steps - count) := by rw [hPow]; omega
    have hOdd : 2 * j + 1 < 2 ^ (steps - count) := by rw [hPow]; omega
    have hIndex : index * 2 ^ (steps - count) + 2 * j =
        2 * (index * 2 ^ (steps - (count + 1)) + j) := by
      rw [hPow, Nat.mul_add, Nat.mul_left_comm 2 index, Nat.mul_comm 2 (2 ^ (steps - (count + 1)))]
    have hIndexOdd : index * 2 ^ (steps - count) + (2 * j + 1) =
        2 * (index * 2 ^ (steps - (count + 1)) + j) + 1 := by
      rw [← Nat.add_assoc, hIndex]
    unfold foldCosetPrefix
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [getD_foldCosetStep _ _ _ _ _ _ _ hj]
    change foldPair (twiddle (logLength - (count + 1)) _) (challengeAt count)
      ((foldCosetPrefix twiddle logLength index steps values challengeAt count).getD (2 * j) 0)
      ((foldCosetPrefix twiddle logLength index steps values challengeAt count).getD
        (2 * j + 1) 0) = _
    rw [ih (by omega) (2 * j) hEven, ih (by omega) (2 * j + 1) hOdd, foldAt,
      hIndex, hIndexOdd]

private theorem foldCoset_eq_foldAt {F : Type} [CommRing F] (twiddle : Nat → Nat → F)
    (logLength index : Nat) (values challenges : Array F) (word : Nat → F)
    (hStart : ∀ j < 2 ^ challenges.size,
      values.getD j 0 = word (index * 2 ^ challenges.size + j)) :
    foldCoset twiddle logLength index values challenges =
      foldAt twiddle logLength word (fun j => challenges.getD j 0) challenges.size index := by
  have h := foldCosetPrefix_getD_eq_foldAt twiddle logLength index challenges.size values word
    (fun j => challenges.getD j 0) hStart challenges.size (le_refl _) 0 (by simp)
  simpa only [foldCosetPrefix, foldCoset, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.zero_add, Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one,
    List.forIn_pure_yield_eq_foldl, Id.run_bind, Id.run_pure, List.range_eq_range',
    Array.getD_eq_getD_getElem?,
    Nat.sub_self, pow_zero, Nat.mul_one, Nat.add_zero] using h

private theorem getD_extract_fiber {F : Type} [Zero F] (word : Array F) (index width j : Nat)
    (hj : j < width) :
    (word.extract (index * width) ((index + 1) * width)).getD j 0 =
      word.getD (index * width + j) 0 := by
  have hIndex : j < min ((index + 1) * width) word.size - index * width ↔
      index * width + j < word.size := by rw [Nat.add_mul, Nat.one_mul]; omega
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract, hIndex]
  by_cases h : index * width + j < word.size <;> simp [h]

/-- The executable whole-word fold computes the indexed recurrence at every destination
index, including for inputs that are not Reed–Solomon codewords. -/
theorem getD_foldWord_eq_foldAt {F : Type} [CommRing F] (twiddle : Nat → Nat → F)
    (logLength : Nat) (word challenges : Array F) (index : Nat)
    (hi : index < 2 ^ (logLength - challenges.size)) :
    (foldWord twiddle logLength word challenges).getD index 0 =
      foldAt twiddle logLength (fun j => word.getD j 0) (fun j => challenges.getD j 0)
        challenges.size index := by
  rw [foldWord]
  simp only [Array.getD_eq_getD_getElem? (xs := Array.ofFn _), Array.getElem?_ofFn,
    hi, dite_true, Option.getD_some]
  exact foldCoset_eq_foldAt twiddle logLength index _ challenges _
    fun j hj => getD_extract_fiber word index (2 ^ challenges.size) j hj

end Binius.Binius64.AdditiveFri
