/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao, Alexander Hicks
-/
module

public import ArkLib.ProofSystem.Binius.BinaryBasefold.Domain

/-!
# Variable-width folding schedules and interleaved initial words for Binary Basefold

This module extends the computable algebra of `Binius.BinaryBasefold.Algebra` to support:

1. **Variable per-round fold widths (`widths : List ℕ`):** block `b` folds `blockWidth s b`
   variables before committing word `b + 1`, with definitional prefix sums
   `prefixWidth s (b + 1) = prefixWidth s b + blockWidth s b` (`rfl`).
2. **Interleaved initial words (`logBatchSize : ℕ`):** the witness `t : Input L 1 s.totalRounds`
   stores `2 ^ s.logBatchSize` interleaved Reed–Solomon lanes in its lowest `s.logBatchSize`
   Boolean variables. Folding the lanes multilinearly by the first `s.logBatchSize` challenges
   commutes with `novelEval` (`foldLanes_encodeInterleaved`).
3. **Terminal repetition rounds (`logTerm : ℕ`):** after the last committed word `f⁽k⁾`, the
   prover and verifier run `s.logTerm` final Sum-check rounds and check that folding `f⁽k⁾` on
   every `2 ^ s.logTerm` fiber yields the constant final value `c`.

Setting `logBatchSize = 0`, `widths = List.replicate k ϑ`, and `logTerm = ϑ` recovers the uniform
[DP24] Construction 4.12 schedule; general parameters match single-oracle Binius64 openings.

## Main definitions

* `Binius.BinaryBasefold.Scheduled.FoldSchedule`: parameters `(logBatchSize, widths, logTerm,
  logInvRate, queryCount)`.
* `Binius.BinaryBasefold.Scheduled.blockWidth`, `prefixWidth`, `numBlocks`, `logDimension`,
  `totalRounds`: schedule arithmetic with definitional block boundaries.
* `Binius.BinaryBasefold.Scheduled.foldLanes`: multilinear fold of `2 ^ b` lane symbols.
* `Binius.BinaryBasefold.Scheduled.encodeInterleaved`: interleaved additive-NTT commitment of
  `t : Input L 1 s.totalRounds`.
* `Binius.BinaryBasefold.Scheduled.scheduledHonestWord`: honest folded word `f⁽ⁱ⁾` after the
  `s.logBatchSize` lane challenges and `i` FRI challenges.

## Main statements

* `Binius.BinaryBasefold.Scheduled.novelEval_linear`: linearity of `novelEval` in its coefficient
  sequence.
* `Binius.BinaryBasefold.Scheduled.foldLanes_encodeInterleaved`: multilinear folding of the
  interleaved commitment `encodeInterleaved` agrees with `scheduledHonestWord` at level `0`.
* `Binius.BinaryBasefold.Scheduled.scheduledHonestWord_last`: after all `s.totalRounds`
  challenges, the honest word is the constant folded evaluation of `t`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Section 4.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.BinaryBasefold.Scheduled

open Binius.BinaryBasefold
open Sumcheck (Input)

/-! ### Folding schedules -/

/-- Folding schedule for generalized single-oracle Binary Basefold:
- `logBatchSize`: log number of interleaved initial Reed–Solomon lanes (`0` = single lane),
- `widths`: number of FRI folding rounds in each committed block (producing words `f⁽¹⁾, …, f⁽ᵏ⁾`),
- `logTerm`: number of terminal folding rounds on the last committed word `f⁽ᵏ⁾`,
- `logInvRate`: log inverse Reed–Solomon rate `R ≥ 1`,
- `queryCount`: number of independent query repetitions `γ`. -/
structure FoldSchedule where
  /-- Logarithm of the number of interleaved lanes in the initial input word. -/
  logBatchSize : ℕ
  /-- Folding widths of the blocks that end in a committed oracle word. -/
  widths : List ℕ
  /-- Number of final folding rounds on the terminal committed word. -/
  logTerm : ℕ
  /-- Logarithm of the inverse Reed–Solomon rate (`R`). -/
  logInvRate : ℕ
  /-- Number of independent query repetitions (`γ`). -/
  queryCount : ℕ
  deriving DecidableEq, Repr

namespace FoldSchedule

/-- Number of committed FRI folding blocks after the initial lane-folded word `f⁽⁰⁾`. -/
def numBlocks (s : FoldSchedule) : ℕ := s.widths.length

/-- Folding width of block `b` (`0` past `s.numBlocks`). -/
def blockWidth (s : FoldSchedule) (b : ℕ) : ℕ := s.widths.getD b 0

/-- Cumulative FRI folding depth before block `b`. By definition,
`prefixWidth s (b + 1) = prefixWidth s b + blockWidth s b`. -/
def prefixWidth (s : FoldSchedule) : ℕ → ℕ
  | 0 => 0
  | b + 1 => prefixWidth s b + blockWidth s b

/-- Total Reed–Solomon message log-dimension `ℓ = ∑_b widths[b] + logTerm`. -/
def logDimension (s : FoldSchedule) : ℕ := s.prefixWidth s.numBlocks + s.logTerm

/-- Total number of Sum-check / folding challenges `logBatchSize + logDimension`. -/
def totalRounds (s : FoldSchedule) : ℕ := s.logBatchSize + s.logDimension

/-- Log-length of the initial Reed–Solomon evaluation domain `S⁽⁰⁾`: `logDimension + logInvRate`. -/
abbrev logDomain (s : FoldSchedule) : ℕ := s.logDimension + s.logInvRate

/-- Prefix widths are monotone in the block index. -/
theorem prefixWidth_mono (s : FoldSchedule) {a b : ℕ} (h : a ≤ b) :
    s.prefixWidth a ≤ s.prefixWidth b := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero h
    exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (Nat.le_add_right _ _)

/-- Every block `b < s.numBlocks` ends at or before `s.logDimension`. -/
theorem prefixWidth_succ_le_logDimension (s : FoldSchedule) {b : ℕ} (hb : b < s.numBlocks) :
    s.prefixWidth (b + 1) ≤ s.logDimension :=
  (s.prefixWidth_mono hb).trans (Nat.le_add_right _ _)

/-- Uniform folding schedule (`logBatchSize = 0`, `k` blocks of width `ϑ`, `logTerm = ϑ`),
matching `Binius.BinaryBasefold.basefoldTable`. -/
def uniform (ϑ k R γ : ℕ) : FoldSchedule where
  logBatchSize := 0
  widths := List.replicate k ϑ
  logTerm := ϑ
  logInvRate := R
  queryCount := γ

end FoldSchedule

/-! ### Multilinear lane folding and interleaved encoding -/

section Algebra

variable {L : Type} [Field L]

/-- Multilinear fold of `2 ^ b` lane values by `b` challenges `r : Fin b → L`, folding the lowest
bit first so it matches `foldCoeffs`. -/
def foldLanes : (b : ℕ) → (r : Fin b → L) → (Fin (2 ^ b) → L) → L
  | 0, _, vals => vals 0
  | b + 1, r, vals =>
    foldLanes b (Fin.tail r) fun u =>
      (1 - r 0) * vals ⟨2 * u.val, by have := u.isLt; rw [Nat.pow_succ]; omega⟩ +
        r 0 * vals ⟨2 * u.val + 1, by have := u.isLt; rw [Nat.pow_succ]; omega⟩

/-- `novelEval` is linear in its coefficient sequence. -/
theorem novelEval_linear (β : ℕ → L) (i m : ℕ) (a b : L) (f g : ℕ → L) (x : L) :
    novelEval β i m (fun j => a * f j + b * g j) x =
      a * novelEval β i m f x + b * novelEval β i m g x := by
  induction m generalizing i f g x with
  | zero => rfl
  | succ m ih =>
    simp only [novelEval]
    rw [ih (i + 1) (fun j => f (2 * j)) (fun j => g (2 * j)),
      ih (i + 1) (fun j => f (2 * j + 1)) (fun j => g (2 * j + 1))]
    ring

/-- Folding a coefficient sequence by `b` challenges commutes with `novelEval` applied to each of
the `2 ^ b` interleaved lanes. -/
theorem foldLanes_novelEval (β : ℕ → L) (i m : ℕ) :
    ∀ (b : ℕ) (r : Fin b → L) (a : ℕ → L) (x : L),
      foldLanes b r (fun lane => novelEval β i m (fun j => a (j * 2 ^ b + lane.val)) x) =
        novelEval β i m (foldCoeffs b r a) x
  | 0, r, a, x => by
    simp only [foldLanes, foldCoeffs_zero, pow_zero, mul_one, Fin.val_zero, add_zero]
  | b + 1, r, a, x => by
    simp only [foldLanes, foldCoeffs_succ]
    rw [← foldLanes_novelEval β i m b (Fin.tail r) (foldStep (r 0) a) x]
    congr 1
    funext u
    rw [← novelEval_linear]
    congr 1
    funext j
    simp only [foldStep]
    have h0 : 2 * (j * 2 ^ b + u.val) = j * 2 ^ (b + 1) + 2 * u.val := by
      rw [Nat.pow_succ]; ring
    rw [h0, Nat.add_assoc]

variable [DecidableEq L]

/-- **The interleaved commitment of `t : Input L 1 s.totalRounds`**: lane `lane : Fin (2 ^ b)`
encodes the slice `j ↦ t(lane, j)` of length `2 ^ s.logDimension` in the additive-NTT novel basis
at level `0`. At `logBatchSize = 0`, lane `0` is `BinaryBasefold.encode β t`. -/
def encodeInterleaved (β : ℕ → L) (s : FoldSchedule) (t : Input L 1 s.totalRounds)
    (x : L) (lane : Fin (2 ^ s.logBatchSize)) : L :=
  novelEval β 0 s.logDimension (fun j => lagrangeCoeffs t (j * 2 ^ s.logBatchSize + lane.val)) x

/-- **The honest folded word `f⁽ⁱ⁾`** at FRI level `i` after `s.logBatchSize` lane challenges and
`i` FRI challenges `r' : Fin (s.logBatchSize + i) → L`. -/
def scheduledHonestWord (β : ℕ → L) (s : FoldSchedule) (t : Input L 1 s.totalRounds)
    {i : ℕ} (r' : Fin (s.logBatchSize + i) → L) : L → L :=
  novelEval β i (s.logDimension - i) (foldCoeffs (s.logBatchSize + i) r' (lagrangeCoeffs t))

omit [DecidableEq L] in
/-- Folding the `2 ^ s.logBatchSize` lanes of `encodeInterleaved β s t x` by `r_lane` equals
`scheduledHonestWord β s t (i := 0) r_lane x`. -/
theorem foldLanes_encodeInterleaved (β : ℕ → L) (s : FoldSchedule)
    (t : Input L 1 s.totalRounds) (r_lane : Fin s.logBatchSize → L) (x : L) :
    foldLanes s.logBatchSize r_lane (encodeInterleaved β s t x) =
      scheduledHonestWord β s t (i := 0) r_lane x := by
  unfold encodeInterleaved scheduledHonestWord
  rw [Nat.sub_zero]
  exact foldLanes_novelEval β 0 s.logDimension s.logBatchSize r_lane (lagrangeCoeffs t) x

omit [DecidableEq L] in
/-- After all `s.totalRounds = s.logBatchSize + s.logDimension` challenges, the honest word is the
constant folded evaluation of `t`. -/
theorem scheduledHonestWord_last (β : ℕ → L) (s : FoldSchedule) (t : Input L 1 s.totalRounds)
    (r' : Fin s.totalRounds → L) (x : L) :
    scheduledHonestWord β s t (i := s.logDimension) r' x =
      foldCoeffs s.totalRounds r' (lagrangeCoeffs t) 0 := by
  simp only [scheduledHonestWord, FoldSchedule.totalRounds, Nat.sub_self]
  rfl

end Algebra

end Binius.BinaryBasefold.Scheduled
