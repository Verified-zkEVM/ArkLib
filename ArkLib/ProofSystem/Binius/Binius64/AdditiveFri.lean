/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-!
# Single-oracle Binius64 FRI execution

The first fold evaluates each interleaved lane block as a multilinear polynomial. The
subsequent folds use the additive NTT twiddles. The verifier checks the sampled positions
through the committed words and then folds the full terminal word to a repetition word.

The verifier reads committed symbols through an ideal oracle interface. It does not check
cryptographic commitments or derive challenges from the transcript.

## Relation to `ArkLib.ProofSystem.Binius.BinaryBasefold.Protocol`

The interactive sibling is `ArkLib.ProofSystem.Binius.BinaryBasefold.Protocol`, which
states the computable evaluation IOP of [DP24] Construction 4.12 using the `protocol`
notation on `ArkLib.Interactive`. By contrast, `ArkLib.ProofSystem.Fri` folds words on
smooth multiplicative cosets, which do not exist in a binary field.

This module provides the `Array`-based folding and query-verification algorithms
matching the Binius64 implementation. `Domain.TypedFold` proves exact fold agreement with
`BinaryBasefold.fold` and `BinaryBasefold.iteratedFold`, and the soundness proofs reuse
`BinaryBasefold.Soundness.{Incremental,FoldDistance,Terminal}`. The Binius64-specific
extensions are interleaved lanes with a multilinear first fold, batching and lifting,
a full-word terminal repetition check, and an explicit query schedule.

## Main definitions

* `Binius.Binius64.AdditiveFri.Config`, `Config.IsValid`: FRI parameters and validity.
* `Binius.Binius64.AdditiveFri.foldPair`, `foldWord`, `foldInterleaved`: additive-NTT
  inverse-butterfly folds and the multilinear lane fold.
* `Binius.Binius64.AdditiveFri.checkRepetitionWord`, `verify`: terminal repetition check
  and query verifier on arrays.

## Main statements

* `Binius.Binius64.AdditiveFri.foldPair_eq_inverseButterfly`: the two weights of one
  additive-NTT fold step on an ordered fiber.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]
* [Binius64 FRI implementation][binius64-fri]

[binius64-fri]: https://github.com/binius-zk/binius64/tree/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/iop/src/fri

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.AdditiveFri

/-- FRI parameters for one unmasked interleaved input oracle. The arities count only
the Reed–Solomon folds whose outputs are sent as new oracles. -/
structure Config where
  /-- The logarithm of the Reed–Solomon message length in each lane. -/
  logDimension : Nat
  /-- The logarithm of the inverse Reed–Solomon rate. -/
  logInvRate : Nat
  /-- The logarithm of the number of interleaved lanes. -/
  logBatchSize : Nat
  /-- The widths of the Reed–Solomon folds between successive oracles. -/
  foldArities : List Nat
  /-- The number of independently sampled initial query indices. -/
  queryCount : Nat
  deriving DecidableEq, Repr

namespace Config

/-- The logarithm of the number of points in the initial evaluation domain. -/
def logLength (config : Config) : Nat := config.logDimension + config.logInvRate

/-- The logarithm of the number of symbols in the interleaved input word. -/
def logInputLength (config : Config) : Nat := config.logLength + config.logBatchSize

/-- The number of lane and Reed–Solomon challenges combined. -/
def challengeCount (config : Config) : Nat := config.logBatchSize + config.logDimension

/-- The logarithm of the length of the word the verifier receives in full. -/
def logTerminalLength (config : Config) : Nat := config.logLength - config.foldArities.sum

/-- The log lengths of the prover's folded oracles, from the first fold to the terminal word. -/
def foldedLogLengths (config : Config) : List Nat :=
  config.foldArities.scanl (· - ·) config.logLength

/-- The length of `foldedLogLengths` equals the number of folding rounds. -/
@[simp]
theorem length_foldedLogLengths (config : Config) :
    config.foldedLogLengths.length = config.foldArities.length + 1 := by
  simp [foldedLogLengths, List.length_scanl]

private theorem foldl_sub_eq_sub_sum (arities : List Nat) (logLength : Nat) :
    arities.foldl (· - ·) logLength = logLength - arities.sum := by
  induction arities generalizing logLength with
  | nil => simp
  | cons arity arities ih => rw [List.foldl_cons, ih, List.sum_cons, Nat.sub_sub]

/-- The final entry of `foldedLogLengths` is `config.logTerminalLength`. -/
@[simp]
theorem foldedLogLengths_getLast? (config : Config) :
    config.foldedLogLengths.getLast? = some config.logTerminalLength := by
  rw [foldedLogLengths, List.getLast?_scanl, foldl_sub_eq_sub_sum, logTerminalLength]

/-- Check the number and lengths of the prover's folded oracles in an explicit trace. -/
def foldedWordsMatch (config : Config) {F : Type*} (words : Array (Array F)) : Bool :=
  words.map (·.size) == (config.foldedLogLengths.map (2 ^ ·)).toArray

/-- Checks that every intermediate fold consumes a positive number of Reed–Solomon variables
and that the schedule leaves enough variables for every fold. -/
def isValid (config : Config) : Bool :=
  config.foldArities.all (0 < ·) && config.foldArities.sum ≤ config.logDimension

/-- Propositional validity predicate for a fold configuration. -/
abbrev IsValid (config : Config) : Prop := config.isValid = true

end Config

variable {F : Type} [CommRing F]

/-- Evaluate the line having values `lo` and `hi` at zero and one, respectively. -/
def evalBooleanPair (challenge lo hi : F) : F := lo + (hi - lo) * challenge

/-- Recover the coefficients of the affine polynomial on two neighboring domain points
by an inverse butterfly, then pair those coefficients with `(1 - challenge, challenge)`. -/
def foldPair (twiddle challenge value₀ value₁ : F) : F :=
  let slope := value₁ - value₀
  let intercept := value₀ - slope * twiddle
  evalBooleanPair challenge intercept slope

/-- The two weights of a single Reed–Solomon fold on the ordered fiber `(t, t + 1)`. -/
theorem foldPair_eq_inverseButterfly (twiddle challenge value₀ value₁ : F) :
    foldPair twiddle challenge value₀ value₁ =
      value₀ * ((1 - challenge) * (twiddle + 1) - challenge) +
        value₁ * (challenge - (1 - challenge) * twiddle) := by
  unfold foldPair evalBooleanPair
  ring

/-- In characteristic two the inverse butterfly and the affine evaluation use only
additions and multiplications. -/
theorem foldPair_eq_additiveButterfly [CharP F 2] (twiddle challenge value₀ value₁ : F) :
    foldPair twiddle challenge value₀ value₁ =
      let slope := value₁ + value₀
      let intercept := value₀ + slope * twiddle
      intercept + (slope + intercept) * challenge := by
  unfold foldPair evalBooleanPair
  simp only [CharTwo.sub_eq_add]

/-- Folding two samples of an affine polynomial interpolates between its coefficients. -/
theorem foldPair_evalBooleanPair (twiddle challenge intercept slope : F) :
    foldPair twiddle challenge (intercept + slope * twiddle)
      (intercept + slope * (twiddle + 1)) = evalBooleanPair challenge intercept slope := by
  unfold foldPair evalBooleanPair
  ring

/-- Apply one Reed–Solomon challenge to the neighboring pairs of a coset. The coset is
numbered `index` in the current word; the pair index determines the twiddle. -/
def foldCosetStep (twiddle : Nat → Nat → F) (layer index logPairCount : Nat)
    (values : Array F) (challenge : F) : Array F :=
  Array.ofFn fun i : Fin (2 ^ logPairCount) =>
    foldPair (twiddle layer (index * 2 ^ logPairCount + i.val)) challenge
      (values[2 * i.val]?.getD 0) (values[2 * i.val + 1]?.getD 0)

/-- Fold a coset of `2 ^ challenges.size` symbols. `logLength` is the logarithm of the
length of the containing word, not of the coset. A valid caller supplies a full coset.
Missing symbols are treated as zero so the fold itself is total. -/
def foldCoset (twiddle : Nat → Nat → F) (logLength index : Nat) (values challenges : Array F) :
    F := Id.run do
  let mut remaining := values
  for i in [:challenges.size] do
    remaining := foldCosetStep twiddle (logLength - (i + 1)) index (challenges.size - (i + 1))
      remaining (challenges[i]?.getD 0)
  return remaining[0]?.getD 0

/-- Fold all cosets of a Reed–Solomon word. The word has `2 ^ logLength` symbols and
the number of challenges is at most `logLength`. -/
def foldWord (twiddle : Nat → Nat → F) (logLength : Nat) (word challenges : Array F) :
    Array F :=
  let width := 2 ^ challenges.size
  Array.ofFn fun i : Fin (2 ^ (logLength - challenges.size)) =>
    foldCoset twiddle logLength i.val
      (word.extract (i.val * width) ((i.val + 1) * width)) challenges

/-- Folding a word divides its size by `2 ^ challenges.size`. -/
@[simp]
theorem size_foldWord (twiddle : Nat → Nat → F) (logLength : Nat) (word challenges : Array F) :
    (foldWord twiddle logLength word challenges).size = 2 ^ (logLength - challenges.size) := by
  simp [foldWord]

/-! ### Interleaved word folding and verification -/
/-- Reading a symbol of the folded word is the same as folding only its source coset. -/
theorem getElem_foldWord (twiddle : Nat → Nat → F) (logLength : Nat)
    (word challenges : Array F) (i : Nat)
    (hi : i < (foldWord twiddle logLength word challenges).size) :
    (foldWord twiddle logLength word challenges)[i] =
      foldCoset twiddle logLength i
        (word.extract (i * 2 ^ challenges.size) ((i + 1) * 2 ^ challenges.size)) challenges := by
  simp [foldWord]

/-- Evaluate a multilinear table in little-endian Boolean order. This folds the upper
half into the lower half for each coordinate, starting at the highest coordinate. -/
def foldLanes (values challenges : Array F) : F := Id.run do
  let mut remaining := values
  for offset in [:challenges.size] do
    let i := challenges.size - (offset + 1)
    let half := 2 ^ i
    let challenge := challenges[i]?.getD 0
    remaining := Array.ofFn fun j : Fin half =>
      evalBooleanPair challenge (remaining[j.val]?.getD 0) (remaining[j.val + half]?.getD 0)
  return remaining[0]?.getD 0

/-- Collapse the lane block at each point of an interleaved Reed–Solomon word. -/
def foldInterleaved (logLength : Nat) (word challenges : Array F) : Array F :=
  let width := 2 ^ challenges.size
  Array.ofFn fun i : Fin (2 ^ logLength) =>
    foldLanes (word.extract (i.val * width) ((i.val + 1) * width)) challenges

/-- Reading a symbol after the lane fold requires only the lane block at that point. -/
theorem getElem_foldInterleaved (logLength : Nat) (word challenges : Array F) (i : Nat)
    (hi : i < (foldInterleaved logLength word challenges).size) :
    (foldInterleaved logLength word challenges)[i] =
      foldLanes (word.extract (i * 2 ^ challenges.size) ((i + 1) * 2 ^ challenges.size))
        challenges := by
  simp [foldInterleaved]

/-- Starting at the word produced by the lane fold, compute the successive oracle words.
The returned list begins with the supplied word and ends with the terminal word. -/
def foldTrace (twiddle : Nat → Nat → F) (challenges : Array F) :
    (arities : List Nat) → (consumed logLength : Nat) → (word : Array F) → List (Array F)
  | [], _, _, word => [word]
  | arity :: arities, consumed, logLength, word =>
    let next := foldWord twiddle logLength word (challenges.extract consumed (consumed + arity))
    word :: foldTrace twiddle challenges arities (consumed + arity) (logLength - arity) next

/-- The sequence of words the prover sends, starting after the lane fold. -/
def honestTrace (config : Config) (twiddle : Nat → Nat → F) (input challenges : Array F) :
    List (Array F) :=
  let first := foldInterleaved config.logLength input (challenges.extract 0 config.logBatchSize)
  foldTrace twiddle challenges config.foldArities config.logBatchSize config.logLength first

/-- Compute the oracle words sent by the honest prover, including the terminal word.
The input word and the verifier's challenges are supplied separately. -/
def prove (config : Config) (twiddle : Nat → Nat → F) (input challenges : Array F) :
    Option (Array (Array F)) := do
  if !config.isValid || input.size != 2 ^ config.logInputLength ||
      challenges.size != config.challengeCount then
    failure
  return (honestTrace config twiddle input challenges).toArray

/-- Read a contiguous block from a flat oracle word. The field symbols are ordered
by their offsets in the block. -/
def readBlockM {m : Type → Type*} [Monad m] (read : Nat → Nat → OptionT m F)
    (round start len : Nat) : OptionT m (Array F) :=
  (Array.range' start len).mapM (read round)

variable [DecidableEq F]

/-- Read an interleaved lane block and compute the first claim at its domain index. -/
def initialClaimM {m : Type → Type*} [Monad m] (read : Nat → Nat → OptionT m F)
    (logLength : Nat) (batchChallenges : Array F) (index : Nat) : OptionT m (Nat × F) := do
  if index ≥ 2 ^ logLength then failure
  let width := 2 ^ batchChallenges.size
  let block ← readBlockM read 0 (index * width) width
  return (index, foldLanes block batchChallenges)

/-- Open the coset containing the current index, check its claim, and return the folded
value at the corresponding index of the next oracle. -/
def reduceClaimM {m : Type → Type*} [Monad m] (twiddle : Nat → Nat → F)
    (read : Nat → Nat → OptionT m F) (round logLength : Nat) (foldChallenges : Array F)
    (claim : Nat × F) : OptionT m (Nat × F) := do
  let (index, value) := claim
  let width := 2 ^ foldChallenges.size
  let coset := index / width
  let symbols ← readBlockM read round (coset * width) width
  let opened ← OptionT.mk (pure symbols[index % width]?)
  if opened != value then failure
  return (coset, foldCoset twiddle logLength coset symbols foldChallenges)

/-- Reduce the prepared claims through the committed Reed–Solomon folds. `round` is the
index of the first oracle to read and `consumed` counts the preceding challenges. -/
def reduceCommittedQueriesM {m : Type → Type*} [Monad m] (arities : List Nat)
    (twiddle : Nat → Nat → F) (read : Nat → Nat → OptionT m F) (challenges : Array F)
    (round consumed logLength : Nat) (claims : Array (Nat × F)) : OptionT m (Array (Nat × F)) :=
  match arities with
  | [] => pure claims
  | arity :: rest => do
    let foldChallenges := challenges.extract consumed (consumed + arity)
    let claims ← claims.mapM (reduceClaimM twiddle read round logLength foldChallenges)
    reduceCommittedQueriesM rest twiddle read challenges (round + 1) (consumed + arity)
      (logLength - arity) claims

/-- Return the repeated value if a nonempty word is constant. -/
def checkRepetitionWord (word : Array F) : Option F := do
  let first ← word[0]?
  if word.all (· == first) then return first else failure

omit [CommRing F] in
/-- The repetition test succeeds exactly when the first symbol exists and every
symbol agrees with it. -/
theorem checkRepetitionWord_eq_some_iff (word : Array F) (value : F) :
    checkRepetitionWord word = some value ↔
      word[0]? = some value ∧ ∀ symbol ∈ word, symbol = value := by
  unfold checkRepetitionWord
  cases h : word[0]? with
  | none => simp
  | some first =>
    change (if word.all (· == first) then some first else none) = some value ↔
      some first = some value ∧ ∀ symbol ∈ word, symbol = value
    have hAllIff : word.all (· == first) ↔ ∀ symbol ∈ word, symbol = first := by
      rw [Array.all_eq_true_iff_forall_mem]
      simp only [beq_iff_eq]
    rw [Option.some.injEq]
    constructor
    · intro hCheck
      by_cases hAll : ∀ symbol ∈ word, symbol = first
      · have hValue : first = value := by
          rwa [ite_eq_left (hAllIff.mpr hAll), Option.some.injEq] at hCheck
        exact ⟨hValue, fun symbol hMem => (hAll symbol hMem).trans hValue⟩
      · rw [ite_eq_right (fun h => hAll (hAllIff.mp h))] at hCheck
        cases hCheck
    · rintro ⟨rfl, hAll⟩
      rw [ite_eq_left (hAllIff.mpr hAll)]

/-- Fold the terminal word with the remaining challenges and check that it is a repetition word. -/
def terminalRepetitionDecision (config : Config) (twiddle : Nat → Nat → F)
    (terminal challenges : Array F) : Option F :=
  let consumed := config.logBatchSize + config.foldArities.sum
  let folded := foldWord twiddle config.logTerminalLength terminal
    (challenges.extract consumed challenges.size)
  checkRepetitionWord folded

/-- Read the full terminal word, check the reduced query claims against it, and return
the value of the final fold if it is a repetition word. -/
def verifyTerminalM {m : Type → Type*} [Monad m] (config : Config) (twiddle : Nat → Nat → F)
    (readTerminal : OptionT m (Array F)) (challenges : Array F) (claims : Array (Nat × F)) :
    OptionT m F := do
  let terminal ← readTerminal
  if terminal.size != 2 ^ config.logTerminalLength ||
      !(claims.all fun (index, claim) => terminal[index]? == some claim) then
    failure
  OptionT.mk (pure (terminalRepetitionDecision config twiddle terminal challenges))

/-- Verify the scheduled folds after the initial claims have been computed.
`firstRound` is the reader's index for the first folded oracle. Each oracle answers all of
its queries before the next is queried, and the terminal word is read in full last. -/
def verifyFoldedQueriesM {m : Type → Type*} [Monad m] (config : Config)
    (twiddle : Nat → Nat → F) (read : Nat → Nat → OptionT m F)
    (firstRound : Nat) (readTerminal : OptionT m (Array F)) (challenges : Array F)
    (claims : Array (Nat × F)) : OptionT m F := do
  let claims ← reduceCommittedQueriesM config.foldArities twiddle read challenges firstRound
    config.logBatchSize config.logLength claims
  verifyTerminalM config twiddle readTerminal challenges claims

/-- Check all queries against the full terminal word and return its common folded value.
The reader supplies only symbols from the committed input and the intermediate oracle words.
The action `readTerminal` reads the full terminal word after those queries. -/
def verifyQueriesM {m : Type → Type*} [Monad m] (config : Config) (twiddle : Nat → Nat → F)
    (read : Nat → Nat → OptionT m F) (readTerminal : OptionT m (Array F))
    (challenges : Array F) (queries : Array Nat) : OptionT m F := do
  if !config.isValid || challenges.size != config.challengeCount ||
      queries.size != config.queryCount then
    failure
  let batchChallenges := challenges.extract 0 config.logBatchSize
  let claims ← queries.mapM (initialClaimM read config.logLength batchChallenges)
  verifyFoldedQueriesM config twiddle read 1 readTerminal challenges claims

/-- Evaluate the query verifier with a pure oracle reader and an explicit terminal word. -/
def verifyQueries (config : Config) (twiddle : Nat → Nat → F) (read : Nat → Nat → Option F)
    (terminal challenges : Array F) (queries : Array Nat) : Option F :=
  (verifyQueriesM (m := Id) config twiddle read (some terminal) challenges queries).run

/-- Run the query verifier against explicit oracle words. This is a convenience wrapper
for executing both parties on the same test input; `verifyQueries` only needs an oracle reader. -/
def verify (config : Config) (twiddle : Nat → Nat → F) (input challenges : Array F)
    (oracles : Array (Array F)) (queries : Array Nat) : Option F := do
  if input.size != 2 ^ config.logInputLength || !config.foldedWordsMatch oracles then
    failure
  let terminal ← oracles.back?
  verifyQueries config twiddle (fun round i => do
    if round = 0 then input[i]? else
      let word ← oracles[round - 1]?
      word[i]?) terminal challenges queries

end Binius.Binius64.AdditiveFri
