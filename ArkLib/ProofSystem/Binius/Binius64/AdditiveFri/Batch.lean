/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri

/-!
# Batched Binius64 FRI

The first fold evaluates each input's interleaved lane blocks, lifts the resulting word
by repeating each symbol, and combines the lifted words using multilinear equality weights
at the oracle-index challenges. Subsequent folds run on the shared Reed–Solomon domain.

The challenge windows describe the supplied words. This module does not choose a schedule,
generate masks, or authenticate queries.

## Main definitions

* `OracleLayout`
* `OracleLayout.logBatchSize`
* `Config`
* `maxEarly`
* `maxLater`

## Main statements

* `logEarlyBatchSize_le_maxEarly`
* `logLaterBatchSize_le_maxLater`
* `oracle_count_le_pow`
* `size_laneChallenges`
* `OracleLayout.lowerIndex_lift`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]
* [Binius64 batched query reduction][binius64-batch]
* [Binius64 first-fold prover][binius64-fold]

[binius64-batch]: https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/iop/src/fri/verify.rs
[binius64-fold]: https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/iop-prover/src/fri/fold.rs

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.AdditiveFri.Batch

/-- The lift and lane layout of one input oracle. -/
structure OracleLayout where
  /-- The logarithm of the repetition factor used to lift the word to the common domain. -/
  logLift : Nat
  /-- The number of within-oracle challenges sampled before the oracle-index challenges. -/
  logEarlyBatchSize : Nat
  /-- The number of within-oracle challenges sampled after the oracle-index challenges. -/
  logLaterBatchSize : Nat
  deriving DecidableEq, Repr

/-- The logarithm of the number of lanes in the committed word. -/
def OracleLayout.logBatchSize (layout : OracleLayout) : Nat :=
  layout.logEarlyBatchSize + layout.logLaterBatchSize

/-- The common Reed–Solomon parameters and the layout of each input oracle. -/
structure Config where
  /-- The logarithm of the shared Reed–Solomon dimension after the first fold. -/
  logDimension : Nat
  /-- The logarithm of the inverse rate, shared by all input oracles. -/
  logInvRate : Nat
  /-- The input layouts in oracle-index order. -/
  oracles : Array OracleLayout
  /-- The widths of the subsequent folds whose outputs are sent as oracles. -/
  foldArities : List Nat
  /-- The number of sampled query indices. -/
  queryCount : Nat
  deriving DecidableEq, Repr

namespace Config

/-- The length of the early challenge window shared by the input oracles. -/
def maxEarly (config : Config) : Nat :=
  config.oracles.foldl (fun a c => max a c.logEarlyBatchSize) 0

/-- The length of the later challenge window shared by the input oracles. -/
def maxLater (config : Config) : Nat :=
  config.oracles.foldl (fun a c => max a c.logLaterBatchSize) 0

private theorem le_foldl_max (config : Config) (size : OracleLayout → Nat)
    (i : Fin config.oracles.size) :
    size config.oracles[i] ≤ config.oracles.foldl (fun a layout => max a (size layout)) 0 := by
  apply Array.foldl_induction (motive := fun j acc => ∀ k : Fin config.oracles.size,
    k.val < j → size config.oracles[k] ≤ acc)
  · omega
  · intro j acc ih k hk
    rcases lt_or_eq_of_le (show k.val ≤ j.val by omega) with h | h
    · exact le_max_of_le_left (ih k h)
    · have h' : k = j := Fin.ext h
      subst k
      exact le_max_right _ _
  · exact i.isLt

/-- Each oracle's early lane variables fit in the shared early challenge window. -/
theorem logEarlyBatchSize_le_maxEarly (config : Config) (i : Fin config.oracles.size) :
    config.oracles[i].logEarlyBatchSize ≤ config.maxEarly :=
  le_foldl_max config OracleLayout.logEarlyBatchSize i

/-- Each oracle's later lane variables fit in the shared later challenge window. -/
theorem logLaterBatchSize_le_maxLater (config : Config) (i : Fin config.oracles.size) :
    config.oracles[i].logLaterBatchSize ≤ config.maxLater :=
  le_foldl_max config OracleLayout.logLaterBatchSize i

/-- The number of oracle-index challenges, rounding the input count up to a power of two. -/
def logOracleCount (config : Config) : Nat :=
  if config.oracles.size ≤ 1 then 0 else (config.oracles.size - 1).log2 + 1

/-- The oracle-index cube has a point for every input oracle. -/
theorem oracle_count_le_pow (config : Config) :
    config.oracles.size ≤ 2 ^ config.logOracleCount := by
  unfold logOracleCount
  split
  · simpa
  · have h : config.oracles.size - 1 < 2 ^ ((config.oracles.size - 1).log2 + 1) :=
      Nat.lt_log2_self
    omega

/-- The number of challenges consumed by the first fold. -/
def firstChallengeCount (config : Config) : Nat :=
  config.maxEarly + config.logOracleCount + config.maxLater

/-- The parameters of the shared RS folds, including the number of preceding challenges. -/
def toFri (config : Config) : AdditiveFri.Config :=
  ⟨config.logDimension, config.logInvRate, config.firstChallengeCount,
    config.foldArities, config.queryCount⟩

/-- The number of symbols in an interleaved input word before lifting. -/
def inputLength (config : Config) (layout : OracleLayout) : Nat :=
  2 ^ (config.toFri.logLength - layout.logLift + layout.logBatchSize)

/-- The input batch must be nonempty, each lift must fit, and the fold schedule must be valid. -/
def isValid (config : Config) : Bool :=
  !config.oracles.isEmpty && config.toFri.isValid &&
    config.oracles.all (fun oracle => oracle.logLift ≤ config.logDimension)

end Config

/-! ### Oracle windows and batched verification -/
/-- The challenge window selecting the input oracle. -/
def oracleWindow {F : Type} (config : Config) (challenges : Array F) : Array F :=
  challenges.extract config.maxEarly (config.maxEarly + config.logOracleCount)

variable {F : Type} [CommRing F]

/-- Evaluate the multilinear equality polynomial for a little-endian Boolean index. -/
def oracleWeight (challenges : Array F) (index : Nat) : F :=
  challenges.zipIdx.foldl (fun acc (r, j) =>
    acc * (if index.testBit j then r else 1 - r)) 1

/-- Select the suffix of each within-oracle window, in early-then-later order. -/
def laneChallenges (config : Config) (layout : OracleLayout) (challenges : Array F) :
    Array F :=
  challenges.extract (config.maxEarly - layout.logEarlyBatchSize) config.maxEarly ++
    challenges.extract (config.firstChallengeCount - layout.logLaterBatchSize)
      config.firstChallengeCount

omit [CommRing F] in
/-- The selected suffixes supply one challenge for each lane variable. -/
theorem size_laneChallenges (config : Config) (layout : OracleLayout) (challenges : Array F)
    (hEarly : layout.logEarlyBatchSize ≤ config.maxEarly)
    (hLater : layout.logLaterBatchSize ≤ config.maxLater)
    (hSize : challenges.size = config.firstChallengeCount) :
    (laneChallenges config layout challenges).size = layout.logBatchSize := by
  simp [laneChallenges, OracleLayout.logBatchSize, hSize, Config.firstChallengeCount]
  omega

/-- The index in the smaller oracle, obtained by dropping the low bits of the lifted index. -/
def OracleLayout.lowerIndex (layout : OracleLayout) (index : Nat) : Nat :=
  index / 2 ^ layout.logLift

/-- The copies of a smaller oracle's entry all read the same original index. -/
theorem OracleLayout.lowerIndex_lift (layout : OracleLayout) (index offset : Nat)
    (hOffset : offset < 2 ^ layout.logLift) :
    layout.lowerIndex (index * 2 ^ layout.logLift + offset) = index := by
  simp [OracleLayout.lowerIndex, Nat.mul_comm index, Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hOffset]

/-- Dropping the lift bits takes an index in the common domain to the smaller domain. -/
theorem OracleLayout.lowerIndex_lt (layout : OracleLayout) {logLength index : Nat}
    (hLift : layout.logLift ≤ logLength) (hIndex : index < 2 ^ logLength) :
    layout.lowerIndex index < 2 ^ (logLength - layout.logLift) := by
  rw [OracleLayout.lowerIndex, Nat.div_lt_iff_lt_mul (Nat.pow_pos Nat.zero_lt_two), ← pow_add,
    Nat.sub_add_cancel hLift]
  exact hIndex

/-- All symbols of a routed lane block lie in the input's interleaved word. -/
theorem lane_index_lt_inputLength (config : Config) (layout : OracleLayout) {index lane : Nat}
    (hLift : layout.logLift ≤ config.toFri.logLength) (hIndex : index < 2 ^ config.toFri.logLength)
    (hLane : lane < 2 ^ layout.logBatchSize) :
    layout.lowerIndex index * 2 ^ layout.logBatchSize + lane < config.inputLength layout := by
  rw [Config.inputLength, pow_add]
  calc
    _ < (layout.lowerIndex index + 1) * 2 ^ layout.logBatchSize := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left hLane _
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (layout.lowerIndex_lt hLift hIndex))

/-- Add one input oracle's contribution to each claim, preserving the query order. -/
def addOracleClaimsM {m : Type → Type*} [Monad m] (config : Config)
    (read : Nat → Nat → OptionT m F) (challenges outer : Array F)
    (entry : OracleLayout × Nat) (claims : Array (Nat × F)) :
    OptionT m (Array (Nat × F)) :=
  let (layout, oracle) := entry
  let lanes := laneChallenges config layout challenges
  let scalar := oracleWeight outer oracle
  let width := 2 ^ layout.logBatchSize
  claims.mapM fun (index, claim) => do
    let block ← AdditiveFri.readBlockM read oracle (layout.lowerIndex index * width) width
    return (index, claim + scalar * AdditiveFri.foldLanes block lanes)

/-- Read the requested lane blocks in input-oracle order and combine all their contributions.
The challenge array is the prefix consumed by the first fold. Indices address the common
domain and are routed to each input's unlifted domain. -/
def firstClaimsM {m : Type → Type*} [Monad m] (config : Config)
    (read : Nat → Nat → OptionT m F) (challenges : Array F) (queries : Array Nat) :
    OptionT m (Array (Nat × F)) := do
  if !config.isValid || challenges.size != config.firstChallengeCount ||
      !(queries.all (· < 2 ^ config.toFri.logLength)) then
    failure
  let outer := oracleWindow config challenges
  let mut claims := queries.map (fun i => (i, (0 : F)))
  for entry in config.oracles.zipIdx do
    claims ← addOracleClaimsM config read challenges outer entry claims
  return claims

/-- Check all input word lengths against their unlifted interleaved layouts. -/
def inputSizesMatch (config : Config) (inputs : Array (Array F)) : Bool :=
  inputs.size == config.oracles.size &&
    (inputs.zip config.oracles).all (fun (word, layout) => word.size == config.inputLength layout)

/-- Compute the first folded word at every point of the common domain. -/
def firstWord (config : Config) (inputs : Array (Array F)) (challenges : Array F) :
    Option (Array F) := do
  if !config.isValid || challenges.size != config.firstChallengeCount ||
      !inputSizesMatch config inputs then
    failure
  let read := fun oracle index => inputs[oracle]?.bind (·[index]?)
  let claims ← (firstClaimsM (m := Id) config read challenges
    (Array.range (2 ^ config.toFri.logLength))).run
  return claims.map Prod.snd

/-- Generate the successive folded words for a batch of interleaved input words. -/
def prove (config : Config) (twiddle : Nat → Nat → F) (inputs : Array (Array F))
    (challenges : Array F) : Option (Array (Array F)) := do
  let fri := config.toFri
  if challenges.size != fri.challengeCount then failure
  let first ← firstWord config inputs (challenges.extract 0 config.firstChallengeCount)
  let words :=
    AdditiveFri.foldTrace twiddle challenges config.foldArities config.firstChallengeCount
    fri.logLength first
  return words.toArray

variable [DecidableEq F]

/-- Check the queries on the batched inputs and on the subsequent shared words.
The two readers use separate zero-based oracle indices. The last word is read in full. -/
def verifyQueriesM {m : Type → Type*} [Monad m] (config : Config) (twiddle : Nat → Nat → F)
    (readInput readFolded : Nat → Nat → OptionT m F) (readTerminal : OptionT m (Array F))
    (challenges : Array F) (queries : Array Nat) : OptionT m F := do
  let fri := config.toFri
  if challenges.size != fri.challengeCount || queries.size != config.queryCount then failure
  let first := challenges.extract 0 config.firstChallengeCount
  let claims ← firstClaimsM config readInput first queries
  AdditiveFri.verifyFoldedQueriesM fri twiddle readFolded 0 readTerminal challenges claims

/-- Run the batch verifier against explicit words. The last folded word is disclosed in full. -/
def verify (config : Config) (twiddle : Nat → Nat → F) (inputs : Array (Array F))
    (challenges : Array F) (folded : Array (Array F)) (queries : Array Nat) : Option F := do
  let fri := config.toFri
  if !inputSizesMatch config inputs || !fri.foldedWordsMatch folded then
    failure
  let terminal ← folded.back?
  let readInput := fun oracle index => inputs[oracle]?.bind (·[index]?)
  let readFolded := fun oracle index => folded[oracle]?.bind (·[index]?)
  (verifyQueriesM (m := Id) config twiddle readInput readFolded (some terminal)
    challenges queries).run

end Binius.Binius64.AdditiveFri.Batch
