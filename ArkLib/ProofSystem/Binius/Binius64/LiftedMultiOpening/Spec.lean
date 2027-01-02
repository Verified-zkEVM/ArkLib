/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Encoding
public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Fri.Batch
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Spec

/-!
# Binius64 lifted multi-opening specification

This module specifies Binius64's **lifted multi-opening** protocol on explicit arrays: opening
multiple committed oracles of differing dimensions (with optional 1-bit blinding masks) inside
one shared BaseFold / additive-FRI trace.

Instead of rolling smaller oracles into intermediate folding levels (rolling FRI), Binius64
**virtually lifts** each smaller oracle into the maximum committed dimension (`logLift_i`
repetitions across unused low coordinates, while its multiplier vanishes outside the active
block). All committed oracles then enter the shared fold schedule together at the top level.

The input consists of round-oracle tables and the multipliers of one combined product-sum
claim in commitment order. Masks are supplied rather than sampled here. An optional mask claim
precedes the mask challenge; sum-check then binds the oracle-index variables followed by the
remaining variables in little-endian order.

## Main definitions

* `RoundOracle`
* `Proof`
* `messageLogLength`
* `xVariableCount`
* `sumcheckChallengeCount`

## Main statements

* `fri_challengeCount`
* `opening_profile_layout`
* `opening_profile_maxEarly_le`
* `witnessTable_apply_index`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]
* [Binius64 opening verifier][opening-verifier]
* [Binius64 opening prover][opening-prover]

[opening-verifier]: https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/iop/src/basefold/opening.rs
[opening-prover]: https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/iop-prover/src/basefold/index_rounds.rs

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.LiftedMultiOpening

open AdditiveFri.Batch (Config OracleLayout)

/-- One prepared round input, in the order its cells occupy in the commitment. -/
structure RoundOracle (F : Type) where
  /-- The witness table, before folding it with the mask. -/
  message : Array F
  /-- The mask table, present exactly for a masked round. -/
  mask : Option (Array F)
  /-- The combined public multiplier for this round. -/
  transparent : Array F

/-- The optional mask claim and the product-sumcheck/FRI messages. -/
structure Proof (F : Type) where
  /-- The mask claim, including the unchanged contributions of unmasked rounds. -/
  maskClaim : Option F
  /-- The compressed round polynomials and the folded oracle words. -/
  messages : Opening.Messages F

/-- The local Boolean arity, without the extra mask coordinate. -/
def messageLogLength (config : Config) (layout : OracleLayout) : Nat :=
  config.logDimension - layout.logLift + layout.logLaterBatchSize

/-- The number of variables shared by the lifted round tables. -/
def xVariableCount (config : Config) : Nat := config.logDimension + config.maxLater

/-- The sumcheck draws the oracle-index challenges first, then the shared table challenges. -/
def sumcheckChallengeCount (config : Config) : Nat :=
  config.logOracleCount + xVariableCount config

/-- The FRI challenges consist of the early challenges and the sumcheck challenges. -/
theorem fri_challengeCount (config : Config) :
    config.toFri.challengeCount = config.maxEarly + sumcheckChallengeCount config := by
  simp only [AdditiveFri.Batch.Config.toFri, AdditiveFri.Config.challengeCount,
    AdditiveFri.Batch.Config.firstChallengeCount, sumcheckChallengeCount, xVariableCount]
  omega

/-- Check the layout used by Binius64's opening. A masked round uses one early challenge
and no later lane challenges. An unmasked round may be lifted or use later lane
challenges, but not both. Some local table must have the full shared arity. -/
def hasOpeningProfile (config : Config) : Bool :=
  config.isValid &&
    config.oracles.all (fun layout =>
      (layout.logEarlyBatchSize == 0 &&
        (layout.logLift == 0 || layout.logLaterBatchSize == 0)) ||
        (layout.logEarlyBatchSize == 1 && layout.logLaterBatchSize == 0)) &&
    config.oracles.any (fun layout => messageLogLength config layout == xVariableCount config)

/-- An opening layout has either no early challenge or one mask challenge. -/
theorem opening_profile_layout (config : Config)
    (hProfile : hasOpeningProfile config = true) (i : Fin config.oracles.size) :
    (config.oracles[i].logEarlyBatchSize = 0 ∧
      (config.oracles[i].logLift = 0 ∨ config.oracles[i].logLaterBatchSize = 0)) ∨
    (config.oracles[i].logEarlyBatchSize = 1 ∧ config.oracles[i].logLaterBatchSize = 0) := by
  have h := hProfile
  simp only [hasOpeningProfile, Bool.and_eq_true] at h
  have hAll := h.1.2
  simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Fin.getElem_fin] using
    Array.all_eq_true_iff_forall_mem.mp hAll _ (Array.getElem_mem i.isLt)

/-- An opening has at most one early challenge across its layouts. -/
theorem opening_profile_maxEarly_le (config : Config)
    (hProfile : hasOpeningProfile config = true) : config.maxEarly ≤ 1 := by
  unfold Config.maxEarly
  apply Array.foldl_induction (motive := fun _ acc => acc ≤ 1)
  · decide
  · intro i acc hAcc
    apply max_le hAcc
    rcases opening_profile_layout config hProfile i with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

/-- Check the local message, multiplier, and mask shapes for the given layouts. -/
def inputsMatch {F : Type} (config : Config) (oracles : Array (RoundOracle F)) : Bool :=
  oracles.size == config.oracles.size && (config.oracles.zip oracles).all fun (layout, oracle) =>
    let size := 2 ^ messageLogLength config layout
    oracle.message.size == size && oracle.transparent.size == size &&
      match oracle.mask with
      | none => layout.logEarlyBatchSize == 0
      | some mask => layout.logEarlyBatchSize == 1 && mask.size == size

/-- Check the optional mask challenge and the number of sumcheck challenges. -/
def challengesMatch {F : Type} (config : Config) (gamma : Option F)
    (challenges : Array F) : Bool :=
  gamma.isSome == (config.maxEarly == 1) && challenges.size == sumcheckChallengeCount config

/-- Prepare the encoder's lane-fast input. For a masked oracle, the low lane bit selects the
message at zero and the mask at one. -/
def RoundOracle.encodeBuffer {F : Type} (oracle : RoundOracle F) : Array F :=
  match oracle.mask with
  | none => oracle.message
  | some mask => (oracle.message.zip mask).flatMap fun (value, blinder) => #[value, blinder]

/-- Encode one batched round oracle according to its layout. -/
def encodeSlot (config : Config) (slot : OracleLayout × RoundOracle Ghash) :
    Option (Array Ghash) :=
  Encoding.encodeInterleaved (config.logDimension - slot.1.logLift)
    config.logInvRate slot.1.logBatchSize slot.2.encodeBuffer

/-! ### Encoding, prover, and verifier -/
/-- Encode the prepared round words over GHASH. For masked oracles the low lane bit
selects the message or the mask. -/
def encode (config : Config) (oracles : Array (RoundOracle Ghash)) :
    Option (Array (Array Ghash)) := do
  if !hasOpeningProfile config || !inputsMatch config oracles then failure
  (config.oracles.zip oracles).mapM (encodeSlot config)

variable {F : Type} [CommRing F]

/-- Inner product of two value and weight arrays truncated to the shorter length. -/
def innerProduct (values weights : Array F) : F :=
  (values.zip weights).foldl (fun total (value, weight) => total + value * weight) 0

/-- Compute the combined claim on honest, correctly sized prepared tables. -/
def honestClaim (oracles : Array (RoundOracle F)) : F :=
  oracles.foldl (fun total oracle => total + innerProduct oracle.message oracle.transparent) 0

/-- Compute the honest mask claim. An unmasked round contributes its original message. -/
def honestMaskClaim (oracles : Array (RoundOracle F)) : F :=
  oracles.foldl (fun total oracle =>
    total + innerProduct (oracle.mask.getD oracle.message) oracle.transparent) 0

/-- Interpolate the original and mask claims when both a mask message and a challenge are
present. Otherwise neither may be present. -/
def openingTarget (claim : F) (gamma maskClaim : Option F) : Option F :=
  match gamma, maskClaim with
  | none, none => some claim
  | some gamma, some maskClaim => some (AdditiveFri.evalBooleanPair gamma claim maskClaim)
  | _, _ => none

/-- Bind the low mask coordinate when both a mask and its challenge are present;
otherwise return the original message. -/
def foldedMessage (gamma : Option F) (oracle : RoundOracle F) : Array F :=
  match gamma, oracle.mask with
  | some gamma, some mask =>
    (oracle.message.zip mask).map fun (value, blinder) =>
      AdditiveFri.evalBooleanPair gamma value blinder
  | _, _ => oracle.message

/-- The lifted witness uses the high local coordinates, is zero unless the next
`logLift` coordinates are zero, and ignores all lower coordinates. -/
def liftedMessage (config : Config) (layout : OracleLayout) (message : Array F) (x : Nat) : F :=
  let unused := xVariableCount config - messageLogLength config layout
  let repeated := unused - layout.logLift
  if (x / 2 ^ repeated) % 2 ^ layout.logLift = 0 then message.getD (x / 2 ^ unused) 0 else 0

/-- The extended multiplier is supported where all lower coordinates are zero. -/
def liftedTransparent (config : Config) (layout : OracleLayout)
    (transparent : Array F) (x : Nat) : F :=
  let unused := xVariableCount config - messageLogLength config layout
  if x % 2 ^ unused = 0 then transparent.getD (x / 2 ^ unused) 0 else 0

/-- Lift a family of committed-order tables into a single Boolean hypercube table. -/
def booleanTable (config : Config) (tables : Array (Array F))
    (lift : Config → OracleLayout → Array F → Nat → F)
    (b : Fin (sumcheckChallengeCount config) → Fin 2) : F :=
  let index := (finFunctionFinEquiv b).val
  let width := 2 ^ config.logOracleCount
  let oracleIndex := index % width
  match config.oracles[oracleIndex]?, tables[oracleIndex]? with
  | some layout, some table => lift config layout table (index / width)
  | _, _ => 0

/-- The sumcheck witness table, with each round's optional mask bound to its challenge. -/
def witnessTable (config : Config) (oracles : Array (RoundOracle F)) (gamma : Option F) :
    (Fin (sumcheckChallengeCount config) → Fin 2) → F :=
  booleanTable config (oracles.map (foldedMessage gamma)) liftedMessage

/-- Read the witness table at a flattened index whose low bits select the input oracle. -/
theorem witnessTable_apply_index (config : Config) (oracles : Array (RoundOracle F))
    (gamma : Option F) (index : Fin (2 ^ sumcheckChallengeCount config)) :
    witnessTable config oracles gamma (finFunctionFinEquiv.symm index) =
      let width := 2 ^ config.logOracleCount
      match config.oracles[index.val % width]?, oracles[index.val % width]? with
      | some layout, some oracle =>
        liftedMessage config layout (foldedMessage gamma oracle) (index.val / width)
      | _, _ => 0 := by
  simp only [witnessTable, booleanTable, Equiv.apply_symm_apply, Array.getElem?_map]
  split <;> split <;> simp_all

/-- The sumcheck multiplier table formed from the prepared local multipliers. -/
def multiplierTable (config : Config) (transparents : Array (Array F)) :
    (Fin (sumcheckChallengeCount config) → Fin 2) → F :=
  booleanTable config transparents liftedTransparent

/-- Evaluate the combined multiplier from the individual committed-order tables.
`rho` contains the shared table coordinates; `zeta` contains the oracle-index coordinates. -/
def evaluateMultiplier (config : Config) (transparents : Array (Array F))
    (rho zeta : Array F) : F :=
  ((config.oracles.zip transparents).zipIdx).foldl (fun total ((layout, table), index) =>
    let unused := xVariableCount config - messageLogLength config layout
    let low := rho.extract 0 unused
    let high := rho.extract unused rho.size
    total + AdditiveFri.Batch.oracleWeight zeta index * AdditiveFri.Batch.oracleWeight low 0 *
      AdditiveFri.foldLanes table high) 0

/-- Generate the mask claim, compressed polynomials, and FRI words using supplied prepared
tables and their input codewords. The sumcheck challenges exclude the optional mask challenge. -/
def prove [BEq F] [LawfulBEq F] (config : Config) (twiddle : Nat → Nat → F)
    (oracles : Array (RoundOracle F)) (codewords : Array (Array F)) (gamma : Option F)
    (challenges : Array F) : Option (Proof F) := do
  if !hasOpeningProfile config || !inputsMatch config oracles ||
      !challengesMatch config gamma challenges then
    failure
  let folds ← AdditiveFri.Batch.prove config twiddle codewords (gamma.toArray ++ challenges)
  let multiplier := multiplierTable config (oracles.map (·.transparent))
  let witness := witnessTable config oracles gamma
  let rounds := CompressedSumcheck.honestRounds multiplier witness challenges
  return ⟨gamma.map (fun _ => honestMaskClaim oracles), ⟨rounds, folds⟩⟩

variable [DecidableEq F]

/-- Common sumcheck-then-FRI verification core parameterized by the FRI query runner. -/
def verifyWithFri {m : Type → Type*} [Monad m] (config : Config)
    (claim : F) (evaluateMultiplier : Array F → Array F → F) (gamma maskClaim : Option F)
    (rounds : Array (CompressedSumcheck.RoundMessage F)) (challenges : Array F)
    (verifyFri : Array F → OptionT m F) : OptionT m F := do
  if !hasOpeningProfile config || !challengesMatch config gamma challenges then failure
  let target ← OptionT.mk (pure (openingTarget claim gamma maskClaim))
  let evaluate (point : Array F) :=
    evaluateMultiplier (point.extract config.logOracleCount point.size)
      (point.extract 0 config.logOracleCount)
  Opening.verifyWithFri target evaluate rounds challenges (fun () =>
    verifyFri (gamma.toArray ++ challenges))

/-- Run the opening with separate readers for input and folded oracles. The terminal
reader must return the full committed terminal word. -/
def verifyQueriesM {m : Type → Type*} [Monad m] (config : Config) (twiddle : Nat → Nat → F)
    (claim : F) (evaluateMultiplier : Array F → Array F → F)
    (readInput readFolded : Nat → Nat → OptionT m F) (readTerminal : OptionT m (Array F))
    (gamma maskClaim : Option F) (rounds : Array (CompressedSumcheck.RoundMessage F))
    (challenges : Array F) (queries : Array Nat) : OptionT m F :=
  verifyWithFri config claim evaluateMultiplier gamma maskClaim rounds challenges
    (fun friChallenges =>
      AdditiveFri.Batch.verifyQueriesM config twiddle
        readInput readFolded readTerminal friChallenges queries)

/-- Check an opening using explicit words and challenges, and return the final FRI
evaluation on acceptance. -/
def verify (config : Config) (twiddle : Nat → Nat → F) (claim : F)
    (evaluateMultiplier : Array F → Array F → F) (codewords : Array (Array F))
    (gamma : Option F) (challenges : Array F) (proof : Proof F) (queries : Array Nat) :
    Option F :=
  (verifyWithFri (m := Id) config claim evaluateMultiplier gamma proof.maskClaim
    proof.messages.rounds challenges fun friChallenges =>
      AdditiveFri.Batch.verify config twiddle codewords friChallenges proof.messages.folds
        queries).run

end Binius.Binius64.LiftedMultiOpening
