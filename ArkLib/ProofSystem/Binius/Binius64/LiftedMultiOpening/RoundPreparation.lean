/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.RelationBatching

/-!
# Preparing oracle-layer Binius64 commitment rounds

The protocol channel lays out each oracle in a rounded block. Only the logical extent
is copied when several oracles share a round. A masked round fills its high pad and
then reverses the message and all its transparent tables. Its blinder is supplied in
commitment order and is not reversed again.

## Main definitions

* `OracleInput`
* `RoundInput`
* `OperandInput`
* `RelationInput`
* `Error`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]
* [Binius64 prover channel][prover-channel]
* [Binius64 round layout][round-layout]

[prover-channel]: https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/iop-prover/src/basefold/channel.rs
[round-layout]: https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/iop/src/basefold/layout.rs

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.LiftedMultiOpening.RoundPreparation

open AdditiveFri.Batch (Config)

/-- One oracle buffer as supplied to its commitment round. -/
structure OracleInput (F : Type) where
  /-- The zero-based round index. -/
  round : Nat
  /-- The number of entries that carry oracle content. -/
  length : Nat
  /-- Whether this oracle requires its round to be masked. -/
  masked : Bool
  /-- The start measured in units of the oracle's rounded block length. -/
  blockOffset : Nat
  /-- The original buffer, including its rounded tail. -/
  values : Array F

/-- Round parameters and prover-supplied pad and blinder values. -/
structure RoundInput (F : Type) where
  /-- The zero-based index, which must agree with the round's position. -/
  round : Nat
  /-- The logarithm of the round message length before interleaving a blinder. -/
  logLength : Nat
  /-- Whether the round is masked. -/
  masked : Bool
  /-- The high-coordinate pad in oracle-layer order, before reversing the message. -/
  pad : Array F
  /-- The optional blinder, already in commitment order. -/
  blinder : Option (Array F)

/-- One transparent operand in an oracle's original block coordinates. -/
structure OperandInput (F : Type) where
  /-- The oracle's zero-based round index. -/
  round : Nat
  /-- The oracle's offset in units of its rounded block length. -/
  blockOffset : Nat
  /-- The transparent table, padded to the rounded block length. -/
  transparent : Array F

/-- The claimed value and transparent operands of one queued relation. -/
structure RelationInput (F : Type) where
  /-- The claimed sum of the operand inner products. -/
  claim : F
  /-- The operands, in their original oracle coordinates. -/
  operands : Array (OperandInput F)

/-- Failures when converting oracle-layer buffers to the opening's round tables. -/
inductive Error where
  /-- The oracle-layer round count or the opening configuration is incompatible. -/
  | invalidConfig
  /-- The given round index, size or mask flag disagrees with its layout. -/
  | roundShape (round : Nat)
  /-- The given round has the wrong pad or blinder length. -/
  | roundRandomness (round : Nat)
  /-- No oracle is assigned to the round. -/
  | emptyRound (round : Nat)
  /-- The oracle is assigned to a nonexistent round. -/
  | unknownRound (oracle : Nat)
  /-- The oracle's buffer has the wrong rounded length. -/
  | oracleBuffer (oracle : Nat)
  /-- The block exceeds the round or its content reaches the pad. -/
  | oracleExtent (oracle : Nat)
  /-- Two oracle content extents overlap. -/
  | overlappingContent (first second : Nat)
  /-- The operand does not identify an oracle with the same round, block offset and size. -/
  | unknownOperand (relation operand : Nat)
  /-- The operand does not vanish above its oracle's logical length. -/
  | nonzeroTransparentTail (relation operand : Nat)
  deriving DecidableEq, Repr

private structure Placement (F : Type) where
  oracle : OracleInput F
  start : Nat

private def roundedLength (n : Nat) : Nat :=
  if n ≤ 1 then 1 else 2 ^ ((n - 1).log2 + 1)

private def checkedPlacements {F : Type} (rounds : Array (RoundInput F))
    (oracles : Array (OracleInput F)) : Except Error (Array (Placement F)) := do
  let mut placements := #[]
  for (oracle, i) in oracles.zipIdx do
    let some round := rounds[oracle.round]? | throw (.unknownRound i)
    let blockLength := roundedLength oracle.length
    if oracle.values.size != blockLength then throw (.oracleBuffer i)
    let start := oracle.blockOffset * blockLength
    let size := 2 ^ round.logLength
    if start + blockLength > size || start + oracle.length > size - round.pad.size then
      throw (.oracleExtent i)
    for (previous, j) in placements.zipIdx do
      if previous.oracle.round == oracle.round &&
          previous.oracle.length != 0 && oracle.length != 0 &&
          start < previous.start + previous.oracle.length &&
          previous.start < start + oracle.length then
        throw (.overlappingContent j i)
    placements := placements.push ⟨oracle, start⟩
  return placements
/-! ### Round validation and preparation -/

private def checkRounds {F : Type} (config : Config) (rounds : Array (RoundInput F)) :
    Except Error Unit := do
  if rounds.size != config.oracles.size || !hasOpeningProfile config then throw .invalidConfig
  for (round, i) in rounds.zipIdx do
    let some layout := config.oracles[i]? | throw (.roundShape i)
    if round.round != i || round.logLength != messageLogLength config layout ||
        round.masked != (layout.logEarlyBatchSize == 1) then
      throw (.roundShape i)
    let size := 2 ^ round.logLength
    let padLength := if round.masked then config.queryCount else 0
    if round.pad.size != padLength || padLength > size ||
        round.blinder.map Array.size != (if round.masked then some size else none) then
      throw (.roundRandomness i)

private def copyBlock {F : Type} [Zero F] (message : Array F) (block : Placement F) : Array F :=
  Id.run do
    let mut message := message
    for j in [:block.oracle.length] do
      message := message.setIfInBounds (block.start + j) (block.oracle.values.getD j 0)
    return message

private def assembleMessage {F : Type} [Zero F] (round : RoundInput F)
    (blocks : Array (Placement F)) : Array F := Id.run do
  let size := 2 ^ round.logLength
  let copyBlocks := fun () => blocks.foldl copyBlock (Array.replicate size 0)
  let mut message := match blocks with
    | #[block] => if block.oracle.values.size == size then block.oracle.values else copyBlocks ()
    | _ => copyBlocks ()
  if round.masked then
    for (value, j) in round.pad.zipIdx do
      message := message.setIfInBounds (size - round.pad.size + j) value
    return message.reverse
  return message

/-- A oracle-layer witness as supplied to the shared opening, before attaching its transparents. -/
structure PreparedWitness (F : Type) where
  /-- The round messages in commitment order. -/
  messages : Array (Array F)
  /-- The optional blinder of each round, in commitment order. -/
  blinders : Array (Option (Array F))

private def assembleWitness {F : Type} [Zero F] (rounds : Array (RoundInput F))
    (placements : Array (Placement F)) : Except Error (PreparedWitness F) := do
  let messages ← rounds.mapM fun round => do
    let blocks := placements.filter (·.oracle.round == round.round)
    if blocks.isEmpty then throw (.emptyRound round.round)
    if blocks.any (·.oracle.masked) != round.masked then throw (.roundShape round.round)
    return assembleMessage round blocks
  return ⟨messages, rounds.map (·.blinder)⟩

/-- Check the oracle-layer round layout and prepare its commitment-order message and blinder
tables. -/
@[no_expose]
def prepareWitness {F : Type} [Zero F] (config : Config) (rounds : Array (RoundInput F))
    (oracles : Array (OracleInput F)) : Except Error (PreparedWitness F) := do
  checkRounds config rounds
  let placements ← checkedPlacements rounds oracles
  assembleWitness rounds placements

private def PreparedWitness.toRoundWitness {F : Type} [Zero F] (witness : PreparedWitness F)
    (config : Config) : RoundWitness F config where
  message i j := (witness.messages.getD i.val #[]).getD j.val 0
  mask i := (witness.blinders.getD i.val none).map fun blinder j => blinder.getD j.val 0

private def addBlock {F : Type} [Add F] [Zero F] (table values : Array F)
    (start length : Nat) : Array F := Id.run do
  let mut table := table
  for j in [:length] do
    let index := start + j
    table := table.setIfInBounds index (table.getD index 0 + values.getD j 0)
  return table

private def assembleRelation {F : Type} [AddMonoid F] [DecidableEq F] (config : Config)
    (rounds : Array (RoundInput F)) (placements : Array (Placement F))
    (relationIndex : Nat) (relation : RelationInput F) :
    Except Error (LiteralRelation F config) := do
  let mut tables : Array (Option (Array F)) := Array.replicate rounds.size none
  for (operand, j) in relation.operands.zipIdx do
    let some block := placements.find? fun placement =>
        placement.oracle.round == operand.round &&
          placement.oracle.blockOffset == operand.blockOffset &&
          placement.oracle.values.size == operand.transparent.size
      | throw (.unknownOperand relationIndex j)
    let some round := rounds[operand.round]? | throw (.unknownOperand relationIndex j)
    if !(operand.transparent.extract block.oracle.length operand.transparent.size).all (· == 0)
    then throw (.nonzeroTransparentTail relationIndex j)
    let table := match tables.getD operand.round none with
      | none => Array.replicate (2 ^ round.logLength) 0
      | some table => table
    let table := addBlock table operand.transparent block.start block.oracle.length
    tables := tables.setIfInBounds operand.round (some table)
  let committed := (rounds.zip tables).map fun (round, table) =>
    let table := table.getD #[]
    if round.masked then table.reverse else table
  return ⟨relation.claim, fun i j => (committed.getD i.val #[]).getD j.val 0⟩

/-- Assemble the oracle-layer witnesses and relations in the shared opening's commitment order.
The pad and blinder are supplied by the caller; preparation draws no randomness. -/
@[no_expose]
def prepareTables {F : Type} [AddMonoid F] [DecidableEq F] (config : Config)
    (rounds : Array (RoundInput F)) (oracles : Array (OracleInput F))
    (relations : Array (RelationInput F)) :
    Except Error (RoundWitness F config × List (LiteralRelation F config)) := do
  checkRounds config rounds
  let placements ← checkedPlacements rounds oracles
  let witness ← assembleWitness rounds placements
  let literalRelations ← relations.zipIdx.mapM fun (relation, i) =>
    assembleRelation config rounds placements i relation
  return (witness.toRoundWitness config, literalRelations.toList)

/-- Prepare oracle-layer rounds and batch their queued relations at challenge `μ`. The result
contains the combined claim and the tables consumed by the existing batched opening. -/
def prepare {F : Type} [CommRing F] [DecidableEq F] (config : Config)
    (rounds : Array (RoundInput F)) (oracles : Array (OracleInput F))
    (relations : Array (RelationInput F)) (μ : F) : Except Error (F × Array (RoundOracle F)) := do
  let (witness, literalRelations) ← prepareTables config rounds oracles relations
  let relation := combineRelations literalRelations μ
  return (relation.claim, prepareRoundOracles witness relation)

end Binius.Binius64.LiftedMultiOpening.RoundPreparation
