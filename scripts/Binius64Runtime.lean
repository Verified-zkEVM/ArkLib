/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
import ArkLib.ProofSystem.Binius.Binius64.Batched.Protocol
import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Spec
import ArkLib.ProofSystem.Binius.Binius64.Batched.Spec
import ArkLib.ProofSystem.Binius.Binius64.Batched.RoundPreparation
import ArkLib.ProofSystem.Binius.Binius64.PublicEvaluation.Spec
import Lean.Data.Json

/-!
# Binius64 oracle-opening conformance replay

Run the Lean encoder, prover and verifier on witnesses and verifier challenges from pinned
upstream tests and benchmarks. The capture records field values and oracle reads, not proof bytes.
-/

open Lean Binius.Binius64

namespace Binius64Runtime

open Interactive OracleComp
open Binius.Binius64.Opening (Move protocolSpecOf)

private structure Config where
  logDimension : Nat
  logInvRate : Nat
  logBatchSize : Nat
  foldArities : List Nat
  queryCount : Nat
  deriving FromJson

private def Config.toFri (config : Config) : AdditiveFri.Config :=
  ⟨config.logDimension, config.logInvRate, config.logBatchSize,
    config.foldArities, config.queryCount⟩

private structure Openings where
  indices : Array Nat
  answers : Array (Array String)
  deriving FromJson

private structure Fixture where
  config : Config
  message : Array String
  challenges : Array String
  codewords : Array (Array String)
  leafSizes : Array Nat
  queryIndices : Array Nat
  openings : Array Openings
  finalValue : String
  deriving FromJson

private structure OracleLayout where
  logLift : Nat
  logEarlyBatchSize : Nat
  logLaterBatchSize : Nat
  deriving FromJson

private def OracleLayout.toBatch (layout : OracleLayout) : AdditiveFri.Batch.OracleLayout :=
  ⟨layout.logLift, layout.logEarlyBatchSize, layout.logLaterBatchSize⟩

private structure BatchConfig where
  logDimension : Nat
  logInvRate : Nat
  oracles : Array OracleLayout
  foldArities : List Nat
  queryCount : Nat
  deriving FromJson

private def BatchConfig.toFri (config : BatchConfig) : AdditiveFri.Batch.Config :=
  ⟨config.logDimension, config.logInvRate, config.oracles.map OracleLayout.toBatch,
    config.foldArities, config.queryCount⟩

private structure BatchFixture where
  config : BatchConfig
  messages : Array (Array String)
  challenges : Array String
  codewords : Array (Array String)
  leafSizes : Array Nat
  queryIndices : Array Nat
  openings : Array Openings
  finalValue : String
  deriving FromJson

private def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def parseHex (format : String) (maxDigits : Nat) (s : String) : Except String Nat := do
  let digits ← match s.toList with
    | '0' :: 'x' :: digits => pure digits
    | _ => throw s!"expected a hexadecimal {format}, got {s}"
  if digits.isEmpty || digits.length > maxDigits then
    throw s!"not a {format}: {s}"
  digits.foldlM (init := 0) fun n c =>
    match hexDigit c with
    | some d => pure (16 * n + d)
    | none => throw s!"invalid hexadecimal digit: {c}"

private def parseField (s : String) : Except String Ghash := do
  let n ← parseHex "128-bit GHASH element" 32 s
  return BF128Ghash.ofBitVec (BitVec.ofNat 128 n)

private def require (passed : Bool) (description : String) : Except String Unit :=
  unless passed do throw description

private def someOrError {α : Type} (value : Option α) (description : String) :
    Except String α :=
  match value with
  | some x => .ok x
  | none => .error description

private structure OracleRead where
  oracle : Nat
  index : Nat
  value : Ghash
  deriving BEq

private def checkBlock (round width : Nat) (indices : Array Nat) (codewords : Array (Array Ghash))
    (openings : Array Openings) : Except String (Array (Array Ghash)) := do
  let oracle ← someOrError codewords[round]? "missing oracle word"
  let expected ← someOrError openings[round]? "missing recorded openings"
  require (indices == expected.indices) s!"oracle {round}: routed indices differ"
  let actual := indices.map fun i => oracle.extract (i * width) ((i + 1) * width)
  let answers ← expected.answers.mapM (·.mapM parseField)
  require (actual == answers) s!"oracle {round}: returned symbols differ"
  return answers

private def blockReadOrder (oracle width : Nat) (indices : Array Nat)
    (answers : Array (Array Ghash)) : Array OracleRead :=
  (indices.zip answers).flatMap fun (index, block) =>
    block.zipIdx.map fun (value, lane) => ⟨oracle, index * width + lane, value⟩

private def checkOpenings (config : AdditiveFri.Config) (leafSizes queryIndices : Array Nat)
    (openings : Array Openings) (codewords : Array (Array Ghash)) :
    Except String Unit := do
  let widths := (2 ^ config.logBatchSize) :: config.foldArities.map (2 ^ ·)
  let terminalWidth := 2 ^ (config.logDimension - config.foldArities.sum)
  require (leafSizes == (widths ++ [terminalWidth]).toArray) "oracle leaf sizes differ"
  require (openings.size == widths.length) "number of opened oracles differs"
  let mut indices := queryIndices
  for (width, round) in widths.zipIdx do
    if round != 0 then
      indices := indices.map (· / width)
    let _ ← checkBlock round width indices codewords openings

private def checkBatchOpenings (config : AdditiveFri.Batch.Config)
    (leafSizes queryIndices : Array Nat)
    (openings : Array Openings) (codewords : Array (Array Ghash)) :
    Except String (Array OracleRead) := do
  let inputWidths := config.oracles.map (fun layout => 2 ^ layout.logBatchSize)
  let foldWidths := config.foldArities.toArray.map (2 ^ ·)
  let terminalWidth := 2 ^ (config.logDimension - config.foldArities.sum)
  require (leafSizes == inputWidths ++ foldWidths ++ #[terminalWidth])
    "batch oracle leaf sizes differ"
  require (openings.size == inputWidths.size + foldWidths.size)
    "number of batch opened oracles differs"
  let mut reads := #[]
  for (layout, i) in config.oracles.zipIdx do
    let width := 2 ^ layout.logBatchSize
    let indices := queryIndices.map layout.lowerIndex
    let answers ← checkBlock i width indices codewords openings
    reads := reads ++ blockReadOrder i width indices answers
  let mut indices := queryIndices
  for (width, i) in foldWidths.zipIdx do
    indices := indices.map (· / width)
    let oracle := config.oracles.size + i
    let answers ← checkBlock oracle width indices codewords openings
    reads := reads ++ blockReadOrder oracle width indices answers
  return reads

private def checkCodewords (actual expected : Array (Array Ghash)) : Except String Unit := do
  require (actual.size == expected.size) "number of committed words differs"
  for i in [:actual.size] do
    require (actual[i]? == expected[i]?) s!"committed word {i} differs"

private def replay (fixture : Fixture) : Except String Unit := do
  let config := fixture.config.toFri
  let message ← fixture.message.mapM parseField
  let challenges ← fixture.challenges.mapM parseField
  let expected ← fixture.codewords.mapM (·.mapM parseField)
  let input ← someOrError
    (Encoding.encodeInterleaved config.logDimension config.logInvRate config.logBatchSize message)
    "the encoder rejected the fixture"
  require (some input == expected[0]?) "interleaved input encoding differs"
  let folds ← someOrError (AdditiveFri.prove config gaoMateerTwiddle input challenges)
    "the prover rejected the fixture"
  let actual := #[input] ++ folds
  checkCodewords actual expected
  let finalValue ← parseField fixture.finalValue
  require (AdditiveFri.verify config gaoMateerTwiddle input challenges folds fixture.queryIndices ==
    some finalValue) "the verifier did not return the reference FRI evaluation"
  checkOpenings config fixture.leafSizes fixture.queryIndices fixture.openings actual

private def replayBatch (fixture : BatchFixture) : Except String Unit := do
  let config := fixture.config.toFri
  require (config.oracles.size == fixture.messages.size) "batch message count differs"
  let inputs ← (config.oracles.zip fixture.messages).mapM fun (layout, values) => do
    let message ← values.mapM parseField
    someOrError (Encoding.encodeInterleaved (config.logDimension - layout.logLift)
      config.logInvRate layout.logBatchSize message) "an input encoder rejected the fixture"
  let challenges ← fixture.challenges.mapM parseField
  let folded ← someOrError (AdditiveFri.Batch.prove config gaoMateerTwiddle inputs challenges)
    "the batch prover rejected the fixture"
  let actual := inputs ++ folded
  let expected ← fixture.codewords.mapM (·.mapM parseField)
  checkCodewords actual expected
  let _ ← checkBatchOpenings config fixture.leafSizes fixture.queryIndices fixture.openings actual
  let finalValue ← parseField fixture.finalValue
  require (AdditiveFri.Batch.verify config gaoMateerTwiddle inputs challenges folded
    fixture.queryIndices == some finalValue) "the batch verifier disagreed with the FRI evaluation"

private structure CaptureEvent where
  event : String
  value : Json
  deriving FromJson

private structure OpeningInput where
  nPack : Nat
  witness : Array String
  evaluationPoint : Array String
  claimedValue : String
  deriving FromJson

private structure PublicEvalInput where
  publicWords : Array String
  evaluationPoint : Array String
  packedLog : Nat
  claimedValue : String
  deriving FromJson

private structure PublicEvalOutput where
  packedEvaluation : String
  multiplierEvaluation : String
  scaledEvaluation : String
  deriving FromJson

private structure RingSwitchEvent where
  partialEvaluations : Array String
  challenges : Array String
  multiplier : Array String
  sumcheckClaim : String
  deriving FromJson

private structure SumcheckRoundEvent where
  coefficients : Array String
  challenge : String
  deriving FromJson

private structure OracleEvent where
  leafSize : Nat
  values : Array String
  deriving FromJson

private structure RoundOracleEvent where
  message : Array String
  mask : Option (Array String)
  transparent : Array String
  deriving FromJson

private def RoundOracleEvent.decode (oracle : RoundOracleEvent) :
    Except String (Batched.RoundOracle Ghash) := do
  return {
    message := ← oracle.message.mapM parseField
    mask := ← oracle.mask.mapM (·.mapM parseField)
    transparent := ← oracle.transparent.mapM parseField
  }

private structure BatchedOpeningInput where
  claim : String
  oracles : Array RoundOracleEvent
  deriving FromJson

private structure NativeOracleEvent where
  round : Nat
  length : Nat
  masked : Bool
  blockOffset : Nat
  values : Array String
  deriving FromJson

private structure NativeRoundEvent where
  round : Nat
  logLength : Nat
  masked : Bool
  pad : Array String
  deriving FromJson

private structure NativeOperandEvent where
  round : Nat
  blockOffset : Nat
  transparent : Array String
  deriving FromJson

private structure NativeRelationEvent where
  claim : String
  operands : Array NativeOperandEvent
  deriving FromJson

private structure MaskFoldEvent where
  claim : String
  challenge : String
  deriving FromJson

private def eventsAs {α : Type} [FromJson α] (name : String)
    (events : Array CaptureEvent) : Except String (Array α) :=
  (events.filter (·.event == name)).mapM fun e => fromJson? e.value

private def oneEvent {α : Type} [FromJson α] (name : String)
    (events : Array CaptureEvent) : Except String α := do
  let values ← eventsAs (α := α) name events
  require (values.size == 1) s!"expected exactly one {name} event"
  someOrError values[0]? s!"missing {name} event"

private structure OpeningTranscript where
  rounds : Array SumcheckRoundEvent
  oracles : Array OracleEvent
  queryIndices : Array Nat
  openings : Array Openings
  terminal : Array Ghash
  finalValue : Ghash
  accepted : Bool

private def readOpeningTranscript (events : Array CaptureEvent) :
    Except String OpeningTranscript := do
  let _ ← oneEvent (α := String) "relationChallenge" events >>= parseField
  return {
    rounds := ← eventsAs "sumcheckRound" events
    oracles := ← eventsAs "oracle" events
    queryIndices := ← eventsAs "queryIndex" events
    openings := ← eventsAs "queryAnswers" events
    terminal := ← oneEvent (α := Array String) "terminalWord" events >>= (·.mapM parseField)
    finalValue := ← oneEvent (α := String) "finalValue" events >>= parseField
    accepted := ← oneEvent "accepted" events
  }

private def OpeningTranscript.challenges (trace : OpeningTranscript) :
    Except String (Array Ghash) :=
  trace.rounds.mapM (fun round => parseField round.challenge)

private def OpeningTranscript.leafSizes (trace : OpeningTranscript) : Array Nat :=
  trace.oracles.map (·.leafSize)

private def checkRounds (rounds : Array SumcheckRoundEvent)
    (actual : Array (CompressedSumcheck.RoundMessage Ghash)) : Except String Unit := do
  require (actual.size == rounds.size) "sumcheck message count differs"
  for ((expected, msg), i) in (rounds.zip actual).zipIdx do
    let coefficients ← expected.coefficients.mapM parseField
    require (coefficients == #[msg.constant, msg.linear]) s!"sumcheck round {i} differs"

private def OpeningTranscript.checkWords (trace : OpeningTranscript)
    (actual : Array (Array Ghash)) : Except String Unit := do
  let expected ← trace.oracles.mapM (·.values.mapM parseField)
  checkCodewords actual expected
  require (actual.back? == some trace.terminal) "disclosed terminal word differs"

private def OpeningTranscript.checkResult (trace : OpeningTranscript) (result : Option Ghash) :
    Except String Unit :=
  require (result.isSome == trace.accepted && result == some trace.finalValue)
    "the verifier did not agree with the Rust accept result and final evaluation"

private abbrev ReadTrace := StateT (Array OracleRead) (Except String)

private def loggedRead (words : Array (Array Ghash)) (oracle index : Nat) : ReadTrace Ghash := do
  let value ← someOrError (words[oracle]?.bind (·[index]?))
    s!"missing symbol at oracle {oracle}, index {index}"
  modify (·.push ⟨oracle, index, value⟩)
  return value

/-- Interpret the public messages and challenges on the typed batched suffix schedule. -/
private def suffixView (queries : Array Nat) :
    (moves : List Move) → List (CompressedSumcheck.RoundMessage Ghash) → List Ghash →
      Except String (ViewTranscript (protocolSpecOf Ghash moves))
  | [], [], [] => pure ⟨⟩
  | [], _, _ => throw "unused round messages or challenges in the suffix view"
  | .polynomial :: moves, msg :: rounds, challenges => do
    return ⟨msg, ← suffixView queries moves rounds challenges⟩
  | .polynomial :: _, [], _ => throw "missing polynomial in the suffix view"
  | .word _ :: moves, rounds, challenges => do
    return ⟨(), ← suffixView queries moves rounds challenges⟩
  | .fieldChallenge :: moves, rounds, ch :: challenges => do
    return ⟨ch, ← suffixView queries moves rounds challenges⟩
  | .fieldChallenge :: _, _, [] => throw "missing challenge in the suffix view"
  | .queryChallenge n count :: moves, rounds, challenges => do
    require (queries.size == count) "wrong query count in the suffix view"
    if h : ∀ i : Fin count, queries.getD i.val (2 ^ n) < 2 ^ n then
      return ⟨fun i => ⟨queries.getD i.val (2 ^ n), h i⟩,
        ← suffixView queries moves rounds challenges⟩
    else
      throw "query outside the domain in the suffix view"

/-- Log a query to a sent oracle, decoding its place in the path bundle. -/
private def loggedSent (words : Array (Array Ghash)) :
    (moves : List Move) → (view : ViewTranscript (protocolSpecOf Ghash moves)) →
    (oracle : Nat) → (query : (oracleMessageBundle (protocolSpecOf Ghash moves) view.path).Query) →
      ReadTrace ((oracleMessageBundle (protocolSpecOf Ghash moves) view.path).spec query)
  | [], _, _, q => nomatch q
  | .polynomial :: moves, ⟨_, view⟩, oracle, q => loggedSent words moves view oracle q
  | .word _ :: _, ⟨_, _⟩, oracle, .inl index => loggedRead words oracle index.val
  | .word _ :: moves, ⟨_, view⟩, oracle, .inr q => loggedSent words moves view (oracle + 1) q
  | .fieldChallenge :: moves, ⟨_, view⟩, oracle, q => loggedSent words moves view oracle q
  | .queryChallenge _ _ :: moves, ⟨_, view⟩, oracle, q => loggedSent words moves view oracle q

/-- Run the typed verifier with a trace of every input or prover-oracle symbol it reads. -/
private def verifyBatchedReads (config : AdditiveFri.Batch.Config) (words : Array (Array Ghash))
    (stmt : Batched.SuffixStatement Ghash config)
    (rounds : Array (CompressedSumcheck.RoundMessage Ghash)) (challenges : Array Ghash)
    (queries : Array Nat) : Except String (Option Unit × Array OracleRead) := do
  let moves := Batched.suffixSchedule config
  let view ← suffixView queries moves rounds.toList challenges.toList
  let proto := protocolSpecOf Ghash moves
  let impl : QueryImpl (pathBundle (Batched.inputOracle Ghash config) proto
        view.path).spec ReadTrace :=
    ⟨fun q => match q with
      | .inl ⟨oracle, index⟩ => loggedRead words oracle.val index.val
      | .inr q => loggedSent words moves view config.oracles.size q⟩
  let verifier := Batched.suffixVerifier config gaoMateerTwiddle
  (simulateQ impl (verifier.verify stmt view).run).run #[]

private def replayPublicEvaluation (events : Array CaptureEvent) : Except String Unit := do
  let input ← oneEvent (α := PublicEvalInput) "publicEvalInput" events
  let output ← oneEvent (α := PublicEvalOutput) "publicEvalOutput" events
  let head ← oneEvent (α := RingSwitchEvent) "ringSwitch" events
  let rounds ← eventsAs (α := SumcheckRoundEvent) "publicSumcheckRound" events
  let words ← input.publicWords.mapM fun s => UInt64.ofNat <$> parseHex "64-bit word" 16 s
  let point ← input.evaluationPoint.mapM parseField
  let row ← head.challenges.mapM parseField
  require (row.size == 7) "expected seven public ring-switching row challenges"
  let rowChallenge := fun (i : Fin 7) => row[i.val]?.getD 0
  let n := PublicEvaluation.packedLog words.size
  require (n == input.packedLog) "public packed arity differs"
  let challenges ← rounds.mapM (fun round => parseField round.challenge)
  let messages ← someOrError (PublicEvaluation.prove words point rowChallenge challenges)
    "Lean rejected the public evaluation input"
  let claim ← parseField input.claimedValue
  require (messages.claim == claim) "public evaluation claim differs"
  let columns ← head.partialEvaluations.mapM parseField
  require (Array.ofFn messages.columns == columns) "public ring-switching columns differ"
  let z := PublicEvaluation.packedPoint n point
  let multiplier := RingSwitch.multiplierTable (2 ^ n) z Fin.elim0 rowChallenge
  let table ← head.multiplier.mapM parseField
  require (Array.ofFn (multiplier ∘ finFunctionFinEquiv.symm) == table)
    "public ring-switching multiplier differs"
  let target ← parseField head.sumcheckClaim
  require (RingSwitch.headVerify (PublicEvaluation.packingPoint point) claim messages.columns
    rowChallenge == some target) "public ring-switching target differs"
  checkRounds rounds messages.rounds
  let expected : PublicEvaluation.Evaluation := {
    packed := ← parseField output.packedEvaluation
    multiplier := ← parseField output.multiplierEvaluation
    extended := ← parseField output.scaledEvaluation }
  let verify := PublicEvaluation.verify words point rowChallenge challenges
  require (verify messages == some expected) "public terminal factors or scaled evaluation differ"
  require ((verify { messages with claim := claim + 1 }).isNone)
    "public verifier accepted a changed local claim"

private def replayOpening (events : Array CaptureEvent) : Except String Unit := do
  let cfg ← oneEvent (α := Config) "friConfig" events
  let source ← oneEvent (α := OpeningInput) "openingInput" events
  let openingEvents := (events.toList.dropWhile (·.event != "openingInput")).toArray
  let ringSwitch ← oneEvent (α := RingSwitchEvent) "ringSwitch" openingEvents
  let trace ← readOpeningTranscript events
  let config := cfg.toFri
  let n := config.challengeCount
  let point ← source.evaluationPoint.mapM parseField
  require (7 + n ≤ point.size) "source evaluation point is too short"
  let s := point.size - (7 + n)
  let claim ← parseField source.claimedValue
  let statement : RingSwitch.Statement n s :=
    ⟨fun i => point[i.val]?.getD 0, fun i => point[7 + i.val]?.getD 0,
      fun i => point[7 + n + i.val]?.getD 0, source.nPack, claim⟩
  let packed ← source.witness.mapM parseField
  let rowChallenges ← ringSwitch.challenges.mapM parseField
  require (rowChallenges.size == 7) "expected seven row challenges"
  let rowChallenge := fun (i : Fin 7) => rowChallenges[i.val]?.getD 0
  let challenges ← trace.challenges
  let (input, messages) ← someOrError
    (RingSwitch.prove statement config packed rowChallenge challenges)
    "the opening prover rejected the fixture"
  let columns ← ringSwitch.partialEvaluations.mapM parseField
  require (Array.ofFn messages.columns == columns) "ring-switching columns differ"
  let multiplier ← ringSwitch.multiplier.mapM parseField
  let table := RingSwitch.multiplierTable source.nPack statement.packedPoint
    statement.surplusPoint rowChallenge
  require (Array.ofFn (table ∘ finFunctionFinEquiv.symm) == multiplier)
    "prefix multiplier table differs"
  let expectedTarget ← parseField ringSwitch.sumcheckClaim
  require (RingSwitch.headVerify statement.packingPoint claim messages.columns rowChallenge ==
    some expectedTarget) "ring-switching claim differs"
  checkRounds trace.rounds messages.opening.rounds
  let actual := #[input] ++ messages.opening.folds
  trace.checkWords actual
  checkOpenings config trace.leafSizes trace.queryIndices trace.openings actual
  let result := RingSwitch.verify statement config input rowChallenge challenges
    messages trace.queryIndices
  trace.checkResult result

private def replayRoundPreparation (events : Array CaptureEvent) (config : AdditiveFri.Batch.Config)
    (expectedClaim : Ghash) (expected : Array (Batched.RoundOracle Ghash)) :
    Except String (Ghash × Array (Batched.RoundOracle Ghash)) := do
  let rawOracles ← eventsAs (α := NativeOracleEvent) "nativeOracle" events
  let rawRounds ← eventsAs (α := NativeRoundEvent) "nativeRound" events
  let rawRelations ← eventsAs (α := NativeRelationEvent) "nativeRelation" events
  let oracles : Array (Batched.RoundPreparation.OracleInput Ghash) ←
    rawOracles.mapM fun oracle => do
      return ⟨oracle.round, oracle.length, oracle.masked, oracle.blockOffset,
        ← oracle.values.mapM parseField⟩
  let rounds : Array (Batched.RoundPreparation.RoundInput Ghash) ←
    rawRounds.mapM fun round => do
      let oracle ← someOrError expected[round.round]? "missing captured blinder for native round"
      let pad ← round.pad.mapM parseField
      return ⟨round.round, round.logLength, round.masked, pad, oracle.mask⟩
  let relations : Array (Batched.RoundPreparation.RelationInput Ghash) ←
    rawRelations.mapM fun relation => do
      let operands ← relation.operands.mapM fun operand => do
        return ⟨operand.round, operand.blockOffset, ← operand.transparent.mapM parseField⟩
      return ⟨← parseField relation.claim, operands⟩
  let mu ← oneEvent (α := String) "relationChallenge" events >>= parseField
  let (claim, prepared) ←
    (Batched.RoundPreparation.prepare config rounds oracles relations mu).mapError fun e =>
      s!"the native round preparation failed: {repr e}"
  require (claim == expectedClaim) "native relation batching claim differs"
  require (prepared.size == expected.size) "prepared native round count differs"
  for ((a, b), i) in (prepared.zip expected).zipIdx do
    require (a.message == b.message) s!"native round {i} message placement differs"
    require (a.transparent == b.transparent) s!"native round {i} combined multiplier differs"
    require (a.mask == b.mask) s!"native round {i} mask differs"
  return (claim, prepared)

private def replayBatchedOpening (events : Array CaptureEvent) : Except String Unit := do
  let configJson ← oneEvent (α := Json) "friConfig" events
  let cfg : BatchConfig ← fromJson? configJson
  let config := cfg.toFri
  let nFinalChallenges ← configJson.getObjValAs? Nat "nFinalChallenges"
  require (nFinalChallenges == config.logDimension - config.foldArities.sum)
    "number of terminal fold challenges differs"
  let source ← oneEvent (α := BatchedOpeningInput) "basefoldInput" events
  let expectedClaim ← parseField source.claim
  let expected ← source.oracles.mapM RoundOracleEvent.decode
  let nativeTags := #["nativeOracle", "nativeRound", "nativeRelation"]
  let (claim, oracles) ←
    if events.any (fun e => nativeTags.contains e.event) then
      replayRoundPreparation events config expectedClaim expected
    else pure (expectedClaim, expected)
  require (Batched.honestClaim oracles == claim) "prepared product-sum claim differs"
  let maskEvents ← eventsAs (α := MaskFoldEvent) "maskFold" events
  let (maskClaim, gamma) ← match maskEvents.toList with
    | [] => pure (none, none)
    | [fold] => pure (some (← parseField fold.claim), some (← parseField fold.challenge))
    | _ => throw "expected at most one maskFold event"
  let target ← oneEvent (α := String) "openingTarget" events >>= parseField
  let trace ← readOpeningTranscript events
  let challenges ← trace.challenges
  let inputs ← someOrError (Batched.encode config oracles)
    "the batched opening encoder rejected the fixture"
  let proof ← someOrError (Batched.prove config gaoMateerTwiddle oracles inputs gamma
    challenges) "the batched opening prover rejected the fixture"
  require (proof.maskClaim == maskClaim) "mask claim differs"
  require (Batched.openingTarget claim gamma proof.maskClaim == some target)
    "sumcheck target after the mask fold differs"
  checkRounds trace.rounds proof.messages.rounds
  let words := inputs ++ proof.messages.folds
  trace.checkWords words
  let expectedReads ← checkBatchOpenings config trace.leafSizes trace.queryIndices
    trace.openings words
  let terminalOracle := config.oracles.size + config.foldArities.length
  let terminalReads := trace.terminal.zipIdx.map fun (value, index) =>
    (⟨terminalOracle, index, value⟩ : OracleRead)
  let transparents := oracles.map (·.transparent)
  let typedRelation : Batched.LiteralRelation Ghash config :=
    ⟨claim, fun round index => (transparents[round.val]?.bind (·[index.val]?)).getD 0⟩
  let (result, reads) ← verifyBatchedReads config words
    ⟨typedRelation, proof.maskClaim.bind fun c => gamma.map (c, ·)⟩
    proof.messages.rounds challenges trace.queryIndices
  require (result.isSome == trace.accepted) "the typed verifier disagrees with Rust acceptance"
  require (reads == expectedReads ++ terminalReads)
    "the typed verifier read different symbols or used a different order"
  let evaluateMultiplier := Batched.evaluateMultiplier config transparents
  let verify := Batched.verify config gaoMateerTwiddle claim evaluateMultiplier
    inputs gamma challenges
  trace.checkResult (verify proof trace.queryIndices)
  let wrongMaskClaim := if proof.maskClaim.isSome then none else some 0
  require ((verify {proof with maskClaim := wrongMaskClaim} trace.queryIndices).isNone)
    "the verifier accepted a missing or unexpected mask claim"
  let missingTerminal := {proof.messages with folds := proof.messages.folds.pop}
  require ((verify {proof with messages := missingTerminal} trace.queryIndices).isNone)
    "the verifier accepted an opening without the terminal word"
  unless trace.queryIndices.isEmpty do
    let badQueries := trace.queryIndices.set! 0 (2 ^ config.toFri.logLength)
    require ((verify proof badQueries).isNone) "the verifier accepted an out-of-domain query"

private def replayOpeningLines (input : String) : Except String Unit := do
  let lines := (input.splitOn "\n").filter (!·.isEmpty)
  let events ← lines.toArray.mapM (fun line => Json.parse line >>= fromJson?)
  if events.any (·.event == "basefoldInput") then
    replayBatchedOpening events
  else
    let publicTags := #["publicEvalInput", "publicSumcheckRound", "publicEvalOutput"]
    if events.any (fun e => publicTags.contains e.event) then
      replayPublicEvaluation (events.toList.takeWhile (·.event != "openingInput")).toArray
    replayOpening events

private def replayFriJSON (input : String) : Except String Unit := do
  let fixture ← Json.parse input
  if (fixture.getObjVal? "messages").isOk then
    fromJson? fixture >>= replayBatch
  else
    fromJson? fixture >>= replay

/-- Regenerate oracle words, replay each query, and compare the final evaluation. -/
def run (paths : List String) : IO Unit := do
  if paths.isEmpty then
    throw (IO.userError "usage: lake exe binius64-runtime FIXTURE [FIXTURE ...]")
  for path in paths do
    let input ← IO.FS.readFile path
    let check := if path.endsWith ".jsonl" then replayOpeningLines input else replayFriJSON input
    match check with
    | .error e => throw (IO.userError s!"{path}: {e}")
    | .ok () => IO.println s!"{path}: oracle-layer outputs match"

end Binius64Runtime

def main (paths : List String) : IO Unit := Binius64Runtime.run paths
