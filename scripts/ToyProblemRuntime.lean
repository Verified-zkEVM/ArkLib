/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/

import ArkLib.Data.Probability.KoalaBear
import ArkLib.ProofSystem.ToyProblem.Codegen
import VCVio.OracleComp.RunIO

/-!
# Compiled toy-problem runtime checks

This executable compiles and runs sextic arithmetic, the executable interleaved Reed–Solomon
extraction path, and the two toy-problem protocols of [ABF26] §6 on the interaction layer:
Construction 6.2 (`ToyProblem.Spec.combineAndSpotCheck`) and Construction 6.9
(`ToyProblem.SimplifiedIOR.combinationRound`). The honest prover runs against the oracle verifier,
and the sampler `Choreo.uniformDraw` draws every challenge. Fixed runs answer the sampler's calls to
the uniform-selection oracle from a list of numbers. Random runs answer them with `IO.rand` through
`OracleComp.runIO`.

The fixture is the interleaved Reed–Solomon code over `ZMod 17` with `s = 2` rows, message length
`k = 4` and four evaluation points. This is not a coverage gap: the security theorems are
parametric in the code, the radius and the repetition count, so they already apply at production
sizes and need no evaluation. What is missing at production sizes is a numeric error value, which
needs the MCA and CA capacity bounds of `ArkLib/Data/CodingTheory/ProximityGap/CapacityBounds`.
Those bounds live outside the toy-problem import cone.

## Main definitions

* `ToyProblemRuntime.fixedRun`, `ToyProblemRuntime.randomRun`: the honest run of Construction 6.2
  with the challenges drawn from a list of numbers, and with random challenges in `IO`.
* `ToyProblemRuntime.fixedSimplifiedRun`: the honest run of Construction 6.9 with fixed coins.
* `ToyProblemRuntime.virtualOracleQuery`: the query program for the combined word that the oracle
  verifier of Construction 6.9 exports, run with a log of its input reads.
* `ToyProblemRuntime.run`: the compiled checks.
-/

namespace ToyProblemRuntime

open Interactive Interaction OracleComp OracleSpec
open ToyProblem.Impl.IRS

/-- The field `ZMod 17` of the fixture. -/
abbrev TestField := ZMod 17

/-- `17` is prime, which gives `ZMod 17` its field structure. -/
instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The uniform sampler of `ZMod 17`, the one of `Fin 17`. -/
instance : SampleableType TestField := inferInstanceAs (SampleableType (Fin 17))

/-- Four distinct test evaluation points in `ZMod 17`. -/
def testDomain : Fin 4 ↪ TestField where
  toFun i := i.val
  inj' := by
    intro i j h
    apply Fin.ext
    have hv := congrArg ZMod.val h
    simpa [ZMod.val_natCast_of_lt (by omega : i.val < 17),
      ZMod.val_natCast_of_lt (by omega : j.val < 17)] using hv

/-- The two rows divide the message length. -/
theorem two_dvd_four : 2 ∣ 4 := by decide

/-- The first message `M₁`. -/
def messageOne : Fin 4 → TestField := ![1, 2, 3, 4]

/-- The second message `M₂`. -/
def messageTwo : Fin 4 → TestField := ![4, 3, 2, 1]

/-- The interleaved Reed–Solomon encoder of the fixture. -/
def encode : (Fin 4 → TestField) → Fin 4 → Fin 2 → TestField :=
  encoder 4 2 two_dvd_four testDomain

/-- The codeword `f₁ = encode M₁`. -/
def encodedOne : Fin 4 → Fin 2 → TestField := encode messageOne

/-- The codeword `f₂ = encode M₂`. -/
def encodedTwo : Fin 4 → Fin 2 → TestField := encode messageTwo

/-- The input: the constraint vector `v = 0` with values `μ₁ = μ₂ = 0`, and the two codewords. -/
def inputStatement : ToyProblem.Spec.Statement (F := TestField) 4 ×
    (∀ i, ToyProblem.Spec.OracleStatement (Fin 4) (Fin 2 → TestField) i) :=
  ((0, 0, 0), ![encodedOne, encodedTwo])

/-- The honest witness `(M₁, M₂)`. -/
def witness : ToyProblem.Spec.Witness (F := TestField) 4 := ![messageOne, messageTwo]

/-- The fixed combination challenge `γ = 3`. -/
def gamma : TestField := 3

/-- The honest combined message `M₁ + γ M₂`. -/
def combinedMessage : Fin 4 → TestField := messageOne + gamma • messageTwo

/-- Answer each call to the uniform-selection oracle with the next number of the list, reduced
into range, and with `0` once the list is empty. -/
def listCoins : QueryImpl unifSpec (StateM (List ℕ)) where
  toFun n := do
    match ← get with
    | [] => pure ⟨0, Nat.succ_pos n⟩
    | c :: rest => do
      set rest
      pure ⟨c % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- Run a computation over the uniform-selection oracle with the numbers `coins`. -/
def runWithCoins {α : Type} (program : ProbComp α) (coins : List ℕ) : α :=
  (simulateQ listCoins program).run' coins

/-- The honest run of Construction 6.2 on the fixture with one spot check, as a computation over
the uniform-selection oracle. -/
def honestRun :=
  simulateQ (QueryImpl.id' unifSpec + QueryImpl.mk
      (Choreo.uniformDraw (ToyProblem.Spec.toyProtocolSpec (Fin 4) TestField 4 1)))
    ((ToyProblem.Spec.oracleReduction (ι := Fin 4) (A := Fin 2 → TestField) 4 1
      encode).runOutcome inputStatement.1 inputStatement.2 witness)

/-- Run `honestRun` with the challenges drawn from the numbers `coins`. -/
def fixedRun (coins : List ℕ) := runWithCoins honestRun coins

/-- Run `honestRun` with random challenges. -/
def randomRun := OracleComp.runIO honestRun

/-- The honest run of Construction 6.9 on the fixture, with the challenge drawn from `coins`. -/
def fixedSimplifiedRun (coins : List ℕ) :=
  runWithCoins (simulateQ (QueryImpl.id' unifSpec + QueryImpl.mk
      (Choreo.uniformDraw (ToyProblem.SimplifiedIOR.combinationProtocolSpec TestField)))
    ((ToyProblem.SimplifiedIOR.oracleReduction (ι := Fin 4) (F := TestField)
      (A := Fin 2 → TestField) 4).runOutcome inputStatement.1 inputStatement.2 witness)) coins

/-- The verifier's decision in Construction 6.2 on the transcript `(γ, g, xs)`. -/
def decision (g : Fin 4 → TestField) (xs : Fin 1 → Fin 4) :=
  (ToyProblem.Spec.oracleVerifier (ι := Fin 4) (A := Fin 2 → TestField) 4 1 encode).decisionOn
    inputStatement ⟨gamma, ⟨g, ⟨xs, ⟨⟩⟩⟩⟩

/-- Run the executable straight-line extractor of Construction 6.2 on the transcript
`(γ, M₁ + γ M₂, 0)`. -/
def extractStraightline : Option (ToyProblem.Spec.Witness (F := TestField) 4) :=
  runWithCoins (straightlineExtractor 4 2 1 two_dvd_four testDomain inputStatement
    ⟨gamma, ⟨combinedMessage, ⟨fun _ => 0, ⟨⟩⟩⟩⟩ ()).run []

/-- Run the executable round-by-round extractor of Construction 6.2 on the same transcript. -/
def extractRbr : ToyProblem.Spec.Witness (F := TestField) 4 :=
  rbrExtractor 4 2 1 two_dvd_four testDomain inputStatement
    ⟨gamma, ⟨combinedMessage, ⟨fun _ => 0, ⟨⟩⟩⟩⟩ ()

/-- Run the executable straight-line extractor of Construction 6.9 on the challenge `γ` and the
output witness `M₁ + γ M₂`. -/
def extractSimplifiedStraightline : Option (ToyProblem.Spec.Witness (F := TestField) 4) :=
  runWithCoins (simplifiedStraightlineExtractor 4 2 two_dvd_four testDomain inputStatement
    ⟨gamma, ⟨⟩⟩ combinedMessage).run []

/-- Run the executable round-by-round extractor of Construction 6.9 on the same input. -/
def extractSimplifiedRbr : ToyProblem.Spec.Witness (F := TestField) 4 :=
  simplifiedRbrExtractor 4 2 two_dvd_four testDomain inputStatement ⟨gamma, ⟨⟩⟩ combinedMessage

/-- Whether a witness is the honest pair `(M₁, M₂)`. -/
def isHonest (w : ToyProblem.Spec.Witness (F := TestField) 4) : Bool :=
  w 0 == messageOne && w 1 == messageTwo

/-- Whether a word is the combined word `f₁ + γ' f₂`. -/
def isCombinedWord (γ' : TestField) (w : Fin 4 → Fin 2 → TestField) : Bool :=
  (List.finRange 4).all fun j => w j == encodedOne j + γ' • encodedTwo j

/-- Sextic `KoalaBear.Ext6` multiplication and division round-trip. -/
def fieldArithmeticPasses : Bool :=
  let x : KoalaBear.Ext6 := CompPoly.Extension.Ext.ofFn fun i ↦ (i.val + 1 : ℕ)
  let y : KoalaBear.Ext6 := CompPoly.Extension.Ext.ofFn fun i ↦ (2 * i.val + 3 : ℕ)
  (x * y) / x == y

/-- Interleaved encoding followed by erasure decoding on all points returns the message. -/
def encodeDecodePasses : Bool :=
  erasureDecodeOrZero 4 2 two_dvd_four testDomain Finset.univ encodedOne == messageOne

/-- The scalar erasure decoder rejects an agreement set that is too small. -/
def rejectedErasurePasses : Bool :=
  ToyProblem.Spec.rsErasureDecoder 2 testDomain ({0} : Finset (Fin 4))
    (fun _ ↦ 0) == none

/-- The transition extractor recovers both messages from the honest combined message. -/
def transitionPasses : Bool :=
  isHonest (transitionExtractor 4 2 two_dvd_four testDomain inputStatement gamma combinedMessage)

/-- The transition extractor returns zero when the agreement set is empty. -/
def rejectedTransitionPasses : Bool :=
  let zeroMessage : Fin 4 → TestField := 0
  let nodes := gammaAgreementSet 4 2 two_dvd_four testDomain
    encodedOne encodedTwo 0 zeroMessage
  let extracted := transitionExtractor 4 2 two_dvd_four testDomain
    inputStatement 0 zeroMessage
  nodes.card == 0 && extracted 0 == 0 && extracted 1 == 0

/-- The honest run of Construction 6.2 with the coins `[3, 2]` draws `γ = 3` and `xs = ![2]`,
sends `M₁ + γ M₂`, and accepts. -/
def honestRunPasses : Bool :=
  let run := fixedRun [3, 2]
  let γ : TestField := run.1.1
  let g : Fin 4 → TestField := run.1.2.1
  let xs : Fin 1 → Fin 4 := run.1.2.2.1
  run.2.2.isSome && γ == gamma && g == combinedMessage && xs 0 == 2

/-- The honest run of Construction 6.9 with the coin `[5]` draws `γ = 5`, outputs the claim
`(0, 0)` about the combined word `f₁ + 5 f₂`, and hands the prover the witness `M₁ + 5 M₂`. -/
def simplifiedHonestRunPasses : Bool :=
  let run := fixedSimplifiedRun [5]
  let γ : TestField := run.1.1
  let proverWitness : Fin 4 → TestField := run.2.1.2
  γ == 5 && proverWitness == messageOne + γ • messageTwo &&
    match run.2.2 with
    | some out =>
        let claim : (Fin 4 → TestField) × TestField := out.1
        let words : ∀ i, ToyProblem.SimplifiedIOR.OutputOracleStatement (Fin 4)
          (Fin 2 → TestField) i := out.2
        claim == (0, 0) && isCombinedWord γ (words 0)
    | none => false

/-- The combined word's query at `x` reads both input words and makes no checks, and its data is
`f₁ + γ f₂`. -/
def combinedWordPasses : Bool :=
  (List.finRange 4).all fun j =>
    let answer := (ToyProblem.SimplifiedIOR.combineQuery (ι := Fin 4) (A := Fin 2 → TestField)
      gamma j).eval (c := .base _) inputStatement.2
    answer.1.isEmpty && answer.2 == encodedOne j + gamma • encodedTwo j &&
      (ToyProblem.SimplifiedIOR.combinedWord (ι := Fin 4) (A := Fin 2 → TestField) gamma).f
        inputStatement.2 0 j == encodedOne j + gamma • encodedTwo j

/-- Answer the queries of a bundle from `data`, and log each query. -/
def loggingAnswer {B : OracleBundle} (data : B.Data) :
    QueryImpl B.spec (StateM (List B.Query)) where
  toFun q := do
    modify (· ++ [q])
    pure (B.answer data q)

/-- Run the query program that the oracle verifier of Construction 6.9 exports for the output word
at `j`, after the challenge `γ = 3`. The program reads the input words and the oracle messages of
the transcript (there are none), answered from the fixture's codewords. The result is the answer
and the log of the input reads, in order. -/
def virtualOracleQuery (j : Fin 4) : (Fin 2 → TestField) × List (Option (Fin 2 × Fin 4)) :=
  let protocol := ToyProblem.SimplifiedIOR.combinationProtocolSpec TestField
  let tr : OracleTranscript protocol := ⟨gamma, ⟨⟩⟩
  let V := ToyProblem.SimplifiedIOR.oracleVerifier (ι := Fin 4) (F := TestField)
    (A := Fin 2 → TestField) 4
  let v := toView protocol tr
  let data : (pathBundle (ToyProblem.Spec.codewordPairSlot (Fin 4) (Fin 2 → TestField)).bundle
      protocol v.path).Data :=
    (inputStatement.2, viewMessages protocol tr)
  let r := ((simulateQ (loggingAnswer data) ((V.outputMap inputStatement.1 v).impl j)).run [] :
    Id _)
  let value : Fin 2 → TestField := r.1
  (value, r.2.map fun
    | .inl q => some (show Fin 2 × Fin 4 from q)
    | .inr _ => none)

/-- The oracle verifier of Construction 6.9 exports a query program for the combined word. At each
of the four positions `j`, the program returns `f₁ j + γ f₂ j`, agrees with the materialized data
of the same oracle map, and reads exactly `f₁ j` and then `f₂ j`. -/
def virtualOraclePasses : Bool :=
  let protocol := ToyProblem.SimplifiedIOR.combinationProtocolSpec TestField
  let tr : OracleTranscript protocol := ⟨gamma, ⟨⟩⟩
  let V := ToyProblem.SimplifiedIOR.oracleVerifier (ι := Fin 4) (F := TestField)
    (A := Fin 2 → TestField) 4
  let v := toView protocol tr
  let data : (pathBundle (ToyProblem.Spec.codewordPairSlot (Fin 4) (Fin 2 → TestField)).bundle
      protocol v.path).Data :=
    (inputStatement.2, viewMessages protocol tr)
  (List.finRange 4).all fun j =>
    let (value, reads) := virtualOracleQuery j
    let materialized : Fin 2 → TestField := (V.outputMap inputStatement.1 v).f data 0 j
    value == encodedOne j + gamma • encodedTwo j && value == materialized &&
      reads == [some (0, j), some (1, j)]

/-- Run the compiled check `ok`, and report it under `name`. -/
def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw <| IO.userError s!"toy-problem runtime check failed: {name}"
  IO.println s!"ok: {name}"

/-- The compiled checks. -/
def run : IO Unit := do
  check "KoalaBear.Ext6 arithmetic" fieldArithmeticPasses
  check "IRS s>1 encode/decode" encodeDecodePasses
  check "rejected erasure pattern" rejectedErasurePasses
  check "dynamic agreement extraction" transitionPasses
  check "rejected dynamic agreement" rejectedTransitionPasses
  check "C6.2 named straightline extractor" <| (extractStraightline.map isHonest) == some true
  check "C6.2 named RBR extractor" <| isHonest extractRbr
  check "C6.2 verifier accepts M₁ + γM₂ and rejects 0" <|
    (decision combinedMessage fun _ => 2).isSome && (decision 0 fun _ => 2).isNone
  check "C6.2 honest run with coins [3, 2] accepts and sends M₁ + γM₂" honestRunPasses
  check "C6.9 named straightline extractor" <|
    (extractSimplifiedStraightline.map isHonest) == some true
  check "C6.9 named RBR extractor" <| isHonest extractSimplifiedRbr
  check "C6.9 honest run with coin [5] outputs the combined word" simplifiedHonestRunPasses
  check "C6.9 combined-word oracle reads both input words" combinedWordPasses
  for j in List.finRange 4 do
    let reads := (virtualOracleQuery j).2.map fun
      | some q => s!"f{q.1.val + 1}({q.2.val})"
      | none => "message"
    IO.println s!"   exported query {j.val} reads {reads}"
  check "C6.9 exported virtual-oracle queries return f₁ + γf₂ with two reads each"
    virtualOraclePasses
  IO.setRandSeed 1789
  for _ in List.range 20 do
    let run ← randomRun
    unless run.2.2.isSome do
      let γ : TestField := run.1.1
      throw <| IO.userError
        s!"toy-problem runtime check failed: a random honest C6.2 run rejects at γ = {γ.val}"
  check "random honest C6.2 runs accept (20 runs)" true
  IO.println "toy-problem runtime checks passed"

end ToyProblemRuntime

/-- Run every compiled toy-problem check. -/
def main : IO Unit := ToyProblemRuntime.run
