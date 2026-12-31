/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.KnowledgeSoundness
public import PolyFun.PFunctor.Free.Cost.Measured

/-!
# Knowledge soundness with a measured extractor

Non-adaptive knowledge soundness (`Security/KnowledgeSoundness.lean`) bounds the error of a named
straight-line extractor, and its interface charges every straight-line extractor cost `0`. The
book's definition also bounds the extraction time. This file states knowledge soundness together
with a cost bound for the extractor. The statement names the extractor, a measured program
(`PFunctor.FreeM.MeasuredProgram`) for each input statement and transcript whose run is the
extractor's result, and a budget on every execution path of each program.

[ChiesaYogev2024] Definition 23.1.6 asks for an extractor `E` with error `κ` and extraction time
`et(x)`. `Verifier.nonAdaptiveKnowledgeSoundnessWithResources` states the error for the named
extractor `E` as `Verifier.nonAdaptiveKnowledgeSoundnessWithExtractor` does. In place of `et`, it
bounds the sum of the declared prices of a named program that computes what `E` returns.

## Main definitions

* `Extractor.StraightLineProgram`: a measured program for each input statement and transcript,
  from the extractor's output witness to an optional input witness.
* `Extractor.StraightLine.RealizedBy` and `Extractor.OracleStraightLine.RealizedBy`: the
  extractor returns the run of the program at its statement and transcript, without coins or
  queries and without reading the query logs.
* `Verifier.nonAdaptiveKnowledgeSoundnessWithResources` and
  `OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources`: non-adaptive knowledge soundness for
  a named extractor, a program family that realizes the extractor, and a budget for the prices on
  every execution path of each program. Both forms draw fresh uniform challenges.
  For a plain verifier, pass `world` after `V`. Append `Using` for a supplied draw or `WithOracle`
  for a stateful oracle that also handles ambient queries in the plain case. The projections,
  `mono` and `mapCost` apply to all three forms.

## Main statements

* `Verifier.nonAdaptiveKnowledgeSoundnessWithResources.nonAdaptiveKnowledgeSoundnessWithExtractor`
  and `.nonAdaptiveKnowledgeSoundness` forget the programs. The oracle forms are the same.
* `Verifier.nonAdaptiveKnowledgeSoundnessWithResources.mono` and its oracle form keep the statement
  for every larger error and budget.
* `Verifier.nonAdaptiveKnowledgeSoundnessWithResources.mapCost` and its oracle form map the prices
  and the budget along a monotone additive map.

`Implications/MeasuredKnowledgeSoundness.lean` proves the statement for the extractor of a
measured knowledge state function.

## Implementation notes

* **The program's input.** A straight-line extractor receives the input statement, the
  transcript, the output witness that the output decoder reads from the prover's output, and the
  query logs. The statement and the transcript select the program, and the program takes the
  output witness as its input. A program realizes only an extractor that ignores the query logs,
  draws no coins and makes no queries.
* **The budget.** The budget is a cost of type `ω` for each statement and transcript. The type is a
  parameter, as in the state-restoration form. Counts per kind use `Kind → ℕ`, added and compared
  pointwise, as in `MeasuredKnowledgeStateFunction`. A budget that grows with the transcript, such
  as one count per move, bounds extraction only together with a bound on the transcript.
* **Prices and counts.** The budget bounds the sum of the declared prices on every completed path of
  every view. It bounds the number of operations if `ω` is a counting cost type
  (`PFunctor.CountCost`), such as `ℕ` or `Kind → ℕ` with finitely many kinds, and no price is `0`
  (`PFunctor.FreeM.Path.length_le_total`). A price of `0` hides an operation. Prices of opposite
  sign cancel, so a program with arbitrarily many operations can meet the budget `0`.
* **What is not charged.** The budget bounds the declared prices of the named programs,
  under the accounting of `PFunctor.FreeM.MeasuredProgram`. It does not charge the selection of
  a program from the statement and the transcript, the program's view of its input, the answers
  to its operations or the code between them. It also does not charge the verifier's run that
  produces the transcript, or the output decoder, which reads the extractor's input from the
  prover's output before the extractor runs.
* **Named programs.** Every function has a program with no operations
  (`PFunctor.FreeM.MeasuredProgram.ofFun`). Its charge is `0`, so it meets every budget `B` with
  `0 ≤ B`. For an extractor that some program family realizes, the
  statement "some program that realizes `E` costs at most `B`" therefore adds nothing to knowledge
  soundness when `0 ≤ B`. The definitions here take the program as an argument, and a cost bound is
  evidence only for that program and its stated instruction set.
* **Assumptions on the cost type.** The definitions need only `[Add ω] [Zero ω] [LE ω]`, and they
  are meant for an ordered additive monoid. At this level of generality `0 ≤ 0` can fail, and then
  a program with no operations can fail the budget `0`.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

namespace Extractor

/-- A measured program for a deterministic straight-line extractor at each input statement
`stmt` and transcript `tr`. The program computes an optional input witness from the extractor's
output witness of type `DecodedWit`. The statement and the transcript select the program without
charge. -/
abbrev StraightLineProgram {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly)
    (protocol : FreeM P Unit) (StmtIn WitIn : Type)
    (DecodedWit : Type) (ω : Type) : Type 1 :=
  StmtIn → Generic.Transcript roles protocol →
    MeasuredProgram DecodedWit (Option WitIn) ω

/-- The straight-line extractor `E` returns, as a pure computation, the run of `program stmt tr`
on its output witness, for every statement, transcript and pair of query logs. Such an extractor
draws no coins, makes no queries and ignores the logs. -/
def StraightLine.RealizedBy {ι : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
    {StmtIn WitIn : Type} {DecodedWit : Type} {ω : Type}
    (E : StraightLine ambient protocol StmtIn WitIn DecodedWit)
    (program : StraightLineProgram plainRoles protocol StmtIn WitIn DecodedWit ω) : Prop :=
  ∀ stmt tr out (proveLog verifyLog : QueryLog ambient),
    (E stmt tr out proveLog verifyLog).run = pure ((program stmt tr).run out)

/-- The straight-line oracle extractor `E` returns, as a pure computation, the run of
`program stmt tr` on its output witness, for every statement and oracle transcript. Such an
extractor draws no coins. -/
def OracleStraightLine.RealizedBy {protocol : OracleProtocolSpec} {StmtIn WitIn : Type}
    {DecodedWit : Type} {ω : Type}
    (E : OracleStraightLine protocol StmtIn WitIn DecodedWit)
    (program : StraightLineProgram oracleRoles protocol StmtIn WitIn DecodedWit ω) : Prop :=
  ∀ stmt tr out, (E stmt tr out).run = pure ((program stmt tr).run out)

end Extractor

section NonAdaptivePlain

variable {ι : Type} {ambient : OracleSpec ι}
  {protocol : ProtocolSpec} {StmtIn WitIn : Type} {StmtOut DecodedWit : Type}
  {ProverOut : Transcript protocol → Type} {ω : Type}

/-- **Knowledge soundness with a measured extractor.** The straight-line extractor `E` makes `V`
non-adaptively knowledge sound with error `ε`
(`Verifier.nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle`). It runs `program stmt tr` at
every statement `stmt` and transcript `tr`, and every execution path of `program stmt tr` costs at
most `budget stmt tr`.

The budget bounds the sum of the declared prices of `program` only. It bounds the number of
operations if `ω` is a counting cost type (`PFunctor.CountCost`) and no price is `0`. It does not
charge the selection of the program from the statement and the transcript, the program's view of its
input, the answers to its operations, the code between them, or the output decoder `D`, which runs
before the extractor. Every extractor that ignores the logs and returns a pure value has a program
without operations, which meets every budget that is at least `0`. The statement is therefore
evidence only for the named `program`. -/
def Verifier.nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle [Add ω] [Zero ω] [LE ω]
    (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit) (ε : ℝ≥0∞)
    (program : Extractor.StraightLineProgram plainRoles protocol StmtIn WitIn DecodedWit ω)
    (budget : StmtIn → Transcript protocol → ω) : Prop :=
  V.nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle oracle
    inputRelation outputRelation D E ε ∧
    E.RealizedBy program ∧ ∀ stmt tr, (program stmt tr).CostAtMost (budget stmt tr)

/-- Knowledge soundness for a measured extractor with challenge draw `draw`. -/
abbrev Verifier.nonAdaptiveKnowledgeSoundnessWithResourcesUsing [Add ω] [Zero ω] [LE ω]
    (V : Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp)
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit) (ε : ℝ≥0∞)
    (program : Extractor.StraightLineProgram plainRoles protocol StmtIn WitIn DecodedWit ω)
    (budget : StmtIn → Transcript protocol → ω) : Prop :=
  V.nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle (world.prod (.ofStateless draw))
    inputRelation outputRelation D E ε program budget

/-- Knowledge soundness for a measured extractor with fresh uniform challenges. -/
abbrev Verifier.nonAdaptiveKnowledgeSoundnessWithResources [Add ω] [Zero ω] [LE ω]
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    (V : Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit) (ε : ℝ≥0∞)
    (program : Extractor.StraightLineProgram plainRoles protocol StmtIn WitIn DecodedWit ω)
    (budget : StmtIn → Transcript protocol → ω) : Prop :=
  V.nonAdaptiveKnowledgeSoundnessWithResourcesUsing world (challengeQueryImpl plainRoles protocol)
    inputRelation outputRelation D E ε program budget

namespace Verifier.nonAdaptiveKnowledgeSoundnessWithResources

variable {V : Verifier ambient protocol StmtIn StmtOut}
  {oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol)}
  {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × DecodedWit)}
  {D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
    StmtOut DecodedWit}
  {E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit} {ε : ℝ≥0∞}
  {program : Extractor.StraightLineProgram plainRoles protocol StmtIn WitIn DecodedWit ω}
  {budget : StmtIn → Transcript protocol → ω}

/-- Knowledge soundness with a measured extractor gives knowledge soundness for the same
extractor. -/
theorem nonAdaptiveKnowledgeSoundnessWithExtractor [Add ω] [Zero ω] [LE ω]
    (h : V.nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle oracle
      inputRelation outputRelation D E ε
      program budget) :
    V.nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle oracle
      inputRelation outputRelation D E ε :=
  h.1

/-- Knowledge soundness with a measured extractor gives knowledge soundness. -/
theorem nonAdaptiveKnowledgeSoundness [Add ω] [Zero ω] [LE ω]
    (h : V.nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle oracle
      inputRelation outputRelation D E ε
      program budget) :
    V.nonAdaptiveKnowledgeSoundnessWithOracle oracle inputRelation outputRelation D ε :=
  ⟨E, h.1⟩

/-- Knowledge soundness with a measured extractor holds for every larger error and budget. -/
theorem mono [Add ω] [Zero ω] [Preorder ω]
    (h : V.nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle oracle
      inputRelation outputRelation D E ε
      program budget)
    {ε' : ℝ≥0∞} {budget' : StmtIn → Transcript protocol → ω} (herror : ε ≤ ε')
    (hbudget : ∀ stmt tr, budget stmt tr ≤ budget' stmt tr) :
    V.nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle oracle
      inputRelation outputRelation D E ε'
      program budget' :=
  ⟨AdversaryModel.knowledgeSoundnessWithExtractor_mono h.1 herror, h.2.1,
    fun stmt tr => (h.2.2 stmt tr).mono (hbudget stmt tr)⟩

/-- **Change of cost model.** Map every price of the program and the budget by a monotone additive
map `φ`. The same extractor, with the same error, then meets the measured form at `ω'`. The map
may send a price to `0`, and the mapped form then does not count that operation. -/
theorem mapCost [AddMonoid ω] [Preorder ω] {ω' : Type} [AddMonoid ω'] [Preorder ω']
    (h : V.nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle oracle
      inputRelation outputRelation D E ε
      program budget)
    (φ : ω →+ ω') (hφ : Monotone φ) :
    V.nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle oracle
      inputRelation outputRelation D E ε
      (fun stmt tr => (program stmt tr).mapCost φ) (fun stmt tr => φ (budget stmt tr)) :=
  ⟨h.1, h.2.1, fun stmt tr v p =>
    (Path.charge_map_addMonoidHom φ (c := (program stmt tr).cost) _ p).trans_le
      (hφ (h.2.2 stmt tr v p))⟩

end Verifier.nonAdaptiveKnowledgeSoundnessWithResources

end NonAdaptivePlain

namespace OracleVerifier

variable {protocol : OracleProtocolSpec} {StmtIn WitIn : Type} {StmtOut DecodedWit : Type}
  {inputOracles outputOracles : OracleBundle} {ProverOut : OracleTranscript protocol → Type}
  {ω : Type}

/-- **Knowledge soundness of an oracle verifier with a measured extractor.** The straight-line
oracle extractor `E` makes `V` non-adaptively knowledge sound with error `ε`
(`OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle`), `E` returns the run of
`program stmt tr` at every input `stmt` and oracle transcript `tr`, and every execution path of
`program stmt tr` costs at most `budget stmt tr`. The input is a statement together with the data of
the input oracles, and the oracle transcript contains the prover's oracle messages.

The budget bounds the sum of the declared prices of `program` only, with the exclusions of
`Verifier.nonAdaptiveKnowledgeSoundnessWithResources`. It bounds the number of operations under the
same assumption on the prices. -/
def nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle [Add ω] [Zero ω] [LE ω]
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (Output StmtOut outputOracles × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (Output StmtOut outputOracles) DecodedWit)
    (E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn DecodedWit)
    (ε : ℝ≥0∞)
    (program : Extractor.StraightLineProgram oracleRoles protocol (StmtIn × inputOracles.Data)
      WitIn DecodedWit ω)
    (budget : StmtIn × inputOracles.Data → OracleTranscript protocol → ω) : Prop :=
  V.nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle oracle inputRelation outputRelation
    D E ε ∧
    E.RealizedBy program ∧ ∀ stmt tr, (program stmt tr).CostAtMost (budget stmt tr)

/-- Non-adaptive knowledge soundness for a measured extractor `E` under the draw `draw`. -/
abbrev nonAdaptiveKnowledgeSoundnessWithResourcesUsing [Add ω] [Zero ω] [LE ω]
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (Output StmtOut outputOracles × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (Output StmtOut outputOracles) DecodedWit)
    (E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn DecodedWit)
    (ε : ℝ≥0∞)
    (program : Extractor.StraightLineProgram oracleRoles protocol (StmtIn × inputOracles.Data)
      WitIn DecodedWit ω)
    (budget : StmtIn × inputOracles.Data → OracleTranscript protocol → ω) : Prop :=
  V.nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle (.ofStateless draw)
    inputRelation outputRelation D E ε program budget

/-- Non-adaptive knowledge soundness for a measured extractor `E` with fresh uniform challenges. -/
abbrev nonAdaptiveKnowledgeSoundnessWithResources [Add ω] [Zero ω] [LE ω]
    [∀ c, SampleableType (challengeSpec oracleRoles protocol c)]
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (Output StmtOut outputOracles × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (Output StmtOut outputOracles) DecodedWit)
    (E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn DecodedWit)
    (ε : ℝ≥0∞)
    (program : Extractor.StraightLineProgram oracleRoles protocol (StmtIn × inputOracles.Data)
      WitIn DecodedWit ω)
    (budget : StmtIn × inputOracles.Data → OracleTranscript protocol → ω) : Prop :=
  V.nonAdaptiveKnowledgeSoundnessWithResourcesUsing (challengeQueryImpl oracleRoles protocol)
    inputRelation outputRelation D E ε program budget

namespace nonAdaptiveKnowledgeSoundnessWithResources

variable {V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles}
  {oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol)}
  {inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn)}
  {outputRelation : Set (Output StmtOut outputOracles × DecodedWit)}
  {D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
    (Output StmtOut outputOracles) DecodedWit}
  {E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn DecodedWit}
  {ε : ℝ≥0∞}
  {program : Extractor.StraightLineProgram oracleRoles protocol (StmtIn × inputOracles.Data)
    WitIn DecodedWit ω}
  {budget : StmtIn × inputOracles.Data → OracleTranscript protocol → ω}

/-- Knowledge soundness of an oracle verifier with a measured extractor gives its knowledge
soundness for the same extractor. -/
theorem nonAdaptiveKnowledgeSoundnessWithExtractor [Add ω] [Zero ω] [LE ω]
    (h : V.nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle oracle
      inputRelation outputRelation D E ε program budget) :
    V.nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle oracle
      inputRelation outputRelation D E ε :=
  h.1

/-- Knowledge soundness of an oracle verifier with a measured extractor gives its knowledge
soundness. -/
theorem nonAdaptiveKnowledgeSoundness [Add ω] [Zero ω] [LE ω]
    (h : V.nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle oracle
      inputRelation outputRelation D E ε program budget) :
    V.nonAdaptiveKnowledgeSoundnessWithOracle oracle inputRelation outputRelation D ε :=
  ⟨E.toPlain, h.1⟩

/-- Knowledge soundness of an oracle verifier with a measured extractor holds for every larger
error and budget. -/
theorem mono [Add ω] [Zero ω] [Preorder ω]
    (h : V.nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle oracle
      inputRelation outputRelation D E ε program budget)
    {ε' : ℝ≥0∞} {budget' : StmtIn × inputOracles.Data → OracleTranscript protocol → ω}
    (herror : ε ≤ ε') (hbudget : ∀ stmt tr, budget stmt tr ≤ budget' stmt tr) :
    V.nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle oracle
      inputRelation outputRelation D E ε' program budget' :=
  ⟨AdversaryModel.knowledgeSoundnessWithExtractor_mono h.1 herror, h.2.1,
    fun stmt tr => (h.2.2 stmt tr).mono (hbudget stmt tr)⟩

/-- **Change of cost model.** Map every price of the program and the budget by a monotone additive
map `φ`. The same extractor, with the same error, then meets the measured form at `ω'`. The map
may send a price to `0`, and the mapped form then does not count that operation. -/
theorem mapCost [AddMonoid ω] [Preorder ω] {ω' : Type} [AddMonoid ω'] [Preorder ω']
    (h : V.nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle oracle
      inputRelation outputRelation D E ε program budget)
    (φ : ω →+ ω') (hφ : Monotone φ) :
    V.nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle oracle
      inputRelation outputRelation D E ε
      (fun stmt tr => (program stmt tr).mapCost φ) (fun stmt tr => φ (budget stmt tr)) :=
  ⟨h.1, h.2.1, fun stmt tr v p =>
    (Path.charge_map_addMonoidHom φ (c := (program stmt tr).cost) _ p).trans_le
      (hφ (h.2.2 stmt tr v p))⟩

end nonAdaptiveKnowledgeSoundnessWithResources

end OracleVerifier

end Interactive
