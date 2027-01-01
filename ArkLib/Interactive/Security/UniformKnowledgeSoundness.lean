/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.Interactive.Security.ExtractorAccess
public import ArkLib.Interactive.Security.MeasuredKnowledgeSoundness

/-!
# Knowledge soundness with one extractor program

`nonAdaptiveKnowledgeSoundnessWithUniformResources` fixes the program, its operations and a
budget before the statement, transcript, decoded witness and query logs are given to the
extractor. Only the operation handler sees these inputs. The prover and verifier logs are
available in the plain game. Oracle extractors have no logs. In both games the extractor's
run must equal a pure result, so the extractor draws no coins and makes no fresh queries.

The program can depend on public parameters such as a field or an evaluation domain. Its
budget bounds the declared operations on every path at those parameters. As in
`nonAdaptiveKnowledgeSoundnessWithResources`, the budget excludes the output decoder, the
work of answering operations and computation between calls. A client must name the access
interface to say how much information a single operation returns.

Uniformity here fixes the implementation across inputs. As in the measured notions, the
headline form draws fresh uniform challenges. `Using` supplies the challenge draw and
`WithOracle` supplies the full stateful oracle.

The oracle form specializes to the measured contract at the same error and budget.
For a plain verifier this specialization is possible exactly when the extractor ignores
the logs. Any realization without log access forces this independence.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM OracleComp OracleSpec
open scoped ENNReal

namespace Extractor

/-- The inputs supplied to a straight-line extractor after a run of the plain protocol. -/
structure PlainInput {ι : Type} (ambient : OracleSpec ι) (protocol : ProtocolSpec)
    (StmtIn DecodedWit : Type) where
  /-- The input statement. -/
  stmt : StmtIn
  /-- The completed transcript. -/
  tr : Transcript protocol
  /-- The decoded output witness. -/
  out : DecodedWit
  /-- Queries and answers of the prover. -/
  proveLog : QueryLog ambient
  /-- Queries and answers of the verifier. -/
  verifyLog : QueryLog ambient

/-- The inputs supplied to an oracle extractor. The statement includes the input oracles. -/
structure OracleInput (protocol : OracleProtocolSpec) (StmtIn DecodedWit : Type) where
  /-- The input statement and input oracle data. -/
  stmt : StmtIn
  /-- The completed transcript, including the oracle messages. -/
  tr : OracleTranscript protocol
  /-- The decoded output witness. -/
  out : DecodedWit

section Plain

variable {ι : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
  {StmtIn WitIn DecodedWit Kind : Type}

/-- The program gives the extractor's result at every input, including arbitrary logs. -/
def StraightLine.UniformlyRealizedBy (E : StraightLine ambient protocol StmtIn WitIn DecodedWit)
    (A : Access (PlainInput ambient protocol StmtIn DecodedWit) Kind)
    (code : FreeM A.ops (Option WitIn)) : Prop :=
  ∀ stmt tr out lp lv, (E stmt tr out lp lv).run = pure (A.run code ⟨stmt, tr, out, lp, lv⟩)

/-- A program indexed by the statement and transcript, with only the output witness
as its view, forces the extractor to give the same answer on all log pairs. This holds
for every cost type and requires no budget. -/
theorem StraightLine.RealizedBy.run_eq_empty_logs {ω : Type}
    {E : StraightLine ambient protocol StmtIn WitIn DecodedWit}
    {P : StraightLineProgram plainRoles protocol StmtIn WitIn DecodedWit ω} (h : E.RealizedBy P)
    (stmt : StmtIn) (tr : Transcript protocol) (out : DecodedWit) (lp lv : QueryLog ambient) :
    (E stmt tr out lp lv).run = (E stmt tr out [] []).run :=
  (h stmt tr out lp lv).trans (h stmt tr out [] []).symm

/-- Fix the statement and transcript and supply empty logs to the handler. -/
def Access.plainProgram (A : Access (PlainInput ambient protocol StmtIn DecodedWit) Kind)
    (code : FreeM A.ops (Option WitIn)) :
    StraightLineProgram plainRoles protocol StmtIn WitIn DecodedWit (Kind → ℕ) :=
  fun stmt tr => (A.measured code).contramap fun out => ⟨stmt, tr, out, [], []⟩

end Plain

section Oracle

variable {protocol : OracleProtocolSpec} {StmtIn WitIn DecodedWit Kind : Type}

/-- The program gives the oracle extractor's result at every input. -/
def OracleStraightLine.UniformlyRealizedBy (E : OracleStraightLine protocol StmtIn WitIn DecodedWit)
    (A : Access (OracleInput protocol StmtIn DecodedWit) Kind)
    (code : FreeM A.ops (Option WitIn)) : Prop :=
  ∀ stmt tr out, (E stmt tr out).run = pure (A.run code ⟨stmt, tr, out⟩)

/-- Fix the statement and transcript in the handler of an oracle extractor. -/
def Access.oracleProgram (A : Access (OracleInput protocol StmtIn DecodedWit) Kind)
    (code : FreeM A.ops (Option WitIn)) :
    StraightLineProgram oracleRoles protocol StmtIn WitIn DecodedWit (Kind → ℕ) :=
  fun stmt tr => (A.measured code).contramap fun out => ⟨stmt, tr, out⟩

end Oracle
end Extractor

section Plain

variable {ι : Type} {ambient : OracleSpec ι}
  {protocol : ProtocolSpec} {StmtIn WitIn StmtOut DecodedWit Kind : Type}
  {ProverOut : Transcript protocol → Type}

/-- Non-adaptive knowledge soundness with one program and one budget for all inputs. The
extractor may read both query logs through operations of `A`. -/
def Verifier.nonAdaptiveKnowledgeSoundnessWithUniformResourcesWithOracle
    (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit) (ε : ℝ≥0∞)
    (A : Extractor.Access (Extractor.PlainInput ambient protocol StmtIn DecodedWit) Kind)
    (code : FreeM A.ops (Option WitIn)) (budget : Kind → ℕ) : Prop :=
  V.nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle oracle inputRelation outputRelation D E ε ∧
    E.UniformlyRealizedBy A code ∧ A.CostAtMost code budget

/-- One implementation across inputs with a specified challenge draw. -/
abbrev Verifier.nonAdaptiveKnowledgeSoundnessWithUniformResourcesUsing
    (V : Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp)
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit) (ε : ℝ≥0∞)
    (A : Extractor.Access (Extractor.PlainInput ambient protocol StmtIn DecodedWit) Kind)
    (code : FreeM A.ops (Option WitIn)) (budget : Kind → ℕ) : Prop :=
  V.nonAdaptiveKnowledgeSoundnessWithUniformResourcesWithOracle (world.prod (.ofStateless draw))
    inputRelation outputRelation D E ε A code budget

/-- One implementation across inputs with fresh uniform challenges. -/
abbrev Verifier.nonAdaptiveKnowledgeSoundnessWithUniformResources
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    (V : Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit) (ε : ℝ≥0∞)
    (A : Extractor.Access (Extractor.PlainInput ambient protocol StmtIn DecodedWit) Kind)
    (code : FreeM A.ops (Option WitIn)) (budget : Kind → ℕ) : Prop :=
  V.nonAdaptiveKnowledgeSoundnessWithUniformResourcesUsing world
    (challengeQueryImpl plainRoles protocol) inputRelation outputRelation D E ε A code budget

/-- Specializing the program at the statement and transcript preserves the game and budget
exactly when the extractor ignores the query logs. -/
theorem Verifier.nonAdaptiveKnowledgeSoundnessWithUniformResources.measured_iff
    {V : Verifier ambient protocol StmtIn StmtOut}
    {oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol)}
    {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × DecodedWit)}
    {D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit}
    {E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit} {ε : ℝ≥0∞}
    {A : Extractor.Access (Extractor.PlainInput ambient protocol StmtIn DecodedWit) Kind}
    {code : FreeM A.ops (Option WitIn)} {budget : Kind → ℕ}
    (h : V.nonAdaptiveKnowledgeSoundnessWithUniformResourcesWithOracle oracle
      inputRelation outputRelation D E ε A code budget) :
    V.nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle oracle
      inputRelation outputRelation D E ε (A.plainProgram code) (fun _ _ => budget) ↔
    ∀ stmt tr out lp lv, (E stmt tr out lp lv).run = (E stmt tr out [] []).run := by
  refine ⟨fun hm => hm.2.1.run_eq_empty_logs, fun hlog => ?_⟩
  exact ⟨h.1, fun stmt tr out lp lv => (hlog stmt tr out lp lv).trans (h.2.1 stmt tr out [] []),
    fun _ _ => h.2.2.measured.contramap _⟩

end Plain

namespace OracleVerifier

variable {protocol : OracleProtocolSpec} {StmtIn WitIn StmtOut DecodedWit Kind : Type}
  {inputOracles outputOracles : OracleBundle}
  {ProverOut : OracleTranscript protocol → Type}

/-- Non-adaptive knowledge soundness of an oracle verifier with one program and one budget
across all statements, oracle data, transcripts and output witnesses. -/
def nonAdaptiveKnowledgeSoundnessWithUniformResourcesWithOracle
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (Output StmtOut outputOracles × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (Output StmtOut outputOracles) DecodedWit)
    (E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn DecodedWit)
    (ε : ℝ≥0∞)
    (A : Extractor.Access
      (Extractor.OracleInput protocol (StmtIn × inputOracles.Data) DecodedWit) Kind)
    (code : FreeM A.ops (Option WitIn)) (budget : Kind → ℕ) : Prop :=
  V.nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle oracle inputRelation outputRelation D E ε ∧
    E.UniformlyRealizedBy A code ∧ A.CostAtMost code budget

/-- One implementation across inputs with a specified challenge draw. -/
abbrev nonAdaptiveKnowledgeSoundnessWithUniformResourcesUsing
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (Output StmtOut outputOracles × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (Output StmtOut outputOracles) DecodedWit)
    (E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn DecodedWit)
    (ε : ℝ≥0∞)
    (A : Extractor.Access
      (Extractor.OracleInput protocol (StmtIn × inputOracles.Data) DecodedWit) Kind)
    (code : FreeM A.ops (Option WitIn)) (budget : Kind → ℕ) : Prop :=
  V.nonAdaptiveKnowledgeSoundnessWithUniformResourcesWithOracle (.ofStateless draw)
    inputRelation outputRelation D E ε A code budget

/-- One implementation across inputs with fresh uniform challenges. -/
abbrev nonAdaptiveKnowledgeSoundnessWithUniformResources
    [∀ c, SampleableType (challengeSpec oracleRoles protocol c)]
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (Output StmtOut outputOracles × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (Output StmtOut outputOracles) DecodedWit)
    (E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn DecodedWit)
    (ε : ℝ≥0∞)
    (A : Extractor.Access
      (Extractor.OracleInput protocol (StmtIn × inputOracles.Data) DecodedWit) Kind)
    (code : FreeM A.ops (Option WitIn)) (budget : Kind → ℕ) : Prop :=
  V.nonAdaptiveKnowledgeSoundnessWithUniformResourcesUsing (challengeQueryImpl oracleRoles protocol)
    inputRelation outputRelation D E ε A code budget

/-- The same extractor and budget also meet the statement- and transcript-indexed contract. -/
theorem nonAdaptiveKnowledgeSoundnessWithUniformResources.toMeasured
    {V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles}
    {oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol)}
    {inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn)}
    {outputRelation : Set (Output StmtOut outputOracles × DecodedWit)}
    {D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (Output StmtOut outputOracles) DecodedWit}
    {E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn DecodedWit}
    {ε : ℝ≥0∞}
    {A : Extractor.Access
      (Extractor.OracleInput protocol (StmtIn × inputOracles.Data) DecodedWit) Kind}
    {code : FreeM A.ops (Option WitIn)} {budget : Kind → ℕ}
    (h : V.nonAdaptiveKnowledgeSoundnessWithUniformResourcesWithOracle oracle
      inputRelation outputRelation D E ε A code budget) :
    V.nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle oracle inputRelation outputRelation D E ε
      (A.oracleProgram code) (fun _ _ => budget) :=
  ⟨h.1, h.2.1, fun _ _ => h.2.2.measured.contramap _⟩

end OracleVerifier
end Interactive
