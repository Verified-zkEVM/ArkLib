/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.Implications.KnowledgeSoundness
public import ArkLib.Interactive.Security.MeasuredKnowledgeSoundness
public import ArkLib.Interactive.Security.RoundByRound.MeasuredExtraction

/-!
# Round-by-round knowledge soundness implies knowledge soundness with a measured extractor

A locally bounded measured knowledge state function `M` gives a straight-line extractor between
the same sets of statement–witness pairs. The game supplies the witness from its output decoder
`D`. The extractor runs the stage programs of `M` backwards along the transcript.

## Main statements

* `MeasuredKnowledgeStateFunction.straightLineExtractor_realizedBy` and its oracle counterpart
  show that the extractor returns the result of `M.straightLineProgram`.
* `MeasuredKnowledgeStateFunction.straightLineProgram_costAtMost` bounds every execution path
  by the leaf bound, one step bound per move, and the root bound.
* `Verifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing` and
  `OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing`
  give the knowledge error of `Implications/KnowledgeSoundness.lean` with this budget.
  Their `_uniform` forms bound the error by `k • e` when every node error is at most `e` and
  every path meets at most `k` challenges.

## Budget

The budget counts the declared operations of the stage programs. It excludes program selection,
views, answers, code between operations, the output decoder and conversions inside a stage.
The number of moves is the length of `completeSpine`. A uniform upper bound on this length gives
a transcript-independent budget via `nonAdaptiveKnowledgeSoundnessWithResources.mono`.
`MeasuredStages.BudgetAtMost` uses one step bound for every move. Separate bounds for messages
and challenges would require counting moves of each kind along an oracle transcript.
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

/-! ### The program of the straight-line extractor -/

namespace MeasuredKnowledgeStateFunction

variable {Kind : Type} [Finite Kind] {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly}
  {protocol : FreeM P Unit} {StmtIn WitIn : Type}
  {DecodedWit : Type} {relIn : StmtIn → WitIn → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → DecodedWit → Prop}

/-- The straight-line extractor runs the stage programs of `M` along `tr` from the decoded
output witness. -/
def straightLineProgram
    (M : MeasuredKnowledgeStateFunction Kind roles protocol StmtIn
      (fun _ _ => DecodedWit) (fun _ => WitIn) relIn validOutput)
    (stmt : StmtIn) (tr : Generic.Transcript roles protocol) :
    BudgetedProgram (M.extractAlong stmt tr) (Kind → ℕ) :=
  M.stages.programAlong stmt tr

/-- The straight-line program computes backward extraction along the transcript. -/
theorem run_straightLineProgram
    (M : MeasuredKnowledgeStateFunction Kind roles protocol StmtIn
      (fun _ _ => DecodedWit) (fun _ => WitIn) relIn validOutput)
    (stmt : StmtIn) (tr : Generic.Transcript roles protocol) (out : DecodedWit) :
    (M.straightLineProgram stmt tr).program.run out = M.extractAlong stmt tr out :=
  M.stages.run_programAlong stmt tr out

/-- The straight-line program uses the budget of the stage programs along the transcript. -/
theorem straightLineProgram_budget
    (M : MeasuredKnowledgeStateFunction Kind roles protocol StmtIn
      (fun _ _ => DecodedWit) (fun _ => WitIn) relIn validOutput)
    (stmt : StmtIn) (tr : Generic.Transcript roles protocol) :
    (M.straightLineProgram stmt tr).budget = (M.stages.programAlong stmt tr).budget :=
  rfl

/-- Each execution path costs at most the leaf bound, one step bound per move and the root
bound. -/
theorem straightLineProgram_costAtMost
    (M : MeasuredKnowledgeStateFunction Kind roles protocol StmtIn
      (fun _ _ => DecodedWit) (fun _ => WitIn) relIn validOutput)
    {rootBound stepBound leafBound : Kind → ℕ}
    (budget : M.stages.BudgetAtMost rootBound stepBound leafBound) (stmt : StmtIn)
    (tr : Generic.Transcript roles protocol) :
    (M.straightLineProgram stmt tr).program.CostAtMost
      (leafBound + (completeSpine roles tr).length • stepBound + rootBound) :=
  M.stages.programAlong_costAtMost budget stmt tr

end MeasuredKnowledgeStateFunction

/-! ### Plain verifiers -/

section Plain

variable {ι : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtIn StmtOut : Type}
  {WitIn DecodedWit : Type} {ProverOut : Transcript protocol → Type}
  {Kind : Type} [Finite Kind]

/-- The straight-line extractor of a measured knowledge state function `M` returns the run of
its program `M.straightLineProgram`. -/
theorem MeasuredKnowledgeStateFunction.straightLineExtractor_realizedBy
    {relIn : StmtIn → WitIn → Prop}
    {validOutput : (stmt : StmtIn) → (tr : Transcript protocol) → DecodedWit → Prop}
    (M : MeasuredKnowledgeStateFunction Kind plainRoles protocol StmtIn
      (fun _ _ => DecodedWit) (fun _ => WitIn) relIn validOutput) :
    (M.straightLineExtractor (ambient := ambient)).RealizedBy
      fun stmt tr => (M.straightLineProgram stmt tr).program :=
  fun stmt tr out _ _ => congrArg pure ((M.straightLineProgram stmt tr).realizes out)

variable {world : StatefulOracle unifSpec ambient} {V : Verifier ambient protocol StmtIn StmtOut}
  {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × DecodedWit)}
  {draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp}
  {ε : ChallengeNode plainRoles protocol → ℝ≥0∞} {rootBound stepBound leafBound : Kind → ℕ}

local notation "MeasuredKState" => MeasuredKnowledgeStateFunction Kind plainRoles protocol StmtIn
  (fun _ _ => DecodedWit) (fun _ => WitIn) (fun stmt wit => (stmt, wit) ∈ inputRelation)
  (fun stmt tr wit => V.validAcceptance world stmt tr
    (Set.ofPred fun t => (t, wit) ∈ outputRelation))

/-- A locally bounded `M` makes `V` non-adaptively knowledge sound against `world` between the
same relations for every output decoder `D`. Under `draw`, the error is at most the supremum
over paths of the summed node errors. The straight-line extractor costs at most the leaf bound,
one step bound per move and the root bound. -/
theorem Verifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing
    (M : MeasuredKState) (bounded : M.LocallyBounded draw ε)
    (budget : M.stages.BudgetAtMost rootBound stepBound leafBound)
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit) :
    V.nonAdaptiveKnowledgeSoundnessWithResourcesUsing world draw inputRelation
      outputRelation D M.straightLineExtractor
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c)
      (fun stmt tr => (M.straightLineProgram stmt tr).program)
      (fun _ tr => leafBound + (completeSpine plainRoles tr).length • stepBound + rootBound) :=
  ⟨nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing
      M.toKnowledgeStateFunction bounded D,
    M.straightLineExtractor_realizedBy,
    M.straightLineProgram_costAtMost budget⟩

/-- If every node error is at most `e` and every path of the protocol spec meets at most `k`
challenge nodes, `Verifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing`
holds with error `k • e`, the same extractor, program and budget. -/
theorem Verifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing_uniform
    {e : ℝ≥0∞} {k : ℕ} (M : MeasuredKState) (bounded : M.LocallyBounded draw ε)
    (budget : M.stages.BudgetAtMost rootBound stepBound leafBound)
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (hε : ∀ c, ε c ≤ e) (hcount : ∀ path, (challengeNodesOn plainRoles protocol path).card ≤ k) :
    V.nonAdaptiveKnowledgeSoundnessWithResourcesUsing world draw inputRelation
      outputRelation D M.straightLineExtractor (k • e)
      (fun stmt tr => (M.straightLineProgram stmt tr).program)
      (fun _ tr => leafBound + (completeSpine plainRoles tr).length • stepBound + rootBound) :=
  Verifier.nonAdaptiveKnowledgeSoundnessWithResources.mono
    (nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing M bounded budget D)
    (iSup_sum_challengeNodesOn_le_nsmul hε hcount)
    fun _ _ => le_rfl

end Plain

/-! ### Oracle verifiers -/

section Oracle

variable {protocol : OracleProtocolSpec} {StmtIn StmtOut : Type}
  {inputOracles outputOracles : OracleBundle} {WitIn DecodedWit : Type}
  {ProverOut : OracleTranscript protocol → Type}
  {Kind : Type} [Finite Kind]

/-- The straight-line oracle extractor of a measured knowledge state function `M` returns the run
of its program `M.straightLineProgram`. -/
theorem MeasuredKnowledgeStateFunction.oracleStraightLineExtractor_realizedBy
    {relIn : (stmt : StmtIn × inputOracles.Data) → WitIn → Prop}
    {validOutput : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
      DecodedWit → Prop}
    (M : MeasuredKnowledgeStateFunction Kind oracleRoles protocol (StmtIn × inputOracles.Data)
      (fun _ _ => DecodedWit) (fun _ => WitIn) relIn validOutput) :
    M.oracleStraightLineExtractor.RealizedBy
      fun stmt tr => (M.straightLineProgram stmt tr).program :=
  fun stmt tr out => congrArg pure ((M.straightLineProgram stmt tr).realizes out)

variable {V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles}
  {inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn)}
  {outputRelation : Set (OracleVerifier.Output StmtOut outputOracles × DecodedWit)}
  {draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp}
  {ε : ChallengeNode oracleRoles protocol → ℝ≥0∞} {rootBound stepBound leafBound : Kind → ℕ}

local notation "MeasuredOracleKState" => MeasuredKnowledgeStateFunction Kind oracleRoles protocol
  (StmtIn × inputOracles.Data) (fun _ _ => DecodedWit) (fun _ => WitIn)
  (fun stmt wit => (stmt, wit) ∈ inputRelation)
  (fun stmt tr wit => V.validAcceptance stmt tr
    (Set.ofPred fun t => (t, wit) ∈ outputRelation))

/-- A locally bounded `M` makes the oracle verifier `V` non-adaptively knowledge sound between
the same relations for every output decoder `D`. Under `draw`, the error is at most the supremum
over paths of the summed node errors. The straight-line extractor costs at most the leaf bound,
one step bound per move and the root bound. -/
theorem OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing
    (M : MeasuredOracleKState) (bounded : M.LocallyBounded draw ε)
    (budget : M.stages.BudgetAtMost rootBound stepBound leafBound)
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (OracleVerifier.Output StmtOut outputOracles) DecodedWit) :
    V.nonAdaptiveKnowledgeSoundnessWithResourcesUsing draw inputRelation outputRelation D
      M.oracleStraightLineExtractor
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn oracleRoles protocol path, ε c)
      (fun stmt tr => (M.straightLineProgram stmt tr).program)
      (fun _ tr => leafBound + (completeSpine oracleRoles tr).length • stepBound + rootBound) :=
  ⟨nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing
      M.toKnowledgeStateFunction bounded D,
    M.oracleStraightLineExtractor_realizedBy,
    M.straightLineProgram_costAtMost budget⟩

namespace OracleVerifier

/-- If every node error is at most `e` and every path of the protocol spec meets at most `k`
challenge nodes, then the conclusion of
`OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing` holds with
error `k • e`, the same extractor, program and budget. -/
theorem nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing_uniform
    {e : ℝ≥0∞} {k : ℕ} (M : MeasuredOracleKState) (bounded : M.LocallyBounded draw ε)
    (budget : M.stages.BudgetAtMost rootBound stepBound leafBound)
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (OracleVerifier.Output StmtOut outputOracles) DecodedWit)
    (hε : ∀ c, ε c ≤ e) (hcount : ∀ path, (challengeNodesOn oracleRoles protocol path).card ≤ k) :
    V.nonAdaptiveKnowledgeSoundnessWithResourcesUsing draw inputRelation outputRelation D
      M.oracleStraightLineExtractor (k • e)
      (fun stmt tr => (M.straightLineProgram stmt tr).program)
      (fun _ tr => leafBound + (completeSpine oracleRoles tr).length • stepBound + rootBound) :=
  nonAdaptiveKnowledgeSoundnessWithResources.mono
    (nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing M bounded budget D)
    (iSup_sum_challengeNodesOn_le_nsmul hε hcount)
    fun _ _ => le_rfl

end OracleVerifier

end Oracle

end Interactive
