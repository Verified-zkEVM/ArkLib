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

`Implications/KnowledgeSoundness.lean` shows that a locally bounded knowledge state function `F`
makes a verifier non-adaptively knowledge sound with the straight-line extractor
`F.straightLineExtractor decode`. That extractor decodes the prover's output witness with `decode`
and runs the backward maps of `F` along the transcript. This file adds the cost of that
extractor. A measured knowledge state function `M` (`RoundByRound/MeasuredExtraction.lean`) has a
budgeted program for each backward map, and a budgeted program `decodeProgram` computes `decode`.
The extractor is then the run of a named program, and its cost on a transcript is at most the
decoding budget plus the stage bounds along the transcript:
```text
decode budget + leaf bound + (number of moves) • step bound + root bound
```
The error is the error of `Implications/KnowledgeSoundness.lean`, and the knowledge part of each
theorem is that file's theorem for `M.toKnowledgeStateFunction`.

## Main definitions

* `MeasuredKnowledgeStateFunction.straightLineProgram`: the program of the straight-line
  extractor at a statement and transcript. It runs `decodeProgram`, then the stage programs
  `M.stages.programAlong` on the decoded witness, and returns `none` if decoding fails.

## Main statements

* `MeasuredKnowledgeStateFunction.straightLineExtractor_realizedBy` and
  `MeasuredKnowledgeStateFunction.oracleStraightLineExtractor_realizedBy`: the straight-line
  extractors of `M` return the run of `straightLineProgram`.
* `MeasuredKnowledgeStateFunction.straightLineProgram_costAtMost`: under stage bounds
  (`MeasuredStages.BudgetAtMost`), every execution path of `straightLineProgram` costs at most the
  decoding budget plus the leaf bound, the step bound once per move, and the root bound.
* `Verifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing` and
  `OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing`: a
  locally bounded measured knowledge state function makes a plain or oracle verifier knowledge
  sound with a measured extractor (`Security/MeasuredKnowledgeSoundness.lean`), with the error of
  `Implications/KnowledgeSoundness.lean` and the budget above.
* The `_uniform` forms bound the error by `k • e` when every node error is at most `e` and every
  path meets at most `k` challenges.

## Implementation notes

* **What the budget charges.** The budget counts the declared instructions of `decodeProgram` and
  of the stage programs. It does not charge what `Security/MeasuredKnowledgeSoundness.lean` and
  `RoundByRound/MeasuredExtraction.lean` exclude: the selection of the programs from the
  statement and the transcript, their views, the answers to their operations, the code between
  operations, the output decoder `D`, and the conversions between witness types inside a stage.
  The check whether decoding returned a witness is pure code and costs nothing.
* **Bounds along a transcript.** The budget grows with the number of moves of the transcript
  (`completeSpine`), and the decoding budget `(decodeProgram stmt tr).budget` may depend on the
  statement and the whole transcript. A budget independent of the transcript needs two bounds: an
  upper bound on the number of moves, and an upper bound on the decoding budget that does not
  depend on the transcript. A budget independent of the statement as well needs the decoding bound
  to be uniform over statements. With such bounds,
  `nonAdaptiveKnowledgeSoundnessWithResources.mono` certifies the same extractor with a budget
  independent of the transcript.
* **Programs on optional inputs.** The straight-line program lifts the stage programs to optional
  inputs with `BudgetedProgram.optionBind` from `RoundByRound/MeasuredExtraction.lean`.
* **Node kinds.** `MeasuredStages.BudgetAtMost` uses one step bound for every move. A bound with
  separate message and challenge step bounds along an arbitrary oracle protocol needs a count of
  the moves of each kind along a transcript, which does not exist yet.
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
  {W : StmtIn → Generic.Transcript roles protocol → Type}
  {WitOut : Generic.Transcript roles protocol → Type} {relIn : StmtIn → WitIn → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
  {decode : ∀ stmt tr, WitOut tr → Option (W stmt tr)}

/-- The program of the straight-line extractor of `M` at the statement `stmt` and the transcript
`tr`. It runs `decodeProgram stmt tr` on the output witness, then the stage programs
`M.stages.programAlong stmt tr` on the decoded witness. It returns `none` without running the
stage programs if decoding fails. Its budget is the decoding budget plus the stage budgets along
`tr` (`straightLineProgram_budget`). -/
def straightLineProgram
    (M : MeasuredKnowledgeStateFunction Kind roles protocol StmtIn W (fun _ => WitIn) relIn
      validOutput)
    (decodeProgram : ∀ stmt tr, BudgetedProgram (decode stmt tr) (Kind → ℕ)) (stmt : StmtIn)
    (tr : Generic.Transcript roles protocol) :
    BudgetedProgram (fun out => (decode stmt tr out).bind (M.extractAlong stmt tr)) (Kind → ℕ) :=
  ((M.stages.programAlong stmt tr).optionBind fun _ => Nat.zero_le _).comp (decodeProgram stmt tr)

/-- The program of the straight-line extractor decodes the output witness and runs backward
extraction along the transcript. -/
theorem run_straightLineProgram
    (M : MeasuredKnowledgeStateFunction Kind roles protocol StmtIn W (fun _ => WitIn) relIn
      validOutput)
    (decodeProgram : ∀ stmt tr, BudgetedProgram (decode stmt tr) (Kind → ℕ)) (stmt : StmtIn)
    (tr : Generic.Transcript roles protocol) (out : WitOut tr) :
    (M.straightLineProgram decodeProgram stmt tr).program.run out =
      (decode stmt tr out).bind (M.extractAlong stmt tr) :=
  ((M.straightLineProgram decodeProgram stmt tr).realizes out).symm

/-- The budget of the straight-line extractor's program is the decoding budget plus the budget of
the stage programs along the transcript. -/
theorem straightLineProgram_budget
    (M : MeasuredKnowledgeStateFunction Kind roles protocol StmtIn W (fun _ => WitIn) relIn
      validOutput)
    (decodeProgram : ∀ stmt tr, BudgetedProgram (decode stmt tr) (Kind → ℕ)) (stmt : StmtIn)
    (tr : Generic.Transcript roles protocol) :
    (M.straightLineProgram decodeProgram stmt tr).budget =
      (decodeProgram stmt tr).budget + (M.stages.programAlong stmt tr).budget :=
  rfl

/-- Under stage bounds, every execution path of the straight-line extractor's program costs at
most the decoding budget, plus the leaf bound, the step bound once per move of the transcript,
and the root bound. -/
theorem straightLineProgram_costAtMost
    (M : MeasuredKnowledgeStateFunction Kind roles protocol StmtIn W (fun _ => WitIn) relIn
      validOutput)
    (decodeProgram : ∀ stmt tr, BudgetedProgram (decode stmt tr) (Kind → ℕ))
    {rootBound stepBound leafBound : Kind → ℕ}
    (budget : M.stages.BudgetAtMost rootBound stepBound leafBound) (stmt : StmtIn)
    (tr : Generic.Transcript roles protocol) :
    (M.straightLineProgram decodeProgram stmt tr).program.CostAtMost
      ((decodeProgram stmt tr).budget +
        (leafBound + (completeSpine roles tr).length • stepBound + rootBound)) :=
  (M.straightLineProgram decodeProgram stmt tr).costAtMost.mono
    (add_le_add le_rfl (M.stages.programAlong_budget_le budget stmt tr))

end MeasuredKnowledgeStateFunction

/-! ### Plain verifiers -/

section Plain

variable {ι : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtIn StmtOut : Type}
  {WitIn DecodedWit : Type} {ProverOut WitOut : Transcript protocol → Type}
  {W : StmtIn → Transcript protocol → Type} {Kind : Type} [Finite Kind]

/-- The straight-line extractor of a measured knowledge state function `M` returns the run of
its program `M.straightLineProgram decodeProgram`. -/
theorem MeasuredKnowledgeStateFunction.straightLineExtractor_realizedBy
    {relIn : StmtIn → WitIn → Prop}
    {validOutput : (stmt : StmtIn) → (tr : Transcript protocol) → W stmt tr → Prop}
    (M : MeasuredKnowledgeStateFunction Kind plainRoles protocol StmtIn W (fun _ => WitIn) relIn
      validOutput)
    {decode : ∀ stmt tr, WitOut tr → Option (W stmt tr)}
    (decodeProgram : ∀ stmt tr, BudgetedProgram (decode stmt tr) (Kind → ℕ)) :
    (M.straightLineExtractor (ambient := ambient) decode).RealizedBy
      fun stmt tr => (M.straightLineProgram decodeProgram stmt tr).program :=
  fun stmt tr out _ _ => congrArg pure ((M.straightLineProgram decodeProgram stmt tr).realizes out)

variable {world : StatefulOracle unifSpec ambient} {V : Verifier ambient protocol StmtIn StmtOut}
  {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × DecodedWit)}
  {relOut : (stmt : StmtIn) → (tr : Transcript protocol) → StmtOut → W stmt tr → Prop}
  {draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp}
  {ε : ChallengeNode plainRoles protocol → ℝ≥0∞} {rootBound stepBound leafBound : Kind → ℕ}

local notation "MeasuredKState" => MeasuredKnowledgeStateFunction Kind plainRoles protocol StmtIn
  W (fun _ => WitIn) (fun stmt wit => (stmt, wit) ∈ inputRelation) (fun stmt tr wit =>
    V.validAcceptance world.impl stmt tr (Set.ofPred fun t => relOut stmt tr t wit))

/-- **Round-by-round knowledge soundness implies knowledge soundness with a measured extractor.**
Let `M` be a measured knowledge state function of `V` over the world `world` whose bad challenges
at each node `c` have probability at most `ε c` under `draw`, and whose stage budgets are at most
`rootBound`, `stepBound` and `leafBound`. Let `decodeProgram` compute `decode`, and let `decode`
satisfy the condition `hrel` of
`Verifier.nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing`. Then `V` is
non-adaptively knowledge sound against `world` with challenges drawn by `draw` and the extractor
`M.straightLineExtractor decode`, with error the supremum over paths of the protocol spec
of the summed node errors. The extractor returns the run of
`M.straightLineProgram decodeProgram stmt tr`, and every execution path of that program costs at
most the decoding budget, plus the leaf bound, the step bound once per move of `tr`, and the root
bound. -/
theorem Verifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing
    (M : MeasuredKState) (bounded : M.LocallyBounded draw ε)
    (budget : M.stages.BudgetAtMost rootBound stepBound leafBound)
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      StmtOut DecodedWit)
    (decode : ∀ stmt tr, WitOut tr → Option (W stmt tr))
    (decodeProgram : ∀ stmt tr, BudgetedProgram (decode stmt tr) (Kind → ℕ))
    (hrel : ∀ stmt tr (out : ProverOut tr) t w, V.validAcceptance world.impl stmt tr {t} →
      D.witness ⟨tr, out, some t⟩ t rfl = some w → (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (D.convert tr t w) = some d ∧ relOut stmt tr t d) :
    V.nonAdaptiveKnowledgeSoundnessWithResources (world.prod (.ofStateless draw)) inputRelation
      outputRelation D (M.straightLineExtractor decode)
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c)
      (fun stmt tr => (M.straightLineProgram decodeProgram stmt tr).program)
      (fun stmt tr => (decodeProgram stmt tr).budget +
        (leafBound + (completeSpine plainRoles tr).length • stepBound + rootBound)) :=
  ⟨nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing
      M.toKnowledgeStateFunction bounded D decode hrel,
    M.straightLineExtractor_realizedBy decodeProgram,
    M.straightLineProgram_costAtMost decodeProgram budget⟩

/-- If every node error is at most `e` and every path of the protocol spec meets at most `k`
challenge nodes, `Verifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing`
holds with error `k • e`, the same extractor, program and budget. -/
theorem Verifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing_uniform
    {e : ℝ≥0∞} {k : ℕ} (M : MeasuredKState) (bounded : M.LocallyBounded draw ε)
    (budget : M.stages.BudgetAtMost rootBound stepBound leafBound)
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      StmtOut DecodedWit)
    (decode : ∀ stmt tr, WitOut tr → Option (W stmt tr))
    (decodeProgram : ∀ stmt tr, BudgetedProgram (decode stmt tr) (Kind → ℕ))
    (hrel : ∀ stmt tr (out : ProverOut tr) t w, V.validAcceptance world.impl stmt tr {t} →
      D.witness ⟨tr, out, some t⟩ t rfl = some w → (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (D.convert tr t w) = some d ∧ relOut stmt tr t d)
    (hε : ∀ c, ε c ≤ e) (hcount : ∀ path, (challengeNodesOn plainRoles protocol path).card ≤ k) :
    V.nonAdaptiveKnowledgeSoundnessWithResources (world.prod (.ofStateless draw)) inputRelation
      outputRelation D (M.straightLineExtractor decode) (k • e)
      (fun stmt tr => (M.straightLineProgram decodeProgram stmt tr).program)
      (fun stmt tr => (decodeProgram stmt tr).budget +
        (leafBound + (completeSpine plainRoles tr).length • stepBound + rootBound)) :=
  have h := nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing M bounded
    budget D decode decodeProgram hrel
  ⟨AdversaryModel.knowledgeSoundnessWithExtractor_mono h.1
    (iSup_sum_challengeNodesOn_le_nsmul hε hcount), h.2⟩

end Plain

/-! ### Oracle verifiers -/

section Oracle

variable {protocol : OracleProtocolSpec} {StmtIn StmtOut : Type}
  {inputOracles outputOracles : OracleBundle} {WitIn DecodedWit : Type}
  {ProverOut WitOut : OracleTranscript protocol → Type}
  {W : StmtIn × inputOracles.Data → OracleTranscript protocol → Type} {Kind : Type} [Finite Kind]

/-- The straight-line oracle extractor of a measured knowledge state function `M` returns the run
of its program `M.straightLineProgram decodeProgram`. -/
theorem MeasuredKnowledgeStateFunction.oracleStraightLineExtractor_realizedBy
    {relIn : (stmt : StmtIn × inputOracles.Data) → WitIn → Prop}
    {validOutput : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
      W stmt tr → Prop}
    (M : MeasuredKnowledgeStateFunction Kind oracleRoles protocol (StmtIn × inputOracles.Data) W
      (fun _ => WitIn) relIn validOutput)
    {decode : ∀ stmt tr, WitOut tr → Option (W stmt tr)}
    (decodeProgram : ∀ stmt tr, BudgetedProgram (decode stmt tr) (Kind → ℕ)) :
    (M.oracleStraightLineExtractor decode).RealizedBy
      fun stmt tr => (M.straightLineProgram decodeProgram stmt tr).program :=
  fun stmt tr out => congrArg pure ((M.straightLineProgram decodeProgram stmt tr).realizes out)

variable {V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles}
  {inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn)}
  {outputRelation : Set (OracleVerifier.Output StmtOut outputOracles × DecodedWit)}
  {relOut : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
    OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop}
  {draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp}
  {ε : ChallengeNode oracleRoles protocol → ℝ≥0∞} {rootBound stepBound leafBound : Kind → ℕ}

local notation "MeasuredOracleKState" => MeasuredKnowledgeStateFunction Kind oracleRoles protocol
  (StmtIn × inputOracles.Data) W (fun _ => WitIn) (fun stmt wit => (stmt, wit) ∈ inputRelation)
  (fun stmt tr wit => V.validAcceptance stmt tr (Set.ofPred fun t => relOut stmt tr t wit))

/-- **Round-by-round knowledge soundness of an oracle verifier implies its knowledge soundness
with a measured extractor.** Let `M` be a measured knowledge state function of the oracle verifier
`V` whose bad challenges at each node `c` have probability at most `ε c` under `draw`, and whose
stage budgets are at most `rootBound`, `stepBound` and `leafBound`. Let `decodeProgram` compute
`decode`, and let `decode` satisfy the condition `hrel` of
`OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing`. Then `V`
is non-adaptively knowledge sound with challenges drawn by `draw` and the extractor
`M.oracleStraightLineExtractor decode`, with error the supremum over paths of the protocol spec of
the summed node errors. The extractor returns the run of
`M.straightLineProgram decodeProgram stmt tr`, and every execution path of that program costs at
most the decoding budget, plus the leaf bound, the step bound once per move of the oracle transcript
`tr`, and the root bound. -/
theorem OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing
    (M : MeasuredOracleKState) (bounded : M.LocallyBounded draw ε)
    (budget : M.stages.BudgetAtMost rootBound stepBound leafBound)
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output StmtOut outputOracles) DecodedWit)
    (decode : ∀ stmt tr, WitOut tr → Option (W stmt tr))
    (decodeProgram : ∀ stmt tr, BudgetedProgram (decode stmt tr) (Kind → ℕ))
    (hrel : ∀ stmt tr (out : ProverOut tr) t w, V.validAcceptance stmt tr {t} →
      D.witness ⟨tr, out, some t⟩ t rfl = some w → (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (D.convert tr t w) = some d ∧ relOut stmt tr t d) :
    V.nonAdaptiveKnowledgeSoundnessWithResources (.ofStateless draw) inputRelation outputRelation D
      (M.oracleStraightLineExtractor decode)
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn oracleRoles protocol path, ε c)
      (fun stmt tr => (M.straightLineProgram decodeProgram stmt tr).program)
      (fun stmt tr => (decodeProgram stmt tr).budget +
        (leafBound + (completeSpine oracleRoles tr).length • stepBound + rootBound)) :=
  ⟨nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing
      M.toKnowledgeStateFunction bounded D decode hrel,
    M.oracleStraightLineExtractor_realizedBy decodeProgram,
    M.straightLineProgram_costAtMost decodeProgram budget⟩

namespace OracleVerifier

/-- If every node error is at most `e` and every path of the protocol spec meets at most `k`
challenge nodes, then the conclusion of
`OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing` holds with
error `k • e`, the same extractor, program and budget. -/
theorem nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing_uniform
    {e : ℝ≥0∞} {k : ℕ} (M : MeasuredOracleKState) (bounded : M.LocallyBounded draw ε)
    (budget : M.stages.BudgetAtMost rootBound stepBound leafBound)
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output StmtOut outputOracles) DecodedWit)
    (decode : ∀ stmt tr, WitOut tr → Option (W stmt tr))
    (decodeProgram : ∀ stmt tr, BudgetedProgram (decode stmt tr) (Kind → ℕ))
    (hrel : ∀ stmt tr (out : ProverOut tr) t w, V.validAcceptance stmt tr {t} →
      D.witness ⟨tr, out, some t⟩ t rfl = some w → (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (D.convert tr t w) = some d ∧ relOut stmt tr t d)
    (hε : ∀ c, ε c ≤ e) (hcount : ∀ path, (challengeNodesOn oracleRoles protocol path).card ≤ k) :
    V.nonAdaptiveKnowledgeSoundnessWithResources (.ofStateless draw) inputRelation outputRelation D
      (M.oracleStraightLineExtractor decode) (k • e)
      (fun stmt tr => (M.straightLineProgram decodeProgram stmt tr).program)
      (fun stmt tr => (decodeProgram stmt tr).budget +
        (leafBound + (completeSpine oracleRoles tr).length • stepBound + rootBound)) :=
  have h := nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing M bounded
    budget D decode decodeProgram hrel
  ⟨AdversaryModel.knowledgeSoundnessWithExtractor_mono h.1
    (iSup_sum_challengeNodesOn_le_nsmul hε hcount), h.2⟩

end OracleVerifier

end Oracle

end Interactive
