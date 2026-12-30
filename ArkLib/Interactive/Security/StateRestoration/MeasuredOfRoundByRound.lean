/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.StateRestoration.Measured
public import ArkLib.Interactive.Security.StateRestoration.OfRoundByRound
public import ArkLib.Interactive.Security.RoundByRound.MeasuredExtraction

/-!
# Round-by-round knowledge soundness implies measured state-restoration knowledge soundness

`OfRoundByRound` gives a state-restoration extractor `F.srExtractor` for a locally bounded
knowledge state function `F`. The game and the state function use the same sets of
statement–witness pairs. The extractor runs the backward maps of `F` from the decoded output
witness along the completed transcript.

A measured knowledge state function `M` supplies a budgeted program for each backward map.
With at most `moves` moves per transcript, the extractor costs at most
`leafBound + moves • stepBound + rootBound` on every input, independent of the query budget.

## Main definitions

* `MeasuredKnowledgeStateFunction.srBudgetedProgram` and
  `MeasuredKnowledgeStateFunction.srProgram` run the stage programs of `M` along the completed
  transcript.

## Main statements

* `MeasuredKnowledgeStateFunction.srExtractor_realizedBy`: the completed-view extractor returns the
  run of `srProgram`.
* `Verifier.srKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness`: a locally bounded
  measured knowledge state function gives state-restoration knowledge soundness with a measured
  extractor, the error of `OfRoundByRound` at each query budget, and the budget above.
* `Verifier.srKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness_uniform`: the same with
  error `(Q + k) * e` at query budget `Q`.

## Implementation notes

* **No query log is read.** The program reads neither query log, because the game passes the
  extractor the completed view. Its cost is the cost of the backward maps. A
  Fiat–Shamir extractor rebuilds the view from the verifier's query log. That reading is charged
  in `FiatShamir/MeasuredKnowledgeSoundness`.
* **Uniform bounds.** The budget of `Verifier.srKnowledgeSoundnessWithResources` depends on the
  number of counted queries and on the statement, and not on the path. The theorem therefore
  takes a bound `moves` on the number of moves of every transcript. A protocol spec of fixed
  shape has such a bound. A protocol spec whose number of rounds depends on a prover message
  may not.
* **What is free.** The budget counts the declared operations of the stage programs. Everything
  that `RoundByRound/MeasuredExtraction` and `Implications/MeasuredKnowledgeSoundness` exclude is
  free here as well.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleSpec OracleComp
open scoped ENNReal

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtOut : Type}
  {Out : StmtIn → Path protocol → Type}
  {WitIn DecodedWit : Type} {Kind : Type} [Finite Kind]

namespace MeasuredKnowledgeStateFunction

variable {relIn : StmtIn → WitIn → Prop}
  {validOutput : StmtIn → Transcript protocol → DecodedWit → Prop}

/-- The completed-view extractor runs the stage programs along `view.val` from the output
witness. It ignores both logs. -/
def srBudgetedProgram
    (M : MeasuredKnowledgeStateFunction Kind plainRoles protocol StmtIn
      (fun _ _ => DecodedWit) (fun _ => WitIn) relIn validOutput)
    (stmt : StmtIn)
    (path : Path protocol) (view : TranscriptAt plainRoles protocol path) :
    BudgetedProgram
      (fun x : SRExtractor.ProgramInput ambient StmtIn protocol DecodedWit =>
        M.extractAlong stmt view.val x.1) (Kind → ℕ) :=
  (M.stages.programAlong stmt view.val).contramap
    fun x : SRExtractor.ProgramInput ambient StmtIn protocol DecodedWit => x.1

/-- The program of the completed-view extractor of `M` (`srBudgetedProgram`). -/
def srProgram
    (M : MeasuredKnowledgeStateFunction Kind plainRoles protocol StmtIn
      (fun _ _ => DecodedWit) (fun _ => WitIn) relIn validOutput) :
    SRExtractor.Program ambient StmtIn protocol WitIn DecodedWit (Kind → ℕ) :=
  fun stmt path view => (M.srBudgetedProgram stmt path view).program

/-- The completed-view program uses the budget of the stages along the completed transcript. -/
theorem srBudgetedProgram_budget
    (M : MeasuredKnowledgeStateFunction Kind plainRoles protocol StmtIn
      (fun _ _ => DecodedWit) (fun _ => WitIn) relIn validOutput)
    (stmt : StmtIn)
    (path : Path protocol) (view : TranscriptAt plainRoles protocol path) :
    (M.srBudgetedProgram (ambient := ambient) stmt path view).budget =
      (M.stages.programAlong stmt view.val).budget :=
  rfl

/-- The completed-view extractor of `M` returns the run of its program `M.srProgram`. -/
theorem srExtractor_realizedBy
    (M : MeasuredKnowledgeStateFunction Kind plainRoles protocol StmtIn
      (fun _ _ => DecodedWit) (fun _ => WitIn) relIn validOutput) :
    (M.srExtractor (ambient := ambient)).RealizedBy M.srProgram :=
  fun stmt path view out proverLog verifierLog =>
    congrArg pure ((M.srBudgetedProgram stmt path view).realizes
      (out, proverLog, verifierLog))

/-- If every transcript has at most `moves` moves, each completed path costs at most the leaf
bound, `moves` times the step bound and the root bound. -/
theorem srProgram_costAtMost
    (M : MeasuredKnowledgeStateFunction Kind plainRoles protocol StmtIn
      (fun _ _ => DecodedWit) (fun _ => WitIn) relIn validOutput)
    {rootBound stepBound leafBound : Kind → ℕ}
    (budget : M.stages.BudgetAtMost rootBound stepBound leafBound)
    {moves : ℕ}
    (hmoves : ∀ tr : Transcript protocol, (completeSpine plainRoles tr).length ≤ moves)
    (stmt : StmtIn) (path : Path protocol) (view : TranscriptAt plainRoles protocol path) :
    (M.srProgram (ambient := ambient) stmt path view).CostAtMost
      (leafBound + moves • stepBound + rootBound) :=
  (M.srBudgetedProgram stmt path view).costAtMost.mono
    ((M.stages.programAlong_budget_le budget stmt view.val).trans
      (add_le_add
        (add_le_add le_rfl (nsmul_le_nsmul_left (fun _ => Nat.zero_le _) (hmoves view.val)))
        le_rfl))

end MeasuredKnowledgeStateFunction

variable [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
  {V : Verifier ambient protocol StmtIn StmtOut} {world : StatefulOracle unifSpec ambient}
  {counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop} [DecidablePred counts]
  {ε : ChallengeNode plainRoles protocol → ℝ≥0∞}
  {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × DecodedWit)}
  {statement : (obs : SROutcome ambient StmtIn protocol Out StmtOut) → Option StmtOut}
  {witness : ∀ stmt path, TranscriptAt plainRoles protocol path → StmtOut → Out stmt path →
    Option DecodedWit}
  {rootBound stepBound leafBound : Kind → ℕ} {moves : ℕ}

local notation "MeasuredKState" => MeasuredKnowledgeStateFunction Kind plainRoles protocol StmtIn
  (fun _ _ => DecodedWit) (fun _ => WitIn) (fun stmt wit => (stmt, wit) ∈ inputRelation)
  (fun stmt tr wit => V.validAcceptance world.impl stmt tr
    (Set.ofPred fun t => (t, wit) ∈ outputRelation))

/-- **Round-by-round knowledge soundness implies measured state-restoration knowledge
soundness.** Let `M` be a locally bounded measured knowledge state function of `V` over
`world.impl` with node errors `ε` under uniform challenges, and stage budgets at most `rootBound`,
`stepBound` and `leafBound`. Suppose every transcript has at most `moves` moves.

Then `M.srExtractor` makes `V` state-restoration knowledge sound between the same relations
at every query budget `Q`, with the error of `OfRoundByRound`. It returns the run of `M.srProgram`.
Every completed path of this program costs at most `leafBound + moves • stepBound + rootBound`. -/
theorem Verifier.srKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness
    (M : MeasuredKState)
    (bounded : M.LocallyBounded (challengeQueryImpl plainRoles protocol) ε)
    (budget : M.stages.BudgetAtMost rootBound stepBound leafBound)
    (hmoves : ∀ tr : Transcript protocol, (completeSpine plainRoles tr).length ≤ moves)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    V.srKnowledgeSoundnessWithResources (Out := Out) world counts inputRelation outputRelation
      statement witness M.srExtractor
      (fun Q => Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c)
      M.srProgram
      (fun _ _ => leafBound + moves • stepBound + rootBound) :=
  ⟨fun Q => srKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundness M.toKnowledgeStateFunction
      bounded hcounts Q,
    M.srExtractor_realizedBy,
    fun stmt path view => (M.srProgram_costAtMost budget hmoves stmt path view).costWithin _⟩

/-- With node errors at most `e` and at most `k` challenges on every path,
`Verifier.srKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness` holds with error
`(Q + k) * e` at query budget `Q`, and the same extractor, program and budget. -/
theorem Verifier.srKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness_uniform
    {e : ℝ≥0∞} {k : ℕ} (M : MeasuredKState)
    (bounded : M.LocallyBounded (challengeQueryImpl plainRoles protocol) ε)
    (budget : M.stages.BudgetAtMost rootBound stepBound leafBound)
    (hmoves : ∀ tr : Transcript protocol, (completeSpine plainRoles tr).length ≤ moves)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles protocol path).card ≤ k) :
    V.srKnowledgeSoundnessWithResources (Out := Out) world counts inputRelation outputRelation
      statement witness M.srExtractor (fun Q => (Q + k : ℕ) * e)
      M.srProgram
      (fun _ _ => leafBound + moves • stepBound + rootBound) :=
  (srKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness M bounded budget hmoves hcounts).mono
    (fun _ => srError_le_uniform hε hcount) fun _ _ => le_rfl

end Interactive
