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

`OfRoundByRound` shows that a locally bounded knowledge state function `F` makes a verifier
state-restoration knowledge sound with the completed-view extractor `F.srExtractor decode`. That
extractor decodes the prover's output witness with `decode` and runs the backward maps of `F`
along the completed transcript. This file adds the cost of that extractor.

A measured knowledge state function `M` (`RoundByRound/MeasuredExtraction`) has a budgeted program
for each backward map, and a budgeted program `decodeProgram` computes `decode`. The extractor
`M.srExtractor decode` then returns the run of the named program `M.srProgram decodeProgram`
(`MeasuredKnowledgeStateFunction.srExtractor_realizedBy`). Under stage bounds, a decoding bound
`decodeBound stmt` and a bound `moves` on the number of moves of a transcript, every completed
path of that program costs at most

```text
decodeBound stmt + (leaf bound + moves • step bound + root bound)
```

on every input. The budget depends on the statement only. It does not grow with the query budget.

## Main definitions

* `MeasuredKnowledgeStateFunction.srBudgetedProgram` and
  `MeasuredKnowledgeStateFunction.srProgram`: the program of the completed-view extractor at a
  statement, path and view. It runs `decodeProgram` on the converted output witness, then the
  stage programs `M.stages.programAlong` along the completed transcript.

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
  extractor the completed view. Its cost is the cost of decoding and of the backward maps. A
  Fiat–Shamir extractor rebuilds the view from the verifier's query log. That reading is charged
  in `FiatShamir/MeasuredKnowledgeSoundness`.
* **Uniform bounds.** The budget of `Verifier.srKnowledgeSoundnessWithResources` depends on the
  number of counted queries and on the statement, and not on the path. The theorem therefore
  takes a decoding bound uniform over transcripts and a bound `moves` on the number of moves of
  every transcript. A protocol spec of fixed shape has such a bound. A protocol spec whose number
  of rounds depends on a prover message may not.
* **What is free.** The budget counts the declared operations of `decodeProgram` and of the stage
  programs. Everything that `RoundByRound/MeasuredExtraction` and
  `Implications/MeasuredKnowledgeSoundness` exclude is free here as well, including the cast of
  the output witness along the view's path equation.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleSpec OracleComp
open scoped ENNReal

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtOut : Type}
  {Out WitOut : StmtIn → Path protocol → Type} {W : StmtIn → Transcript protocol → Type}
  {WitIn DecodedWit : Type} {Kind : Type} [Finite Kind]

namespace MeasuredKnowledgeStateFunction

variable {relIn : StmtIn → WitIn → Prop} {validOutput : ∀ stmt tr, W stmt tr → Prop}
  {decode : ∀ stmt tr, WitOut stmt tr.path → Option (W stmt tr)}

/-- The budgeted program of the completed-view extractor at the statement `stmt`, path `path` and
view `view`. It converts the output witness along the path equation of `view`, runs
`decodeProgram stmt view.1`, and then the stage programs along `view.1`. It returns `none` without
running the stage programs if decoding fails. Both logs are ignored. -/
def srBudgetedProgram
    (M : MeasuredKnowledgeStateFunction Kind plainRoles protocol StmtIn W (fun _ => WitIn) relIn
      validOutput)
    (decodeProgram : ∀ stmt tr, BudgetedProgram (decode stmt tr) (Kind → ℕ)) (stmt : StmtIn)
    (path : Path protocol) (view : TranscriptAt plainRoles protocol path) :
    BudgetedProgram (fun x : SRExtractor.ProgramInput ambient StmtIn protocol WitOut stmt path =>
      (decode stmt view.val (cast (congrArg (WitOut stmt) view.property.symm) x.1)).bind
        (M.extractAlong stmt view.val)) (Kind → ℕ) :=
  (((M.stages.programAlong stmt view.val).optionBind fun _ => Nat.zero_le _).comp
    (decodeProgram stmt view.val)).contramap
    fun x : SRExtractor.ProgramInput ambient StmtIn protocol WitOut stmt path =>
      cast (congrArg (WitOut stmt) view.property.symm) x.1

/-- The program of the completed-view extractor of `M` (`srBudgetedProgram`). -/
def srProgram
    (M : MeasuredKnowledgeStateFunction Kind plainRoles protocol StmtIn W (fun _ => WitIn) relIn
      validOutput)
    (decodeProgram : ∀ stmt tr, BudgetedProgram (decode stmt tr) (Kind → ℕ)) :
    SRExtractor.Program ambient StmtIn protocol WitIn WitOut (Kind → ℕ) :=
  fun stmt path view => (M.srBudgetedProgram decodeProgram stmt path view).program

/-- The budget of the completed-view program is the decoding budget plus the budget of the stage
programs along the completed transcript. -/
theorem srBudgetedProgram_budget
    (M : MeasuredKnowledgeStateFunction Kind plainRoles protocol StmtIn W (fun _ => WitIn) relIn
      validOutput)
    (decodeProgram : ∀ stmt tr, BudgetedProgram (decode stmt tr) (Kind → ℕ)) (stmt : StmtIn)
    (path : Path protocol) (view : TranscriptAt plainRoles protocol path) :
    (M.srBudgetedProgram (ambient := ambient) decodeProgram stmt path view).budget =
      (decodeProgram stmt view.val).budget + (M.stages.programAlong stmt view.val).budget :=
  rfl

/-- The completed-view extractor of `M` returns the run of its program
`M.srProgram decodeProgram`. -/
theorem srExtractor_realizedBy
    (M : MeasuredKnowledgeStateFunction Kind plainRoles protocol StmtIn W (fun _ => WitIn) relIn
      validOutput)
    (decodeProgram : ∀ stmt tr, BudgetedProgram (decode stmt tr) (Kind → ℕ)) :
    (M.srExtractor (ambient := ambient) decode).RealizedBy (M.srProgram decodeProgram) :=
  fun stmt path view out proverLog verifierLog =>
    congrArg pure ((M.srBudgetedProgram decodeProgram stmt path view).realizes
      (out, proverLog, verifierLog))

/-- Under stage bounds, a decoding bound uniform over transcripts and a bound on the number of
moves, every completed path of the completed-view program costs at most the decoding bound plus
the leaf bound, the step bound once per move and the root bound. -/
theorem srProgram_costAtMost
    (M : MeasuredKnowledgeStateFunction Kind plainRoles protocol StmtIn W (fun _ => WitIn) relIn
      validOutput)
    (decodeProgram : ∀ stmt tr, BudgetedProgram (decode stmt tr) (Kind → ℕ))
    {rootBound stepBound leafBound : Kind → ℕ}
    (budget : M.stages.BudgetAtMost rootBound stepBound leafBound)
    {decodeBound : StmtIn → Kind → ℕ}
    (hdecode : ∀ stmt tr, (decodeProgram stmt tr).budget ≤ decodeBound stmt) {moves : ℕ}
    (hmoves : ∀ tr : Transcript protocol, (completeSpine plainRoles tr).length ≤ moves)
    (stmt : StmtIn) (path : Path protocol) (view : TranscriptAt plainRoles protocol path) :
    (M.srProgram (ambient := ambient) decodeProgram stmt path view).CostAtMost
      (decodeBound stmt + (leafBound + moves • stepBound + rootBound)) :=
  (M.srBudgetedProgram decodeProgram stmt path view).costAtMost.mono
    (add_le_add (hdecode stmt view.val)
      ((M.stages.programAlong_budget_le budget stmt view.val).trans
        (add_le_add
          (add_le_add le_rfl (nsmul_le_nsmul_left (fun _ => Nat.zero_le _) (hmoves view.val)))
          le_rfl)))

end MeasuredKnowledgeStateFunction

variable [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
  {V : Verifier ambient protocol StmtIn StmtOut} {world : StatefulOracle unifSpec ambient}
  {counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop} [DecidablePred counts]
  {ε : ChallengeNode plainRoles protocol → ℝ≥0∞}
  {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × DecodedWit)}
  {readWitness : ∀ stmt path, StmtOut → DecodedWit → WitOut stmt path}
  {relOut : (stmt : StmtIn) → (tr : Transcript protocol) → StmtOut → W stmt tr → Prop}
  {statement : (obs : SROutcome ambient StmtIn protocol Out StmtOut) → Option StmtOut}
  {witness : ∀ stmt path, TranscriptAt plainRoles protocol path → StmtOut → Out stmt path →
    Option DecodedWit}
  {rootBound stepBound leafBound : Kind → ℕ} {decodeBound : StmtIn → Kind → ℕ} {moves : ℕ}

local notation "MeasuredKState" => MeasuredKnowledgeStateFunction Kind plainRoles protocol StmtIn
  W (fun _ => WitIn) (fun stmt wit => (stmt, wit) ∈ inputRelation) (fun stmt tr wit =>
    V.validAcceptance world.impl stmt tr (Set.ofPred fun t => relOut stmt tr t wit))

/-- **Round-by-round knowledge soundness implies measured state-restoration knowledge
soundness.** Let `M` be a locally bounded measured knowledge state function of `V` over
`world.impl` with node errors `ε` under uniform challenges, and stage budgets at most `rootBound`,
`stepBound` and `leafBound`. Let `decodeProgram` compute `decode` within `decodeBound stmt` on
every transcript, let every transcript have at most `moves` moves, and let `decode` satisfy the
condition `hrel` of `Verifier.srKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundness`.

Then the one extractor `M.srExtractor decode` makes `V` state-restoration knowledge sound at every
query budget `Q`, with the error of `OfRoundByRound`. It returns the run of
`M.srProgram decodeProgram`, and every completed path of that program costs at most
`decodeBound stmt + (leafBound + moves • stepBound + rootBound)`. -/
theorem Verifier.srKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness
    (M : MeasuredKState)
    (bounded : M.LocallyBounded (challengeQueryImpl plainRoles protocol) ε)
    (budget : M.stages.BudgetAtMost rootBound stepBound leafBound)
    (decode : ∀ stmt tr, WitOut stmt tr.path → Option (W stmt tr))
    (decodeProgram : ∀ stmt tr, BudgetedProgram (decode stmt tr) (Kind → ℕ))
    (hdecode : ∀ stmt tr, (decodeProgram stmt tr).budget ≤ decodeBound stmt)
    (hmoves : ∀ tr : Transcript protocol, (completeSpine plainRoles tr).length ≤ moves)
    (hrel : ∀ stmt tr t w, V.validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧ relOut stmt tr t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    V.srKnowledgeSoundnessWithResources (Out := Out) world counts inputRelation outputRelation
      statement witness readWitness (M.srExtractor decode)
      (fun Q => Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c)
      (M.srProgram decodeProgram)
      (fun _ stmt => decodeBound stmt + (leafBound + moves • stepBound + rootBound)) :=
  ⟨fun Q => srKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundness M.toKnowledgeStateFunction
      bounded decode hrel hcounts Q,
    M.srExtractor_realizedBy decodeProgram,
    fun stmt path view => (M.srProgram_costAtMost decodeProgram budget hdecode hmoves stmt path
      view).costWithin _⟩

/-- With node errors at most `e` and at most `k` challenges on every path,
`Verifier.srKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness` holds with error
`(Q + k) * e` at query budget `Q`, and the same extractor, program and budget. -/
theorem Verifier.srKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness_uniform
    {e : ℝ≥0∞} {k : ℕ} (M : MeasuredKState)
    (bounded : M.LocallyBounded (challengeQueryImpl plainRoles protocol) ε)
    (budget : M.stages.BudgetAtMost rootBound stepBound leafBound)
    (decode : ∀ stmt tr, WitOut stmt tr.path → Option (W stmt tr))
    (decodeProgram : ∀ stmt tr, BudgetedProgram (decode stmt tr) (Kind → ℕ))
    (hdecode : ∀ stmt tr, (decodeProgram stmt tr).budget ≤ decodeBound stmt)
    (hmoves : ∀ tr : Transcript protocol, (completeSpine plainRoles tr).length ≤ moves)
    (hrel : ∀ stmt tr t w, V.validAcceptance world.impl stmt tr {out | out = t} →
      (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (readWitness stmt tr.path t w) = some d ∧ relOut stmt tr t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles protocol path).card ≤ k) :
    V.srKnowledgeSoundnessWithResources (Out := Out) world counts inputRelation outputRelation
      statement witness readWitness (M.srExtractor decode) (fun Q => (Q + k : ℕ) * e)
      (M.srProgram decodeProgram)
      (fun _ stmt => decodeBound stmt + (leafBound + moves • stepBound + rootBound)) :=
  (srKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness M bounded budget decode
    decodeProgram hdecode hmoves hrel hcounts).mono
    (fun _ => srError_le_uniform hε hcount) fun _ _ => le_rfl

end Interactive
