/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.Extraction
public import PolyFun.PFunctor.Free.Cost.Measured

/-!
# Knowledge state functions with measured extraction

The papers' round-by-round knowledge soundness also bounds the extractor's running time. The
backward maps of a `KnowledgeStateFunction` (`RoundByRound/KnowledgeSoundness.lean`) are plain
functions with no cost. This file attaches a program with a budget to each map, so a theorem can
state how much work extraction does.

## Stage programs

* A knowledge state function extracts in three kinds of stage: the leaf map, the step map at
  each move (`KnowledgeStateFunction.stageMap`), and the root map.
* `KnowledgeStateFunction.MeasuredStages` gives each stage a budgeted instruction program
  (`PFunctor.FreeM.BudgetedProgram`), indexed by the statement and the full transcript prefix.
* `MeasuredStages.programAlong` composes the programs along a completed transcript. It computes
  `KnowledgeStateFunction.extractAlong`, and its budget is the sum of the stage budgets.

## Programs on optional inputs and dependent pairs

The stage programs of composite state functions are built from those of the parts with uncharged
plumbing. `PFunctor.FreeM.MeasuredProgram.map` post-composes an uncharged map on results,
`MeasuredProgram.optionBind` and `MeasuredProgram.optionMap` lift a program to `Option` inputs (the
`none` branch makes no call), and `MeasuredProgram.sigma` runs, on a dependent pair `⟨a, b⟩`, the
branch of `a` on `b`. The `BudgetedProgram` forms keep the budget (`optionBind` and `optionMap`
need it to be at least `0`, and `sigma` takes a common bound on the branches).
`BudgetedProgram.congr` moves a program to a pointwise equal function.

## Bounds

* `MeasuredStages.BudgetAtMost` bounds the root, step and leaf budgets separately. The composed
  budget is then at most the leaf bound, plus the step bound once per move, plus the root bound
  (`MeasuredStages.programAlong_budget_le`). With zero root and leaf bounds this is the
  transcript length times the step bound (`MeasuredStages.programAlong_budget_le_nsmul`).
* On an oracle protocol, `MeasuredStages.ProtocolBudgetAtMost` bounds message and oracle-message
  steps by one bound and challenge steps by another (`MeasuredStages.stepBound`). A common step
  bound gives both (`MeasuredStages.BudgetAtMost.protocolBudgetAtMost`).
* `MeasuredKnowledgeStateFunction` counts resources of a finite kind type `Kind` as natural
  numbers, added and compared pointwise. A scalar count uses `Unit → Nat`.

## What a budget does not cover

A budget counts the declared instructions of one stage under the accounting of
`PFunctor.FreeM.MeasuredProgram`, whose docstring lists what is uncharged. Every map has a program
with budget zero (`MeasuredStages.zero`), so a budget is evidence only for a named program with a
stated instruction set. In addition:

* A stage may compute anything from the statement and the earlier moves without charge, and
  stages at different prefixes may have different budgets. A common bound is the hypothesis
  `MeasuredStages.BudgetAtMost`.
* The witness types are chosen with the state function, so a game must separately charge the
  conversion between them and its own witnesses.
* The cost of running the composition, the size of intermediate witnesses and the cost of the
  knowledge states are not bounded.
* The budget along a transcript depends on the transcript. Through an unbounded protocol the
  number of moves is unbounded, so a stage bound alone gives no global bound.

## Main definitions

* `KnowledgeStateFunction.MeasuredStages`, `MeasuredStages.programFrom`,
  `MeasuredStages.programAlong`: stage programs and their composition along a transcript.
* `MeasuredStages.BudgetAtMost`, `MeasuredStages.ProtocolBudgetAtMost`: stage bounds.
* `MeasuredKnowledgeStateFunction`: a state function with stage programs counting resources of a
  finite kind type.
* `PFunctor.FreeM.MeasuredProgram.map`, `MeasuredProgram.optionBind`, `MeasuredProgram.optionMap`,
  `MeasuredProgram.sigma` and their `BudgetedProgram` forms.

## Main statements

* `MeasuredStages.run_programAlong`: the composed program computes `extractAlong`.
* `MeasuredStages.programAlong_budget_le`, `MeasuredStages.programAlong_costAtMost`: the composed
  budget, and the cost of every execution path, is at most the leaf bound, plus the step bound
  once per move, plus the root bound.

## Implementation notes

Measured forms of the compositions of state functions live elsewhere.
`Composition/MeasuredStages.lean` composes stage programs along `KnowledgeStateFunction.append`
and its restrictions, and `Choreo/MeasuredKnowledge.lean` does so for the named composites of
`Choreo` scripts (`bindPath`, `bind`, `repeatUp`, bad events). At the seam of an append, the
composed step charges the step of the prefix, the leaf of the prefix and the root of the suffix.
On a fixed transcript `tr₁ ++ tr₂`, `MeasuredStages.appendProgramAlong` runs the suffix program
along `tr₂` and, when it returns a witness, the prefix program along `tr₁`. Its budget is the sum
of their budgets.
`Fri/MeasuredKnowledge.lean` instantiates them for FRI.

The end-to-end theorems with a measured extractor live elsewhere:
`Implications/MeasuredKnowledgeSoundness.lean` for straight-line extraction,
`StateRestoration/MeasuredOfRoundByRound.lean` for the state-restoration game and
`FiatShamir/MeasuredKnowledgeSoundness.lean` for the Fiat–Shamir compiler.

## References

* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/

@[expose] public section

universe uA uI u w

/-! ### Programs on optional inputs and dependent pairs -/

namespace PFunctor.FreeM

namespace MeasuredProgram

variable {Input : Type uI} {Result Result' : Type u} {ω : Type w}

/-- Post-compose a program with an uncharged map on results. The view, the operations, the answers
and the prices are unchanged. -/
def map (g : Result → Result') (M : MeasuredProgram Input Result ω) :
    MeasuredProgram Input Result' ω where
  View := M.View
  view := M.view
  Op := M.Op
  spec := M.spec
  program v := g <$> M.program v
  answer := M.answer
  cost := M.cost

/-- The mapped program returns the map of the result. -/
@[simp] theorem run_map (g : Result → Result') (M : MeasuredProgram Input Result ω) (i : Input) :
    (M.map g).run i = g (M.run i) := by
  simp only [run, map, FreeM.liftM_map]
  rfl

/-- If `M` computes `f`, then `M.map g` computes `g ∘ f`. -/
theorem Realizes.map {M : MeasuredProgram Input Result ω} {f : Input → Result} (h : M.Realizes f)
    (g : Result → Result') : (M.map g).Realizes (g ∘ f) := fun i => by
  rw [run_map, Function.comp_apply, h i]

/-- A budget of `M` is a budget of `M.map g`. -/
theorem CostAtMost.map [Add ω] [Zero ω] [LE ω] {M : MeasuredProgram Input Result ω} {B : ω}
    (h : M.CostAtMost B) (g : Result → Result') : (M.map g).CostAtMost B := fun v p =>
  (Path.charge_pullMap (c := M.cost) g (M.program v) p).trans_le (h v _)

/-- The program for `fun o => o.bind f`, from a program `M` for `f`. On `some i` it runs `M` on
`i`, with the same operations and prices. On `none` it returns `none` with no operation. -/
def optionBind (M : MeasuredProgram Input (Option Result) ω) :
    MeasuredProgram (Option Input) (Option Result) ω where
  View := Option M.View
  view := Option.map M.view
  Op := M.Op
  spec
    | none, _ => PUnit
    | some v, o => M.spec v o
  program
    | none => .pure none
    | some v => M.program v
  answer
    | none, _ => PUnit.unit
    | some v, o => M.answer v o
  cost := M.cost

/-- The program for `fun o => o.bind f` runs `M` on a present input. -/
@[simp] theorem run_optionBind (M : MeasuredProgram Input (Option Result) ω) (o : Option Input) :
    M.optionBind.run o = o.bind M.run := by
  cases o <;> rfl

/-- If `M` computes `f`, then `M.optionBind` computes `fun o => o.bind f`. -/
theorem Realizes.optionBind {M : MeasuredProgram Input (Option Result) ω}
    {f : Input → Option Result} (h : M.Realizes f) :
    M.optionBind.Realizes fun o => o.bind f := by
  rintro (_ | i)
  · rfl
  · exact h i

/-- A budget of `M` that is at least `0`, the cost of the `none` branch, is a budget of
`M.optionBind`. -/
theorem CostAtMost.optionBind [Add ω] [Zero ω] [LE ω]
    {M : MeasuredProgram Input (Option Result) ω} {B : ω} (h : M.CostAtMost B) (h0 : 0 ≤ B) :
    M.optionBind.CostAtMost B := by
  rintro (_ | v) p
  · exact h0
  · exact h v p

/-- The program for `Option.map f`, from a program `M` for `f`: `M.map some`, run through
`optionBind`. On `none` it returns `none` with no operation. -/
def optionMap (M : MeasuredProgram Input Result ω) :
    MeasuredProgram (Option Input) (Option Result) ω :=
  (M.map some).optionBind

/-- The program for `Option.map f` runs `M` on a present input. -/
@[simp] theorem run_optionMap (M : MeasuredProgram Input Result ω) (o : Option Input) :
    M.optionMap.run o = o.map M.run := by
  cases o
  · rfl
  · exact run_map some M _

/-- If `M` computes `f`, then `M.optionMap` computes `Option.map f`. -/
theorem Realizes.optionMap {M : MeasuredProgram Input Result ω} {f : Input → Result}
    (h : M.Realizes f) : M.optionMap.Realizes (Option.map f) := by
  rintro (_ | i)
  · rfl
  · exact ((h.map some) i).trans rfl

/-- A budget of `M` that is at least `0`, the cost of the `none` branch, is a budget of
`M.optionMap`. -/
theorem CostAtMost.optionMap [Add ω] [Zero ω] [Preorder ω] {M : MeasuredProgram Input Result ω}
    {B : ω} (h : M.CostAtMost B) (h0 : 0 ≤ B) : M.optionMap.CostAtMost B :=
  (h.map some).optionBind h0

section sigma

variable {α : Type u} {β : α → Type uI}

/-- The inclusion of the interface of the branch `a` at view `v` into the interface of `sigma`. -/
def sigmaLens (M : (a : α) → MeasuredProgram (β a) Result ω) (a : α) (v : (M a).View) :
    Lens ⟨(M a).Op, (M a).spec v⟩
      ⟨(a : α) × (_ : (M a).View) × (M a).Op, fun o => (M o.1).spec o.2.1 o.2.2⟩ :=
  ⟨fun o => ⟨a, v, o⟩, fun _ b => b⟩

/-- The program that runs, on an input `⟨a, b⟩`, the program of the branch `a` on `b`. Every
operation is tagged with its branch and view, and keeps its answer and price. -/
def sigma (M : (a : α) → MeasuredProgram (β a) Result ω) :
    MeasuredProgram ((a : α) × β a) Result ω where
  View := (a : α) × (M a).View
  view i := ⟨i.1, (M i.1).view i.2⟩
  Op := (a : α) × (_ : (M a).View) × (M a).Op
  spec _ o := (M o.1).spec o.2.1 o.2.2
  program v := ((M v.1).program v.2).mapLens (sigmaLens M v.1 v.2)
  answer _ o := (M o.1).answer o.2.1 o.2.2
  cost o := (M o.1).cost o.2.2

/-- `sigma M` runs the program of the input's branch. -/
@[simp] theorem run_sigma (M : (a : α) → MeasuredProgram (β a) Result ω) (i : (a : α) × β a) :
    (MeasuredProgram.sigma M).run i = (M i.1).run i.2 := by
  simp only [run, MeasuredProgram.sigma, FreeM.liftM_mapLens]
  rfl

/-- If every branch `M a` computes `f a`, then `sigma M` computes `fun i => f i.1 i.2`. -/
theorem Realizes.sigma {M : (a : α) → MeasuredProgram (β a) Result ω}
    {f : (a : α) → β a → Result} (h : ∀ a, (M a).Realizes (f a)) :
    (MeasuredProgram.sigma M).Realizes (fun i => f i.1 i.2) := fun i =>
  (h i.1 i.2).trans (run_sigma M i).symm

/-- A common budget of the branches is a budget of `sigma M`. -/
theorem CostAtMost.sigma [Add ω] [Zero ω] [LE ω] {M : (a : α) → MeasuredProgram (β a) Result ω}
    {B : ω} (h : ∀ a, (M a).CostAtMost B) : (MeasuredProgram.sigma M).CostAtMost B := fun v p =>
  (Path.charge_pullMapLens (d := (MeasuredProgram.sigma M).cost) (sigmaLens M v.1 v.2)
    ((M v.1).program v.2) p).trans_le (h v.1 v.2 _)

end sigma

end MeasuredProgram

namespace BudgetedProgram

variable {Input : Type uI} {Result Result' : Type u} {ω : Type w}

/-- The same program and budget, for a function equal to `f` at every input. -/
def congr [Add ω] [Zero ω] [LE ω] {f g : Input → Result} (M : BudgetedProgram f ω)
    (h : ∀ i, f i = g i) : BudgetedProgram g ω :=
  ⟨M.program, M.budget, fun i => (h i).symm.trans (M.realizes i), M.costAtMost⟩

/-- The budgeted program for `g ∘ f`, with the budget of `M`. -/
def map [Add ω] [Zero ω] [LE ω] {f : Input → Result} (g : Result → Result')
    (M : BudgetedProgram f ω) : BudgetedProgram (g ∘ f) ω :=
  ⟨M.program.map g, M.budget, M.realizes.map g, M.costAtMost.map g⟩

/-- The budgeted program for `fun o => o.bind f`, with the budget of `M`. The budget must be at
least `0`, the cost of the `none` branch. -/
def optionBind [Add ω] [Zero ω] [LE ω] {f : Input → Option Result} (M : BudgetedProgram f ω)
    (h0 : 0 ≤ M.budget) : BudgetedProgram (fun o : Option Input => o.bind f) ω :=
  ⟨M.program.optionBind, M.budget, M.realizes.optionBind, M.costAtMost.optionBind h0⟩

/-- The budgeted program for `Option.map f`, with the budget of `M`. The budget must be at least
`0`, the cost of the `none` branch. -/
def optionMap [Add ω] [Zero ω] [Preorder ω] {f : Input → Result} (M : BudgetedProgram f ω)
    (h0 : 0 ≤ M.budget) : BudgetedProgram (Option.map f) ω :=
  ⟨M.program.optionMap, M.budget, M.realizes.optionMap, M.costAtMost.optionMap h0⟩

/-- The budgeted program that runs, on an input `⟨a, b⟩`, the branch `M a` on `b`. Its budget is
a common bound `B` on the branch budgets. -/
def sigma [Add ω] [Zero ω] [Preorder ω] {α : Type u} {β : α → Type uI}
    {f : (a : α) → β a → Result} (M : (a : α) → BudgetedProgram (f a) ω) (B : ω)
    (hB : ∀ a, (M a).budget ≤ B) : BudgetedProgram (fun i : (a : α) × β a => f i.1 i.2) ω :=
  ⟨MeasuredProgram.sigma fun a => (M a).program, B,
    MeasuredProgram.Realizes.sigma fun a => (M a).realizes,
    MeasuredProgram.CostAtMost.sigma fun a => (M a).costAtMost.mono (hB a)⟩

end BudgetedProgram

end PFunctor.FreeM

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly}

namespace KnowledgeStateFunction

variable {protocol : FreeM P Unit} {StmtIn : Type} {WitIn : StmtIn → Type}
  {W : StmtIn → Generic.Transcript roles protocol → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
  (F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput)

/-- The input of the step at an interaction node: a move and a witness of the state after it. -/
def StageInput (stmt : StmtIn) {a : P.A} {next : P.B a → FreeM P Unit}
    (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (history : PartialTranscriptAt roles
      pathPrefix) : Type :=
  (x : Move roles a) × F.Witness stmt (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
    (PartialTranscriptAt.snoc roles pathPrefix history x)

/-- The backward witness map at an interaction node. -/
def stageMap (stmt : StmtIn) {a : P.A} {next : P.B a → FreeM P Unit}
    (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (history : PartialTranscriptAt roles
      pathPrefix)
    (input : F.StageInput stmt pathPrefix history) : F.Witness stmt pathPrefix history :=
  F.extractStep stmt pathPrefix history input.1 input.2

/-- Backward extraction at an interaction node applies the stage map to the witness extracted
from the rest of the transcript. -/
theorem extractFrom_eq_stageMap (stmt : StmtIn) {a : P.A} {next : P.B a → FreeM P Unit}
    (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (history : PartialTranscriptAt roles
      pathPrefix)
    (x : Move roles a) (tr : Generic.Transcript roles (next (roles.toFunB a x)))
    (w : W stmt (PartialTranscriptAt.completeWith roles pathPrefix history (t := .liftBind a next)
      ⟨x, tr⟩)) :
    F.extractFrom stmt pathPrefix history ⟨x, tr⟩ w =
      F.stageMap stmt pathPrefix history
        ⟨x, F.extractFrom stmt _ (PartialTranscriptAt.snoc roles pathPrefix history x) tr w⟩ := rfl

/-- A budgeted program for every extraction stage: the root map, the step map at every
interaction node and the leaf map, each indexed by the statement and the full prefix. -/
structure MeasuredStages (ω : Type) [AddCommMonoid ω] [Preorder ω] where
  /-- The input-witness map. -/
  root : ∀ stmt, BudgetedProgram (F.extractRoot stmt) ω
  /-- The step map at every interaction node. -/
  step : ∀ stmt {a : P.A} {next : P.B a → FreeM P Unit}
    (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (history : PartialTranscriptAt roles
      pathPrefix),
    BudgetedProgram (F.stageMap stmt pathPrefix history) ω
  /-- The leaf-witness map at every completed prefix, from output witnesses at its
  transcript. -/
  leaf : ∀ stmt (pathPrefix : Cursor.Spine protocol (.pure ⟨⟩)) (history : PartialTranscriptAt
    roles pathPrefix),
    BudgetedProgram (F.extractLeaf stmt pathPrefix history) ω

namespace MeasuredStages

variable {F} {ω : Type}

section bounds

variable [AddCommMonoid ω] [Preorder ω]

/-- The root, step and leaf budgets are at most the given bounds, at every statement and prefix. -/
structure BudgetAtMost (stages : MeasuredStages F ω) (rootBound stepBound leafBound : ω) :
    Prop where
  /-- The root budget is bounded. -/
  root : ∀ stmt, (stages.root stmt).budget ≤ rootBound
  /-- Every step budget is bounded. -/
  step : ∀ stmt {a : P.A} {next : P.B a → FreeM P Unit}
    (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (history : PartialTranscriptAt roles
      pathPrefix),
    (stages.step stmt pathPrefix history).budget ≤ stepBound
  /-- Every leaf budget is bounded. -/
  leaf : ∀ stmt (pathPrefix : Cursor.Spine protocol (.pure ⟨⟩)) (history : PartialTranscriptAt
    roles pathPrefix),
    (stages.leaf stmt pathPrefix history).budget ≤ leafBound

variable (F) in
/-- The stages that request no instruction, for every state function. -/
def zero : MeasuredStages F ω where
  root _ := BudgetedProgram.ofFun _
  step _ _ _ _ _ := BudgetedProgram.ofFun _
  leaf _ _ _ := BudgetedProgram.ofFun _

variable (F) in
/-- The stages that request no instruction have zero budgets. -/
theorem zero_budgetAtMost : (zero F (ω := ω)).BudgetAtMost 0 0 0 where
  root _ := le_rfl
  step _ _ _ _ _ := le_rfl
  leaf _ _ _ := le_rfl

end bounds

section compose

variable [AddCommMonoid ω] [PartialOrder ω] [IsOrderedAddMonoid ω]

/-- The stage programs composed along the rest of a transcript from a prefix: the leaf program,
then the step program at every move, from the last move to the first. -/
def programFrom (stages : MeasuredStages F ω) (stmt : StmtIn) :
    {t : FreeM P Unit} → (pathPrefix : Cursor.Spine protocol t) → (history : PartialTranscriptAt
      roles pathPrefix) →
    (tr : Generic.Transcript roles t) → BudgetedProgram (F.extractFrom stmt pathPrefix history tr) ω
  | .pure _, pathPrefix, history, _ => stages.leaf stmt pathPrefix history
  | .liftBind _ _, pathPrefix, history, ⟨x, tr⟩ =>
    ((stages.step stmt pathPrefix history).contramap
      (fun w : F.Witness stmt _ (PartialTranscriptAt.snoc roles pathPrefix history x) =>
        (⟨x, w⟩ : F.StageInput stmt _ _))).comp
      (programFrom stages stmt _ (PartialTranscriptAt.snoc roles pathPrefix history x) tr)

/-- The stage programs composed along a completed transcript, ending with the root program. Its
input is an output witness at that transcript. -/
def programAlong (stages : MeasuredStages F ω) (stmt : StmtIn)
    (tr : Generic.Transcript roles protocol) :
    BudgetedProgram (F.extractAlong stmt tr) ω :=
  ((stages.root stmt).comp (stages.programFrom stmt (.root protocol) ⟨⟩ tr)).contramap
    (cast (congrArg (W stmt) (PartialTranscriptAt.completeWith_root roles tr).symm))

/-- The composed program returns the same optional input witness as backward extraction. -/
theorem run_programAlong (stages : MeasuredStages F ω) (stmt : StmtIn)
    (tr : Generic.Transcript roles protocol) (w : W stmt tr) :
    (stages.programAlong stmt tr).program.run w = F.extractAlong stmt tr w :=
  ((stages.programAlong stmt tr).realizes w).symm

/-- At a completed prefix, the composed budget is the leaf budget. -/
@[simp] theorem programFrom_budget_pure (stages : MeasuredStages F ω) (stmt : StmtIn)
    (pathPrefix : Cursor.Spine protocol (.pure ⟨⟩)) (history : PartialTranscriptAt roles pathPrefix)
    (tr : Generic.Transcript roles (FreeM.pure (P := P) PUnit.unit)) :
    (stages.programFrom stmt pathPrefix history tr).budget = (stages.leaf stmt pathPrefix
      history).budget := rfl

/-- At an interaction node, the composed budget is the budget of the rest plus the step budget. -/
theorem programFrom_budget_liftBind (stages : MeasuredStages F ω) (stmt : StmtIn) {a : P.A}
    {next : P.B a → FreeM P Unit} (pathPrefix : Cursor.Spine protocol (.liftBind a next))
    (history : PartialTranscriptAt roles pathPrefix) (x : Move roles a)
    (tr : Generic.Transcript roles (next (roles.toFunB a x))) :
    (stages.programFrom stmt pathPrefix history ⟨x, tr⟩).budget =
      (stages.programFrom stmt _ (PartialTranscriptAt.snoc roles pathPrefix history x) tr).budget +
        (stages.step stmt pathPrefix history).budget := rfl

/-- The budget along a transcript is the budget from the root plus the root budget. -/
theorem programAlong_budget (stages : MeasuredStages F ω) (stmt : StmtIn)
    (tr : Generic.Transcript roles protocol) :
    (stages.programAlong stmt tr).budget =
      (stages.programFrom stmt (.root protocol) ⟨⟩ tr).budget + (stages.root stmt).budget := rfl

/-- Under stage bounds, the budget from a prefix is at most the leaf bound plus the step bound for
each remaining move. -/
theorem programFrom_budget_le (stages : MeasuredStages F ω) {rootBound stepBound leafBound : ω}
    (h : stages.BudgetAtMost rootBound stepBound leafBound) (stmt : StmtIn) :
    {t : FreeM P Unit} → (pathPrefix : Cursor.Spine protocol t) → (history : PartialTranscriptAt
      roles pathPrefix) →
    (tr : Generic.Transcript roles t) →
    (stages.programFrom stmt pathPrefix history tr).budget ≤
      leafBound + (completeSpine roles tr).length • stepBound
  | .pure _, pathPrefix, history, _ => by
    simpa [completeSpine] using h.leaf stmt pathPrefix history
  | .liftBind _ _, pathPrefix, history, ⟨x, tr⟩ => by
    rw [programFrom_budget_liftBind, length_completeSpine_liftBind, succ_nsmul, ← add_assoc]
    exact add_le_add (programFrom_budget_le stages h stmt _ _ tr) (h.step stmt pathPrefix history)

/-- Under stage bounds, the budget along a transcript is at most the leaf bound, plus the step
bound for each move, plus the root bound. -/
theorem programAlong_budget_le (stages : MeasuredStages F ω) {rootBound stepBound leafBound : ω}
    (h : stages.BudgetAtMost rootBound stepBound leafBound) (stmt : StmtIn)
    (tr : Generic.Transcript roles protocol) :
    (stages.programAlong stmt tr).budget ≤
      leafBound + (completeSpine roles tr).length • stepBound + rootBound :=
  add_le_add (programFrom_budget_le stages h stmt (.root protocol) ⟨⟩ tr) (h.root stmt)

/-- With zero root and leaf bounds, the budget along a transcript is at most its number of moves
times the step bound. -/
theorem programAlong_budget_le_nsmul (stages : MeasuredStages F ω) {stepBound : ω}
    (h : stages.BudgetAtMost 0 stepBound 0) (stmt : StmtIn)
    (tr : Generic.Transcript roles protocol) :
    (stages.programAlong stmt tr).budget ≤ (completeSpine roles tr).length • stepBound := by
  simpa using programAlong_budget_le stages h stmt tr

/-- Under stage bounds, every execution path of the composed program costs at most the leaf
bound, plus the step bound for each move, plus the root bound. -/
theorem programAlong_costAtMost (stages : MeasuredStages F ω) {rootBound stepBound leafBound : ω}
    (h : stages.BudgetAtMost rootBound stepBound leafBound) (stmt : StmtIn)
    (tr : Generic.Transcript roles protocol) :
    (stages.programAlong stmt tr).program.CostAtMost
      (leafBound + (completeSpine roles tr).length • stepBound + rootBound) :=
  (stages.programAlong stmt tr).costAtMost.mono (programAlong_budget_le stages h stmt tr)

/-- With zero root and leaf bounds, every execution path of the composed program costs at most the
number of moves times the step bound. -/
theorem programAlong_costAtMost_nsmul (stages : MeasuredStages F ω) {stepBound : ω}
    (h : stages.BudgetAtMost 0 stepBound 0) (stmt : StmtIn)
    (tr : Generic.Transcript roles protocol) :
    (stages.programAlong stmt tr).program.CostAtMost ((completeSpine roles tr).length •
      stepBound) :=
  (stages.programAlong stmt tr).costAtMost.mono (programAlong_budget_le_nsmul stages h stmt tr)

end compose

end MeasuredStages

end KnowledgeStateFunction

/-- A knowledge state function with a budgeted program for every extraction stage, charging
natural-number counts indexed by the finite type `Kind`.

This structure alone does not bound extraction time, because every knowledge state function has
the zero-instruction stages `MeasuredStages.zero`. For example, round-by-round soundness for the
language of the input relation gives a knowledge state function with node-indexed draws and
errors, provided each statement has a default input witness and valid output witnesses imply the
acceptance predicate. Its root map uses classical choice, and with the zero stages its declared
instruction cost is zero on every transcript. An operation-count result names the stage programs
and the price of each instruction. Stage selection, uncharged host computations and conversions
between witness types stay outside that cost. -/
structure MeasuredKnowledgeStateFunction (Kind : Type) [Finite Kind]
    (roles : PFunctor.Lens P rolePoly)
    (protocol : FreeM P Unit) (StmtIn : Type)
    (W : StmtIn → Generic.Transcript roles protocol → Type)
      (WitIn : StmtIn → Type)
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    extends KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput where
  /-- A measured program and budget for each extraction stage. -/
  stages : toKnowledgeStateFunction.MeasuredStages (Kind → Nat)

end Interactive

/-! ### Budgets by node kind on oracle protocols -/

namespace Interactive.KnowledgeStateFunction.MeasuredStages
open PFunctor FreeM Interaction.TwoParty.Lens

variable {protocol : OracleProtocolSpec} {StmtIn : Type} {WitIn : StmtIn → Type}
  {W : StmtIn → OracleTranscript protocol → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : OracleTranscript protocol) → W stmt tr → Prop}
  {F : KnowledgeStateFunction oracleRoles protocol StmtIn W WitIn relIn validOutput}
    {ω : Type}

/-- The step bound at a node: `challengeBound` at a challenge, `messageBound` at a message or an
oracle message. -/
def stepBound (messageBound challengeBound : ω) : OraclePos → ω
  | .challenge _ => challengeBound
  | _ => messageBound

/-- For one statement, the root and leaf budgets are bounded, every message and oracle-message
step budget is at most `messageBound`, and every challenge step budget is at most
`challengeBound`. -/
structure ProtocolBudgetAtMost [AddCommMonoid ω] [Preorder ω] (stages : MeasuredStages F ω)
    (stmt : StmtIn) (rootBound messageBound challengeBound leafBound : ω) : Prop where
  /-- The root budget is bounded. -/
  root : (stages.root stmt).budget ≤ rootBound
  /-- Every step budget is bounded by the bound of its node's kind. -/
  step : ∀ {a : OraclePos} {next : OraclePoly.B a → OracleProtocolSpec}
    (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (history : PartialTranscriptAt
      oracleRoles pathPrefix),
    (stages.step stmt pathPrefix history).budget ≤ stepBound messageBound challengeBound a
  /-- Every leaf budget is bounded. -/
  leaf : ∀ (pathPrefix : Cursor.Spine protocol (.pure ⟨⟩)) (history : PartialTranscriptAt
    oracleRoles pathPrefix),
    (stages.leaf stmt pathPrefix history).budget ≤ leafBound

/-- Stage bounds with one step bound give the bounds by node kind, with that step bound for
messages and challenges alike. -/
theorem BudgetAtMost.protocolBudgetAtMost [AddCommMonoid ω] [Preorder ω]
    {stages : MeasuredStages F ω} {rootBound stepBound' leafBound : ω}
    (h : stages.BudgetAtMost rootBound stepBound' leafBound) (stmt : StmtIn) :
    stages.ProtocolBudgetAtMost stmt rootBound stepBound' stepBound' leafBound where
  root := h.root stmt
  step {a} _ pathPrefix history := by
    cases a <;> exact h.step stmt pathPrefix history
  leaf := h.leaf stmt

end Interactive.KnowledgeStateFunction.MeasuredStages
