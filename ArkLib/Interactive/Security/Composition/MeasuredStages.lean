/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.Composition.RoundByRoundKnowledge
public import ArkLib.Interactive.Security.RoundByRound.KnowledgeBadEvents
public import ArkLib.Interactive.Security.RoundByRound.MeasuredExtraction

/-!
# Measured stages of composed knowledge state functions

`KnowledgeStateFunction.MeasuredStages` (`RoundByRound/MeasuredExtraction.lean`) gives every
extraction stage of a knowledge state function a budgeted program. This file builds the stage
programs of the composed state functions of `Composition/KnowledgeStateFunction.lean`,
`Composition/RoundByRoundKnowledge.lean` and `RoundByRound/KnowledgeBadEvents.lean` from the stage
programs of their parts, and bounds their budgets.

## Main definitions

* `KnowledgeStateFunction.MeasuredStages.append`: the stage programs of
  `KnowledgeStateFunction.append`, with the seam bound `MeasuredStages.SeamAtMost`.
* `KnowledgeStateFunction.MeasuredStages.appendProgramAlong`: the composed program along a fixed
  transcript `tr₁ ++ tr₂`, whose budget is the sum of the budgets of the parts.
* `KnowledgeStateFunction.MeasuredStages.condition`, `MeasuredStages.comap`,
  `MeasuredStages.restrictOutput`, `MeasuredStages.weakenInput`: the stage programs of the
  restricted state functions.
* `KnowledgeStateFunction.MeasuredStages.ofBadEvents`: the stage programs of the bad-event state
  function, free except for a given leaf program.
* `KnowledgeStateFunction.MeasuredStages.child`: the stage programs below a first move.

## Main statements

* `KnowledgeStateFunction.MeasuredStages.appendProgramAlong_budget`: along `tr₁ ++ tr₂`, the
  budget of `appendProgramAlong` is the budget of `S₁` along `tr₁` plus the budget of `S₂ tr₁`
  along `tr₂`.
* `KnowledgeStateFunction.MeasuredStages.run_appendProgramAlong`: `appendProgramAlong` computes
  extraction along `tr₁ ++ tr₂`.
* `KnowledgeStateFunction.MeasuredStages.programAlong_budget_append_le`: the budget of the stage
  programs of `MeasuredStages.append` along `tr₁ ++ tr₂`.
* `KnowledgeStateFunction.MeasuredStages.BudgetAtMost.append`,
  `KnowledgeStateFunction.MeasuredStages.ProtocolBudgetAtMost.append`: stage bounds of the
  composite.
* `KnowledgeStateFunction.MeasuredStages.programAlong_budget_condition` and its counterparts for
  `comap`, `restrictOutput` and `weakenInput`: restrictions keep the composed budget.
* `KnowledgeStateFunction.MeasuredStages.BudgetAtMost.ofBadEvents`: zero root and step bounds and
  the leaf bound of the given leaf programs.

## Implementation notes

### Sequential composition

`KnowledgeStateFunction.append F₁ F₂ seam` extracts backwards through the suffix first. Before the
seam its witnesses are optional prefix witnesses. `MeasuredStages.append S₁ S₂ seam seamBound
hseam` composes the stage programs `S₁` of `F₁` and `S₂ tr₁` of `F₂ tr₁`:

* After the seam, every stage is the suffix stage.
* The step at a prefix move runs, for the move `y`, the root program of the composite below `y`,
  then the prefix step on the result. Below the last prefix move that root program is the seam:
  the suffix root program, then the prefix leaf program, both on `Option` inputs. Elsewhere it
  returns its input. A failed extraction propagates as `none` at no cost.
* The root program is the prefix root program on the optional witness. On an empty prefix
  protocol it is the seam followed by the prefix root program.

Two quantities differ here: the charge, which counts the instructions a run executes, and the
budget, which bounds the charge of every run. A run executes the seam at most once, at the move
that ends the prefix (at the root, if the prefix protocol is empty). The suffix root program
always runs there; the prefix leaf program runs only when the suffix root program returns a
witness. The seam step therefore charges at most `step₁ + leaf₁ + root₂`, and the other prefix
steps charge at most `step₁`. A step program has one budget for all the moves at its node,
however, and `BudgetedProgram.contramap` keeps that budget when `programAlong` fixes the move. The
step budget at every prefix node is therefore `seamBound + step₁`, where `seamBound` bounds the
suffix root budget plus the prefix leaf budget at every completed prefix
(`MeasuredStages.SeamAtMost`). Every prefix move reserves the seam in its budget, although a run
pays for the seam at most once.

`MeasuredStages.appendProgramAlong` avoids the repeated reservation on a fixed transcript
`tr₁ ++ tr₂`. It runs the suffix stage programs along `tr₂` and then, on success, the prefix stage
programs along `tr₁` (`BudgetedProgram.optionBind`, `BudgetedProgram.comp`). Its run agrees with
extraction by `KnowledgeStateFunction.extractAlong_append`.

### Bounds

* Along `tr₁ ++ tr₂` the budget of `appendProgramAlong` is the budget of `S₁` along `tr₁` plus the
  budget of `S₂ tr₁` along `tr₂` (`appendProgramAlong_budget`). The seam enters once, through the
  suffix root budget and the prefix leaf budget.
* Along `tr₁ ++ tr₂` the stage programs of `MeasuredStages.append` have a budget of at most the
  same sum plus `seamBound` once per move of `tr₁` (`programAlong_budget_append_le`). With
  `seamBound = 0` it is at most the sum.
* Stage bounds `(r₁, s₁, l₁)` and `(r₂, s₂, l₂)` give the composite the root bound
  `seamBound + r₁`, every step bound `s` with `seamBound + s₁ ≤ s` and `s₂ ≤ s`, and the leaf
  bound `l₂`. `MeasuredStages.SeamAtMost.of_budgetAtMost` gives the seam bound `r₂ + l₁`.
  `MeasuredStages.ProtocolBudgetAtMost.append` is the form with separate message and challenge
  step bounds on oracle protocols.

### Restrictions

The restrictions keep the stage programs of the state function they restrict, and the composed
budgets stay the same. The conversion `inputMap` of `KnowledgeStateFunction.comap` is applied to
the root result, and `outputMap` to the leaf input, without charge, as the witness conversions of
`MeasuredExtraction.lean` are.

## References

* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}

namespace KnowledgeStateFunction.MeasuredStages

variable {StmtIn : Type} {ω : Type}

/-- Stage bounds hold for all larger bounds. -/
theorem BudgetAtMost.mono [AddCommMonoid ω] [Preorder ω] {protocol : FreeM P Unit}
    {WitIn : StmtIn → Type} {W : StmtIn → Generic.Transcript roles protocol → Type}
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
    {F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput}
    {S : MeasuredStages F ω} {rootBound stepBound leafBound rootBound' stepBound' leafBound' : ω}
    (h : S.BudgetAtMost rootBound stepBound leafBound) (hroot : rootBound ≤ rootBound')
    (hstep : stepBound ≤ stepBound') (hleaf : leafBound ≤ leafBound') :
    S.BudgetAtMost rootBound' stepBound' leafBound' where
  root stmt := (h.root stmt).trans hroot
  step stmt _ _ pathPrefix history := (h.step stmt pathPrefix history).trans hstep
  leaf stmt pathPrefix history := (h.leaf stmt pathPrefix history).trans hleaf

/-! ### Restrictions -/

section restrict

variable {protocol : FreeM P Unit} {WitIn : StmtIn → Type}
  {W : StmtIn → Generic.Transcript roles protocol → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
  {F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput}

/-- The stage programs of `F.condition gate hout`, which are the stage programs of `F`. -/
def condition [AddCommMonoid ω] [Preorder ω] (S : MeasuredStages F ω) (gate : StmtIn → Prop)
    {validOutput' : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
    (hout : ∀ stmt tr w, validOutput' stmt tr w → gate stmt ∧ validOutput stmt tr w) :
    MeasuredStages (F.condition gate hout) ω where
  root := S.root
  step := S.step
  leaf := S.leaf

/-- Stage bounds carry over to the conditioned stages. -/
theorem BudgetAtMost.condition [AddCommMonoid ω] [Preorder ω] {S : MeasuredStages F ω}
    {gate : StmtIn → Prop}
    {validOutput' : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
    {hout : ∀ stmt tr w, validOutput' stmt tr w → gate stmt ∧ validOutput stmt tr w}
    {rootBound stepBound leafBound : ω} (h : S.BudgetAtMost rootBound stepBound leafBound) :
    (S.condition gate hout).BudgetAtMost rootBound stepBound leafBound :=
  ⟨h.root, h.step, h.leaf⟩

/-- The stage programs of `F.comap f inputMap outputMap hout`: the stage programs of `F` at
`f stmt`, with `inputMap` applied to the root result and `outputMap` to the leaf input, both
without charge. -/
def comap [AddCommMonoid ω] [Preorder ω] {StmtIn' : Type} {WitIn' : StmtIn' → Type}
    {W' : StmtIn' → Generic.Transcript roles protocol → Type} (S : MeasuredStages F ω)
    (f : StmtIn' → StmtIn) (inputMap : ∀ stmt, WitIn (f stmt) → WitIn' stmt)
    (outputMap : ∀ stmt tr, W' stmt tr → W (f stmt) tr)
    {validOutput' : (stmt : StmtIn') → (tr : Generic.Transcript roles protocol) → W' stmt tr → Prop}
    (hout : ∀ stmt tr w, validOutput' stmt tr w →
      validOutput (f stmt) tr (outputMap stmt tr w)) :
    MeasuredStages (F.comap f inputMap outputMap hout) ω where
  root stmt := (S.root (f stmt)).map (Option.map (inputMap stmt))
  step stmt _ _ pathPrefix history := S.step (f stmt) pathPrefix history
  leaf stmt pathPrefix history := (S.leaf (f stmt) pathPrefix history).contramap (outputMap stmt _)

/-- Stage bounds carry over to the pulled-back stages. -/
theorem BudgetAtMost.comap [AddCommMonoid ω] [Preorder ω] {StmtIn' : Type} {WitIn' : StmtIn' → Type}
    {W' : StmtIn' → Generic.Transcript roles protocol → Type} {S : MeasuredStages F ω}
    {f : StmtIn' → StmtIn} {inputMap : ∀ stmt, WitIn (f stmt) → WitIn' stmt}
    {outputMap : ∀ stmt tr, W' stmt tr → W (f stmt) tr}
    {validOutput' : (stmt : StmtIn') → (tr : Generic.Transcript roles protocol) → W' stmt tr → Prop}
    {hout : ∀ stmt tr w, validOutput' stmt tr w →
      validOutput (f stmt) tr (outputMap stmt tr w)}
    {rootBound stepBound leafBound : ω} (h : S.BudgetAtMost rootBound stepBound leafBound) :
    (S.comap f inputMap outputMap hout).BudgetAtMost rootBound stepBound leafBound :=
  ⟨fun stmt => h.root (f stmt), fun stmt _ _ pathPrefix history =>
    h.step (f stmt) pathPrefix history, fun stmt pathPrefix history =>
    h.leaf (f stmt) pathPrefix history⟩

/-- The stage programs of `F.restrictOutput hout`, which are the stage programs of `F`. -/
def restrictOutput [AddCommMonoid ω] [Preorder ω] (S : MeasuredStages F ω)
    {validOutput' : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
    (hout : ∀ stmt tr w, validOutput' stmt tr w → validOutput stmt tr w) :
    MeasuredStages (F.restrictOutput hout) ω where
  root := S.root
  step := S.step
  leaf := S.leaf

/-- Stage bounds carry over to the stages with restricted valid outputs. -/
theorem BudgetAtMost.restrictOutput [AddCommMonoid ω] [Preorder ω] {S : MeasuredStages F ω}
    {validOutput' : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
    {hout : ∀ stmt tr w, validOutput' stmt tr w → validOutput stmt tr w}
    {rootBound stepBound leafBound : ω} (h : S.BudgetAtMost rootBound stepBound leafBound) :
    (S.restrictOutput hout).BudgetAtMost rootBound stepBound leafBound :=
  ⟨h.root, h.step, h.leaf⟩

/-- The stage programs of `F.weakenInput hin`, which are the stage programs of `F`. -/
def weakenInput [AddCommMonoid ω] [Preorder ω] (S : MeasuredStages F ω)
    {relIn' : (stmt : StmtIn) → WitIn stmt → Prop} (hin : ∀ stmt w, relIn stmt w → relIn' stmt w) :
    MeasuredStages (F.weakenInput hin) ω where
  root := S.root
  step := S.step
  leaf := S.leaf

/-- Stage bounds carry over to the stages with a weaker input relation. -/
theorem BudgetAtMost.weakenInput [AddCommMonoid ω] [Preorder ω] {S : MeasuredStages F ω}
    {relIn' : (stmt : StmtIn) → WitIn stmt → Prop} {hin : ∀ stmt w, relIn stmt w → relIn' stmt w}
    {rootBound stepBound leafBound : ω} (h : S.BudgetAtMost rootBound stepBound leafBound) :
    (S.weakenInput hin).BudgetAtMost rootBound stepBound leafBound :=
  ⟨h.root, h.step, h.leaf⟩

/-- Two stage families on one protocol whose step and leaf budgets agree at every prefix compose
the same budget from every prefix. -/
theorem programFrom_budget_congr [AddCommMonoid ω] [PartialOrder ω] [IsOrderedAddMonoid ω]
    {StmtIn' : Type} {WitIn' : StmtIn' → Type}
    {W' : StmtIn' → Generic.Transcript roles protocol → Type}
    {relIn' : (stmt : StmtIn') → WitIn' stmt → Prop}
    {validOutput' : (stmt : StmtIn') → (tr : Generic.Transcript roles protocol) → W' stmt tr → Prop}
    {F' : KnowledgeStateFunction roles protocol StmtIn' W' WitIn' relIn' validOutput'}
    (S : MeasuredStages F ω) (S' : MeasuredStages F' ω) (stmt : StmtIn) (stmt' : StmtIn')
    (hstep : ∀ {a : P.A} {next : P.B a → FreeM P Unit}
      (pathPrefix : Cursor.Spine protocol (.liftBind a next))
      (history : PartialTranscriptAt roles pathPrefix),
      (S.step stmt pathPrefix history).budget = (S'.step stmt' pathPrefix history).budget)
    (hleaf : ∀ (pathPrefix : Cursor.Spine protocol (.pure ⟨⟩))
      (history : PartialTranscriptAt roles pathPrefix),
      (S.leaf stmt pathPrefix history).budget = (S'.leaf stmt' pathPrefix history).budget) :
    ∀ {t : FreeM P Unit} (pathPrefix : Cursor.Spine protocol t)
      (history : PartialTranscriptAt roles pathPrefix) (tr : Generic.Transcript roles t),
      (S.programFrom stmt pathPrefix history tr).budget =
        (S'.programFrom stmt' pathPrefix history tr).budget
  | .pure _, pathPrefix, history, _ => hleaf pathPrefix history
  | .liftBind _ _, pathPrefix, history, ⟨y, tr⟩ => by
    rw [programFrom_budget_liftBind, programFrom_budget_liftBind, hstep pathPrefix history]
    exact congrArg (· + _) (programFrom_budget_congr S S' stmt stmt' hstep hleaf
      (pathPrefix.comp _) (PartialTranscriptAt.snoc roles pathPrefix history y) tr)

/-- The conditioned stages compose the same budget along every transcript. -/
theorem programAlong_budget_condition [AddCommMonoid ω] [PartialOrder ω] [IsOrderedAddMonoid ω]
    (S : MeasuredStages F ω) (gate : StmtIn → Prop)
    {validOutput' : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
    (hout : ∀ stmt tr w, validOutput' stmt tr w → gate stmt ∧ validOutput stmt tr w)
    (stmt : StmtIn) (tr : Generic.Transcript roles protocol) :
    ((S.condition gate hout).programAlong stmt tr).budget = (S.programAlong stmt tr).budget := by
  rw [programAlong_budget, programAlong_budget,
    programFrom_budget_congr (S.condition gate hout) S stmt stmt (fun _ _ => rfl) (fun _ _ => rfl)]
  rfl

/-- The pulled-back stages at `stmt` compose the budget of the original stages at `f stmt`. -/
theorem programAlong_budget_comap [AddCommMonoid ω] [PartialOrder ω] [IsOrderedAddMonoid ω]
    {StmtIn' : Type}
    {WitIn' : StmtIn' → Type} {W' : StmtIn' → Generic.Transcript roles protocol → Type}
    (S : MeasuredStages F ω) (f : StmtIn' → StmtIn)
    (inputMap : ∀ stmt, WitIn (f stmt) → WitIn' stmt)
    (outputMap : ∀ stmt tr, W' stmt tr → W (f stmt) tr)
    {validOutput' : (stmt : StmtIn') → (tr : Generic.Transcript roles protocol) → W' stmt tr → Prop}
    (hout : ∀ stmt tr w, validOutput' stmt tr w →
      validOutput (f stmt) tr (outputMap stmt tr w))
    (stmt : StmtIn') (tr : Generic.Transcript roles protocol) :
    ((S.comap f inputMap outputMap hout).programAlong stmt tr).budget =
      (S.programAlong (f stmt) tr).budget := by
  rw [programAlong_budget, programAlong_budget,
    programFrom_budget_congr (S.comap f inputMap outputMap hout) S stmt (f stmt)
      (fun _ _ => rfl) (fun _ _ => rfl)]
  rfl

/-- The stages with restricted valid outputs compose the same budget along every transcript. -/
theorem programAlong_budget_restrictOutput [AddCommMonoid ω] [PartialOrder ω]
    [IsOrderedAddMonoid ω] (S : MeasuredStages F ω)
    {validOutput' : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
    (hout : ∀ stmt tr w, validOutput' stmt tr w → validOutput stmt tr w)
    (stmt : StmtIn) (tr : Generic.Transcript roles protocol) :
    ((S.restrictOutput hout).programAlong stmt tr).budget = (S.programAlong stmt tr).budget := by
  rw [programAlong_budget, programAlong_budget,
    programFrom_budget_congr (S.restrictOutput hout) S stmt stmt (fun _ _ => rfl) (fun _ _ => rfl)]
  rfl

/-- The stages with a weaker input relation compose the same budget along every transcript. -/
theorem programAlong_budget_weakenInput [AddCommMonoid ω] [PartialOrder ω]
    [IsOrderedAddMonoid ω] (S : MeasuredStages F ω)
    {relIn' : (stmt : StmtIn) → WitIn stmt → Prop} (hin : ∀ stmt w, relIn stmt w → relIn' stmt w)
    (stmt : StmtIn) (tr : Generic.Transcript roles protocol) :
    ((S.weakenInput hin).programAlong stmt tr).budget = (S.programAlong stmt tr).budget := by
  rw [programAlong_budget, programAlong_budget,
    programFrom_budget_congr (S.weakenInput hin) S stmt stmt (fun _ _ => rfl) (fun _ _ => rfl)]
  rfl

end restrict

/-! ### Bad events -/

section badEvents

variable {protocol : FreeM P Unit} {Wit : Type}
  {W : StmtIn → Generic.Transcript roles protocol → Type}

/-- The stage programs of `KnowledgeStateFunction.ofBadEvents`. The root map `some` and the
identity step maps are free (`BudgetedProgram.ofFun`): they convert witness types and carry a
witness back unchanged. The leaf stage at a completed prefix is the given program for the leaf
map at the transcript that the prefix completes. -/
def ofBadEvents [AddCommMonoid ω] [Preorder ω] (relIn : StmtIn → Wit → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    (bad : StmtIn → BadEventTree roles protocol)
    (leaf : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Wit)
    (hterminal : ∀ stmt tr w, validOutput stmt tr w →
      relIn stmt (leaf stmt tr w) ∨ (bad stmt).Occurs tr)
    (leafProgram : ∀ stmt tr, BudgetedProgram (leaf stmt tr) ω) :
    MeasuredStages (KnowledgeStateFunction.ofBadEvents relIn validOutput bad leaf hterminal) ω where
  root _ := BudgetedProgram.ofFun _
  step _ _ _ _ _ := BudgetedProgram.ofFun _
  leaf stmt pathPrefix history :=
    leafProgram stmt (PartialTranscriptAt.complete roles pathPrefix history)

/-- The bad-event stages have zero root and step budgets, and a leaf bound if every leaf program
has one. -/
theorem BudgetAtMost.ofBadEvents [AddCommMonoid ω] [Preorder ω] (relIn : StmtIn → Wit → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    (bad : StmtIn → BadEventTree roles protocol)
    (leaf : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Wit)
    (hterminal : ∀ stmt tr w, validOutput stmt tr w →
      relIn stmt (leaf stmt tr w) ∨ (bad stmt).Occurs tr)
    (leafProgram : ∀ stmt tr, BudgetedProgram (leaf stmt tr) ω) {leafBound : ω}
    (hleaf : ∀ stmt tr, (leafProgram stmt tr).budget ≤ leafBound) :
    (MeasuredStages.ofBadEvents relIn validOutput bad leaf hterminal leafProgram).BudgetAtMost 0 0
      leafBound :=
  ⟨fun _ => le_rfl, fun _ _ _ _ _ => le_rfl, fun stmt _ _ => hleaf stmt _⟩

end badEvents

/-! ### Restriction below a first move -/

section child

variable {a : P.A} {next : P.B a → FreeM P Unit} {WitIn : StmtIn → Type}
  {W : StmtIn → Generic.Transcript roles (.liftBind a next) → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (.liftBind a next)) →
    W stmt tr → Prop}
  {F : KnowledgeStateFunction roles (.liftBind a next) StmtIn W WitIn relIn validOutput}

/-- The stage programs of `F.child x`: the step and leaf programs of `F` below the move `x`, and
the root program `some`, which requests no instruction. -/
def child [AddCommMonoid ω] [Preorder ω] (S : MeasuredStages F ω) (x : Move roles a) :
    MeasuredStages (F.child x) ω where
  root _ := BudgetedProgram.ofFun _
  step stmt _ _ pathPrefix history := S.step stmt (.down _ pathPrefix) ⟨⟨x, rfl⟩, history⟩
  leaf stmt pathPrefix history := S.leaf stmt (.down _ pathPrefix) ⟨⟨x, rfl⟩, history⟩

/-- The root program of the restricted stages has budget zero. -/
@[simp] theorem child_root_budget [AddCommMonoid ω] [Preorder ω] (S : MeasuredStages F ω)
    (x : Move roles a) (stmt : StmtIn) : ((S.child x).root stmt).budget = 0 := rfl

/-- Below a first move, the budget composed from a prefix is the budget of the restricted stages
from the restricted prefix. -/
theorem programFrom_budget_child [AddCommMonoid ω] [PartialOrder ω] [IsOrderedAddMonoid ω]
    (S : MeasuredStages F ω) (stmt : StmtIn) (x : Move roles a) :
    ∀ {t : FreeM P Unit} (pathPrefix : Cursor.Spine (next (roles.toFunB a x)) t)
      (history : PartialTranscriptAt roles pathPrefix) (tr : Generic.Transcript roles t),
      (S.programFrom stmt (.down _ pathPrefix) ⟨⟨x, rfl⟩, history⟩ tr).budget =
        ((S.child x).programFrom stmt pathPrefix history tr).budget
  | .pure _, _, _, _ => rfl
  | .liftBind _ _, pathPrefix, history, ⟨y, tr⟩ =>
    congrArg (· + (S.step stmt (.down _ pathPrefix) ⟨⟨x, rfl⟩, history⟩).budget)
      (programFrom_budget_child S stmt x (pathPrefix.comp _)
        (PartialTranscriptAt.snoc roles pathPrefix history y) tr)

end child

/-! ### Sequential composition -/

section seam

variable {protocol₁ : FreeM P Unit} {protocol₂ : Path protocol₁ → FreeM P Unit}
  {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type} {WitIn : StmtIn → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → Wmid stmt tr → Prop}
  {W₂ : (tr₁ : Generic.Transcript roles protocol₁) → StmtIn →
    Generic.Transcript roles (protocol₂ tr₁.path) → Type}
  {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop}
  {valid₂ : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) →
    (tr₂ : Generic.Transcript roles (protocol₂ tr₁.path)) → W₂ tr₁ stmt tr₂ → Prop}
  {F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid}
  {F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
    KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn (W₂ tr₁) (fun stmt => Wmid stmt tr₁)
      (relMid tr₁) (valid₂ tr₁)}

/-- At every completed prefix, the root budget of the suffix stages plus the leaf budget of the
prefix stages is at most `seamBound`. This is the work that `MeasuredStages.append` adds to the
step at a prefix move. -/
def SeamAtMost [AddCommMonoid ω] [Preorder ω] (S₁ : MeasuredStages F₁ ω)
    (S₂ : (tr₁ : Generic.Transcript roles protocol₁) → MeasuredStages (F₂ tr₁) ω)
    (seamBound : ω) : Prop :=
  ∀ stmt (pathPrefix : Cursor.Spine protocol₁ (.pure ⟨⟩))
    (history : PartialTranscriptAt roles pathPrefix),
    ((S₂ (PartialTranscriptAt.complete roles pathPrefix history)).root stmt).budget +
      (S₁.leaf stmt pathPrefix history).budget ≤ seamBound

/-- Root bounds of the suffix stages and leaf bounds of the prefix stages bound the seam. -/
theorem SeamAtMost.of_budgetAtMost [AddCommMonoid ω] [PartialOrder ω] [IsOrderedAddMonoid ω]
    {S₁ : MeasuredStages F₁ ω}
    {S₂ : (tr₁ : Generic.Transcript roles protocol₁) → MeasuredStages (F₂ tr₁) ω}
    {rootBound₁ stepBound₁ leafBound₁ rootBound₂ stepBound₂ leafBound₂ : ω}
    (h₁ : S₁.BudgetAtMost rootBound₁ stepBound₁ leafBound₁)
    (h₂ : ∀ tr₁, (S₂ tr₁).BudgetAtMost rootBound₂ stepBound₂ leafBound₂) :
    SeamAtMost S₁ S₂ (rootBound₂ + leafBound₁) := fun stmt pathPrefix history =>
  add_le_add ((h₂ _).root stmt) (h₁.leaf stmt pathPrefix history)

end seam

section append

variable [AddCommMonoid ω] [PartialOrder ω] [IsOrderedAddMonoid ω] [CanonicallyOrderedAdd ω]

/-- The root program of `MeasuredStages.append`. -/
def appendRoot :
    {protocol₁ : FreeM P Unit} → {protocol₂ : Path protocol₁ → FreeM P Unit} →
    {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type} →
    {W : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Type} →
    {WitIn : StmtIn → Type} →
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop} →
    {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → Wmid stmt tr → Prop} →
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁.append protocol₂))
      → W stmt tr → Prop} →
    {F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid} →
    {F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
        (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁) (relMid tr₁)
        (fun stmt tr₂ w => validOutput stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)
          w)} →
    (S₁ : MeasuredStages F₁ ω) → (S₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      MeasuredStages (F₂ tr₁) ω) →
    (stmt : StmtIn) → BudgetedProgram (appendExtractRoot F₁ F₂ stmt) ω
  | .pure _, _, _, _, _, _, _, _, _, _, _, S₁, S₂, stmt =>
    (((S₁.root stmt).comp (S₁.leaf stmt (.root _) ⟨⟩)).optionBind zero_le).comp
      ((S₂ ⟨⟩).root stmt)
  | .liftBind _ _, _, _, _, _, _, _, _, _, _, _, S₁, _, stmt => (S₁.root stmt).optionBind zero_le

/-- The root budget of the composed stages is at most `seamBound` plus the prefix root budget. -/
theorem appendRoot_budget_le :
    {protocol₁ : FreeM P Unit} → {protocol₂ : Path protocol₁ → FreeM P Unit} →
    {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type} →
    {W : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Type} →
    {WitIn : StmtIn → Type} →
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop} →
    {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → Wmid stmt tr → Prop} →
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁.append protocol₂))
      → W stmt tr → Prop} →
    {F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid} →
    {F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
        (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁) (relMid tr₁)
        (fun stmt tr₂ w => validOutput stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)
          w)} →
    (S₁ : MeasuredStages F₁ ω) → (S₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      MeasuredStages (F₂ tr₁) ω) →
    (seamBound : ω) → (hseam : SeamAtMost S₁ S₂ seamBound) →
    ∀ stmt, (appendRoot S₁ S₂ stmt).budget ≤ seamBound + (S₁.root stmt).budget
  | .pure _, _, _, _, _, _, _, _, _, _, _, S₁, S₂, _, h, stmt => by
    change ((S₂ ⟨⟩).root stmt).budget + ((S₁.leaf stmt (.root _) ⟨⟩).budget +
      (S₁.root stmt).budget) ≤ _
    rw [← add_assoc]
    exact add_le_add (h stmt (.root _) ⟨⟩) le_rfl
  | .liftBind _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => le_add_self

/-- The step programs of `MeasuredStages.append`. -/
def appendStep :
    {protocol₁ : FreeM P Unit} → {protocol₂ : Path protocol₁ → FreeM P Unit} →
    {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type} →
    {W : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Type} →
    {WitIn : StmtIn → Type} →
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop} →
    {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → Wmid stmt tr → Prop} →
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁.append protocol₂))
      → W stmt tr → Prop} →
    {F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid} →
    {F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
        (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁) (relMid tr₁)
        (fun stmt tr₂ w => validOutput stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)
          w)} →
    (S₁ : MeasuredStages F₁ ω) → (S₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      MeasuredStages (F₂ tr₁) ω) →
    (seamBound : ω) → (hseam : SeamAtMost S₁ S₂ seamBound) →
    ∀ (stmt : StmtIn) {a' : P.A} {next' : P.B a' → FreeM P Unit}
      (pathPrefix : Cursor.Spine (protocol₁.append protocol₂) (.liftBind a' next'))
      (history : PartialTranscriptAt roles pathPrefix),
      BudgetedProgram (fun input : (y : Move roles a') × appendWitness (protocol₂ := protocol₂)
          F₁.Witness (fun tr => (F₂ tr).Witness) stmt
          (pathPrefix.comp (.down (roles.toFunB a' y) (.root _)))
          (PartialTranscriptAt.snoc roles pathPrefix history y) =>
        appendExtractStep F₁ F₂ pathPrefix history stmt input.1 input.2) ω
  | .pure _, _, _, _, _, _, _, _, _, _, _, _, S₂, _, _, stmt, _, _, pathPrefix, history =>
    (S₂ ⟨⟩).step stmt pathPrefix history
  | .liftBind a _, protocol₂, Wmid, W, _, _, validMid, relMid, validOutput, F₁, F₂, S₁, S₂,
      seamBound, hseam, stmt, _, _, .root _, _ =>
    BudgetedProgram.sigma (f := fun y w => appendExtractStep F₁ F₂ (.root _) ⟨⟩ stmt y w)
      (fun y => (((S₁.step stmt (.root _) ⟨⟩).contramap
        (fun w => (⟨y, w⟩ : F₁.StageInput stmt (.root _) ⟨⟩))).optionMap zero_le).comp
          (appendRoot (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a y, path⟩)
        (Wmid := fun stmt tr => Wmid stmt ⟨y, tr⟩) (W := fun stmt tr => W stmt ⟨y, tr⟩)
        (validMid := fun stmt tr w => validMid stmt ⟨y, tr⟩ w)
        (relMid := fun tr => relMid ⟨y, tr⟩)
        (validOutput := fun stmt tr w => validOutput stmt ⟨y, tr⟩ w)
            (S₁.child y) (fun tr => S₂ ⟨y, tr⟩) stmt))
      (seamBound + (S₁.step stmt (.root _) ⟨⟩).budget)
      (fun y => add_le_add ((appendRoot_budget_le
          (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a y, path⟩)
        (Wmid := fun stmt tr => Wmid stmt ⟨y, tr⟩) (W := fun stmt tr => W stmt ⟨y, tr⟩)
        (validMid := fun stmt tr w => validMid stmt ⟨y, tr⟩ w)
        (relMid := fun tr => relMid ⟨y, tr⟩)
        (validOutput := fun stmt tr w => validOutput stmt ⟨y, tr⟩ w)
          (S₁.child y) (fun tr => S₂ ⟨y, tr⟩) seamBound
          (fun stmt pathPrefix history => hseam stmt (.down _ pathPrefix) ⟨⟨y, rfl⟩, history⟩)
          stmt).trans_eq (add_zero _)) le_rfl)
  | .liftBind a _, protocol₂, Wmid, W, _, _, validMid, relMid, validOutput, F₁, F₂, S₁, S₂,
      seamBound, hseam, stmt, _, _, .down _ tail, history => by
    rcases history with ⟨⟨x, rfl⟩, history⟩
    exact appendStep (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a x, path⟩)
        (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
        (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
        (relMid := fun tr => relMid ⟨x, tr⟩)
        (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
      (S₁.child x) (fun tr => S₂ ⟨x, tr⟩) seamBound
      (fun stmt pathPrefix history => hseam stmt (.down _ pathPrefix) ⟨⟨x, rfl⟩, history⟩)
      stmt tail history

/-- The leaf programs of `MeasuredStages.append`, which are the suffix leaf programs. -/
def appendLeaf :
    {protocol₁ : FreeM P Unit} → {protocol₂ : Path protocol₁ → FreeM P Unit} →
    {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type} →
    {W : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Type} →
    {WitIn : StmtIn → Type} →
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop} →
    {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → Wmid stmt tr → Prop} →
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁.append protocol₂))
      → W stmt tr → Prop} →
    {F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid} →
    {F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
        (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁) (relMid tr₁)
        (fun stmt tr₂ w => validOutput stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)
          w)} →
    (S₁ : MeasuredStages F₁ ω) → (S₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      MeasuredStages (F₂ tr₁) ω) →
    ∀ (stmt : StmtIn) (pathPrefix : Cursor.Spine (protocol₁.append protocol₂) (.pure ⟨⟩))
      (history : PartialTranscriptAt roles pathPrefix),
      BudgetedProgram (appendExtractLeaf F₁ F₂ pathPrefix history stmt) ω
  | .pure _, _, _, _, _, _, _, _, _, _, _, _, S₂, stmt, pathPrefix,
      history => (S₂ ⟨⟩).leaf stmt pathPrefix history
  | .liftBind a _, protocol₂, Wmid, W, _, _, validMid, relMid, validOutput, F₁, F₂, S₁, S₂, stmt,
      .down _ tail, history => by
    rcases history with ⟨⟨x, rfl⟩, history⟩
    exact appendLeaf (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a x, path⟩)
        (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
        (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
        (relMid := fun tr => relMid ⟨x, tr⟩)
        (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
      (S₁.child x) (fun tr => S₂ ⟨x, tr⟩) stmt tail history

/-- Every step budget of the composed stages is at most a bound `bound a` depending on the node
`a`, if `seamBound` plus every prefix step budget and every suffix step budget are. -/
theorem appendStep_budget_le :
    {protocol₁ : FreeM P Unit} → {protocol₂ : Path protocol₁ → FreeM P Unit} →
    {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type} →
    {W : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Type} →
    {WitIn : StmtIn → Type} →
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop} →
    {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → Wmid stmt tr → Prop} →
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁.append protocol₂))
      → W stmt tr → Prop} →
    {F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid} →
    {F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
        (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁) (relMid tr₁)
        (fun stmt tr₂ w => validOutput stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)
          w)} →
    (S₁ : MeasuredStages F₁ ω) → (S₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      MeasuredStages (F₂ tr₁) ω) →
    (seamBound : ω) → (hseam : SeamAtMost S₁ S₂ seamBound) →
    ∀ (stmt : StmtIn) (bound : P.A → ω),
      (∀ {a : P.A} {next : P.B a → FreeM P Unit}
        (pathPrefix : Cursor.Spine protocol₁ (.liftBind a next))
        (history : PartialTranscriptAt roles pathPrefix),
        seamBound + (S₁.step stmt pathPrefix history).budget ≤ bound a) →
      (∀ (tr₁ : Generic.Transcript roles protocol₁) {a : P.A} {next : P.B a → FreeM P Unit}
        (pathPrefix : Cursor.Spine (protocol₂ tr₁.path) (.liftBind a next))
        (history : PartialTranscriptAt roles pathPrefix),
        ((S₂ tr₁).step stmt pathPrefix history).budget ≤ bound a) →
      ∀ {a : P.A} {next : P.B a → FreeM P Unit}
        (pathPrefix : Cursor.Spine (protocol₁.append protocol₂) (.liftBind a next))
        (history : PartialTranscriptAt roles pathPrefix),
        (appendStep S₁ S₂ seamBound hseam stmt pathPrefix history).budget ≤ bound a
  | .pure _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h₂, _, _, pathPrefix,
      history => h₂ ⟨⟩ pathPrefix history
  | .liftBind _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h₁, _, _, _, .root _,
      _ => h₁ (.root _) ⟨⟩
  | .liftBind a _, protocol₂, Wmid, W, _, _, validMid, relMid, validOutput, F₁, F₂, S₁, S₂,
      seamBound, hseam, stmt, bound, h₁, h₂, _, _, .down _ tail, history => by
    rcases history with ⟨⟨x, rfl⟩, history⟩
    exact appendStep_budget_le (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a x, path⟩)
        (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
        (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
        (relMid := fun tr => relMid ⟨x, tr⟩)
        (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
      (S₁.child x) (fun tr => S₂ ⟨x, tr⟩) seamBound
      (fun stmt pathPrefix history => hseam stmt (.down _ pathPrefix) ⟨⟨x, rfl⟩, history⟩)
      stmt bound (fun pathPrefix history => h₁ (.down _ pathPrefix) ⟨⟨x, rfl⟩, history⟩)
      (fun tr => h₂ ⟨x, tr⟩) tail history

omit [IsOrderedAddMonoid ω] [CanonicallyOrderedAdd ω] in
/-- Every leaf budget of the composed stages is at most `leafBound` if every suffix leaf budget
is. -/
theorem appendLeaf_budget_le :
    {protocol₁ : FreeM P Unit} → {protocol₂ : Path protocol₁ → FreeM P Unit} →
    {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type} →
    {W : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Type} →
    {WitIn : StmtIn → Type} →
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop} →
    {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → Wmid stmt tr → Prop} →
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁.append protocol₂))
      → W stmt tr → Prop} →
    {F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid} →
    {F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
        (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁) (relMid tr₁)
        (fun stmt tr₂ w => validOutput stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)
          w)} →
    (S₁ : MeasuredStages F₁ ω) → (S₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      MeasuredStages (F₂ tr₁) ω) →
    ∀ (stmt : StmtIn) (leafBound : ω),
      (∀ (tr₁ : Generic.Transcript roles protocol₁)
        (pathPrefix : Cursor.Spine (protocol₂ tr₁.path) (.pure ⟨⟩))
        (history : PartialTranscriptAt roles pathPrefix),
        ((S₂ tr₁).leaf stmt pathPrefix history).budget ≤ leafBound) →
      ∀ (pathPrefix : Cursor.Spine (protocol₁.append protocol₂) (.pure ⟨⟩))
        (history : PartialTranscriptAt roles pathPrefix),
        (appendLeaf S₁ S₂ stmt pathPrefix history).budget ≤ leafBound
  | .pure _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h₂, pathPrefix,
      history => h₂ ⟨⟩ pathPrefix history
  | .liftBind a _, protocol₂, Wmid, W, _, _, validMid, relMid, validOutput, F₁, F₂, S₁, S₂, stmt,
      leafBound, h₂, .down _ tail, history => by
    rcases history with ⟨⟨x, rfl⟩, history⟩
    exact appendLeaf_budget_le (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a x, path⟩)
        (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
        (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
        (relMid := fun tr => relMid ⟨x, tr⟩)
        (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
      (S₁.child x) (fun tr => S₂ ⟨x, tr⟩) stmt leafBound (fun tr => h₂ ⟨x, tr⟩) tail history

section appendStages

variable {protocol₁ : FreeM P Unit} {protocol₂ : Path (protocol₁) → FreeM P Unit}
  {Wmid : StmtIn → Generic.Transcript roles (protocol₁) → Type}
  {W : StmtIn → Generic.Transcript roles ((protocol₁).append protocol₂) → Type}
  {WitIn : StmtIn → Type} {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁)) → Wmid stmt tr → Prop}
  {relMid : (tr₁ : Generic.Transcript roles (protocol₁)) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles ((protocol₁).append protocol₂)) →
    W stmt tr → Prop}
  {F₁ : KnowledgeStateFunction roles (protocol₁) StmtIn Wmid WitIn relIn validMid}
  {F₂ : (tr₁ : Generic.Transcript roles (protocol₁)) →
    KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
      (fun stmt tr₂ => W stmt (Generic.Transcript.append _ protocol₂ tr₁ tr₂))
      (fun stmt => Wmid stmt tr₁) (relMid tr₁)
      (fun stmt tr₂ w => validOutput stmt (Generic.Transcript.append _ protocol₂ tr₁ tr₂) w)}
  (S₁ : MeasuredStages F₁ ω)
  (S₂ : (tr₁ : Generic.Transcript roles (protocol₁)) → MeasuredStages (F₂ tr₁) ω)
  (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
    ∃ wit, (F₂ tr₁).extractRoot stmt w = some wit ∧ validMid stmt tr₁ wit)
  (seamBound : ω) (hseam : SeamAtMost S₁ S₂ seamBound)

/-- The stage programs of `KnowledgeStateFunction.append F₁ F₂ seam`, composed from the stage
programs `S₁` of the prefix and `S₂ tr₁` of each suffix. The step at a prefix move runs the seam
(suffix root, then prefix leaf) when the move ends the prefix, and the prefix step. Its budget is
`seamBound + step₁`, with `seamBound` bounding the seam (`SeamAtMost`). After the seam the stages
are the suffix stages. -/
def append : MeasuredStages (KnowledgeStateFunction.append F₁ F₂ seam) ω where
  root := appendRoot S₁ S₂
  step stmt _ _ pathPrefix history := appendStep S₁ S₂ seamBound hseam stmt pathPrefix history
  leaf := appendLeaf S₁ S₂

/-- **The composed program along a fixed transcript `tr₁ ++ tr₂`**: the stage programs of `S₂ tr₁`
along `tr₂`, then, when they return a witness, the stage programs of `S₁` along `tr₁`. The prefix
programs, the prefix leaf program among them, run only in that case. Its budget is the sum of the
two budgets (`appendProgramAlong_budget`). -/
def appendProgramAlong (stmt : StmtIn) (tr₁ : Generic.Transcript roles protocol₁)
    (tr₂ : Generic.Transcript roles (protocol₂ tr₁.path)) :
    BudgetedProgram ((KnowledgeStateFunction.append F₁ F₂ seam).extractAlong stmt
      (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)) ω :=
  (((S₁.programAlong stmt tr₁).optionBind zero_le).comp
    ((S₂ tr₁).programAlong stmt tr₂)).congr fun w =>
      (extractAlong_append F₁ F₂ seam stmt tr₁ tr₂ w).symm

/-- `appendProgramAlong` returns the same optional input witness as extraction along
`tr₁ ++ tr₂`. -/
theorem run_appendProgramAlong (stmt : StmtIn) (tr₁ : Generic.Transcript roles protocol₁)
    (tr₂ : Generic.Transcript roles (protocol₂ tr₁.path))
    (w : W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)) :
    (appendProgramAlong S₁ S₂ seam stmt tr₁ tr₂).program.run w =
      (KnowledgeStateFunction.append F₁ F₂ seam).extractAlong stmt
        (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w :=
  ((appendProgramAlong S₁ S₂ seam stmt tr₁ tr₂).realizes w).symm

/-- **The budget of `appendProgramAlong`** is the budget of `S₁` along `tr₁` plus the budget of
`S₂ tr₁` along `tr₂`. -/
theorem appendProgramAlong_budget (stmt : StmtIn) (tr₁ : Generic.Transcript roles protocol₁)
    (tr₂ : Generic.Transcript roles (protocol₂ tr₁.path)) :
    (appendProgramAlong S₁ S₂ seam stmt tr₁ tr₂).budget =
      (S₁.programAlong stmt tr₁).budget + ((S₂ tr₁).programAlong stmt tr₂).budget :=
  add_comm _ _

end appendStages

section appendPure

variable {u : Unit} {protocol₂ : Path (FreeM.pure (P := P) u) → FreeM P Unit}
  {Wmid : StmtIn → Generic.Transcript roles (FreeM.pure (P := P) u) → Type}
  {W : StmtIn → Generic.Transcript roles ((FreeM.pure (P := P) u).append protocol₂) → Type}
  {WitIn : StmtIn → Type} {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles (FreeM.pure (P := P) u)) →
      Wmid stmt tr → Prop}
  {relMid : (tr₁ : Generic.Transcript roles (FreeM.pure (P := P) u)) → (stmt : StmtIn) →
      Wmid stmt tr₁ → Prop}
  {validOutput : (stmt : StmtIn) →
      (tr : Generic.Transcript roles ((FreeM.pure (P := P) u).append protocol₂)) →
    W stmt tr → Prop}
  {F₁ : KnowledgeStateFunction roles (FreeM.pure (P := P) u) StmtIn Wmid WitIn relIn validMid}
  {F₂ : (tr₁ : Generic.Transcript roles (FreeM.pure (P := P) u)) →
    KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
      (fun stmt tr₂ => W stmt (Generic.Transcript.append _ protocol₂ tr₁ tr₂))
      (fun stmt => Wmid stmt tr₁) (relMid tr₁)
      (fun stmt tr₂ w => validOutput stmt (Generic.Transcript.append _ protocol₂ tr₁ tr₂) w)}
  (S₁ : MeasuredStages F₁ ω)
  (S₂ : (tr₁ : Generic.Transcript roles (FreeM.pure (P := P) u)) → MeasuredStages (F₂ tr₁) ω)
  (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
    ∃ wit, (F₂ tr₁).extractRoot stmt w = some wit ∧ validMid stmt tr₁ wit)
  (seamBound : ω) (hseam : SeamAtMost S₁ S₂ seamBound)

/-- With an empty prefix protocol, the budget composed from a prefix of the composite is the
budget of the suffix stages. -/
theorem programFrom_budget_append_pure (stmt : StmtIn) :
    ∀ {t : FreeM P Unit} (pathPrefix : Cursor.Spine (protocol₂ ⟨⟩) t)
      (history : PartialTranscriptAt roles pathPrefix) (tr : Generic.Transcript roles t),
      ((append S₁ S₂ seam seamBound hseam).programFrom stmt pathPrefix history tr).budget =
        ((S₂ ⟨⟩).programFrom stmt pathPrefix history tr).budget
  | .pure _, _, _, _ => rfl
  | .liftBind _ _, pathPrefix, history, ⟨y, tr⟩ => by
    rw [programFrom_budget_liftBind, programFrom_budget_liftBind]
    exact congrArg (· + _) (programFrom_budget_append_pure stmt (pathPrefix.comp _)
      (PartialTranscriptAt.snoc roles pathPrefix history y) tr)

end appendPure

section appendDown

variable {a : P.A} {cont : P.B a → FreeM P Unit}
  {protocol₂ : Path (FreeM.liftBind a cont) → FreeM P Unit}
  {Wmid : StmtIn → Generic.Transcript roles (FreeM.liftBind a cont) → Type}
  {W : StmtIn → Generic.Transcript roles ((FreeM.liftBind a cont).append protocol₂) → Type}
  {WitIn : StmtIn → Type} {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles (FreeM.liftBind a cont)) →
      Wmid stmt tr → Prop}
  {relMid : (tr₁ : Generic.Transcript roles (FreeM.liftBind a cont)) → (stmt : StmtIn) →
      Wmid stmt tr₁ → Prop}
  {validOutput : (stmt : StmtIn) →
      (tr : Generic.Transcript roles ((FreeM.liftBind a cont).append protocol₂)) →
    W stmt tr → Prop}
  {F₁ : KnowledgeStateFunction roles (FreeM.liftBind a cont) StmtIn Wmid WitIn relIn validMid}
  {F₂ : (tr₁ : Generic.Transcript roles (FreeM.liftBind a cont)) →
    KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
      (fun stmt tr₂ => W stmt (Generic.Transcript.append _ protocol₂ tr₁ tr₂))
      (fun stmt => Wmid stmt tr₁) (relMid tr₁)
      (fun stmt tr₂ w => validOutput stmt (Generic.Transcript.append _ protocol₂ tr₁ tr₂) w)}
  (S₁ : MeasuredStages F₁ ω)
  (S₂ : (tr₁ : Generic.Transcript roles (FreeM.liftBind a cont)) → MeasuredStages (F₂ tr₁) ω)
  (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
    ∃ wit, (F₂ tr₁).extractRoot stmt w = some wit ∧ validMid stmt tr₁ wit)
  (seamBound : ω) (hseam : SeamAtMost S₁ S₂ seamBound)

/-- Below a first prefix move, the budget composed from a prefix of the composite is the budget
of the composite of the restricted stages. -/
theorem programFrom_budget_append_down (stmt : StmtIn) (x : Move roles a) :
    ∀ {t : FreeM P Unit} (pathPrefix : Cursor.Spine ((cont (roles.toFunB a x)).append
        (fun path => protocol₂ ⟨roles.toFunB a x, path⟩)) t)
      (history : PartialTranscriptAt roles pathPrefix) (tr : Generic.Transcript roles t),
      ((append S₁ S₂ seam seamBound hseam).programFrom stmt (.down _ pathPrefix)
          ⟨⟨x, rfl⟩, history⟩ tr).budget =
        ((append (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a x, path⟩)
        (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
        (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
        (relMid := fun tr => relMid ⟨x, tr⟩)
        (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
          (S₁.child x) (fun tr => S₂ ⟨x, tr⟩) (fun tr => seam ⟨x, tr⟩) seamBound
          (fun stmt pathPrefix history =>
            hseam stmt (.down _ pathPrefix) ⟨⟨x, rfl⟩, history⟩)).programFrom
            stmt pathPrefix history tr).budget
  | .pure _, _, _, _ => rfl
  | .liftBind _ _, pathPrefix, history, ⟨y, tr⟩ => by
    rw [programFrom_budget_liftBind, programFrom_budget_liftBind]
    exact congrArg (· + _) (programFrom_budget_append_down stmt x (pathPrefix.comp _)
      (PartialTranscriptAt.snoc roles pathPrefix history y) tr)

end appendDown

/-- From the root, the composed budget along `tr₁ ++ tr₂` is at most the suffix budget from the
root along `tr₂`, plus the prefix budget from the root along `tr₁`, plus `seamBound` per move of
`tr₁`. -/
theorem programFrom_budget_append_le :
    {protocol₁ : FreeM P Unit} → {protocol₂ : Path protocol₁ → FreeM P Unit} →
    {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type} →
    {W : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Type} →
    {WitIn : StmtIn → Type} →
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop} →
    {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → Wmid stmt tr → Prop} →
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁.append protocol₂))
      → W stmt tr → Prop} →
    {F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid} →
    {F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
        (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁) (relMid tr₁)
        (fun stmt tr₂ w => validOutput stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)
          w)} →
    (S₁ : MeasuredStages F₁ ω) → (S₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      MeasuredStages (F₂ tr₁) ω) →
    (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      ∃ wit, (F₂ tr₁).extractRoot stmt w = some wit ∧ validMid stmt tr₁ wit) →
    (seamBound : ω) → (hseam : SeamAtMost S₁ S₂ seamBound) →
    ∀ (stmt : StmtIn) (tr₁ : Generic.Transcript roles protocol₁)
      (tr₂ : Generic.Transcript roles (protocol₂ tr₁.path)),
      ((append S₁ S₂ seam seamBound hseam).programFrom stmt (.root _) ⟨⟩
          (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)).budget ≤
        ((S₂ tr₁).programFrom stmt (.root _) ⟨⟩ tr₂).budget +
          (S₁.programFrom stmt (.root _) ⟨⟩ tr₁).budget +
            (completeSpine roles tr₁).length • seamBound
  | .pure _, _, _, _, _, _, _, _, _, _, _, S₁, S₂, seam, seamBound, hseam, stmt, ⟨⟩, tr₂ =>
    (programFrom_budget_append_pure S₁ S₂ seam seamBound hseam stmt (.root _) ⟨⟩ tr₂).trans_le
      (le_add_right le_self_add)
  | .liftBind a _, protocol₂, Wmid, W, _, _, validMid, relMid, validOutput, F₁, F₂, S₁, S₂, seam,
      seamBound, hseam, stmt, ⟨x, tr₁⟩, tr₂ => by
    have ih := programFrom_budget_append_le
        (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a x, path⟩)
        (Wmid := fun stmt tr => Wmid stmt ⟨x, tr⟩) (W := fun stmt tr => W stmt ⟨x, tr⟩)
        (validMid := fun stmt tr w => validMid stmt ⟨x, tr⟩ w)
        (relMid := fun tr => relMid ⟨x, tr⟩)
        (validOutput := fun stmt tr w => validOutput stmt ⟨x, tr⟩ w)
      (S₁.child x) (fun tr => S₂ ⟨x, tr⟩) (fun tr => seam ⟨x, tr⟩) seamBound
      (fun stmt pathPrefix history => hseam stmt (.down _ pathPrefix) ⟨⟨x, rfl⟩, history⟩)
      stmt tr₁ tr₂
    rw [← programFrom_budget_append_down S₁ S₂ seam seamBound hseam stmt x,
      ← programFrom_budget_child S₁ stmt x] at ih
    change _ ≤ ((S₂ ⟨x, tr₁⟩).programFrom stmt (.root _) ⟨⟩ tr₂).budget + _ + _ at ih
    calc _ = ((append S₁ S₂ seam seamBound hseam).programFrom stmt
            (.down (roles.toFunB a x) (.root _)) ⟨⟨x, rfl⟩, ⟨⟩⟩
              (Generic.Transcript.append _ _ tr₁ tr₂)).budget +
            (seamBound + (S₁.step stmt (.root _) ⟨⟩).budget) := rfl
      _ ≤ _ + (seamBound + (S₁.step stmt (.root _) ⟨⟩).budget) := add_le_add ih le_rfl
      _ = ((S₂ ⟨x, tr₁⟩).programFrom stmt (.root _) ⟨⟩ tr₂).budget +
            ((S₁.programFrom stmt (.down (roles.toFunB a x) (.root _)) ⟨⟨x, rfl⟩, ⟨⟩⟩ tr₁).budget +
              (S₁.step stmt (.root _) ⟨⟩).budget) +
            ((completeSpine roles tr₁).length • seamBound + seamBound) := by abel
      _ = _ := by rw [length_completeSpine_liftBind, succ_nsmul]; rfl

/-- Along `tr₁ ++ tr₂`, the budget of the stage programs of `MeasuredStages.append` is at most the
budget of `S₁` along `tr₁`, plus the budget of `S₂ tr₁` along `tr₂`, plus `seamBound` once per
move of `tr₁`, since every prefix step reserves the seam. `appendProgramAlong_budget` gives the
sum without the reservation, for the program `appendProgramAlong`. -/
theorem programAlong_budget_append_le :
    {protocol₁ : FreeM P Unit} → {protocol₂ : Path protocol₁ → FreeM P Unit} →
    {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type} →
    {W : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Type} →
    {WitIn : StmtIn → Type} →
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop} →
    {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → Wmid stmt tr → Prop} →
    {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop} →
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁.append protocol₂))
      → W stmt tr → Prop} →
    {F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid} →
    {F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
        (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁) (relMid tr₁)
        (fun stmt tr₂ w => validOutput stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)
          w)} →
    (S₁ : MeasuredStages F₁ ω) → (S₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      MeasuredStages (F₂ tr₁) ω) →
    (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      ∃ wit, (F₂ tr₁).extractRoot stmt w = some wit ∧ validMid stmt tr₁ wit) →
    (seamBound : ω) → (hseam : SeamAtMost S₁ S₂ seamBound) →
    ∀ (stmt : StmtIn) (tr₁ : Generic.Transcript roles protocol₁)
      (tr₂ : Generic.Transcript roles (protocol₂ tr₁.path)),
      ((append S₁ S₂ seam seamBound hseam).programAlong stmt
          (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)).budget ≤
        (S₁.programAlong stmt tr₁).budget + ((S₂ tr₁).programAlong stmt tr₂).budget +
          (completeSpine roles tr₁).length • seamBound
  | .pure _, _, _, _, _, _, _, _, _, _, _, S₁, S₂, seam, seamBound, hseam, stmt, ⟨⟩, tr₂ => by
    refine le_of_eq ?_
    calc _ = ((S₂ ⟨⟩).programFrom stmt (.root _) ⟨⟩ tr₂).budget + (((S₂ ⟨⟩).root stmt).budget +
            ((S₁.leaf stmt (.root _) ⟨⟩).budget + (S₁.root stmt).budget)) :=
          congrArg (· + _)
            (programFrom_budget_append_pure S₁ S₂ seam seamBound hseam stmt (.root _) ⟨⟩ tr₂)
      _ = ((S₁.leaf stmt (.root _) ⟨⟩).budget + (S₁.root stmt).budget) +
            (((S₂ ⟨⟩).programFrom stmt (.root _) ⟨⟩ tr₂).budget + ((S₂ ⟨⟩).root stmt).budget) := by
          abel
      _ = (S₁.programAlong stmt ⟨⟩).budget + ((S₂ ⟨⟩).programAlong stmt tr₂).budget +
            0 • seamBound := by rw [zero_nsmul, add_zero]; rfl
  | .liftBind _ _, _, _, _, _, _, _, _, _, _, _, S₁, S₂, seam, seamBound, hseam, stmt, tr₁,
      tr₂ => by
    rw [programAlong_budget, programAlong_budget, programAlong_budget]
    change _ + (S₁.root stmt).budget ≤ _
    calc _ ≤ _ + (S₁.root stmt).budget :=
          add_le_add (programFrom_budget_append_le S₁ S₂ seam seamBound hseam stmt tr₁ tr₂) le_rfl
      _ ≤ _ + ((S₂ tr₁).root stmt).budget := le_self_add
      _ = _ := by abel

section appendBounds

variable {protocol₁ : FreeM P Unit} {protocol₂ : Path (protocol₁) → FreeM P Unit}
  {Wmid : StmtIn → Generic.Transcript roles (protocol₁) → Type}
  {W : StmtIn → Generic.Transcript roles ((protocol₁).append protocol₂) → Type}
  {WitIn : StmtIn → Type} {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁)) → Wmid stmt tr → Prop}
  {relMid : (tr₁ : Generic.Transcript roles (protocol₁)) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles ((protocol₁).append protocol₂)) →
    W stmt tr → Prop}
  {F₁ : KnowledgeStateFunction roles (protocol₁) StmtIn Wmid WitIn relIn validMid}
  {F₂ : (tr₁ : Generic.Transcript roles (protocol₁)) →
    KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
      (fun stmt tr₂ => W stmt (Generic.Transcript.append _ protocol₂ tr₁ tr₂))
      (fun stmt => Wmid stmt tr₁) (relMid tr₁)
      (fun stmt tr₂ w => validOutput stmt (Generic.Transcript.append _ protocol₂ tr₁ tr₂) w)}
  (S₁ : MeasuredStages F₁ ω)
  (S₂ : (tr₁ : Generic.Transcript roles (protocol₁)) → MeasuredStages (F₂ tr₁) ω)
  (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
    ∃ wit, (F₂ tr₁).extractRoot stmt w = some wit ∧ validMid stmt tr₁ wit)
  (seamBound : ω) (hseam : SeamAtMost S₁ S₂ seamBound)

/-- Stage bounds of the parts give stage bounds of the composite: the root bound
`seamBound + rootBound₁`, a step bound `stepBound` at least `seamBound + stepBound₁` and
`stepBound₂`, and the suffix leaf bound. With `SeamAtMost.of_budgetAtMost`, the seam costs at
most `rootBound₂ + leafBound₁`, and the step at a prefix move costs at most
`rootBound₂ + leafBound₁ + stepBound₁`. -/
theorem BudgetAtMost.append
    {rootBound₁ stepBound₁ leafBound₁ rootBound₂ stepBound₂ leafBound₂ stepBound : ω}
    (h₁ : S₁.BudgetAtMost rootBound₁ stepBound₁ leafBound₁)
    (h₂ : ∀ tr₁, (S₂ tr₁).BudgetAtMost rootBound₂ stepBound₂ leafBound₂)
    (hstep₁ : seamBound + stepBound₁ ≤ stepBound) (hstep₂ : stepBound₂ ≤ stepBound) :
    (append S₁ S₂ seam seamBound hseam).BudgetAtMost (seamBound + rootBound₁) stepBound
      leafBound₂ where
  root stmt := (appendRoot_budget_le S₁ S₂ seamBound hseam stmt).trans
    (add_le_add le_rfl (h₁.root stmt))
  step stmt _ _ pathPrefix history := appendStep_budget_le S₁ S₂ seamBound hseam stmt
    (fun _ => stepBound) (fun pathPrefix history => (add_le_add le_rfl
      (h₁.step stmt pathPrefix history)).trans hstep₁)
    (fun tr₁ _ _ pathPrefix history => ((h₂ tr₁).step stmt pathPrefix history).trans hstep₂)
    pathPrefix history
  leaf stmt pathPrefix history := appendLeaf_budget_le S₁ S₂ stmt leafBound₂
    (fun tr₁ pathPrefix history => (h₂ tr₁).leaf stmt pathPrefix history) pathPrefix history

end appendBounds

section appendOracle

variable {protocol₁ : OracleProtocolSpec} {protocol₂ : Path protocol₁ → OracleProtocolSpec}
  {Wmid : StmtIn → Generic.Transcript oracleRoles protocol₁ → Type}
  {W : StmtIn → Generic.Transcript oracleRoles (protocol₁.append protocol₂) → Type}
  {WitIn : StmtIn → Type} {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validMid : (stmt : StmtIn) → (tr : Generic.Transcript oracleRoles protocol₁) →
      Wmid stmt tr → Prop}
  {relMid : (tr₁ : Generic.Transcript oracleRoles protocol₁) → (stmt : StmtIn) →
      Wmid stmt tr₁ → Prop}
  {validOutput : (stmt : StmtIn) →
      (tr : Generic.Transcript oracleRoles (protocol₁.append protocol₂)) →
    W stmt tr → Prop}
  {F₁ : KnowledgeStateFunction oracleRoles protocol₁ StmtIn Wmid WitIn relIn validMid}
  {F₂ : (tr₁ : Generic.Transcript oracleRoles protocol₁) →
    KnowledgeStateFunction oracleRoles (protocol₂ tr₁.path) StmtIn
      (fun stmt tr₂ => W stmt (Generic.Transcript.append _ protocol₂ tr₁ tr₂))
      (fun stmt => Wmid stmt tr₁) (relMid tr₁)
      (fun stmt tr₂ w => validOutput stmt (Generic.Transcript.append _ protocol₂ tr₁ tr₂) w)}
  (S₁ : MeasuredStages F₁ ω)
  (S₂ : (tr₁ : Generic.Transcript oracleRoles protocol₁) → MeasuredStages (F₂ tr₁) ω)
  (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
    ∃ wit, (F₂ tr₁).extractRoot stmt w = some wit ∧ validMid stmt tr₁ wit)
  (seamBound : ω) (hseam : SeamAtMost S₁ S₂ seamBound)

/-- On oracle protocols, bounds by node kind of the parts give bounds by node kind of the
composite, as in `BudgetAtMost.append`. -/
theorem ProtocolBudgetAtMost.append (stmt : StmtIn)
    {rootBound₁ messageBound₁ challengeBound₁ leafBound₁ rootBound₂ messageBound₂ challengeBound₂
      leafBound₂ messageBound challengeBound : ω}
    (h₁ : S₁.ProtocolBudgetAtMost stmt rootBound₁ messageBound₁ challengeBound₁ leafBound₁)
    (h₂ : ∀ tr₁, (S₂ tr₁).ProtocolBudgetAtMost stmt rootBound₂ messageBound₂ challengeBound₂
      leafBound₂)
    (hmessage₁ : seamBound + messageBound₁ ≤ messageBound)
    (hmessage₂ : messageBound₂ ≤ messageBound)
    (hchallenge₁ : seamBound + challengeBound₁ ≤ challengeBound)
    (hchallenge₂ : challengeBound₂ ≤ challengeBound) :
    (append S₁ S₂ seam seamBound hseam).ProtocolBudgetAtMost stmt (seamBound + rootBound₁)
      messageBound challengeBound leafBound₂ where
  root := (appendRoot_budget_le S₁ S₂ seamBound hseam stmt).trans (add_le_add le_rfl h₁.root)
  step pathPrefix history := appendStep_budget_le S₁ S₂ seamBound hseam stmt
    (stepBound messageBound challengeBound)
    (fun {a} _ pathPrefix history => (add_le_add le_rfl (h₁.step pathPrefix history)).trans
      (by cases a <;> assumption))
    (fun tr₁ {a} _ pathPrefix history => ((h₂ tr₁).step pathPrefix history).trans
      (by cases a <;> assumption))
    pathPrefix history
  leaf pathPrefix history := appendLeaf_budget_le S₁ S₂ stmt leafBound₂
    (fun tr₁ pathPrefix history => (h₂ tr₁).leaf pathPrefix history) pathPrefix history

end appendOracle

end append

end KnowledgeStateFunction.MeasuredStages

end Interactive
