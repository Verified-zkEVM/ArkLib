/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Knowledge
public import ArkLib.Interactive.Choreo.KnowledgeBadEvents
public import ArkLib.Interactive.Security.Composition.MeasuredStages

/-!
# Measured extraction for composed scripts

The composition rules of `ArkLib/Interactive/Choreo/Knowledge.lean` build named knowledge state
functions: `OracleVerifier.appendKnowledgeStateFunction` for an appended oracle verifier,
`Choreo.bindPathKnowledgeStateFunction` and `Choreo.bindKnowledgeStateFunction` for a composed
script, `Choreo.repeatUpKnowledgeStateFunction` for a loop, and
`Choreo.badEventsKnowledgeStateFunction` for a round proved from bad events. This module gives each
of them stage programs (`KnowledgeStateFunction.MeasuredStages`) built from the stage programs of
its parts, and bounds their budgets.

## Budgets

* **Append and bind.** The stages are `MeasuredStages.append` of the prefix stages and the suffix
  stages, the latter pulled back to the accepted claim. The seam step costs the prefix step plus
  the prefix leaf plus the suffix root. `OracleVerifier.AppendSeamAtMost` bounds the prefix leaf
  plus the suffix root by `seamBound`, and every prefix step reserves `seamBound` in its budget
  (see `Composition/MeasuredStages.lean`). On a fixed transcript `tr₁ ++ tr₂`,
  `Choreo.bindPathProgramAlong` runs the suffix stage programs along `tr₂` and then the prefix
  stage programs along `tr₁`. Its budget is the prefix budget along `tr₁` plus the suffix budget
  along `tr₂` at the accepted claim (`Choreo.bindPathProgramAlong_budget`), with no reservation.
* **Loops.** `Choreo.repeatUpMeasuredStages` composes round stages with zero root and leaf
  budgets and tail stages with zero root budget. Every seam is then free, and the loop has the
  step bound of its parts and the leaf bound of its tail
  (`Choreo.budgetAtMost_repeatUpMeasuredStages`).
* **Bad events.** `Choreo.badEventsMeasuredStages` has free root and step programs, since the
  bad-event state function carries the witness back unchanged, and the given leaf program.

## Main definitions

* `OracleVerifier.appendSuffixMeasuredStages`, `OracleVerifier.appendMeasuredStages`,
  `OracleVerifier.AppendSeamAtMost`, `OracleVerifier.appendProgramAlong`
* `Choreo.bindPathMeasuredStages`, `Choreo.bindMeasuredStages`
* `Choreo.bindPathProgramAlong`, `Choreo.bindProgramAlong`: the composed programs along a fixed
  transcript
* `Choreo.repeatUpMeasuredStages`
* `Choreo.badEventsMeasuredStages`

## Main statements

* `OracleVerifier.budgetAtMost_appendMeasuredStages`, `OracleVerifier.appendProgramAlong_budget`
* `Choreo.budgetAtMost_bindPathMeasuredStages`, `Choreo.bindPathProgramAlong_budget`
* `Choreo.budgetAtMost_bindMeasuredStages`, `Choreo.bindProgramAlong_budget`
* `Choreo.budgetAtMost_repeatUpMeasuredStages`
* `Choreo.budgetAtMost_badEventsMeasuredStages`

## Implementation notes

The witness conversions of the composites (the claim map, `midWitness`, `outWitness`, `Option`
wrapping at the seam) are free, as in `RoundByRound/MeasuredExtraction.lean`. The stage
programs charge only the instructions of the stage programs of the parts.

## References

* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/

@[expose] public section

namespace Interactive

open Interaction
open PFunctor FreeM OracleComp
open KnowledgeStateFunction (MeasuredStages)

namespace OracleVerifier

section appendStages

variable {StmtIn : Type} {protocol₁ : OracleProtocolSpec}
    {protocol₂ : Path protocol₁ → OracleProtocolSpec}
  {StmtMid StmtOut : Type} {inputOracles middle outputOracles : OracleBundle}
  {ω : Type} [AddCommMonoid ω] [PartialOrder ω] [IsOrderedAddMonoid ω] [CanonicallyOrderedAdd ω]
  {WitIn : (StmtIn × inputOracles.Data) → Type}
  {Wmid : (StmtIn × inputOracles.Data) → OracleTranscript protocol₁ → Type}
  {WitIn₂ : OracleVerifier.Output StmtMid middle → Type}
  {W : (StmtIn × inputOracles.Data) → OracleTranscript (protocol₁.append protocol₂) → Type}
  {W₂ : (path : Path protocol₁) → OracleVerifier.Output StmtMid middle →
    OracleTranscript (protocol₂ path) → Type}
  (V₁ : OracleVerifier protocol₁ StmtIn StmtMid inputOracles middle)
  (V₂ : (path : Path protocol₁) → OracleVerifier (protocol₂ path) StmtMid StmtOut
    middle outputOracles)
  (compatible : V₁.OutputCompatibility V₂) (acc₁ : V₁.Accepts)
  {relIn : (stmt : StmtIn × inputOracles.Data) → WitIn stmt → Prop}
  {relOut₁ : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol₁) →
    OracleVerifier.Output StmtMid middle → Wmid stmt tr → Prop}
  {relMid : (t : OracleVerifier.Output StmtMid middle) → WitIn₂ t → Prop}
  {relOut₂ : (path : Path protocol₁) → (t : OracleVerifier.Output StmtMid middle) →
    (tr₂ : OracleTranscript (protocol₂ path)) →
    OracleVerifier.Output StmtOut outputOracles → W₂ path t tr₂ → Prop}
  {relOut : (stmt : StmtIn × inputOracles.Data) →
    (tr : OracleTranscript (protocol₁.append protocol₂)) →
    OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop}
  (midWitness : ∀ stmt tr₁, WitIn₂ (acc₁.claim stmt tr₁) → Wmid stmt tr₁)
  (outWitness : ∀ stmt tr₁ tr₂,
    W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) →
    W₂ tr₁.path (acc₁.claim stmt tr₁) tr₂)
  {F₁ : V₁.KnowledgeStateFunction relIn relOut₁}
  {F₂ : ∀ path, (V₂ path).KnowledgeStateFunction relMid (relOut₂ path)}
  (glue : ∀ stmt tr₁ w, relMid (acc₁.claim stmt tr₁) w →
    relOut₁ stmt tr₁ (acc₁.claim stmt tr₁) (midWitness stmt tr₁ w))
  (hout : ∀ stmt tr₁ tr₂ out w,
    relOut stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) out w →
    relOut₂ tr₁.path (acc₁.claim stmt tr₁) tr₂ out (outWitness stmt tr₁ tr₂ w))

/-- The stage programs of `appendSuffixKnowledgeStateFunction` after the first transcript `tr₁`:
the stages `S₂ tr₁.path` at the accepted claim `acc₁.claim stmt tr₁`, with the witness maps
`midWitness` and `outWitness` applied without charge (`MeasuredStages.comap`,
`MeasuredStages.condition`). -/
def appendSuffixMeasuredStages (S₂ : ∀ path, MeasuredStages (F₂ path) ω)
    (tr₁ : OracleTranscript protocol₁) :
    MeasuredStages (appendSuffixKnowledgeStateFunction V₁ V₂ compatible acc₁ midWitness outWitness
      F₂ hout tr₁) ω :=
  ((S₂ tr₁.path).comap (fun stmt => acc₁.claim stmt tr₁) (fun stmt => midWitness stmt tr₁)
    (fun stmt tr₂ => outWitness stmt tr₁ tr₂) _).condition _ _

omit [IsOrderedAddMonoid ω] [CanonicallyOrderedAdd ω] in
/-- The suffix stages keep the stage bounds of `S₂`. -/
theorem budgetAtMost_appendSuffixMeasuredStages {S₂ : ∀ path, MeasuredStages (F₂ path) ω}
    {rootBound stepBound leafBound : ω}
    (h₂ : ∀ path, (S₂ path).BudgetAtMost rootBound stepBound leafBound)
    (tr₁ : OracleTranscript protocol₁) :
    (appendSuffixMeasuredStages V₁ V₂ compatible acc₁ midWitness outWitness hout S₂
      tr₁).BudgetAtMost rootBound stepBound leafBound :=
  MeasuredStages.BudgetAtMost.condition (MeasuredStages.BudgetAtMost.comap (h₂ tr₁.path))

omit [CanonicallyOrderedAdd ω] in
/-- Along `tr₂`, the suffix stages compose the budget of `S₂ tr₁.path` at the accepted claim. -/
theorem programAlong_budget_appendSuffixMeasuredStages (S₂ : ∀ path, MeasuredStages (F₂ path) ω)
    (tr₁ : OracleTranscript protocol₁) (stmt : StmtIn × inputOracles.Data)
    (tr₂ : OracleTranscript (protocol₂ tr₁.path)) :
    ((appendSuffixMeasuredStages V₁ V₂ compatible acc₁ midWitness outWitness hout S₂
      tr₁).programAlong stmt tr₂).budget =
      ((S₂ tr₁.path).programAlong (acc₁.claim stmt tr₁) tr₂).budget :=
  (MeasuredStages.programAlong_budget_condition _ _ _ stmt tr₂).trans
    (MeasuredStages.programAlong_budget_comap _ _ _ _ _ stmt tr₂)

variable {V₁ V₂} in
/-- At every completed first transcript, the root budget of `S₂` at the accepted claim plus the
leaf budget of `S₁` is at most `seamBound`. This is `MeasuredStages.SeamAtMost` for the suffix
stages `appendSuffixMeasuredStages`. -/
def AppendSeamAtMost (S₁ : MeasuredStages F₁ ω) (S₂ : ∀ path, MeasuredStages (F₂ path) ω)
    (seamBound : ω) : Prop :=
  ∀ stmt (pathPrefix : Cursor.Spine protocol₁ (.pure ⟨⟩))
    (history : PartialTranscriptAt oracleRoles pathPrefix),
    ((S₂ (PartialTranscriptAt.complete oracleRoles pathPrefix history).path).root
        (acc₁.claim stmt (PartialTranscriptAt.complete oracleRoles pathPrefix history))).budget +
      (S₁.leaf stmt pathPrefix history).budget ≤ seamBound

omit [CanonicallyOrderedAdd ω] in
variable {V₁ V₂} in
/-- Root bounds of `S₂` and leaf bounds of `S₁` bound the seam. -/
theorem AppendSeamAtMost.of_budgetAtMost {S₁ : MeasuredStages F₁ ω}
    {S₂ : ∀ path, MeasuredStages (F₂ path) ω}
    {rootBound₁ stepBound₁ leafBound₁ rootBound₂ stepBound₂ leafBound₂ : ω}
    (h₁ : S₁.BudgetAtMost rootBound₁ stepBound₁ leafBound₁)
    (h₂ : ∀ path, (S₂ path).BudgetAtMost rootBound₂ stepBound₂ leafBound₂) :
    AppendSeamAtMost acc₁ S₁ S₂ (rootBound₂ + leafBound₁) := fun stmt pathPrefix history =>
  add_le_add ((h₂ _).root _) (h₁.leaf stmt pathPrefix history)

/-- **The stage programs of `appendKnowledgeStateFunction`**: `MeasuredStages.append` of the
stages `S₁` of `V₁` and the suffix stages `appendSuffixMeasuredStages` of `S₂`. The step at a
move of the first transcript has the budget `seamBound` plus the step budget of `S₁`. -/
def appendMeasuredStages (S₁ : MeasuredStages F₁ ω) (S₂ : ∀ path, MeasuredStages (F₂ path) ω)
    (seamBound : ω) (hseam : AppendSeamAtMost acc₁ S₁ S₂ seamBound) :
    MeasuredStages (appendKnowledgeStateFunction V₁ V₂ compatible acc₁ midWitness outWitness F₁ F₂
      glue hout) ω :=
  MeasuredStages.append (W := W)
    (validOutput := fun stmt tr w => (V₁.append V₂ compatible).validAcceptance stmt tr
      {out | relOut stmt tr out w}) S₁
    (appendSuffixMeasuredStages V₁ V₂ compatible acc₁ midWitness outWitness hout S₂) _ seamBound
    hseam

/-- **Stage bounds of the appended stages**, from those of the parts: the root bound
`seamBound + rootBound₁`, a step bound `stepBound` at least `seamBound + stepBound₁` and
`stepBound₂`, and the leaf bound of `S₂`. -/
theorem budgetAtMost_appendMeasuredStages {S₁ : MeasuredStages F₁ ω}
    {S₂ : ∀ path, MeasuredStages (F₂ path) ω} {seamBound : ω}
    {hseam : AppendSeamAtMost acc₁ S₁ S₂ seamBound}
    {rootBound₁ stepBound₁ leafBound₁ rootBound₂ stepBound₂ leafBound₂ stepBound : ω}
    (h₁ : S₁.BudgetAtMost rootBound₁ stepBound₁ leafBound₁)
    (h₂ : ∀ path, (S₂ path).BudgetAtMost rootBound₂ stepBound₂ leafBound₂)
    (hstep₁ : seamBound + stepBound₁ ≤ stepBound) (hstep₂ : stepBound₂ ≤ stepBound) :
    (appendMeasuredStages V₁ V₂ compatible acc₁ midWitness outWitness glue hout S₁ S₂ seamBound
      hseam).BudgetAtMost (seamBound + rootBound₁) stepBound leafBound₂ :=
  MeasuredStages.BudgetAtMost.append _ _ _ _ _ h₁
    (budgetAtMost_appendSuffixMeasuredStages V₁ V₂ compatible acc₁ midWitness outWitness hout h₂)
    hstep₁ hstep₂

/-- **The composed program along a fixed transcript `tr₁ ++ tr₂`** of
`appendKnowledgeStateFunction`: `MeasuredStages.appendProgramAlong` of `S₁` and the suffix stages
`appendSuffixMeasuredStages`. It runs the stage programs of `S₂ tr₁.path` along `tr₂` at the
accepted claim and then, on success, the stage programs of `S₁` along `tr₁`. -/
def appendProgramAlong (S₁ : MeasuredStages F₁ ω) (S₂ : ∀ path, MeasuredStages (F₂ path) ω)
    (stmt : StmtIn × inputOracles.Data) (tr₁ : OracleTranscript protocol₁)
    (tr₂ : OracleTranscript (protocol₂ tr₁.path)) :
    BudgetedProgram ((appendKnowledgeStateFunction V₁ V₂ compatible acc₁ midWitness outWitness F₁
      F₂ glue hout).extractAlong stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)) ω :=
  MeasuredStages.appendProgramAlong (W := W)
    (validOutput := fun stmt tr w => (V₁.append V₂ compatible).validAcceptance stmt tr
      {out | relOut stmt tr out w}) S₁
    (appendSuffixMeasuredStages V₁ V₂ compatible acc₁ midWitness outWitness hout S₂)
    (appendSuffixKnowledgeStateFunction_seam V₁ V₂ compatible acc₁ midWitness outWitness F₂ glue
      hout) stmt tr₁ tr₂

/-- **The budget of `appendProgramAlong`** is the budget of `S₁` along `tr₁` plus the budget of
`S₂ tr₁.path` along `tr₂` at the accepted claim. -/
theorem appendProgramAlong_budget (S₁ : MeasuredStages F₁ ω)
    (S₂ : ∀ path, MeasuredStages (F₂ path) ω) (stmt : StmtIn × inputOracles.Data)
    (tr₁ : OracleTranscript protocol₁) (tr₂ : OracleTranscript (protocol₂ tr₁.path)) :
    (appendProgramAlong V₁ V₂ compatible acc₁ midWitness outWitness glue hout S₁ S₂ stmt tr₁
      tr₂).budget =
      (S₁.programAlong stmt tr₁).budget +
        ((S₂ tr₁.path).programAlong (acc₁.claim stmt tr₁) tr₂).budget := by
  rw [appendProgramAlong, MeasuredStages.appendProgramAlong_budget,
    programAlong_budget_appendSuffixMeasuredStages]

end appendStages

end OracleVerifier

namespace Choreo

section bind

variable {In Mid Out : OracleBundle} {StmtIn StmtMid StmtOut P Q R : Type}
  {ω : Type} [AddCommMonoid ω] [PartialOrder ω] [IsOrderedAddMonoid ω] [CanonicallyOrderedAdd ω]

/-- **The stage programs of `bindPathKnowledgeStateFunction`**: the stages of the appended oracle
verifiers (`OracleVerifier.appendMeasuredStages`), with the valid outputs of the composed
script. -/
def bindPathMeasuredStages {p₁ : OracleProtocolSpec} {p₂ : Path p₁ → OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut (p₂ path))
    {WitIn : (StmtIn × In.Data) → Type}
    {Wmid : (StmtIn × In.Data) → OracleTranscript p₁ → Type}
    {WitIn₂ : OracleVerifier.Output StmtMid Mid → Type}
    {W : (StmtIn × In.Data) → OracleTranscript (FreeM.append p₁ p₂) → Type}
    {W₂ : (path : Path p₁) → OracleVerifier.Output StmtMid Mid →
      OracleTranscript (p₂ path) → Type}
    {relIn : (stmt : StmtIn × In.Data) → WitIn stmt → Prop}
    {relOut₁ : (stmt : StmtIn × In.Data) → (tr : OracleTranscript p₁) →
      OracleVerifier.Output StmtMid Mid → Wmid stmt tr → Prop}
    {relMid : (t : OracleVerifier.Output StmtMid Mid) → WitIn₂ t → Prop}
    {relOut₂ : (path : Path p₁) → (t : OracleVerifier.Output StmtMid Mid) →
      (tr₂ : OracleTranscript (p₂ path)) → OracleVerifier.Output StmtOut Out → W₂ path t tr₂ → Prop}
    {relOut : (stmt : StmtIn × In.Data) → (tr : OracleTranscript (FreeM.append p₁ p₂)) →
      OracleVerifier.Output StmtOut Out → W stmt tr → Prop}
    (midWitness : ∀ stmt tr₁, WitIn₂ ((oracleAccepts s₁).claim stmt tr₁) → Wmid stmt tr₁)
    (outWitness : ∀ stmt tr₁ tr₂, W stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂) →
      W₂ tr₁.path ((oracleAccepts s₁).claim stmt tr₁) tr₂)
    {F₁ : (oracleVerifier s₁).KnowledgeStateFunction relIn relOut₁}
    {F₂ : ∀ path, (oracleVerifier (s₂ path)).KnowledgeStateFunction relMid (relOut₂ path)}
    (glue : ∀ stmt tr₁ w, relMid ((oracleAccepts s₁).claim stmt tr₁) w →
      relOut₁ stmt tr₁ ((oracleAccepts s₁).claim stmt tr₁) (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ out w,
      relOut stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂) out w →
      relOut₂ tr₁.path ((oracleAccepts s₁).claim stmt tr₁) tr₂ out
        (outWitness stmt tr₁ tr₂ w))
    (S₁ : MeasuredStages F₁ ω) (S₂ : ∀ path, MeasuredStages (F₂ path) ω) (seamBound : ω)
    (hseam : OracleVerifier.AppendSeamAtMost (oracleAccepts s₁) S₁ S₂ seamBound) :
    MeasuredStages (bindPathKnowledgeStateFunction s₁ s₂ midWitness outWitness F₁ F₂ glue hout)
      ω :=
  (OracleVerifier.appendMeasuredStages _ _ _ _ midWitness outWitness glue hout S₁ S₂ seamBound
    hseam).restrictOutput _

/-- **Stage bounds of the stages of `bindPath`**, as in
`OracleVerifier.budgetAtMost_appendMeasuredStages`. -/
theorem budgetAtMost_bindPathMeasuredStages {p₁ : OracleProtocolSpec}
    {p₂ : Path p₁ → OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut (p₂ path))
    {WitIn : (StmtIn × In.Data) → Type}
    {Wmid : (StmtIn × In.Data) → OracleTranscript p₁ → Type}
    {WitIn₂ : OracleVerifier.Output StmtMid Mid → Type}
    {W : (StmtIn × In.Data) → OracleTranscript (FreeM.append p₁ p₂) → Type}
    {W₂ : (path : Path p₁) → OracleVerifier.Output StmtMid Mid →
      OracleTranscript (p₂ path) → Type}
    {relIn : (stmt : StmtIn × In.Data) → WitIn stmt → Prop}
    {relOut₁ : (stmt : StmtIn × In.Data) → (tr : OracleTranscript p₁) →
      OracleVerifier.Output StmtMid Mid → Wmid stmt tr → Prop}
    {relMid : (t : OracleVerifier.Output StmtMid Mid) → WitIn₂ t → Prop}
    {relOut₂ : (path : Path p₁) → (t : OracleVerifier.Output StmtMid Mid) →
      (tr₂ : OracleTranscript (p₂ path)) → OracleVerifier.Output StmtOut Out → W₂ path t tr₂ → Prop}
    {relOut : (stmt : StmtIn × In.Data) → (tr : OracleTranscript (FreeM.append p₁ p₂)) →
      OracleVerifier.Output StmtOut Out → W stmt tr → Prop}
    (midWitness : ∀ stmt tr₁, WitIn₂ ((oracleAccepts s₁).claim stmt tr₁) → Wmid stmt tr₁)
    (outWitness : ∀ stmt tr₁ tr₂, W stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂) →
      W₂ tr₁.path ((oracleAccepts s₁).claim stmt tr₁) tr₂)
    {F₁ : (oracleVerifier s₁).KnowledgeStateFunction relIn relOut₁}
    {F₂ : ∀ path, (oracleVerifier (s₂ path)).KnowledgeStateFunction relMid (relOut₂ path)}
    (glue : ∀ stmt tr₁ w, relMid ((oracleAccepts s₁).claim stmt tr₁) w →
      relOut₁ stmt tr₁ ((oracleAccepts s₁).claim stmt tr₁) (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ out w,
      relOut stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂) out w →
      relOut₂ tr₁.path ((oracleAccepts s₁).claim stmt tr₁) tr₂ out
        (outWitness stmt tr₁ tr₂ w))
    {S₁ : MeasuredStages F₁ ω} {S₂ : ∀ path, MeasuredStages (F₂ path) ω} {seamBound : ω}
    {hseam : OracleVerifier.AppendSeamAtMost (oracleAccepts s₁) S₁ S₂ seamBound}
    {rootBound₁ stepBound₁ leafBound₁ rootBound₂ stepBound₂ leafBound₂ stepBound : ω}
    (h₁ : S₁.BudgetAtMost rootBound₁ stepBound₁ leafBound₁)
    (h₂ : ∀ path, (S₂ path).BudgetAtMost rootBound₂ stepBound₂ leafBound₂)
    (hstep₁ : seamBound + stepBound₁ ≤ stepBound) (hstep₂ : stepBound₂ ≤ stepBound) :
    (bindPathMeasuredStages s₁ s₂ midWitness outWitness glue hout S₁ S₂ seamBound
      hseam).BudgetAtMost (seamBound + rootBound₁) stepBound leafBound₂ :=
  MeasuredStages.BudgetAtMost.restrictOutput
    (OracleVerifier.budgetAtMost_appendMeasuredStages _ _ _ _ midWitness outWitness glue hout h₁
      h₂ hstep₁ hstep₂)

/-- **The composed program along a fixed transcript `tr₁ ++ tr₂`** of
`bindPathKnowledgeStateFunction`: `OracleVerifier.appendProgramAlong` for the oracle verifiers of
the two scripts. -/
def bindPathProgramAlong {p₁ : OracleProtocolSpec}
    {p₂ : Path p₁ → OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut (p₂ path))
    {WitIn : (StmtIn × In.Data) → Type}
    {Wmid : (StmtIn × In.Data) → OracleTranscript p₁ → Type}
    {WitIn₂ : OracleVerifier.Output StmtMid Mid → Type}
    {W : (StmtIn × In.Data) → OracleTranscript (FreeM.append p₁ p₂) → Type}
    {W₂ : (path : Path p₁) → OracleVerifier.Output StmtMid Mid →
      OracleTranscript (p₂ path) → Type}
    {relIn : (stmt : StmtIn × In.Data) → WitIn stmt → Prop}
    {relOut₁ : (stmt : StmtIn × In.Data) → (tr : OracleTranscript p₁) →
      OracleVerifier.Output StmtMid Mid → Wmid stmt tr → Prop}
    {relMid : (t : OracleVerifier.Output StmtMid Mid) → WitIn₂ t → Prop}
    {relOut₂ : (path : Path p₁) → (t : OracleVerifier.Output StmtMid Mid) →
      (tr₂ : OracleTranscript (p₂ path)) → OracleVerifier.Output StmtOut Out → W₂ path t tr₂ → Prop}
    {relOut : (stmt : StmtIn × In.Data) → (tr : OracleTranscript (FreeM.append p₁ p₂)) →
      OracleVerifier.Output StmtOut Out → W stmt tr → Prop}
    (midWitness : ∀ stmt tr₁, WitIn₂ ((oracleAccepts s₁).claim stmt tr₁) → Wmid stmt tr₁)
    (outWitness : ∀ stmt tr₁ tr₂, W stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂) →
      W₂ tr₁.path ((oracleAccepts s₁).claim stmt tr₁) tr₂)
    {F₁ : (oracleVerifier s₁).KnowledgeStateFunction relIn relOut₁}
    {F₂ : ∀ path, (oracleVerifier (s₂ path)).KnowledgeStateFunction relMid (relOut₂ path)}
    (glue : ∀ stmt tr₁ w, relMid ((oracleAccepts s₁).claim stmt tr₁) w →
      relOut₁ stmt tr₁ ((oracleAccepts s₁).claim stmt tr₁) (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ out w,
      relOut stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂) out w →
      relOut₂ tr₁.path ((oracleAccepts s₁).claim stmt tr₁) tr₂ out
        (outWitness stmt tr₁ tr₂ w))
    (S₁ : MeasuredStages F₁ ω) (S₂ : ∀ path, MeasuredStages (F₂ path) ω)
    (stmt : StmtIn × In.Data) (tr₁ : OracleTranscript p₁) (tr₂ : OracleTranscript (p₂ tr₁.path)) :
    BudgetedProgram ((bindPathKnowledgeStateFunction s₁ s₂ midWitness outWitness F₁ F₂ glue
      hout).extractAlong stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂)) ω :=
  OracleVerifier.appendProgramAlong _ _ _ _ midWitness outWitness glue hout S₁ S₂ stmt tr₁ tr₂

/-- **The budget of `bindPathProgramAlong`** is the budget of `S₁` along `tr₁` plus the budget of
`S₂ tr₁.path` along `tr₂` at the accepted claim. -/
theorem bindPathProgramAlong_budget {p₁ : OracleProtocolSpec}
    {p₂ : Path p₁ → OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut (p₂ path))
    {WitIn : (StmtIn × In.Data) → Type}
    {Wmid : (StmtIn × In.Data) → OracleTranscript p₁ → Type}
    {WitIn₂ : OracleVerifier.Output StmtMid Mid → Type}
    {W : (StmtIn × In.Data) → OracleTranscript (FreeM.append p₁ p₂) → Type}
    {W₂ : (path : Path p₁) → OracleVerifier.Output StmtMid Mid →
      OracleTranscript (p₂ path) → Type}
    {relIn : (stmt : StmtIn × In.Data) → WitIn stmt → Prop}
    {relOut₁ : (stmt : StmtIn × In.Data) → (tr : OracleTranscript p₁) →
      OracleVerifier.Output StmtMid Mid → Wmid stmt tr → Prop}
    {relMid : (t : OracleVerifier.Output StmtMid Mid) → WitIn₂ t → Prop}
    {relOut₂ : (path : Path p₁) → (t : OracleVerifier.Output StmtMid Mid) →
      (tr₂ : OracleTranscript (p₂ path)) → OracleVerifier.Output StmtOut Out → W₂ path t tr₂ → Prop}
    {relOut : (stmt : StmtIn × In.Data) → (tr : OracleTranscript (FreeM.append p₁ p₂)) →
      OracleVerifier.Output StmtOut Out → W stmt tr → Prop}
    (midWitness : ∀ stmt tr₁, WitIn₂ ((oracleAccepts s₁).claim stmt tr₁) → Wmid stmt tr₁)
    (outWitness : ∀ stmt tr₁ tr₂, W stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂) →
      W₂ tr₁.path ((oracleAccepts s₁).claim stmt tr₁) tr₂)
    {F₁ : (oracleVerifier s₁).KnowledgeStateFunction relIn relOut₁}
    {F₂ : ∀ path, (oracleVerifier (s₂ path)).KnowledgeStateFunction relMid (relOut₂ path)}
    (glue : ∀ stmt tr₁ w, relMid ((oracleAccepts s₁).claim stmt tr₁) w →
      relOut₁ stmt tr₁ ((oracleAccepts s₁).claim stmt tr₁) (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ out w,
      relOut stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂) out w →
      relOut₂ tr₁.path ((oracleAccepts s₁).claim stmt tr₁) tr₂ out
        (outWitness stmt tr₁ tr₂ w))
    (S₁ : MeasuredStages F₁ ω) (S₂ : ∀ path, MeasuredStages (F₂ path) ω)
    (stmt : StmtIn × In.Data) (tr₁ : OracleTranscript p₁) (tr₂ : OracleTranscript (p₂ tr₁.path)) :
    (bindPathProgramAlong s₁ s₂ midWitness outWitness glue hout S₁ S₂ stmt tr₁ tr₂).budget =
      (S₁.programAlong stmt tr₁).budget +
        ((S₂ tr₁.path).programAlong ((oracleAccepts s₁).claim stmt tr₁) tr₂).budget :=
  OracleVerifier.appendProgramAlong_budget _ _ _ _ midWitness outWitness glue hout S₁ S₂ stmt tr₁
    tr₂

variable {WitIn WitMid WitOut : Type} {relIn : StmtIn × In.Data → WitIn → Prop}
  {relMid : OracleVerifier.Output StmtMid Mid → WitMid → Prop}
  {relOut : OracleVerifier.Output StmtOut Out → WitOut → Prop}

/-- **The stage programs of `bindKnowledgeStateFunction`**: `bindPathMeasuredStages` with identity
witness maps and the same suffix stages on every path. -/
def bindMeasuredStages {p₁ p₂ : OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    {F₁ : (oracleVerifier s₁).KnowledgeStateFunction (W := fun _ _ => WitMid) relIn
      (fun _ _ => relMid)}
    {F₂ : (oracleVerifier s₂).KnowledgeStateFunction (W := fun _ _ => WitOut) relMid
      (fun _ _ => relOut)}
    (S₁ : MeasuredStages F₁ ω) (S₂ : MeasuredStages F₂ ω) (seamBound : ω)
    (hseam : OracleVerifier.AppendSeamAtMost (oracleAccepts s₁) S₁ (fun _ => S₂) seamBound) :
    MeasuredStages (bindKnowledgeStateFunction s₁ s₂ F₁ F₂) ω :=
  bindPathMeasuredStages (p₂ := fun _ => p₂) (Wmid := fun _ _ => WitMid) (W := fun _ _ => WitOut)
    (WitIn₂ := fun _ => WitMid) (W₂ := fun _ _ _ => WitOut) (relOut₁ := fun _ _ => relMid)
    (relOut₂ := fun _ _ _ => relOut) (relOut := fun _ _ => relOut) s₁ (fun _ => s₂)
    (fun _ _ w => w) (fun _ _ _ w => w) (fun _ _ _ h => h) (fun _ _ _ _ _ h => h) S₁ (fun _ => S₂)
    seamBound hseam

/-- **Stage bounds of the stages of `bind`**, as in `budgetAtMost_bindPathMeasuredStages`. -/
theorem budgetAtMost_bindMeasuredStages {p₁ p₂ : OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    {F₁ : (oracleVerifier s₁).KnowledgeStateFunction (W := fun _ _ => WitMid) relIn
      (fun _ _ => relMid)}
    {F₂ : (oracleVerifier s₂).KnowledgeStateFunction (W := fun _ _ => WitOut) relMid
      (fun _ _ => relOut)}
    {S₁ : MeasuredStages F₁ ω} {S₂ : MeasuredStages F₂ ω} {seamBound : ω}
    {hseam : OracleVerifier.AppendSeamAtMost (oracleAccepts s₁) S₁ (fun _ => S₂) seamBound}
    {rootBound₁ stepBound₁ leafBound₁ rootBound₂ stepBound₂ leafBound₂ stepBound : ω}
    (h₁ : S₁.BudgetAtMost rootBound₁ stepBound₁ leafBound₁)
    (h₂ : S₂.BudgetAtMost rootBound₂ stepBound₂ leafBound₂)
    (hstep₁ : seamBound + stepBound₁ ≤ stepBound) (hstep₂ : stepBound₂ ≤ stepBound) :
    (bindMeasuredStages s₁ s₂ S₁ S₂ seamBound hseam).BudgetAtMost (seamBound + rootBound₁)
      stepBound leafBound₂ :=
  budgetAtMost_bindPathMeasuredStages (p₂ := fun _ => p₂) (Wmid := fun _ _ => WitMid)
    (W := fun _ _ => WitOut)
    (WitIn₂ := fun _ => WitMid) (W₂ := fun _ _ _ => WitOut) (relOut₁ := fun _ _ => relMid)
    (relOut₂ := fun _ _ _ => relOut) (relOut := fun _ _ => relOut) s₁ (fun _ => s₂)
    (fun _ _ w => w) (fun _ _ _ w => w) (fun _ _ _ h => h) (fun _ _ _ _ _ h => h) h₁ (fun _ => h₂)
    hstep₁ hstep₂

/-- **The composed program along a fixed transcript `tr₁ ++ tr₂`** of
`bindKnowledgeStateFunction`: `bindPathProgramAlong` with identity witness maps and the same
suffix stages on every path. -/
def bindProgramAlong {p₁ p₂ : OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    {F₁ : (oracleVerifier s₁).KnowledgeStateFunction (W := fun _ _ => WitMid) relIn
      (fun _ _ => relMid)}
    {F₂ : (oracleVerifier s₂).KnowledgeStateFunction (W := fun _ _ => WitOut) relMid
      (fun _ _ => relOut)}
    (S₁ : MeasuredStages F₁ ω) (S₂ : MeasuredStages F₂ ω)
    (stmt : StmtIn × In.Data) (tr₁ : OracleTranscript p₁) (tr₂ : OracleTranscript p₂) :
    BudgetedProgram ((bindKnowledgeStateFunction s₁ s₂ F₁ F₂).extractAlong stmt
      (Generic.Transcript.append p₁ (fun _ => p₂) tr₁ tr₂)) ω :=
  bindPathProgramAlong (p₂ := fun _ => p₂) (Wmid := fun _ _ => WitMid) (W := fun _ _ => WitOut)
    (WitIn₂ := fun _ => WitMid) (W₂ := fun _ _ _ => WitOut) (relOut₁ := fun _ _ => relMid)
    (relOut₂ := fun _ _ _ => relOut) (relOut := fun _ _ => relOut) s₁ (fun _ => s₂)
    (fun _ _ w => w) (fun _ _ _ w => w) (fun _ _ _ h => h) (fun _ _ _ _ _ h => h) S₁ (fun _ => S₂)
    stmt tr₁ tr₂

/-- **The budget of `bindProgramAlong`** is the budget of `S₁` along `tr₁` plus the budget of
`S₂` along `tr₂` at the accepted claim. -/
theorem bindProgramAlong_budget {p₁ p₂ : OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    {F₁ : (oracleVerifier s₁).KnowledgeStateFunction (W := fun _ _ => WitMid) relIn
      (fun _ _ => relMid)}
    {F₂ : (oracleVerifier s₂).KnowledgeStateFunction (W := fun _ _ => WitOut) relMid
      (fun _ _ => relOut)}
    (S₁ : MeasuredStages F₁ ω) (S₂ : MeasuredStages F₂ ω)
    (stmt : StmtIn × In.Data) (tr₁ : OracleTranscript p₁) (tr₂ : OracleTranscript p₂) :
    (bindProgramAlong s₁ s₂ S₁ S₂ stmt tr₁ tr₂).budget =
      (S₁.programAlong stmt tr₁).budget +
        (S₂.programAlong ((oracleAccepts s₁).claim stmt tr₁) tr₂).budget :=
  bindPathProgramAlong_budget (p₂ := fun _ => p₂) (Wmid := fun _ _ => WitMid)
    (W := fun _ _ => WitOut) (WitIn₂ := fun _ => WitMid) (W₂ := fun _ _ _ => WitOut)
    (relOut₁ := fun _ _ => relMid) (relOut₂ := fun _ _ _ => relOut) (relOut := fun _ _ => relOut)
    s₁ (fun _ => s₂) (fun _ _ w => w) (fun _ _ _ w => w) (fun _ _ _ h => h)
    (fun _ _ _ _ _ h => h) S₁ (fun _ => S₂) stmt tr₁ tr₂

/-- With zero root and leaf budgets in the first stages and a zero root budget in the second, the
seam of `bind` is free: the composed stages have a zero root budget, the common step bound, and
the leaf bound of the second stages. -/
theorem budgetAtMost_bindMeasuredStages_zero {p₁ p₂ : OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    {F₁ : (oracleVerifier s₁).KnowledgeStateFunction (W := fun _ _ => WitMid) relIn
      (fun _ _ => relMid)}
    {F₂ : (oracleVerifier s₂).KnowledgeStateFunction (W := fun _ _ => WitOut) relMid
      (fun _ _ => relOut)}
    {S₁ : MeasuredStages F₁ ω} {S₂ : MeasuredStages F₂ ω}
    {hseam : OracleVerifier.AppendSeamAtMost (oracleAccepts s₁) S₁ (fun _ => S₂) 0}
    {stepBound leafBound : ω} (h₁ : S₁.BudgetAtMost 0 stepBound 0)
    (h₂ : S₂.BudgetAtMost 0 stepBound leafBound) :
    (bindMeasuredStages s₁ s₂ S₁ S₂ 0 hseam).BudgetAtMost 0 stepBound leafBound :=
  (budgetAtMost_bindMeasuredStages s₁ s₂ h₁ h₂ (zero_add stepBound).le le_rfl).mono
    (zero_add 0).le le_rfl le_rfl

omit [CanonicallyOrderedAdd ω] in
/-- With zero root and leaf budgets in the first stages and a zero root budget in the second, the
seam of `bind` costs nothing. -/
theorem appendSeamAtMost_zero {p₁ p₂ : OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    {F₁ : (oracleVerifier s₁).KnowledgeStateFunction (W := fun _ _ => WitMid) relIn
      (fun _ _ => relMid)}
    {F₂ : (oracleVerifier s₂).KnowledgeStateFunction (W := fun _ _ => WitOut) relMid
      (fun _ _ => relOut)}
    {S₁ : MeasuredStages F₁ ω} {S₂ : MeasuredStages F₂ ω}
    {stepBound₁ stepBound₂ leafBound₂ : ω} (h₁ : S₁.BudgetAtMost 0 stepBound₁ 0)
    (h₂ : S₂.BudgetAtMost 0 stepBound₂ leafBound₂) :
    OracleVerifier.AppendSeamAtMost (oracleAccepts s₁) S₁ (fun _ => S₂) 0 :=
  fun stmt pathPrefix history =>
    (OracleVerifier.AppendSeamAtMost.of_budgetAtMost (oracleAccepts s₁) h₁ (fun _ => h₂) stmt
      pathPrefix history).trans (zero_add 0).le

end bind

section repeatUp

variable {T : ℕ → Type} {B : ℕ → OracleBundle} {W : ℕ → Type} {p : ℕ → OracleProtocolSpec}
  {Out : OracleBundle} {R StmtOut : Type} {Wit : ℕ → Type} {WitOut : Type}
  {relOut : OracleVerifier.Output StmtOut Out → WitOut → Prop}
  {ω : Type} [AddCommMonoid ω] [PartialOrder ω] [IsOrderedAddMonoid ω] [CanonicallyOrderedAdd ω]

/-- **The stage programs of `repeatUpKnowledgeStateFunction`**, for round stages with zero root
and leaf budgets and tail stages with a zero root budget. They recurse as the state function does:
the stages of the last round and of the tail compose with `bindMeasuredStages` into the stages of
a new tail, at the free seam of `appendSeamAtMost_zero`. -/
def repeatUpMeasuredStages : (n : ℕ) → {q : OracleProtocolSpec} →
    (body : (i : Fin n) → T i →
      Choreo .oracle (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i)) →
    (tail : T n → Choreo .oracle (.base (B n)) Out (W n) R StmtOut q) →
    (rel : (i : ℕ) → T i × (B i).Data → Wit i → Prop) →
    {Fbody : ∀ i : Fin n, (oracleVerifier (body i)).KnowledgeStateFunction
      (W := fun _ _ => Wit (i + 1)) (rel i) (fun _ _ => rel (i + 1))} →
    {Ftail : (oracleVerifier tail).KnowledgeStateFunction (W := fun _ _ => WitOut) (rel n)
      (fun _ _ => relOut)} →
    (Sbody : ∀ i, MeasuredStages (Fbody i) ω) → (Stail : MeasuredStages Ftail ω) →
    {stepBound leafBound : ω} → (∀ i, (Sbody i).BudgetAtMost 0 stepBound 0) →
    Stail.BudgetAtMost 0 stepBound leafBound →
    MeasuredStages (repeatUpKnowledgeStateFunction n body tail rel Fbody Ftail) ω
  | 0, _, _, _, _, _, _, _, Stail, _, _, _, _ => Stail
  | n + 1, _, body, _, rel, _, _, Sbody, Stail, _, _, hbody, htail =>
    repeatUpMeasuredStages n (fun i => body i.castSucc) _ rel (fun i => Sbody i.castSucc)
      (bindMeasuredStages _ _ (Sbody (Fin.last n)) Stail 0
        (appendSeamAtMost_zero _ _ (hbody (Fin.last n)) htail))
      (fun i => hbody i.castSucc)
      (budgetAtMost_bindMeasuredStages_zero _ _ (hbody (Fin.last n)) htail)

/-- **Stage bounds of the stages of a loop.** With zero root and leaf budgets in the rounds and a
zero root budget in the tail, the loop has a zero root budget, the common step bound, and the leaf
bound of the tail. -/
theorem budgetAtMost_repeatUpMeasuredStages (n : ℕ) {q : OracleProtocolSpec}
    (body : (i : Fin n) → T i →
      Choreo .oracle (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i))
    (tail : T n → Choreo .oracle (.base (B n)) Out (W n) R StmtOut q)
    (rel : (i : ℕ) → T i × (B i).Data → Wit i → Prop)
    {Fbody : ∀ i : Fin n, (oracleVerifier (body i)).KnowledgeStateFunction
      (W := fun _ _ => Wit (i + 1)) (rel i) (fun _ _ => rel (i + 1))}
    {Ftail : (oracleVerifier tail).KnowledgeStateFunction (W := fun _ _ => WitOut) (rel n)
      (fun _ _ => relOut)}
    (Sbody : ∀ i, MeasuredStages (Fbody i) ω) (Stail : MeasuredStages Ftail ω)
    {stepBound leafBound : ω} (hbody : ∀ i, (Sbody i).BudgetAtMost 0 stepBound 0)
    (htail : Stail.BudgetAtMost 0 stepBound leafBound) :
    (repeatUpMeasuredStages n body tail rel Sbody Stail hbody htail).BudgetAtMost 0 stepBound
      leafBound := by
  induction n generalizing q with
  | zero => exact htail
  | succ n ih =>
    exact ih (fun i => body i.castSucc) _ (fun i => Sbody i.castSucc) _ (fun i => hbody i.castSucc)
      (budgetAtMost_bindMeasuredStages_zero _ _ (hbody (Fin.last n)) htail)

end repeatUp

section badEvents

variable {In Out : OracleBundle} {StmtIn P Q StmtOut Wit WitOut : Type} {p : OracleProtocolSpec}
  {ω : Type} [AddCommMonoid ω] [Preorder ω]

/-- **The stage programs of `badEventsKnowledgeStateFunction`**: `MeasuredStages.ofBadEvents`
with the leaf program `leafProgram`. The root map `some` and the identity step maps are free:
they wrap the witness and carry it back unchanged. -/
def badEventsMeasuredStages (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (relIn : StmtIn × In.Data → Wit → Prop)
    (relOut : OracleVerifier.Output StmtOut Out → WitOut → Prop)
    (bad : StmtIn × In.Data → BadEventTree oracleRoles p)
    (leaf : StmtIn × In.Data → OracleTranscript p → WitOut → Wit)
    (hterminal : ∀ x tr w,
      (∀ chk ∈ ((s x.1).eval x.2 tr).1, chk.holds = true) →
      relOut (((s x.1).eval x.2 tr).2.1, ((s x.1).eval x.2 tr).2.2) w →
      relIn x (leaf x tr w) ∨ (bad x).Occurs tr)
    (leafProgram : ∀ x tr, BudgetedProgram (leaf x tr) ω) :
    MeasuredStages (badEventsKnowledgeStateFunction s relIn relOut bad leaf hterminal) ω :=
  MeasuredStages.ofBadEvents relIn _ bad leaf _ leafProgram

/-- The bad-event stages of a script have zero root and step budgets, and a leaf bound if every
leaf program has one. -/
theorem budgetAtMost_badEventsMeasuredStages
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (relIn : StmtIn × In.Data → Wit → Prop)
    (relOut : OracleVerifier.Output StmtOut Out → WitOut → Prop)
    (bad : StmtIn × In.Data → BadEventTree oracleRoles p)
    (leaf : StmtIn × In.Data → OracleTranscript p → WitOut → Wit)
    (hterminal : ∀ x tr w,
      (∀ chk ∈ ((s x.1).eval x.2 tr).1, chk.holds = true) →
      relOut (((s x.1).eval x.2 tr).2.1, ((s x.1).eval x.2 tr).2.2) w →
      relIn x (leaf x tr w) ∨ (bad x).Occurs tr)
    (leafProgram : ∀ x tr, BudgetedProgram (leaf x tr) ω) {leafBound : ω}
    (hleaf : ∀ x tr, (leafProgram x tr).budget ≤ leafBound) :
    (badEventsMeasuredStages s relIn relOut bad leaf hterminal leafProgram).BudgetAtMost 0 0
      leafBound :=
  MeasuredStages.BudgetAtMost.ofBadEvents relIn _ bad leaf _ leafProgram hleaf

end badEvents

end Choreo

end Interactive
