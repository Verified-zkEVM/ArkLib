/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Prototype.WitnessContext.Security
public import ArkLib.Interactive.Security.Composition.Completeness
public import ArkLib.Interactive.Security.Composition.RoundByRoundKnowledge
public import ArkLib.Interactive.LiftContext

/-! # Composition and context lifting with direct witnesses -/

@[expose] public section

namespace Interactive.WitnessContext

open PFunctor FreeM Interaction.TwoParty.Lens Oracle OracleComp MeasureTheory
open scoped ENNReal

section Append

variable {ι StmtIn WitIn : Type} {ambient : OracleSpec ι} {protocol₁ : Protocol}
  {protocol₂ : Path protocol₁ → Protocol} {StmtMid : Path protocol₁ → Type}
  {StmtOut : (path : Path protocol₁) → Path (protocol₂ path) → Type}
  (midRelation : IndexedRelation (Path protocol₁) StmtMid)
  (suffixRelation : ∀ path, IndexedRelation (Path (protocol₂ path)) (StmtOut path))

/-- The output relation of the appended protocol: split the path into its prefix and suffix
paths, and use the suffix relation at that prefix path. -/
def splitRelation :
    IndexedRelation (Path (protocol₁.append protocol₂)) (splitFamily StmtOut) :=
  ⟨fun path => (suffixRelation (Path.split protocol₁ protocol₂ path).1).Witness
      (Path.split protocol₁ protocol₂ path).2,
    fun path => (suffixRelation (Path.split protocol₁ protocol₂ path).1).rel
      (Path.split protocol₁ protocol₂ path).2⟩

/-- What the prefix prover hands to the suffix prover: an intermediate statement and a witness
for the intermediate relation. The witness type depends only on the prefix path. -/
abbrev Handover (transcript : Transcript plainRoles protocol₁) :=
  (_ : StmtMid transcript.path) × midRelation.Witness transcript.path

variable (inputRelation : StmtIn → WitIn → Prop)
  (R₁ : Reduction ambient protocol₁ StmtIn (fun _ => WitIn) StmtMid (Handover midRelation))
  (R₂ : ∀ path, Reduction ambient (protocol₂ path) (StmtMid path)
    (fun _ => midRelation.Witness path) (StmtOut path) (HonestOut (suffixRelation path)))
  (world : StatefulOracle unifSpec ambient)
  (draw : QueryImpl (challengeSpec plainRoles (protocol₁.append protocol₂)) ProbComp)

/-- Completeness of the prefix reduction: the verifier accepts the intermediate statement that the
prefix prover hands over, and the handed-over witness satisfies the intermediate relation. -/
def handoverCompleteness
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol₁))
    (ε : ℝ≥0∞) : Prop :=
  R₁.completeness oracle (Relation.ofRel inputRelation) midRelation.toFamily
    (fun _ handover => some handover.1) (fun outcome _ _ => some outcome.2.1.2)
    (fun _ wit => wit) ε

/-- Completeness of the appended reduction: on the suffix part of the transcript, the verifier
accepts the statement the suffix prover expects, and its witness satisfies the suffix relation. -/
def appendCompleteness (oracle : StatefulOracle unifSpec
    (ambient + challengeSpec plainRoles (protocol₁.append protocol₂))) (ε : ℝ≥0∞) : Prop :=
  let : MeasurableSpace (Outcome plainRoles (protocol₁.append protocol₂)
    (splitOut (fun path => HonestOut (suffixRelation path))) (splitFamily StmtOut)) := ⊤
  ∀ stmt wit, inputRelation stmt wit →
    1 - ε ≤ 𝒟[oracle.experiment ((Reduction.append (WitIn := fun _ : StmtIn => WitIn)
      (W₂ := fun path _ => midRelation.Witness path) R₁ R₂).runOutcome stmt wit)]
    {outcome | honest (suffixRelation (Transcript.split protocol₁ protocol₂ outcome.1).1.path)
      (suffixOutcome outcome)}

/-- Appending reductions adds their completeness errors, provided the two runs can be reordered
and every suffix reduction is complete from every ambient start state. -/
theorem append_complete {ε₁ ε₂ : ℝ≥0∞}
    (hreorder : ∀ stmt wit, inputRelation stmt wit →
      (world.prod (.ofStateless draw)).experiment
        ((Reduction.append (WitIn := fun _ : StmtIn => WitIn)
          (W₂ := fun path _ => midRelation.Witness path) R₁ R₂).runOutcome stmt wit) =ᵈ
        (world.prod (.ofStateless draw)).experiment
          (Reduction.appendBoundaryRun (WitIn := fun _ : StmtIn => WitIn)
            (W₂ := fun path _ => midRelation.Witness path) R₁ R₂ stmt wit))
    (h₁ : handoverCompleteness midRelation inputRelation R₁
      (world.prod (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂ draw⟩)) ε₁)
    (h₂ : ∀ path state, Plain.completeness (midRelation.rel path) (suffixRelation path) (R₂ path)
      (({ world with init := pure state }).prod
        (.ofStateless ⟨suffixDraw plainRoles protocol₁ protocol₂ draw path⟩)) ε₂) :
    appendCompleteness midRelation suffixRelation inputRelation R₁ R₂
      (world.prod (.ofStateless draw)) (ε₁ + ε₂) := by
  let readClaim : ∀ path transcript,
      HonestOut (roles := plainRoles) (suffixRelation path) transcript →
        Option (StmtOut path transcript.path) :=
    fun _ _ out => out.1
  let readWitness : ∀ path
      (outcome : Outcome plainRoles (protocol₂ path) (HonestOut (suffixRelation path))
        (StmtOut path)) stmtOut,
      outcome.2.2 = some stmtOut →
        Option (((suffixRelation path).toFamily outcome.1.path).Witness stmtOut) :=
    fun _ outcome _ _ => some outcome.2.1.2
  have h := Reduction.append_completeness (WitIn := fun _ : StmtIn => WitIn)
    (W₂ := fun path _ => midRelation.Witness path) R₁ R₂ world draw
    (Relation.ofRel inputRelation) midRelation.toFamily (fun path => (suffixRelation path).toFamily)
    (fun outcome _ _ => some outcome.2.1.2) readClaim readWitness (fun _ wit => wit)
    (fun _ _ wit => wit) hreorder (fun _ _ _ _ hwit _ => Option.some.inj hwit.symm) h₁
    (fun path state => (Plain.completeness_iff (midRelation.rel path) (suffixRelation path)
      (R₂ path) _ ε₂).mp (h₂ path state))
  intro stmt wit hrel
  refine (h stmt wit hrel).trans (measure_mono fun outcome houtcome => ?_)
  exact (honestJudgement_honest (suffixRelation _) _).mp
    ((splitJudgement_honest_iff (fun path => (suffixRelation path).toFamily) readClaim readWitness
      outcome).mp houtcome)

end Append

section Lift

variable {ι InnerStmtIn OuterStmtIn InnerWitIn OuterWitIn : Type} {ambient : OracleSpec ι}
  {protocol : Protocol} {InnerStmtOut OuterStmtOut : Path protocol → Type}
  (innerInputRelation : InnerStmtIn → InnerWitIn → Prop)
  (outerInputRelation : OuterStmtIn → OuterWitIn → Prop)
  (innerOutputRelation : IndexedRelation (Path protocol) InnerStmtOut)
  (outerOutputRelation : IndexedRelation (Path protocol) OuterStmtOut)

/-- Lifting a complete inner reduction along a context lens gives a complete outer reduction with
the same error, provided the lens satisfies its completeness law. -/
theorem lift_complete
    (lens : ContextLens plainRoles protocol OuterStmtIn InnerStmtIn (fun _ => OuterWitIn)
      (fun _ => InnerWitIn) OuterStmtOut InnerStmtOut (HonestOut outerOutputRelation)
      (HonestOut innerOutputRelation))
    (reduction : Reduction ambient protocol InnerStmtIn (fun _ => InnerWitIn) InnerStmtOut
      (HonestOut innerOutputRelation))
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    {ε : ℝ≥0∞}
    (hlens : lens.IsComplete (Relation.ofRel outerInputRelation)
      (Relation.ofRel innerInputRelation) (fun _ wit => wit) (fun _ wit => wit)
      (honest outerOutputRelation) (honest innerOutputRelation) reduction.verifier.Compatible)
    (h : Plain.completeness innerInputRelation innerOutputRelation reduction oracle ε) :
    Plain.completeness outerInputRelation outerOutputRelation (reduction.liftContext lens)
      oracle ε := by
  apply (Plain.completeness_iff outerInputRelation outerOutputRelation _ oracle ε).mpr
  apply Reduction.liftContext_completeness lens reduction oracle _
    ((Plain.completeness_iff ..).mp h)
  refine ⟨hlens.proj_complete, ?_⟩
  intro stmt wit hrel transcript out stmtOut hclaim hhonest
  apply (honestJudgement_honest outerOutputRelation _).mpr
  exact hlens.lift_complete stmt wit hrel transcript out stmtOut hclaim
    ((honestJudgement_honest innerOutputRelation _).mp hhonest)

/-- Lifting a round-by-round knowledge sound inner verifier along an extractor lens gives a round-
by-round knowledge sound outer verifier with the same round errors, provided the lens satisfies its
knowledge law. -/
theorem lift_rbr {σ : Type} [Nonempty σ]
    (lens : ExtractorLens plainRoles protocol OuterStmtIn InnerStmtIn OuterStmtOut InnerStmtOut
      (fun _ => OuterWitIn) (fun _ => InnerWitIn) (fun _ => Submitted outerOutputRelation)
      (fun _ => Submitted innerOutputRelation))
    [Nonempty InnerWitIn]
    (V : Verifier ambient protocol InnerStmtIn InnerStmtOut)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    {draw : PrefixDraw plainRoles ProbComp protocol} {roundError : PrefixError plainRoles protocol}
    (hlens : lens.IsKnowledgeSound outerInputRelation innerInputRelation
      (fun _ transcript stmtOut wit => outerOutputRelation.rel transcript.path stmtOut wit)
      (fun _ transcript stmtOut wit => innerOutputRelation.rel transcript.path stmtOut wit)
      V.Compatible)
    (h : V.rbrKnowledgeSoundness impl innerInputRelation
      (fun _ transcript stmtOut wit => innerOutputRelation.rel transcript.path stmtOut wit)
      draw roundError) :
    (V.liftContext lens.stmt).rbrKnowledgeSoundness impl outerInputRelation
      (fun _ transcript stmtOut wit => outerOutputRelation.rel transcript.path stmtOut wit)
      draw roundError :=
  Verifier.liftContext_rbrKnowledgeSoundness lens V impl hlens h

end Lift
end Interactive.WitnessContext
