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

/-! # Composition and context lenses for direct witnesses -/

@[expose] public section

namespace Interactive.WitnessContext

open PFunctor FreeM Interaction.TwoParty.Lens Oracle OracleComp MeasureTheory
open scoped ENNReal

section Append

variable {ι X A : Type} {ambient : OracleSpec ι} {s₁ : Protocol} {s₂ : Path s₁ → Protocol}
  {M : Path s₁ → Type} {U : (p : Path s₁) → Path (s₂ p) → Type}
  (mid : CtxRelation (Path s₁) M) (out : ∀ p, CtxRelation (Path (s₂ p)) (U p))

/-- The appended relation uses the suffix relation at the two split paths. -/
def splitRelation : CtxRelation (Path (s₁.append s₂)) (splitFamily U) :=
  ⟨fun p => (out (Path.split s₁ s₂ p).1).Witness (Path.split s₁ s₂ p).2,
    fun p => (out (Path.split s₁ s₂ p).1).rel (Path.split s₁ s₂ p).2⟩

/-- The prefix prover hands a total claim and its witness to the suffix prover. -/
abbrev Handover (tr : Transcript plainRoles s₁) := (_ : M tr.path) × mid.Witness tr.path

variable (rin : X → A → Prop)
  (R₁ : Reduction ambient s₁ X (fun _ => A) M (Handover mid))
  (R₂ : ∀ p, Reduction ambient (s₂ p) (M p) (fun _ => mid.Witness p) (U p) (HonestOut (out p)))
  (world : StatefulOracle unifSpec ambient)
  (draw : QueryImpl (challengeSpec plainRoles (s₁.append s₂)) ProbComp)

/-- The prefix completeness event checks agreement on the handed-over claim and witness. -/
def handoverCompleteness (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles s₁))
    (ε : ℝ≥0∞) : Prop :=
  R₁.completeness oracle (Relation.ofRel rin) mid.toFamily
    (fun _ o => some o.1) (fun obs _ _ => some obs.2.1.2) (fun _ w => w) ε

/-- Completeness of the append checks the suffix claim and witness at its split transcript. -/
def appendCompleteness (oracle : StatefulOracle unifSpec
    (ambient + challengeSpec plainRoles (s₁.append s₂))) (ε : ℝ≥0∞) : Prop :=
  let : MeasurableSpace (Outcome plainRoles (s₁.append s₂)
    (splitOut (fun p => HonestOut (out p))) (splitFamily U)) := ⊤
  ∀ x w, rin x w → 1 - ε ≤ 𝒟[oracle.experiment ((Reduction.append (WitIn := fun _ : X => A)
      (W₂ := fun p _ => mid.Witness p) R₁ R₂).runOutcome x w)]
    {obs | honest (out (Transcript.split s₁ s₂ obs.1).1.path) (suffixOutcome obs)}

/-- Appending adds the stage errors when the runs can be reordered and every suffix is complete
from every ambient start state. -/
theorem append_complete {ε₁ ε₂ : ℝ≥0∞}
    (hreorder : ∀ x w, rin x w →
      (world.prod (.ofStateless draw)).experiment ((Reduction.append (WitIn := fun _ : X => A)
      (W₂ := fun p _ => mid.Witness p) R₁ R₂).runOutcome x w) =ᵈ
        (world.prod (.ofStateless draw)).experiment
          (Reduction.appendBoundaryRun (WitIn := fun _ : X => A)
            (W₂ := fun p _ => mid.Witness p) R₁ R₂ x w))
    (h₁ : handoverCompleteness mid rin R₁
      (world.prod (.ofStateless ⟨prefixDraw plainRoles s₁ s₂ draw⟩)) ε₁)
    (h₂ : ∀ p state, Plain.completeness (mid.rel p) (out p) (R₂ p)
      (({ world with init := pure state }).prod
        (.ofStateless ⟨suffixDraw plainRoles s₁ s₂ draw p⟩)) ε₂) :
    appendCompleteness mid out rin R₁ R₂ (world.prod (.ofStateless draw)) (ε₁ + ε₂) := by
  let readClaim : ∀ p tr, HonestOut (roles := plainRoles) (out p) tr → Option (U p tr.path) :=
    fun _ _ o => o.1
  let readWitness : ∀ p (obs : Outcome plainRoles (s₂ p) (HonestOut (out p)) (U p)) t,
      obs.2.2 = some t → Option (((out p).toFamily obs.1.path).Witness t) :=
    fun _ obs _ _ => some obs.2.1.2
  have h := Reduction.append_completeness (WitIn := fun _ : X => A)
    (W₂ := fun p _ => mid.Witness p) R₁ R₂ world draw (Relation.ofRel rin) mid.toFamily
    (fun p => (out p).toFamily) (fun obs _ _ => some obs.2.1.2) readClaim readWitness
    (fun _ w => w) (fun _ _ w => w) hreorder (fun _ _ _ _ hw _ => Option.some.inj hw.symm)
    h₁ (fun p st => (Plain.completeness_iff (mid.rel p) (out p) (R₂ p) _ ε₂).mp (h₂ p st))
  intro x w hin
  refine (h x w hin).trans (measure_mono fun obs hobs => ?_)
  exact (honestJudgement_honest (out _) _).mp
    ((splitJudgement_honest_iff (fun p => (out p).toFamily) readClaim readWitness obs).mp hobs)

end Append

section Lift

variable {ι X Y A B : Type} {ambient : OracleSpec ι} {s : Protocol}
  {T : Path s → Type} {U : Path s → Type}
  (rin : X → A → Prop) (rout : Y → B → Prop)
  (I : CtxRelation (Path s) T) (O : CtxRelation (Path s) U)

/-- The honest lift preserves completeness under the context lens law. -/
theorem lift_complete
    (lens : ContextLens plainRoles s Y X (fun _ => B) (fun _ => A) U T
      (HonestOut O) (HonestOut I))
    (R : Reduction ambient s X (fun _ => A) T (HonestOut I))
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles s))
    {ε : ℝ≥0∞}
    (hlens : lens.IsComplete (Relation.ofRel rout) (Relation.ofRel rin)
      (fun _ w => w) (fun _ w => w) (honest O) (honest I) R.verifier.Compatible)
    (h : Plain.completeness rin I R oracle ε) :
    Plain.completeness rout O (R.liftContext lens) oracle ε := by
  apply (Plain.completeness_iff rout O _ oracle ε).mpr
  apply Reduction.liftContext_completeness lens R oracle _ ((Plain.completeness_iff ..).mp h)
  refine ⟨hlens.proj_complete, ?_⟩
  intro x w hr tr o t hc ht
  apply (honestJudgement_honest O _).mpr
  exact hlens.lift_complete x w hr tr o t hc ((honestJudgement_honest I _).mp ht)

/-- The extractor lens lifts round-by-round knowledge soundness at the same error. -/
theorem lift_rbr {σ : Type} [Nonempty σ]
    (lens : ExtractorLens plainRoles s Y X U T (fun _ => B) (fun _ => A)
      (fun _ => Submitted O) (fun _ => Submitted I))
    [Nonempty A]
    (V : Verifier ambient s X T) (impl : QueryImpl ambient (StateT σ ProbComp))
    {draw : PrefixDraw plainRoles ProbComp s} {ε : PrefixError plainRoles s}
    (hlens : lens.IsKnowledgeSound rout rin
      (fun _ tr t w => O.rel tr.path t w) (fun _ tr t w => I.rel tr.path t w) V.Compatible)
    (h : V.rbrKnowledgeSoundness impl rin (fun _ tr t w => I.rel tr.path t w) draw ε) :
    (V.liftContext lens.stmt).rbrKnowledgeSoundness impl rout
      (fun _ tr t w => O.rel tr.path t w) draw ε :=
  Verifier.liftContext_rbrKnowledgeSoundness lens V impl hlens h

end Lift
end Interactive.WitnessContext
