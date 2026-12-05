/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Prototype.WitnessContext.Composition
public import ArkLib.Interactive.Prototype.WitnessContext.Examples.ExcludedIndices

/-! # A two-branch handover and the halving reduction with a tagged input -/

@[expose] public section

namespace Interactive.WitnessContext.Examples.Composition

open PFunctor FreeM Oracle OracleSpec OracleComp Interaction.TwoParty.Lens MeasureTheory
open scoped ENNReal

/-- The first prover announces a Boolean branch. -/
abbrev first : Protocol := .message Bool fun _ => .done

/-- Both branches finish with an empty suffix. -/
abbrev second (_ : Path first) : Protocol := .done

/-- The handover relates each Boolean claim to itself. -/
abbrev middle : IndexedRelation (Path first) (fun _ => Bool) :=
  ⟨fun _ => Bool, fun _ t w => t = w⟩

/-- Each branch uses the same relation on the suffix output. -/
abbrev final (_ : Path first) : IndexedRelation (Path Protocol.done) (fun _ => Bool) :=
  ⟨fun _ => Bool, fun _ t w => t = w⟩

/-- The prefix verifier accepts the public branch as its output statement. -/
def send : Reduction emptySpec first Bool (fun _ => Unit) (fun _ => Bool) (Handover middle) where
  prover b _ := pure ⟨b, pure ⟨b, b⟩⟩
  verifier := ⟨fun _ p _ => pure p.1⟩

/-- The suffix prover uses its input witness directly. -/
def receive (p : Path first) : Reduction emptySpec (second p) Bool (fun _ => Bool)
    (fun _ => Bool) (HonestOut (final p)) where
  prover b w := pure (some b, w)
  verifier := ⟨fun b _ _ => pure b⟩

/-- The world has no ambient queries. -/
def world : StatefulOracle unifSpec emptySpec.{0, 0} := .ofStateless ⟨fun q => q.elim⟩

/-- The composition has no challenges on either public branch. -/
def draw : QueryImpl (challengeSpec plainRoles (first.append second)) ProbComp :=
  ⟨fun ⟨node, h⟩ => match node with
    | .inl _ => nomatch h
    | .inr ⟨_, tail⟩ => nomatch tail⟩

/-- The two-branch reduction has the sum of the component completeness errors. -/
theorem twoBranch_complete {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : handoverCompleteness middle (fun _ _ => True) send
      (world.prod (.ofStateless ⟨prefixDraw plainRoles first second draw⟩)) ε₁)
    (h₂ : ∀ p state, Plain.completeness (middle.rel p) (final p) (receive p)
      (({ world with init := pure state }).prod
        (.ofStateless ⟨suffixDraw plainRoles first second draw p⟩)) ε₂) :
    appendCompleteness middle final (fun _ _ => True) send receive
      (world.prod (.ofStateless draw)) (ε₁ + ε₂) := by
  apply append_complete middle final _ send receive world draw _ h₁ h₂
  intro x w _
  rw [Reduction.appendBoundaryRun_eq_of_pure (W₂ := fun _ _ => Bool) send receive x w
    (fun p _ => ⟨some p.1, rfl⟩)]

open ExcludedIndices (firstProtocol firstVerifier secondVerifier suffix compatible noInputs)

/-- On supported prefix acceptance the appended materialized output equals the routed suffix
output at the same verdict. -/
theorem accepted_oracle_eq_routed (p : Path (firstProtocol.append suffix))
    (v : View (firstProtocol.append suffix) p)
    (d : (pathBundle noInputs (firstProtocol.append suffix) p).Data) (mid out : Bool)
    (h : some mid ∈ support (firstVerifier.decideWith () (Path.split firstProtocol suffix p).1
      (View.split firstProtocol suffix p v).1
      ((OracleVerifier.prefixRoute (inputOracles := noInputs) p).f d))) :
    ((out, ((firstVerifier.append secondVerifier compatible).outputMap () p v).f d) :
      OracleVerifier.Output (splitFamily (fun _ _ => Bool))
        (OracleVerifier.splitOutputs (fun _ _ => ExcludedIndices.exportFamily)) p) =
    (out, ((secondVerifier (Path.split firstProtocol suffix p).1).outputMap mid
      (Path.split firstProtocol suffix p).2 (View.split firstProtocol suffix p v).2).f
      ((OracleVerifier.suffixRoute firstVerifier () p v).f d)) :=
  congrArg (Prod.mk out) (compatible.agrees () p v d mid h)

/-- The number is twice the input witness. -/
def halfInput (n w : Nat) : Prop := 2 * w = n

/-- The reduction returns the initial number with the unit witness. -/
abbrev halfOutput : IndexedRelation (Path Protocol.done) (fun _ => Nat) :=
  ⟨fun _ => Unit, fun _ _ _ => True⟩

/-- The outer reduction retains the Boolean tag. -/
abbrev taggedOutput : IndexedRelation (Path Protocol.done) (fun _ => Nat × Bool) :=
  ⟨fun _ => Unit, fun _ _ _ => True⟩

/-- The halving prover doubles its witness and the verifier checks parity. -/
def halfReduction : Reduction emptySpec .done Nat (fun _ => Nat) (fun _ => Nat)
    (HonestOut halfOutput) where
  prover _ w := pure (some (2 * w), ())
  verifier := ⟨fun n _ _ => OptionT.mk (pure (if n % 2 = 0 then some n else none))⟩

/-- The tag lens adds the tag to the verifier's statement and the honest prover's claim. -/
def tagLens : ContextLens plainRoles Protocol.done (Nat × Bool) Nat (fun _ => Nat) (fun _ => Nat)
    (fun _ => Nat × Bool) (fun _ => Nat) (HonestOut taggedOutput) (HonestOut halfOutput) where
  stmt := ⟨Prod.fst, fun x _ t => (t, x.2)⟩
  wit := ⟨fun _ w => w, fun x _ _ o => (o.1.map fun t => (t, x.2), o.2)⟩

/-- The halving tag lens preserves the honest claim and unit witness. -/
theorem tagLens_complete : tagLens.IsComplete (Relation.ofRel (fun x => halfInput x.1))
    (Relation.ofRel halfInput) (fun _ w => w) (fun _ w => w) (honest taggedOutput)
    (honest halfOutput) halfReduction.verifier.Compatible where
  proj_complete _ w h := ⟨w, h, rfl⟩
  lift_complete x _ _ tr out t _ h := by
    have hc := (honest_some halfOutput tr out t).mp h
    exact (honest_some taggedOutput tr _ _).mpr ⟨by simp [tagLens, hc.1], trivial⟩

/-- The tag lift preserves the halving reduction's completeness error. -/
theorem halfReduction_lifted_complete
    (oracle : StatefulOracle unifSpec (emptySpec + challengeSpec plainRoles Protocol.done))
    (ε : ℝ≥0∞) (h : Plain.completeness halfInput halfOutput halfReduction oracle ε) :
    Plain.completeness (fun x => halfInput x.1) taggedOutput
      (halfReduction.liftContext tagLens) oracle ε :=
  lift_complete halfInput (fun x => halfInput x.1) halfOutput taggedOutput
    tagLens halfReduction oracle tagLens_complete h

/-- The extraction lens drops the tag and returns the same natural-number witness. -/
def tagExtraction : ExtractorLens plainRoles Protocol.done (Nat × Bool) Nat (fun _ => Nat × Bool)
    (fun _ => Nat) (fun _ => Nat) (fun _ => Nat) (fun _ => Submitted taggedOutput)
    (fun _ => Submitted halfOutput) :=
  ⟨tagLens.stmt, fun _ _ w => w, fun _ _ _ w => w⟩

/-- The tag extraction maps preserve relation validity in both directions. -/
theorem tagExtraction_valid : tagExtraction.IsKnowledgeSound (fun x => halfInput x.1) halfInput
    (fun _ tr t w => taggedOutput.rel tr.path t w) (fun _ tr t w => halfOutput.rel tr.path t w)
    halfReduction.verifier.Compatible :=
  ⟨fun _ _ _ _ h => h, fun _ _ _ _ _ _ => Or.inl trivial⟩

/-- The tag lift preserves the halving verifier's round-by-round knowledge error. -/
theorem halfReduction_lifted_rbr
    (impl : QueryImpl emptySpec (StateT Unit ProbComp))
    {draw : PrefixDraw plainRoles ProbComp Protocol.done} {ε : PrefixError plainRoles Protocol.done}
    (h : halfReduction.verifier.rbrKnowledgeSoundness impl halfInput
      (fun _ tr t w => halfOutput.rel tr.path t w) draw ε) :
    (halfReduction.verifier.liftContext tagLens.stmt).rbrKnowledgeSoundness impl
      (fun x => halfInput x.1) (fun _ tr t w => taggedOutput.rel tr.path t w) draw ε :=
  lift_rbr halfInput (fun x => halfInput x.1) halfOutput taggedOutput tagExtraction
    halfReduction.verifier impl tagExtraction_valid h

end Interactive.WitnessContext.Examples.Composition
