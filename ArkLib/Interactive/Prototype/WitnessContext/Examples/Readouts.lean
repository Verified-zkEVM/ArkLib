/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Prototype.WitnessContext.NonInteractive
public import ArkLib.Interactive.Prototype.WitnessContext.StateRestoration

/-! # Regressions for caller-selected output readouts -/

@[expose] public section

namespace Interactive.WitnessContext.Examples.Readouts

open PFunctor FreeM OracleComp OracleSpec Oracle MeasureTheory
open scoped ENNReal

/-- A single Boolean challenge. -/
abbrev coin : Protocol := .challenge Bool .done

/-- The empty ambient oracle. -/
def world : StatefulOracle unifSpec emptySpec.{0, 0} := .ofStateless ⟨fun q => q.elim⟩

/-- The verifier always accepts. -/
def accepts : Verifier emptySpec coin Unit (fun _ => Unit) where
  decide _ _ _ := pure ()

/-- Only the true witness satisfies the output relation. -/
def output : IndexedRelation (Path coin) (fun _ => Unit) :=
  ⟨fun _ => Bool, fun _ _ bit => bit = true⟩

/-- No input witness satisfies the input relation. -/
def input (_ _ : Unit) : Prop := False

instance : DecidableEq (ChallengeNode plainRoles coin) := by
  rintro ⟨(_ | ⟨_, tail⟩), _⟩ ⟨(_ | ⟨_, other⟩), _⟩
  · exact isTrue rfl
  · exact other.elim
  · exact tail.elim
  · exact tail.elim

instance (q : ChallengeNode plainRoles coin) :
    SampleableType (challengeSpec plainRoles coin q) :=
  match q with
  | ⟨.inl _, _⟩ => inferInstanceAs (SampleableType Bool)
  | ⟨.inr ⟨_, tail⟩, _⟩ => tail.elim

/-- The budget counts every query. -/
abbrev counts (_ : ℕ ⊕ (PEmpty ⊕ (Unit × ChallengeNode plainRoles coin))) := True

private abbrev Decoder := ∀ (_ : Unit) (p : Path coin), PlainView coin p →
  Unit → Bool → Option Bool

private def missing : Decoder := fun _ _ _ _ _ => none

private def xorRead : Decoder := fun _ _ view _ w => some (Bool.xor w view.val.1)

#check_failure srKnowledgeSoundnessWith output accepts world counts input missing 0 0
#check_failure srKnowledgeSoundnessWith output accepts world counts input xorRead 0 0

/-- Submit a bit on the unique public path. -/
def submit (bit : Bool) : SRProver emptySpec Unit coin (SRSubmitted output) :=
  pure ⟨(), ⟨(), ()⟩, bit⟩

example (b : Bool) : IsQueryBoundP (submit b) counts 0 := isQueryBoundP_pure ..

/-- This extractor always returns no witness. -/
def failExtract :
    SRExtractor emptySpec Unit coin (fun _ => Unit) (SRSubmitted output) :=
  .ofDeterministic fun _ _ _ => none

private abbrev Record := SROutcome emptySpec Unit coin (SRSubmitted output) (fun _ => Unit)
private abbrev Result := Record × Option Unit
private def observed (b c : Bool) : Record :=
  ⟨(), ⟨(), ()⟩, toPlainView coin ⟨c, ()⟩, b, some (), [], []⟩

/-- The extraction experiment for a fixed submission. -/
def game (b : Bool) :=
  (world.prod (.cached _)).experiment
    (srExtractionExperiment output accepts failExtract (submit b))

private theorem game_eq (b : Bool) :
    game b = (fun c => ((observed b c, none) : Result)) <$> ($ᵗ Bool : ProbComp Bool) := by
  apply congrArg (OracleComp.queryBind (spec := unifSpec) (α := Result) 1)
  funext answer
  change Fin 2 at answer
  fin_cases answer <;> rfl

/-- The knowledge soundness event has probability one for the true submission and zero for the
false submission. -/
theorem badMass_submit (b : Bool) :
    Pr{let ⟨outcome, extracted⟩ ← game b}[
        (∃ stmtOut, outcome.verdict = some stmtOut ∧
            output.rel outcome.path stmtOut outcome.proverOut) ∧
          ∀ w ∈ extracted, ¬ input outcome.stmt w] = if b then 1 else 0 := by
  rw [game_eq, prEvent_map]
  cases b
  · exact prEvent_eq_zero_of_forall_mem_support _ _ (fun c _ h => by
      simpa [observed, output] using h.1)
  · exact prEvent_eq_one_of_forall_mem_support _ _ (fun c _ => by
      simp [observed, output, input])

/-- The output relation accepts the unique unit pair. -/
def nargOutput : IndexedRelation Unit (fun _ => Unit) :=
  ⟨fun _ => Unit, fun _ _ _ => True⟩

private def narg : Interactive.NARG.Verifier emptySpec Bool Unit (fun _ => Unit) where
  decide _ _ _ := pure ()

/-- The outcome of the unit-proof verifier. -/
abbrev NargObs := Outcome plainRoles (Protocol.narg Unit) (fun _ => Unit) (fun _ => Unit)

private def byInput (x : Bool) (_ : NargObs) (_ : Unit) : Option Unit :=
  if x then some () else none

private def byVerdict (_ : Bool)
    (obs : Outcome plainRoles (Protocol.narg Unit) (fun _ => Bool) (fun _ => Unit))
    (_ : Unit) : Option Bool := if obs.2.1 then some obs.2.1 else none

private def boolOutput : IndexedRelation Unit (fun _ => Unit) :=
  ⟨fun _ => Bool, fun _ _ _ => True⟩

#check_failure NARG.knowledgeSoundnessWith (fun (_ : Bool) => input ()) world narg
  (fun _ => True) nargOutput 0 byInput 0
#check_failure NARG.knowledgeSoundnessWith (fun (_ : Bool) => input ()) world narg
  (fun _ => True) boolOutput 0 byVerdict 0

/-- Validity of the run output at a chosen input. -/
def validOn (_ : Bool) (obs : NargObs) : Prop := valid (NARG.atPath nargOutput) obs

/-- Identical run output fields have the same validity on both chosen inputs. -/
theorem validOn_false_iff_true (obs : NargObs) : validOn false obs ↔ validOn true obs := Iff.rfl

end Interactive.WitnessContext.Examples.Readouts
