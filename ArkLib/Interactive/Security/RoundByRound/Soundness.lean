/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.Prefix
public import ArkLib.Interactive.Security.Soundness

/-!
# Round-by-round soundness

Round-by-round soundness is a property of a verifier. A state function (`StateFunction`) assigns
a truth value to every prefix of a run. It is false at a false input, stays false across the
prover's moves, and rules out valid acceptance at a false leaf. At each receiver prefix where the
state is false, the challenge makes it true with probability at most that challenge node's error.

`rbrSoundness` states this for any signature lens. `Verifier.rbrSoundness` and
`OracleVerifier.rbrSoundness` take the verifier's valid acceptance (`Verifier.validAcceptance`) as
the leaf event. `Implications/RoundByRound.lean` proves that round-by-round soundness implies
soundness.
-/

@[expose] public section

universe uA vDraw

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle MeasureTheory
open scoped ENNReal

variable {P : PFunctor.{uA, 0}} (l : PFunctor.Lens P rolePoly0)

/-- A state predicate on every full prefix, with root, sender and leaf obligations. -/
structure StateFunction (s : FreeM P Unit) (S : Type)
    (admissible language : S → Prop) (accepts : S → Transcript l s → Prop) where
  toFun : ∀ {t}, (sp : Cursor.Spine s t) → PartialTranscriptAt l sp → S → Prop
  root : ∀ stmt, admissible stmt → toFun (.root s) ⟨⟩ stmt → language stmt
  send : ∀ {a next} (sp : Cursor.Spine s (.liftBind a next)) history stmt,
    owner l a = .sender → ¬ toFun sp history stmt → ∀ x,
      ¬ toFun (sp.comp (.down (l.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc l sp history x) stmt
  leaf : ∀ (sp : Cursor.Spine s (.pure ⟨⟩)) history stmt,
    ¬ toFun sp history stmt → ¬ accepts stmt (PartialTranscriptAt.complete l sp history)

/-- Worst-case-per-prefix round-by-round soundness; there is no adversary-model argument. -/
def rbrSoundness {P : PFunctor.{uA, 0}} (l : PFunctor.Lens P rolePoly)
    {S : Type} (s : FreeM P Unit)
    (admissible language : S → Prop) (accepts : S → Transcript l s → Prop)
    (draw : QueryImpl (challengeSpec l s) ProbComp) (ε : ChallengeNode l s → ℝ≥0∞) : Prop :=
  ∃ F : StateFunction l s S admissible language accepts,
    ∀ stmt, admissible stmt → ¬ language stmt →
    ∀ (a : P.A) (next : P.B a → FreeM P Unit)
      (sp : Cursor.Spine s (.liftBind a next)) (h : owner l a = .receiver)
      (history : PartialTranscriptAt l sp),
      letI : MeasurableSpace (Move l a) := ⊤
      𝒟[sampleAt l draw sp h] {x | ¬ F.toFun sp history stmt ∧
        F.toFun (sp.comp (.down (l.toFunB a x) (.root _)))
          (PartialTranscriptAt.snoc l sp history x) stmt} ≤ ε (spineChallenge l sp h)

/-- The plain verifier's default round-by-round soundness form. The output language is indexed
by the shape path and judged at the transcript's path. -/
abbrev Verifier.rbrSoundness {ι σ : Type} {S : Type} {ambient : OracleSpec ι} {s : Protocol}
    {T : Path s → Type} (V : Verifier ambient s S T)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (input : StatementProblem S) (output : PathProblem s T)
    (draw : QueryImpl (challengeSpec plainSig s) ProbComp)
    (ε : ChallengeNode plainSig s → ℝ≥0∞) : Prop :=
  Interactive.rbrSoundness plainSig s (input.admissible ()) (input.language ())
    (fun stmt tr => V.validAcceptance impl stmt tr
      (output.language tr.path)) draw ε

namespace OracleVerifier
variable {ι σ : Type} {S : Type} {ambient : OracleSpec ι} {s : OracleProtocol}
  {T : Path s → Type} {inputs : OracleBundle}
  {outputs : Path s → OracleBundle}

/-- Worst-case-per-prefix oracle soundness with the full input admissibility boundary. The
output language is indexed by the shape path and judged at the transcript's path. -/
abbrev rbrSoundness (V : OracleVerifier ambient s S T inputs outputs)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (input : StatementProblem (S × inputs.Data))
    (output : PathProblem s (OracleVerifier.Output T outputs))
    (draw : QueryImpl (challengeSpec oracleSig s) ProbComp)
    (ε : ChallengeNode oracleSig s → ℝ≥0∞) : Prop :=
  Interactive.rbrSoundness oracleSig s (input.admissible ()) (input.language ())
    (fun stmt tr => V.validAcceptance impl stmt tr
      (output.language tr.path)) draw ε

end OracleVerifier

end Interactive
