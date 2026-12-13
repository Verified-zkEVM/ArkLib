/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.Extraction
public import ArkLib.Interactive.Security.RoundByRound.Soundness

/-!
# Round-by-round knowledge soundness from round-by-round soundness, for witness `Unit`

Some relations have no private witness: the statement alone decides whether it holds. Examples
are the claims of Sum-check and the claims of a protocol after the prover has sent its witness as
an oracle, where the witness is part of the oracle data. Such a relation is a language `L`, read
as the relation with witness `Unit` that holds at `(stmt, ())` exactly when `stmt ∈ L`.

For these relations, round-by-round knowledge soundness follows from round-by-round soundness with
the same draw and the same errors. The extractor returns `()`. The constant extractor is not the
whole proof: round-by-round soundness bounds the challenges only for inputs outside `L`, while
knowledge soundness bounds them for every input. The knowledge state at a partial transcript is
"the input is in `L`, or the soundness state function holds there", with `Unit` witnesses. For an
input in `L` this state is always true, and no challenge is bad. For an input outside `L` it is
the soundness state, and the soundness bound applies.

## Main definitions

* `StateFunction.toKnowledgeStateFunction`: the knowledge state function with `Unit` witnesses
  and the state "`stmt ∈ language`, or `F` holds", built from a state function `F`.

## Main statements

* `StateFunction.locallyBoundedOfNodes_toKnowledgeStateFunction`: if a state function `F` has the
  bound of round-by-round soundness, then `F.toKnowledgeStateFunction` is locally bounded with the
  same draw and errors. A composition that names its knowledge state function uses this form.
* `StateFunction.extractAlong_toKnowledgeStateFunction`: backward extraction with
  `F.toKnowledgeStateFunction` returns `some ()` along every transcript.
* `rbrKnowledgeSoundnessOfNodes_of_rbrSoundness`: for any role assignment, round-by-round
  soundness gives round-by-round knowledge soundness for the relations with witness `Unit` given
  by the languages.
* `OracleVerifier.rbrKnowledgeSoundnessOfNodes_of_rbrSoundness`: the same for an oracle verifier.
  The input relation is `fun stmt _ => stmt ∈ inputLanguage`, and the output relation is
  `fun _ _ out _ => out ∈ outputLanguage`.
* `Verifier.rbrKnowledgeSoundnessOfNodes_of_rbrSoundness`: the same for a plain verifier.
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

namespace StateFunction

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} {protocol : FreeM P Unit}
  {StmtIn : Type} {language : Set StmtIn}
  {accepts : StmtIn → Generic.Transcript roles protocol → Prop}

/-- **The knowledge state function of a soundness state function**, for witness `Unit`. Every
witness type is `Unit` and every extraction map returns `()`. The state of `stmt` at a partial
transcript is `stmt ∈ language ∨ F` there. The input relation is membership in `language`, and a
valid output is one that `accepts` takes. -/
def toKnowledgeStateFunction (F : StateFunction roles protocol StmtIn language accepts) :
    KnowledgeStateFunction roles protocol StmtIn (fun _ _ => Unit) (fun _ => Unit)
      (fun stmt _ => stmt ∈ language) (fun stmt tr _ => accepts stmt tr) where
  Witness _ _ _ _ := Unit
  toFun stmt _ pathPrefix history _ := stmt ∈ language ∨ F.toFun pathPrefix history stmt
  extractRoot _ _ := some ()
  extractStep _ _ _ _ _ _ _ := ()
  extractLeaf _ _ _ _ := ()
  emptyTranscript stmt _ h := ⟨(), rfl, h.elim id (F.emptyTranscript stmt)⟩
  proverMove pathPrefix history stmt hsender x _ h :=
    h.imp_right fun hafter => Classical.byContradiction fun hbefore =>
      F.proverMove pathPrefix history stmt hsender hbefore x hafter
  fullTranscript pathPrefix history stmt _ hacc :=
    Or.inr (Classical.byContradiction fun hfalse =>
      F.fullTranscript pathPrefix history stmt hfalse hacc)

/-- **The local bound of `toKnowledgeStateFunction`.** Suppose that the state function `F` has
the bound of round-by-round soundness: for every input outside `language`, every challenge turns a
false state into a true one with probability at most its error. Then `F.toKnowledgeStateFunction`
is locally bounded with the same draw and errors, for every input. For an input in `language` the
knowledge state is always true, and no challenge is bad. -/
theorem locallyBoundedOfNodes_toKnowledgeStateFunction
    {draw : QueryImpl (challengeSpec roles protocol) ProbComp}
    {ε : ChallengeNode roles protocol → ℝ≥0∞}
    (F : StateFunction roles protocol StmtIn language accepts)
    (hF : ∀ stmt ∉ language, ∀ (a : P.A) (next : P.B a → FreeM P Unit)
      (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (h : owner roles a = .receiver)
      (history : PartialTranscriptAt roles pathPrefix),
      Pr{let challenge ← sampleAt roles draw pathPrefix h}[¬F.toFun pathPrefix history stmt ∧
        F.toFun (pathPrefix.comp (.down (roles.toFunB a challenge) (.root _)))
          (PartialTranscriptAt.snoc roles pathPrefix history challenge) stmt] ≤
        ε (spineChallenge roles pathPrefix h)) :
    F.toKnowledgeStateFunction.LocallyBoundedOfNodes draw ε := by
  intro stmt a next pathPrefix hr history
  by_cases hL : stmt ∈ language
  · exact le_of_eq_of_le
      (prEvent_eq_zero_of_forall_not _ _ fun _ ⟨_, hbad, _⟩ => hbad (Or.inl hL)) zero_le
  · refine le_trans (prEvent_mono _ _ _ ?_) (hF stmt hL a next pathPrefix hr history)
    rintro challenge ⟨_, hbad, hgood⟩
    exact ⟨fun hbefore => hbad (Or.inr hbefore), hgood.resolve_left hL⟩

/-- **Extraction along a transcript returns `()`.** Backward extraction applies the root extractor
to the result of the backward fold (`KnowledgeStateFunction.extractAlong`). The root extractor of
`F.toKnowledgeStateFunction` returns `some ()` whatever that result is. The straight-line
extractor built from `F.toKnowledgeStateFunction` and an output decoder therefore returns `()`
whenever the decoder succeeds, and `none` when it fails
(`KnowledgeStateFunction.oracleStraightLineExtractor`). -/
@[simp]
theorem extractAlong_toKnowledgeStateFunction
    (F : StateFunction roles protocol StmtIn language accepts) (stmt : StmtIn)
    (tr : Generic.Transcript roles protocol) (w : Unit) :
    F.toKnowledgeStateFunction.extractAlong stmt tr w = some () :=
  rfl

end StateFunction

section generic

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} {protocol : FreeM P Unit}
  {StmtIn : Type} {language : Set StmtIn}
  {accepts : StmtIn → Generic.Transcript roles protocol → Prop}

/-- **Round-by-round knowledge soundness from round-by-round soundness, for witness `Unit`.** If
the protocol is round-by-round sound from `language` to the leaf event `accepts`, it is
round-by-round knowledge sound with the same draw and errors. The input relation holds at
`(stmt, ())` when `stmt ∈ language`, and a valid output is one that `accepts` takes. The extractor
returns `()`. -/
theorem rbrKnowledgeSoundnessOfNodes_of_rbrSoundness
    {draw : QueryImpl (challengeSpec roles protocol) ProbComp}
    {ε : ChallengeNode roles protocol → ℝ≥0∞}
    (h : rbrSoundness roles protocol language accepts draw ε) :
    rbrKnowledgeSoundnessOfNodes roles protocol (WitIn := fun _ => Unit) (W := fun _ _ => Unit)
      (fun stmt _ => stmt ∈ language) (fun stmt tr _ => accepts stmt tr) draw ε := by
  obtain ⟨F, hF⟩ := h
  exact ⟨F.toKnowledgeStateFunction, F.locallyBoundedOfNodes_toKnowledgeStateFunction hF⟩

end generic

/-- **Round-by-round knowledge soundness of an oracle verifier from its round-by-round soundness,
for witness `Unit`.** If `V` is round-by-round sound from `inputLanguage` to `outputLanguage`, it
is round-by-round knowledge sound with the same draw and errors. The input relation holds at
`(stmt, ())` when `stmt ∈ inputLanguage`. The output relation holds at `(out, ())` when
`out ∈ outputLanguage`. The extractor returns `()`. -/
theorem OracleVerifier.rbrKnowledgeSoundnessOfNodes_of_rbrSoundness {StmtIn StmtOut : Type}
    {protocol : OracleProtocolSpec} {inputOracles outputOracles : OracleBundle}
    {V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles}
    {inputLanguage : Set (StmtIn × inputOracles.Data)}
    {outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)}
    {draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp}
    {ε : ChallengeNode oracleRoles protocol → ℝ≥0∞}
    (h : V.rbrSoundness inputLanguage outputLanguage draw ε) :
    V.rbrKnowledgeSoundnessOfNodes (WitIn := fun _ => Unit) (W := fun _ _ => Unit)
      (fun stmt _ => stmt ∈ inputLanguage) (fun _ _ out _ => out ∈ outputLanguage) draw ε := by
  rw [OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_nodes]
  exact Interactive.rbrKnowledgeSoundnessOfNodes_of_rbrSoundness ((V.rbrSoundness_iff ..).mp h)

/-- **Round-by-round knowledge soundness of a plain verifier from its round-by-round soundness,
for witness `Unit`.** If `V` is round-by-round sound from `inputLanguage` to `outputLanguage`, it
is round-by-round knowledge sound with the same draw and errors, for the input relation
`fun stmt _ => stmt ∈ inputLanguage` and the output relation
`fun _ _ out _ => out ∈ outputLanguage`. The extractor returns `()`. -/
theorem Verifier.rbrKnowledgeSoundnessOfNodes_of_rbrSoundness {ι σ : Type} [Nonempty σ]
    {StmtIn StmtOut : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
    {V : Verifier ambient protocol StmtIn StmtOut} {impl : QueryImpl ambient (StateT σ ProbComp)}
    {inputLanguage : Set StmtIn} {outputLanguage : Set StmtOut}
    {draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp}
    {ε : ChallengeNode plainRoles protocol → ℝ≥0∞}
    (h : V.rbrSoundness impl inputLanguage outputLanguage draw ε) :
    V.rbrKnowledgeSoundnessOfNodes impl (WitIn := fun _ => Unit) (W := fun _ _ => Unit)
      (fun stmt _ => stmt ∈ inputLanguage) (fun _ _ out _ => out ∈ outputLanguage) draw ε :=
  Interactive.rbrKnowledgeSoundnessOfNodes_of_rbrSoundness h

end Interactive
