/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.KnowledgeOfSoundness

/-!
# Round-by-round soundness from knowledge soundness with unit output witnesses

`rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing` turns round-by-round soundness into round-by-round
knowledge soundness with witnesses of type `Unit`. This file proves the converse for any input
witness type: round-by-round knowledge soundness with unit output witnesses gives round-by-round
soundness for the inputs that have a witness. When input witnesses are also `Unit`, a
transformation of protocols can transfer both notions with one proof: it transfers knowledge
soundness, and soundness follows through the unit witnesses. The insertion of prover messages
(`ArkLib.Interactive.Security.RoundByRound.Insert`) uses it this way.

## Main statements

* `rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_unitOutput`: round-by-round knowledge soundness
  with unit output witnesses and any input witness type gives round-by-round soundness for the
  inputs that have a witness, with the same challenge draws and errors.
* `rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_unit`: the specialization to unit input
  witnesses.
* `OracleVerifier.rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_unitOutput`: the same for an
  oracle verifier, from `inputRelation` and `outputLanguage.unitRelation` to
  `inputRelation.language` and `outputLanguage`.
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

/-- For any role assignment, round-by-round knowledge soundness with unit output witnesses implies
round-by-round soundness for the inputs that have a witness, with the same draw and errors. The
soundness state holds at a prefix if some input witness satisfies the knowledge state there. -/
theorem rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_unitOutput
    {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} {p : FreeM P Unit}
    {StmtIn : Type} {WitIn : StmtIn → Type} {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {A : StmtIn → Generic.Transcript roles p → Prop}
    {draw : QueryImpl (challengeSpec roles p) ProbComp}
    {ε : ChallengeNode roles p → ℝ≥0∞}
    (h : rbrKnowledgeSoundnessUsing roles p (W := fun _ _ => Unit) (relIn := relIn)
      (validOutput := fun s t _ => A s t) draw ε) :
    rbrSoundnessUsing roles p {s | ∃ w, relIn s w} A draw ε := by
  obtain ⟨F, bound⟩ := h
  refine ⟨{ toFun := fun q hist s => ∃ w, F.toFun s q hist w
            emptyTranscript := ?_
            proverMove := ?_
            fullTranscript := ?_ }, ?_⟩
  · rintro s ⟨w, hw⟩
    exact ⟨_, (F.emptyTranscript s w hw).choose_spec.2⟩
  · rintro a k q hist s hs hn x ⟨w, hw⟩
    exact hn ⟨_, F.proverMove q hist s hs x w hw⟩
  · intro q hist s hn ha
    exact hn ⟨_, F.fullTranscript q hist s () ha⟩
  · intro s _ a k q hr hist
    refine le_trans (prEvent_mono _ _ _ ?_) (bound s a k q hr hist)
    rintro c ⟨hn, w, hw⟩
    exact ⟨w, fun hg => hn ⟨_, hg⟩, hw⟩

/-- For any role assignment, round-by-round knowledge soundness with unit input and output
witnesses implies round-by-round soundness with the same draw and errors. The soundness state
holds at a prefix if some witness satisfies the knowledge state there. This is the converse of
`rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing`. -/
theorem rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_unit
    {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} {p : FreeM P Unit}
    {StmtIn : Type} {L : Set StmtIn} {A : StmtIn → Generic.Transcript roles p → Prop}
    {draw : QueryImpl (challengeSpec roles p) ProbComp}
    {ε : ChallengeNode roles p → ℝ≥0∞}
    (h : rbrKnowledgeSoundnessUsing roles p (WitIn := fun _ => Unit) (W := fun _ _ => Unit)
      (relIn := fun s _ => s ∈ L) (validOutput := fun s t _ => A s t) draw ε) :
    rbrSoundnessUsing roles p L A draw ε := by
  simpa using rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_unitOutput h

/-- Round-by-round soundness of an oracle verifier from its round-by-round knowledge soundness,
when the output witness is `Unit`. The input language is `inputRelation.language`, the set of
inputs that have a witness. -/
theorem OracleVerifier.rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_unitOutput
    {StmtIn StmtOut WitIn : Type} {protocol : OracleProtocolSpec}
    {inputOracles outputOracles : OracleBundle}
    {V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles}
    {inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn)}
    {outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)}
    {draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp}
    {ε : ChallengeNode oracleRoles protocol → ℝ≥0∞}
    (h : V.rbrKnowledgeSoundnessUsing draw inputRelation outputLanguage.unitRelation ε) :
    V.rbrSoundnessUsing draw inputRelation.language outputLanguage ε := by
  rw [OracleVerifier.rbrSoundnessUsing_iff]
  rw [OracleVerifier.rbrKnowledgeSoundnessUsing_iff] at h
  have hL : inputRelation.language = {stmt | ∃ w, (stmt, w) ∈ inputRelation} := by
    ext stmt
    exact Set.mem_language_iff inputRelation stmt
  rw [hL]
  exact Interactive.rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_unitOutput
    (relIn := fun stmt w => (stmt, w) ∈ inputRelation)
    (A := fun stmt tr => V.validAcceptance stmt tr outputLanguage) h

end Interactive
