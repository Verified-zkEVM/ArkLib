/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.KnowledgeOfSoundness

/-!
# Round-by-round soundness from knowledge soundness with unit witnesses

`rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing` turns round-by-round soundness into round-by-round
knowledge soundness with witnesses of type `Unit`. This file proves the converse. A transformation
of protocols can then transfer both notions with one proof: it transfers knowledge soundness, and
soundness follows through the unit witnesses. The insertion of prover messages
(`ArkLib.Interactive.Security.RoundByRound.Insert`) uses it this way.

## Main statements

* `rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_unit`: round-by-round knowledge soundness with
  input and output witnesses of type `Unit` gives round-by-round soundness with the same challenge
  draws and errors.
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

/-- For any role assignment, round-by-round knowledge soundness with unit input and output
witnesses implies round-by-round soundness with the same draw and errors. The soundness state
holds at a prefix if some witness satisfies the knowledge state there. This is the converse of
`rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing`. -/
theorem rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_unit
    {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} {p : FreeM P Unit}
    {StmtIn : Type} {L : Set StmtIn} {A : StmtIn → Generic.Transcript roles p → Prop}
    {draw : QueryImpl (challengeSpec roles p) ProbComp}
    {ε : ChallengeNode roles p → ℝ≥0∞}
    (h : rbrKnowledgeSoundnessUsing roles p (WitIn := fun _ => Unit)
      (W := fun _ _ => Unit) (fun s _ => s ∈ L) (fun s t _ => A s t) draw ε) :
    rbrSoundnessUsing roles p L A draw ε := by
  obtain ⟨F, bound⟩ := h
  refine ⟨{ toFun := fun q hist s => ∃ w, F.toFun s q hist w
            emptyTranscript := ?_
            proverMove := ?_
            fullTranscript := ?_ }, ?_⟩
  · rintro s ⟨w, hw⟩
    exact (F.emptyTranscript s w hw).choose_spec.2
  · rintro a k q hist s hs hn x ⟨w, hw⟩
    exact hn ⟨_, F.proverMove q hist s hs x w hw⟩
  · intro q hist s hn ha
    exact hn ⟨_, F.fullTranscript q hist s () ha⟩
  · intro s _ a k q hr hist
    refine le_trans (prEvent_mono _ _ _ ?_) (bound s a k q hr hist)
    rintro c ⟨hn, w, hw⟩
    exact ⟨w, fun hg => hn ⟨_, hg⟩, hw⟩

end Interactive
