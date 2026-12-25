/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Interactive.Security.Implications.KnowledgeSoundness
public import ArkLib.Interactive.Security.Implications.RoundByRound

/-!
# Oracle verifiers with trivial output witnesses

An oracle proof has no output witness: the verifier accepts or rejects. This file specializes
round-by-round knowledge soundness to that case, where the output witness has type `Unit` and the
output relation is `True`.

## Main statements

* `Interactive.rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_unitOutput`: for any role
  assignment, round-by-round knowledge soundness with unit output witnesses gives round-by-round
  soundness for the inputs that have a witness, with the same draw and errors.
* `Interactive.OracleVerifier.nonAdaptiveSoundness_of_rbrKnowledgeSoundnessUsing_trueUnit`:
  non-adaptive soundness of an oracle verifier, from round-by-round knowledge soundness.
* `Interactive.OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing_trueUnit`:
  non-adaptive knowledge soundness of an oracle verifier, with the extractor that reads
  a single accepted transcript.
* `Interactive.OracleVerifier.nonAdaptiveSoundness_of_rbrKnowledgeSoundness_trueUnit` and
  `Interactive.OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness_trueUnit`:
  uniform-draw specializations of the two corollaries above.

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

/-- For any role assignment, round-by-round knowledge soundness with unit output witnesses implies
round-by-round soundness of the inputs that have a witness. The soundness state holds at a prefix
if some input witness satisfies the knowledge state there. -/
theorem rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_unitOutput
    {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} {p : FreeM P Unit}
    {StmtIn : Type} {WitIn : StmtIn → Type} {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {A : StmtIn → Generic.Transcript roles p → Prop}
    {draw : QueryImpl (challengeSpec roles p) ProbComp}
    {ε : ChallengeNode roles p → ℝ≥0∞}
    (h : rbrKnowledgeSoundnessUsing roles p (W := fun _ _ => Unit) relIn (fun s t _ => A s t)
      draw ε) :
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

namespace OracleVerifier

variable {protocol : OracleProtocolSpec} {StmtIn StmtOut : Type}
  {In Out : OracleBundle} {WitIn : (StmtIn × In.Data) → Type}
  {V : OracleVerifier protocol StmtIn StmtOut In Out}
  {draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp}
  {ε : ChallengeNode oracleRoles protocol → ℝ≥0∞}

/-- If the output witness is `Unit` and the output relation is `True`, round-by-round knowledge
soundness implies round-by-round soundness for all accepted outputs. -/
theorem rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_trueUnit
    {WitIn : (StmtIn × In.Data) → Type} {relIn : (stmt : StmtIn × In.Data) → WitIn stmt → Prop}
    (h : V.rbrKnowledgeSoundnessUsing relIn (W := fun _ _ => Unit)
      (fun _ _ _ _ => True) draw ε) :
    V.rbrSoundnessUsing {stmt | ∃ w, relIn stmt w} Set.univ draw ε := by
  rw [OracleVerifier.rbrSoundnessUsing_iff]
  rw [OracleVerifier.rbrKnowledgeSoundnessUsing_iff] at h
  simpa only [Set.ofPred_true] using
    rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_unitOutput
      (relIn := relIn) (A := fun stmt tr => V.validAcceptance stmt tr Set.univ) h

/-- Under fresh node draws, round-by-round knowledge soundness with unit output witnesses and the
trivial output relation bounds acceptance on false inputs. The error is the supremum over paths of
the sums of the node errors. -/
theorem nonAdaptiveSoundness_of_rbrKnowledgeSoundnessUsing_trueUnit
    {WitIn : (StmtIn × In.Data) → Type} {relIn : (stmt : StmtIn × In.Data) → WitIn stmt → Prop}
    (h : V.rbrKnowledgeSoundnessUsing relIn (W := fun _ _ => Unit)
      (fun _ _ _ _ => True) draw ε) :
    V.nonAdaptiveSoundness (.ofStateless draw) {stmt | ∃ w, relIn stmt w} Set.univ
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn oracleRoles protocol path, ε c) :=
  OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing
    (rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_trueUnit h)

variable {ProverOut : OracleTranscript protocol → Type}

/-- Read a unit witness from every accepted verdict, independent of the prover's output. -/
def acceptanceDecoder :
    Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := fun (_ : OracleTranscript protocol) => Unit) (Output StmtOut Out) Unit where
  claim := fun _ _ => none
  witness := fun _ _ _ => some ()
  convert := fun _ _ _ => ()

/-- For an oracle verifier with unit output witnesses and the trivial output relation,
round-by-round knowledge soundness gives non-adaptive knowledge soundness. The extractor reads a
single accepted transcript, without rewinding or querying additional oracles. The theorem does not
bound the extractor's running time. -/
theorem nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing_trueUnit
    {WitIn : Type} {inputRelation : Set ((StmtIn × In.Data) × WitIn)}
    (h : V.rbrKnowledgeSoundnessUsing (W := fun _ _ => Unit)
      (fun stmt w => (stmt, w) ∈ inputRelation) (fun _ _ _ _ => True) draw ε) :
    V.nonAdaptiveKnowledgeSoundness (.ofStateless draw) inputRelation Set.univ
      (acceptanceDecoder (ProverOut := ProverOut) (StmtOut := StmtOut) (Out := Out))
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn oracleRoles protocol path, ε c) :=
  OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing h
    (acceptanceDecoder (ProverOut := ProverOut) (StmtOut := StmtOut) (Out := Out))
    (fun _ _ _ => some ()) (fun _ _ _ _ _ _ _ _ => ⟨(), rfl, trivial⟩)

/-- Uniform-draw specialization of `nonAdaptiveSoundness_of_rbrKnowledgeSoundnessUsing_trueUnit`. -/
theorem nonAdaptiveSoundness_of_rbrKnowledgeSoundness_trueUnit
    [∀ c, SampleableType (challengeSpec oracleRoles protocol c)]
    {WitIn : (StmtIn × In.Data) → Type} {relIn : (stmt : StmtIn × In.Data) → WitIn stmt → Prop}
    (h : V.rbrKnowledgeSoundness relIn (W := fun _ _ => Unit) (fun _ _ _ _ => True) ε) :
    V.nonAdaptiveSoundness (.ofStateless (challengeQueryImpl oracleRoles protocol))
      {stmt | ∃ w, relIn stmt w} Set.univ
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn oracleRoles protocol path, ε c) :=
  nonAdaptiveSoundness_of_rbrKnowledgeSoundnessUsing_trueUnit h

/-- Uniform-draw specialization of
`nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing_trueUnit`. -/
theorem nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness_trueUnit
    [∀ c, SampleableType (challengeSpec oracleRoles protocol c)]
    {WitIn : Type} {inputRelation : Set ((StmtIn × In.Data) × WitIn)}
    (h : V.rbrKnowledgeSoundness (W := fun _ _ => Unit)
      (fun stmt w => (stmt, w) ∈ inputRelation) (fun _ _ _ _ => True) ε) :
    V.nonAdaptiveKnowledgeSoundness (.ofStateless (challengeQueryImpl oracleRoles protocol))
      inputRelation Set.univ
      (acceptanceDecoder (ProverOut := ProverOut) (StmtOut := StmtOut) (Out := Out))
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn oracleRoles protocol path, ε c) :=
  nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing_trueUnit h

end OracleVerifier

end Interactive
