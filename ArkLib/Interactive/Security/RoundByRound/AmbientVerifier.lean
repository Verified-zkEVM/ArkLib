/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.AmbientVerifier
public import ArkLib.Interactive.Security.Composition.RoundByRoundKnowledge
public import ArkLib.Interactive.Security.RoundByRound.KnowledgeTreeSteps
public import ArkLib.Interactive.Security.RoundByRound.ToKnowledgeTree

/-!
# Round-by-round knowledge soundness of ambient verifier constructions

An ambient verifier for the empty ambient oracle is an oracle verifier
(`AmbientOracleVerifier.toOracleVerifier`). This file carries round-by-round knowledge soundness
through the constructions of `ArkLib.Interactive.Oracle.AmbientVerifier`: passing further input
oracles through, keeping the input oracles as output oracles, and accepting a public message. It
also weakens the input relation of a round-by-round knowledge sound oracle verifier
(`OracleVerifier.rbrKnowledgeSoundnessUsing_weakenInput`). That lemma lives here, and not beside
`OracleVerifier.rbrKnowledgeSoundnessUsing_mapWitness` in
`ArkLib.Interactive.Security.RoundByRound.ToKnowledgeTree`, because it needs
`KnowledgeStateFunction.weakenInput` from
`ArkLib.Interactive.Security.Composition.RoundByRoundKnowledge`, which no other round-by-round
file imports.

## Main statements

* `OracleVerifier.rbrKnowledgeSoundnessUsing_weakenInput`: round-by-round knowledge soundness from
  an input relation gives it from every larger input relation.
* `AmbientOracleVerifier.passThrough_rbrKnowledgeSoundnessUsing`: the further input oracles of a
  pass-through verifier carry a relation on them, and a witness for it, through the protocol.
* `AmbientOracleVerifier.keepInputs_rbrKnowledgeSoundnessUsing`: keeping the input oracles carries
  a relation on them, and a witness for it, through the protocol.
* `AmbientOracleVerifier.acceptMessage_rbrKnowledgeSoundnessUsing`: the verifier that accepts one
  public message is round-by-round knowledge sound.

## Implementation notes

The pass-through and keep-input statements pair the knowledge tree of the verifier with an output
witness for the relation on the further oracles (`RBRKnowledgeTree.pairWith`). The knowledge tree
comes from a locally bounded knowledge state function
(`OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded`).

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

/-! ### Changing the input relation -/

namespace OracleVerifier

variable {protocol : OracleProtocolSpec} {S T : Type} {In Out : OracleBundle}

/-- **Weakening the input relation.** Round-by-round knowledge soundness from `relIn` gives
round-by-round knowledge soundness from every larger relation `relIn'`, with the same errors. The
knowledge state function stays the same. -/
theorem rbrKnowledgeSoundnessUsing_weakenInput {WitIn WitOut : Type}
    {V : OracleVerifier protocol S T In Out} {relIn relIn' : Set ((S × In.Data) × WitIn)}
    {relOut : Set (OracleVerifier.Output T Out × WitOut)}
    {draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp}
    {ε : ChallengeNode oracleRoles protocol → ℝ≥0∞} (hin : relIn ⊆ relIn')
    (h : V.rbrKnowledgeSoundnessUsing draw relIn relOut ε) :
    V.rbrKnowledgeSoundnessUsing draw relIn' relOut ε := by
  rw [rbrKnowledgeSoundnessUsing_iff] at h ⊢
  obtain ⟨F, hF⟩ := h
  exact ⟨F.weakenInput fun _ _ hw => hin hw, fun stmt =>
    Interactive.KnowledgeStateFunction.BoundedAt.weakenInput (hF stmt)⟩

end OracleVerifier

/-! ### Ambient verifiers without an ambient oracle -/

namespace AmbientOracleVerifier

variable {q : OracleProtocolSpec} {S : Type} {In : OracleBundle}

/-- **Pass-through keeps a relation on the further oracles.** Let `V` be round-by-round knowledge
sound from `relIn` to the trivial relation. Then `V.passThrough others` is round-by-round knowledge
sound with the same errors, from the relation that asks `relIn` of the first part of the statement
and the witness and `Q` of the further oracle data and the rest of the witness, to the relation `Q`
on its output oracles, which are the further oracles. -/
theorem passThrough_rbrKnowledgeSoundnessUsing {X WO : Type}
    (V : AmbientOracleVerifier []ₒ q S PUnit In OracleBundle.empty) (others : OracleBundle)
    {relIn : Set ((S × In.Data) × X)} (Q : others.Data → WO → Prop)
    {draw : QueryImpl (challengeSpec oracleRoles q) ProbComp}
    {ε : ChallengeNode oracleRoles q → ℝ≥0∞}
    (h : V.toOracleVerifier.rbrKnowledgeSoundnessUsing draw relIn
      (Set.univ : Set (OracleVerifier.Output PUnit OracleBundle.empty × PUnit)) ε) :
    (V.passThrough others).toOracleVerifier.rbrKnowledgeSoundnessUsing draw
      {z : (S × (In.sum others).Data) × (X × WO) |
        ((z.1.1, z.1.2.1), z.2.1) ∈ relIn ∧ Q z.1.2.2 z.2.2}
      {z : OracleVerifier.Output PUnit others × WO | Q z.1.2 z.2} ε := by
  obtain ⟨F, hF⟩ := (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded
    _ _ _ _ _).mp h
  refine RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _
    fun (stmt : S × (In.sum others).Data) =>
    { WitRoot := WO × F.Witness (stmt.1, stmt.2.1) (.root q) ()
      goodRoot := fun z => Q stmt.2.2 z.1 ∧ F.toFun (stmt.1, stmt.2.1) (.root q) () z.2
      extractRoot := fun z => (F.extractRoot (stmt.1, stmt.2.1) z.2).map fun x => (x, z.1)
      extractRoot_valid := fun z hz => ?_
      tree := RBRKnowledgeTree.pairWith (Q stmt.2.2) (fun _ => ⟨⟩) (fun tr w hw => ?_)
        (F.toKnowledgeTree (stmt.1, stmt.2.1) (hF _)) }
  · obtain ⟨x, hx, hrel⟩ := F.emptyTranscript _ _ hz.2
    exact ⟨(x, z.1), by rw [hx]; rfl, hrel, hz.1⟩
  · obtain ⟨out, hv, hQ⟩ := (OracleVerifier.validAcceptance_iff_verifyWith _ _ _ _).mp hw
    rw [toOracleVerifier_verifyWith, passThrough_verifyWith] at hv
    refine ⟨hQ, (OracleVerifier.validAcceptance_iff_verifyWith _ _ _ _).mpr ⟨out, ?_, trivial⟩⟩
    rw [toOracleVerifier_verifyWith]
    exact hv

/-- **Keeping the input oracles keeps a relation on them.** Let `V` be round-by-round knowledge
sound from `relIn` to the trivial relation. Then `V.keepInputs` is round-by-round knowledge sound
with the same errors, from the relation that asks `relIn` of the statement and the first part of
the witness and `Q` of the input oracle data and the second part, to the relation `Q` on its
output oracles, which are the input oracles. -/
theorem keepInputs_rbrKnowledgeSoundnessUsing {X WO : Type}
    (V : AmbientOracleVerifier []ₒ q S PUnit In OracleBundle.empty)
    {relIn : Set ((S × In.Data) × X)} (Q : In.Data → WO → Prop)
    {draw : QueryImpl (challengeSpec oracleRoles q) ProbComp}
    {ε : ChallengeNode oracleRoles q → ℝ≥0∞}
    (h : V.toOracleVerifier.rbrKnowledgeSoundnessUsing draw relIn
      (Set.univ : Set (OracleVerifier.Output PUnit OracleBundle.empty × PUnit)) ε) :
    V.keepInputs.toOracleVerifier.rbrKnowledgeSoundnessUsing draw
      {z : (S × In.Data) × (X × WO) | (z.1, z.2.1) ∈ relIn ∧ Q z.1.2 z.2.2}
      {z : OracleVerifier.Output PUnit In × WO | Q z.1.2 z.2} ε := by
  obtain ⟨F, hF⟩ := (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded
    _ _ _ _ _).mp h
  refine RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _
    fun (stmt : S × In.Data) =>
    { WitRoot := WO × F.Witness stmt (.root q) ()
      goodRoot := fun z => Q stmt.2 z.1 ∧ F.toFun stmt (.root q) () z.2
      extractRoot := fun z => (F.extractRoot stmt z.2).map fun x => (x, z.1)
      extractRoot_valid := fun z hz => ?_
      tree := RBRKnowledgeTree.pairWith (Q stmt.2) (fun _ => ⟨⟩) (fun tr w hw => ?_)
        (F.toKnowledgeTree stmt (hF _)) }
  · obtain ⟨x, hx, hrel⟩ := F.emptyTranscript _ _ hz.2
    exact ⟨(x, z.1), by rw [hx]; rfl, hrel, hz.1⟩
  · obtain ⟨out, hv, hQ⟩ := (OracleVerifier.validAcceptance_iff_verifyWith _ _ _ _).mp hw
    rw [toOracleVerifier_verifyWith] at hv
    refine ⟨hQ, (OracleVerifier.validAcceptance_iff_verifyWith _ _ _ _).mpr ⟨out, ?_, trivial⟩⟩
    rw [toOracleVerifier_verifyWith]
    exact hv

/-- The verifier `acceptMessage` is round-by-round knowledge sound from the relation that always
holds, with the witness `PUnit`, to the trivial relation. -/
theorem acceptMessage_rbrKnowledgeSoundnessUsing (A : Type) (In : OracleBundle)
    (draw : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.message A fun _ => OracleProtocolSpec.done)) ProbComp)
    (ε : ChallengeNode oracleRoles (OracleProtocolSpec.message A fun _ => OracleProtocolSpec.done) →
      ℝ≥0∞) :
    (acceptMessage []ₒ A In).toOracleVerifier.rbrKnowledgeSoundnessUsing draw
      (Set.univ : Set ((PUnit × In.Data) × PUnit))
      (Set.univ : Set (OracleVerifier.Output PUnit OracleBundle.empty × PUnit)) ε :=
  RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _ fun _ =>
    { WitRoot := PUnit
      goodRoot := fun _ => True
      extractRoot := fun _ => some ⟨⟩
      extractRoot_valid := fun _ _ => ⟨⟨⟩, rfl, trivial⟩
      tree := .messageKeep fun _ => .done (fun _ => ⟨⟩) fun _ _ => trivial }

end AmbientOracleVerifier

end Interactive
