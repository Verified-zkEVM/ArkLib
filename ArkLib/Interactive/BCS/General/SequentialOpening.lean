/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.General.KnowledgeTreeSteps

/-!
# Round-by-round soundness of the sequential opening phase

The sequential opening phase opens the committed oracle messages one after the other, each with the
opening protocol of its own commitment. This file proves that it is round-by-round sound for the
group promise relation when every commitment of the plan is round-by-round secure. Its error is the
opening error of each commitment at the challenges of its own opening protocol.

## Main definitions

* `CommitChoice.openingError`: the error of the opening of one oracle message: the opening error of
  its commitment, or nothing for a kept message.
* `sequentialOpeningError`: the errors of the sequential opening protocol, one opening after the
  other.
* `OracleVerifier.appendUnitCompatibility`: the output compatibility of two oracle verifiers without
  output oracles.
* `OracleVerifier.acceptsOfPUnit`: a verifier whose output statement is `PUnit` accepts one
  statement.

## Main statements

* `OracleVerifier.rbrKnowledgeSoundnessUsing_congr`: round-by-round knowledge soundness depends only
  on the decision and the output map.
* `OracleVerifier.rbrKnowledgeSoundnessUsing_weakenInput`: round-by-round knowledge soundness from
  an input relation gives it from every larger input relation.
* `OracleVerifier.rbrKnowledgeSoundnessUsing_of_done`: every verifier of the empty protocol is
  round-by-round knowledge sound if one witness works for every statement.
* `AmbientOracleVerifier.toOracleVerifier_append_verifyWith`: without an ambient oracle, the
  appended ambient verifier decides as the appended oracle verifier.
* `AmbientOracleVerifier.passThrough_rbrKnowledgeSoundnessUsing`: the further input oracles of a
  pass-through verifier carry a relation on them, and a witness for it, through the protocol.
* `CommitChoice.RbrSecure.openVerifier_rbrKnowledgeSoundnessUsing`: the opening of one oracle
  message is round-by-round knowledge sound from its promise relation.
* `sequentialOpenVerifier_rbrKnowledgeSoundnessUsing`, `sequentialOpeningPhase_rbrSound`:
  round-by-round soundness of the sequential opening phase.

## Implementation notes

* **Composition.** The verifier of the sequential openings appends ambient verifiers. With the
  empty ambient oracle, read as an oracle verifier, it makes the decision of the appended oracle
  verifier (`toOracleVerifier_append_verifyWith`). The composition theorem
  `OracleVerifier.rbrKnowledgeSoundnessUsing_append` then applies. Its intermediate relation is the
  promise relation of each later opening, on the commitment oracles that the pass-through verifier
  hands on.
* **Group promise.** The induction proves soundness from the componentwise relation
  `CommitPlan.EachPromise`. `sequentialOpeningPhase_rbrSound` weakens the input relation to the
  group promise relation with `CommitPlan.EachPromise.groupPromise`.
* **Draws.** A uniform draw for the appended protocol restricts to uniform draws for both parts
  (`ChallengeDraw.IsUniform.first`, `ChallengeDraw.IsUniform.second`) and is the combination of
  these restrictions (`ChallengeDraw.combine_first_second`).

## References

* [Ben-Sasson, E., Chiesa, A., and Spooner, N., *Interactive Oracle Proofs*][BCS16]
* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
* [Bünz, B., Fenzi, G., Rothblum, R. D., and Wang, W., *TensorSwitch: Nearly Optimal
    Polynomial Commitments from Tensor Codes*][BFRW25], Section 4.

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

/-! ### Oracle verifiers -/

namespace OracleVerifier

variable {protocol : OracleProtocolSpec} {S T : Type} {In Out : OracleBundle}

/-- Round-by-round knowledge soundness depends only on the decision, the output map and the draw:
it transfers to a verifier with the same decision on all data and the same output map, and to an
equal draw. -/
theorem rbrKnowledgeSoundnessUsing_congr {WitIn WitOut : Type}
    {V V' : OracleVerifier protocol S T In Out}
    (hverify : ∀ stmt v data, V.verifyWith stmt v data = V'.verifyWith stmt v data)
    (houtput : ∀ stmt v, V.outputMap stmt v = V'.outputMap stmt v)
    {draw draw' : QueryImpl (challengeSpec oracleRoles protocol) ProbComp} (hdraw : draw = draw')
    {relIn : Set ((S × In.Data) × WitIn)} {relOut : Set (OracleVerifier.Output T Out × WitOut)}
    {ε : ChallengeNode oracleRoles protocol → ℝ≥0∞}
    (h : V.rbrKnowledgeSoundnessUsing draw relIn relOut ε) :
    V'.rbrKnowledgeSoundnessUsing draw' relIn relOut ε := by
  subst hdraw
  have hvalid : V.validAcceptance = V'.validAcceptance := by
    funext stmt tr L
    unfold validAcceptance decisionOn
    rw [hverify, houtput]
  rw [rbrKnowledgeSoundnessUsing_iff] at h ⊢
  rwa [← hvalid]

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

/-- A verifier of the empty protocol is round-by-round knowledge sound if the single witness `w₀`
satisfies the input relation at every statement. There is no challenge, so the error does not
matter. -/
theorem rbrKnowledgeSoundnessUsing_of_done {WitIn WitOut : Type}
    (V : OracleVerifier OracleProtocolSpec.done S T In Out)
    {relIn : Set ((S × In.Data) × WitIn)} (relOut : Set (OracleVerifier.Output T Out × WitOut))
    (draw : QueryImpl (challengeSpec oracleRoles OracleProtocolSpec.done) ProbComp)
    (ε : ChallengeNode oracleRoles OracleProtocolSpec.done → ℝ≥0∞)
    (w₀ : WitIn) (h : ∀ stmt, (stmt, w₀) ∈ relIn) :
    V.rbrKnowledgeSoundnessUsing draw relIn relOut ε :=
  RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _ fun stmt =>
    { WitRoot := PUnit
      goodRoot := fun _ => True
      extractRoot := fun _ => some w₀
      extractRoot_valid := fun _ _ => ⟨w₀, rfl, h stmt⟩
      tree := .done (fun _ => ⟨⟩) fun _ _ => trivial }

variable {protocol₁ : OracleProtocolSpec} {protocol₂ : Path protocol₁ → OracleProtocolSpec}
  {M : Type} {Mid : OracleBundle}

/-- The output compatibility of two oracle verifiers whose second verifier has no output oracles:
there is nothing to compute. -/
def appendUnitCompatibility (V₁ : OracleVerifier protocol₁ S M In Mid)
    (V₂ : (path : Path protocol₁) → OracleVerifier (protocol₂ path) M T Mid OracleBundle.empty) :
    OutputCompatibility V₁ V₂ where
  outputMap _ _ := OracleMap.toEmpty _
  agrees _ _ _ _ _ := rfl

/-- A verifier whose output statement is `PUnit` accepts at most the statement `PUnit.unit`. -/
def acceptsOfPUnit (V : OracleVerifier protocol S PUnit In Out) : V.Accepts where
  out _ _ _ := ⟨⟩
  outQ _ _ := pure ⟨⟩
  simulateQ_outQ _ _ _ := rfl
  accepted _ _ _ _ _ := rfl

end OracleVerifier

/-! ### Ambient verifiers without an ambient oracle -/

namespace AmbientOracleVerifier

variable {S T M : Type} {In Mid Out : OracleBundle}

section Append

variable {protocol₁ : OracleProtocolSpec} {protocol₂ : Path protocol₁ → OracleProtocolSpec}

/-- Without an ambient oracle, the appended ambient verifier, read as an oracle verifier, makes the
decision of the appended oracle verifier. -/
theorem toOracleVerifier_append_verifyWith
    (V₁ : AmbientOracleVerifier []ₒ protocol₁ S M In Mid)
    (V₂ : (path : Path protocol₁) →
      AmbientOracleVerifier []ₒ (protocol₂ path) M T Mid OracleBundle.empty)
    (stmt : S) (v : ViewTranscript (protocol₁.append protocol₂))
    (data : (pathBundle In (protocol₁.append protocol₂) v.path).Data) :
    (V₁.append V₂ (.ofEmpty V₁ V₂)).toOracleVerifier.verifyWith stmt v data =
      (V₁.toOracleVerifier.append (fun path => (V₂ path).toOracleVerifier)
        (OracleVerifier.appendUnitCompatibility _ _)).verifyWith stmt v data := by
  rw [OracleVerifier.append_verifyWith, toOracleVerifier_verifyWith, append_verifyWith,
    toOracleVerifier_verifyWith]
  simp only [OptionT.run_bind, Option.elimM, simulateQ_bind, toOracleVerifier_verifyWith]
  generalize (simulateQ (r := Id) QueryImpl.empty
    (V₁.verifyWith stmt (Generic.Transcript.split protocol₁ protocol₂ v).1
      ((OracleVerifier.prefixRoute (inputOracles := In) v).f data)).run : Option M) = result
  rcases result with _ | mid
  · rfl
  · rfl

end Append

variable {q : OracleProtocolSpec}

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

end AmbientOracleVerifier

namespace BCS.General

variable {X : Type} {I : OracleInterface X} {p : OracleProtocolSpec}

/-! ### The opening of one oracle message -/

namespace CommitChoice

/-- The error of the opening of one oracle message, for the commitment `commitment` and the claims
`c`: the opening error of its commitment. A kept message has an empty opening protocol. -/
def openingError : (choice : CommitChoice []ₒ I) → choice.ForCommit OpeningErrorEntry →
    (commitment : choice.Commitment) → (c : choice.Claim) →
    ChallengeNode oracleRoles (choice.openProtocolSpec commitment c) → ℝ≥0∞
  | .keep, _, _, _ => fun _ => 0
  | .commit _ _, ε, commitment, c => ε commitment c

/-- **The opening of a round-by-round secure commitment.** The opening verifier of one oracle
message is round-by-round knowledge sound at every uniform draw, from its promise relation to the
trivial relation, with the error `openingError`. For a kept message the promise relation holds and
the opening protocol is empty. -/
theorem RbrSecure.openVerifier_rbrKnowledgeSoundnessUsing : {choice : CommitChoice []ₒ I} →
    {R : choice.ForCommit RelationEntry} → {εb : choice.ForCommit BindingErrorEntry} →
    {εo : choice.ForCommit OpeningErrorEntry} → choice.RbrSecure R εb εo →
    (view : choice.CommitmentView) → (c : choice.Claim) →
    (draw : ChallengeDraw (choice.openProtocolSpec view.toCommitment c)) → draw.IsUniform →
    (choice.openVerifier view c).toOracleVerifier.rbrKnowledgeSoundnessUsing draw
      {z | choice.Promise R view c z.1.2 z.2}
      (Set.univ : Set (OracleVerifier.Output PUnit OracleBundle.empty × PUnit))
      (choice.openingError εo view.toCommitment c)
  | .keep, _, _, _, _, _, _, draw, _ =>
    OracleVerifier.rbrKnowledgeSoundnessUsing_of_done _ _ draw _ ⟨⟩ fun _ => trivial
  | .commit _ _, _, _, _, h, view, c, draw, hdraw => h.opening view c draw hdraw

end CommitChoice

/-! ### The sequential opening phase -/

/-- **The errors of the sequential opening protocol**: at the challenges of the opening of each
committed oracle message, the opening error of its commitment for its claims. -/
def sequentialOpeningError : {p : OracleProtocolSpec} → (s : CommitPlan []ₒ p) →
    s.OpeningErrors → (r : Path p) → (commitments : Commitments s r) → (c : Claims s r) →
    ChallengeNode oracleRoles (sequentialOpenings s r commitments c) → ℝ≥0∞
  | .pure _, _, _, _, _, _ => fun _ => 0
  | .liftBind (.message _) next, s, ε, ⟨x, r⟩, commitments, c =>
    sequentialOpeningError (p := next x) (s x) (ε x) r commitments c
  | .liftBind (.challenge _) next, s, ε, ⟨_, r⟩, commitments, c =>
    sequentialOpeningError (p := next ()) s ε r commitments c
  | .liftBind (.oracle _ _) next, s, ε, ⟨_, r⟩, commitments, c =>
    combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (s.1.openProtocolSpec commitments.1 c.1)
      (fun _ => sequentialOpenings (p := next ()) s.2 r commitments.2 c.2)
      (s.1.openingError ε.1 commitments.1 c.1)
      fun _ => sequentialOpeningError (p := next ()) s.2 ε.2 r commitments.2 c.2

/-- **Round-by-round knowledge soundness of the sequential openings.** If every commitment of the
plan is round-by-round secure, then along every source path, for all commit views and claims and
at every uniform draw, the verifier of the sequential openings is round-by-round knowledge sound
from the promise relation of each committed message to the trivial relation, with the error
`sequentialOpeningError`. -/
theorem sequentialOpenVerifier_rbrKnowledgeSoundnessUsing : {p : OracleProtocolSpec} →
    {s : CommitPlan []ₒ p} → {R : s.Relations} → {εB : s.BindingErrors} →
    {εO : s.OpeningErrors} → s.RbrSecure R εB εO →
    (r : Path p) → (views : CommitmentViews s r) → (c : Claims s r) →
    (draw : ChallengeDraw (sequentialOpenings s r views.toCommitments c)) → draw.IsUniform →
    (sequentialOpenVerifier s r views c).toOracleVerifier.rbrKnowledgeSoundnessUsing draw
      {z | CommitPlan.EachPromise s R r views c z.1.2 z.2}
      (Set.univ : Set (OracleVerifier.Output PUnit OracleBundle.empty × PUnit))
      (sequentialOpeningError s εO r views.toCommitments c)
  | .pure _, _, _, _, _, _, _, _, _, draw, _ =>
    OracleVerifier.rbrKnowledgeSoundnessUsing_of_done _ _ draw _ ⟨⟩ fun _ => trivial
  | .liftBind (.message _) next, _, _, _, _, h, ⟨x, r⟩, views, c, draw, hdraw =>
    sequentialOpenVerifier_rbrKnowledgeSoundnessUsing (p := next x) (h x) r views c draw hdraw
  | .liftBind (.challenge _) next, _, _, _, _, h, ⟨_, r⟩, views, c, draw, hdraw =>
    sequentialOpenVerifier_rbrKnowledgeSoundnessUsing (p := next ()) h r views c draw hdraw
  | .liftBind (.oracle _ _) next, s, R, _, εO, h, ⟨_, r⟩, views, c, draw, hdraw => by
    have hfirst := AmbientOracleVerifier.passThrough_rbrKnowledgeSoundnessUsing
      (s.1.openVerifier views.1 c.1)
      (commitmentOracles (p := next ()) s.2 r
        (CommitmentViews.toCommitments (p := next ()) views.2))
      (fun oracles committed => CommitPlan.EachPromise (p := next ()) s.2 R.2 r views.2 c.2
        oracles committed)
      (CommitChoice.RbrSecure.openVerifier_rbrKnowledgeSoundnessUsing h.1 views.1 c.1
        draw.first hdraw.first)
    have hrest := fun path =>
      sequentialOpenVerifier_rbrKnowledgeSoundnessUsing (p := next ()) h.2 r views.2 c.2
        (draw.second path) (hdraw.second path)
    have happend := OracleVerifier.rbrKnowledgeSoundnessUsing_append _ _
      (OracleVerifier.appendUnitCompatibility _ _) (OracleVerifier.acceptsOfPUnit _)
      hfirst hrest
    exact OracleVerifier.rbrKnowledgeSoundnessUsing_congr
      (fun stmt v data => (AmbientOracleVerifier.toOracleVerifier_append_verifyWith _ _
        stmt v data).symm) (fun _ _ => rfl) (ChallengeDraw.combine_first_second draw) happend

/-- **Round-by-round soundness of the sequential opening phase.** If every commitment of the plan
is round-by-round secure for the relations `R`, with the binding errors `εB` and the opening
errors `εO`, then the sequential opening phase is round-by-round sound for the group promise
relation of `R`, with the error `sequentialOpeningError s εO`: the opening error of each
commitment at the challenges of its own opening protocol. The sequential openings are sound for
the promise relation of each committed message, which implies the group promise relation. -/
theorem sequentialOpeningPhase_rbrSound {s : CommitPlan []ₒ p} {R : s.Relations}
    {εB : s.BindingErrors} {εO : s.OpeningErrors} (h : s.RbrSecure R εB εO) :
    (sequentialOpeningPhase s).RbrSound R (sequentialOpeningError s εO) :=
  fun r views c draw hdraw =>
    OracleVerifier.rbrKnowledgeSoundnessUsing_weakenInput
      (fun _ hz => CommitPlan.EachPromise.groupPromise hz)
      (sequentialOpenVerifier_rbrKnowledgeSoundnessUsing h r views c draw hdraw)

end BCS.General

end Interactive
