/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.General.CommitmentRelation
public import ArkLib.Interactive.Security.RoundByRound.AmbientVerifier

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

## Main statements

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
