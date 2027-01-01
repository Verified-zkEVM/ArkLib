/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.General.SequentialOpening
public import ArkLib.Interactive.Security.RoundByRound.BadEvents

/-!
# Round-by-round security of the identity commitment and of the message in the clear

The identity commitment `InteractiveCommitment.id` sends the message as an oracle message, and the
commitment `InteractiveCommitment.clear` sends it as a public message. In both, the checkpoint of
the commit phase contains the message. This file proves that both are round-by-round secure, with
zero errors, for the commitment relation in which a checkpoint commits to the message it contains
and binding never fails.

## Main definitions

* `CommitmentRelation.ofMessage`: the commitment relation of a map from checkpoints to messages. A
  checkpoint commits to its message, and binding never fails.
* `InteractiveCommitment.idRelation`, `InteractiveCommitment.clearRelation`: the relations of the
  identity commitment and of the message in the clear.

## Main statements

* `CommitmentRelation.ofMessage_isBinding`: the relation of a map is binding.
* `InteractiveCommitment.rbrBinding_of_not_bindingBroken`: a commitment relation whose binding never
  fails is round-by-round binding with zero errors.
* `OracleVerifier.rbrKnowledgeSoundnessUsing_of_done_of_accepts`: on the empty protocol, a verifier
  whose acceptance proves a fact about the input oracles is round-by-round knowledge sound.
* `InteractiveCommitment.id_rbrSecure`, `InteractiveCommitment.clear_rbrSecure`: round-by-round
  security with zero errors.

## Implementation notes

* **Openings.** Both opening protocols are empty. Each opening verifier checks every claim against
  the answer of the message that the checkpoint contains, so acceptance shows that the claims are
  right (`checkClaims_eq_batch_answer`). The extractor returns that message.

## References

* [Bünz, B., Fenzi, G., Rothblum, R. D., and Wang, W., *TensorSwitch: Nearly Optimal
    Polynomial Commitments from Tensor Codes*][BFRW25], Definitions 4.2–4.5.

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

/-! ### Ambient verifiers without an ambient oracle -/

namespace AmbientOracleVerifier

variable {protocol : OracleProtocolSpec} {S T : Type} {In Out : OracleBundle}

/-- Without an ambient oracle, the decision of `V.toOracleVerifier` on given data runs the decision
of `V` with each query to the input oracles and the oracle messages answered from the data. -/
theorem toOracleVerifier_verifyWith_eq (V : AmbientOracleVerifier []ₒ protocol S T In Out)
    (stmt : S) (v : ViewTranscript protocol) (data : (pathBundle In protocol v.path).Data) :
    V.toOracleVerifier.verifyWith stmt v data =
      (simulateQ (QueryImpl.empty (m := Id) + (pathBundle In protocol v.path).answer data)
        (V.verify stmt v).run : Id (Option T)) := by
  rw [toOracleVerifier_verifyWith]
  unfold verifyWith
  rw [OptionT.run_mk, QueryImpl.simulateQ_simulateQ_eq_of_apply
    (impl := QueryImpl.empty (m := Id) + (pathBundle In protocol v.path).answer data)]
  rintro (q | q)
  · exact q.elim
  · simp [OracleBundle.answerWithAmbient]
    rfl

end AmbientOracleVerifier

/-! ### A verifier of the empty protocol -/

namespace OracleVerifier

variable {S T : Type} {In Out : OracleBundle}

/-- **Knowledge soundness on the empty protocol from acceptance.** Let every acceptance of `V` show
the fact `good` about the input oracle data, and let `good data` make `wit data` a witness of the
statement with the input oracle data `data`. Then `V` is round-by-round knowledge sound from
`relIn` to the trivial relation, with any errors. The extractor returns `wit data`. -/
theorem rbrKnowledgeSoundnessUsing_of_done_of_accepts {WitIn WitOut : Type}
    (V : OracleVerifier OracleProtocolSpec.done S T In Out)
    {relIn : Set ((S × In.Data) × WitIn)} (wit : In.Data → WitIn) (good : In.Data → Prop)
    (haccept : ∀ stmt v data t, V.verifyWith stmt v data = some t → good data.1)
    (hrel : ∀ stmt, good stmt.2 → (stmt, wit stmt.2) ∈ relIn)
    (draw : QueryImpl (challengeSpec oracleRoles OracleProtocolSpec.done) ProbComp)
    (ε : ChallengeNode oracleRoles OracleProtocolSpec.done → ℝ≥0∞) :
    V.rbrKnowledgeSoundnessUsing draw relIn (Set.univ : Set (OracleVerifier.Output T Out × WitOut))
      ε :=
  RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _ fun stmt =>
    { WitRoot := PUnit
      goodRoot := fun _ => good stmt.2
      extractRoot := fun _ => some (wit stmt.2)
      extractRoot_valid := fun _ h => ⟨wit stmt.2, rfl, hrel stmt h⟩
      tree := .done (fun _ => ⟨⟩) fun _ hw => by
        obtain ⟨t, hv, -⟩ := (validAcceptance_iff_verifyWith _ _ _ _).mp hw
        exact haccept _ _ _ t hv }

end OracleVerifier

namespace BCS.General

variable {X : Type} {I : OracleInterface X}

/-! ### Commitment relations of a message map -/

/-- The commitment relation of the map `message` from checkpoints to messages: a checkpoint commits
to its message `message c`, and binding never fails. -/
def CommitmentRelation.ofMessage {Checkpoint : Type} (message : Checkpoint → X) :
    CommitmentRelation Checkpoint X where
  commitsTo c x := message c = x
  bindingBroken _ := False

/-- The commitment relation of a message map is binding: a checkpoint commits only to its
message. -/
theorem CommitmentRelation.ofMessage_isBinding {Checkpoint : Type} (message : Checkpoint → X) :
    (CommitmentRelation.ofMessage message).IsBinding :=
  fun _ _ _ _ hx hx' => hx.symm.trans hx'

namespace InteractiveCommitment

/-- **A commitment relation whose binding never fails is round-by-round binding**, with zero
errors: no bad event is needed, because the verifier of the binding game never accepts. -/
theorem rbrBinding_of_not_bindingBroken {F : InteractiveCommitment []ₒ X I}
    {R : CommitmentRelation F.Checkpoint X} (h : ∀ tr, ¬ R.bindingBroken (tr, [])) :
    RbrBinding R 0 :=
  fun draw _ => rbrSoundnessUsing_of_badEvents oracleRoles _ _ draw 0
    (fun _ => BadEventTree.none _) (fun _ _ => BadEventTree.bounded_none draw)
    fun _ _ tr hbroken => (h tr hbroken).elim

variable [∀ q, DecidableEq (I.spec q)]

/-- The commitment relation of the identity commitment: the checkpoint commits to the oracle
message of its commit phase. -/
def idRelation : CommitmentRelation (InteractiveCommitment.id []ₒ X I).Checkpoint X :=
  .ofMessage fun c => c.1.1

/-- The commitment relation of the message in the clear: the checkpoint commits to the public
message of its commit phase. -/
def clearRelation : CommitmentRelation (clear []ₒ X I).Checkpoint X :=
  .ofMessage fun c => c.1.1

/-- **The identity commitment is round-by-round secure** for `idRelation`, with zero binding and
opening errors. The opening verifier queries the oracle message, so acceptance shows that the
claims are right. -/
theorem id_rbrSecure : (InteractiveCommitment.id []ₒ X I).RbrSecure idRelation 0 0 where
  isBinding := CommitmentRelation.ofMessage_isBinding _
  binding := rbrBinding_of_not_bindingBroken fun _ => id
  opening v c draw _ :=
    OracleVerifier.rbrKnowledgeSoundnessUsing_of_done_of_accepts _
      (fun messages => ((InteractiveCommitment.id []ₒ X I).oracleCheckpoint v messages).1.1)
      (fun messages => c.2 = I.batch.answer
        ((InteractiveCommitment.id []ₒ X I).oracleCheckpoint v messages).1.1 c.1)
      (fun stmt w data t hv => by
        have hrun := (AmbientOracleVerifier.toOracleVerifier_verifyWith_eq
          ((InteractiveCommitment.id []ₒ X I).openVerifier v c) stmt w data).symm.trans hv
        refine checkClaims_eq_batch_answer _ _ _ (fun q => ?_) c.1 c.2 t hrun
        exact (simulateQ_spec_query _ _).trans rfl)
      (fun _ hgood => Or.inl ⟨rfl, hgood⟩) draw _

/-- **The message in the clear is round-by-round secure** for `clearRelation`, with zero binding
and opening errors. The opening verifier computes each answer from the public message, so
acceptance shows that the claims are right. -/
theorem clear_rbrSecure : (clear []ₒ X I).RbrSecure clearRelation 0 0 where
  isBinding := CommitmentRelation.ofMessage_isBinding _
  binding := rbrBinding_of_not_bindingBroken fun _ => id
  opening v c draw _ :=
    OracleVerifier.rbrKnowledgeSoundnessUsing_of_done_of_accepts _ (fun _ => v.1)
      (fun _ => c.2 = I.batch.answer v.1 c.1)
      (fun stmt w data t hv => checkClaims_eq_batch_answer _ _ v.1 (fun _ => simulateQ_pure _ _)
        c.1 c.2 t ((AmbientOracleVerifier.toOracleVerifier_verifyWith_eq
          ((clear []ₒ X I).openVerifier v c) stmt w data).symm.trans hv))
      (fun _ hgood => Or.inl ⟨rfl, hgood⟩) draw _

end InteractiveCommitment

end BCS.General

end Interactive
