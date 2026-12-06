/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Composition
public import ArkLib.ProofSystem.Sumcheck.Types

/-!
# One Sumcheck round in the interaction layer

A round is a fixed two-node oracle protocol. The prover sends its round polynomial as an oracle
message with evaluation queries, and the verifier replies with one challenge in the ring. Both
carriers are fixed by the protocol parameters, so neither the message nor the challenge selects
the remaining protocol.

The honest round strategy has a `pure` slot at the challenge node and a `pure` leaf. It reacts to
the challenge only by choosing its pure continuation, as the legacy `receiveChallenge` does.

-/

@[expose] public section

namespace Sumcheck

open Polynomial PFunctor FreeM Interactive Interaction Interaction.TwoParty.Lens Interactive.Oracle

variable (R : Type) [CommSemiring R] (deg : ℕ)

/-- One round: an evaluation oracle for the round polynomial, then one ring challenge. -/
@[implicit_reducible]
def round : OracleProtocol :=
  .liftBind (.oracle (R⦃≤ deg⦄[X]) inferInstance) fun _ =>
    .liftBind (.challenge R) fun _ => .pure ⟨⟩

/-- The unique shape path of a round. Neither move selects a branch. -/
def roundPath : Path (round R deg) := ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩

/-- Every shape path of a round is the unique one. -/
theorem roundPath_eq (p : Path (round R deg)) : p = roundPath R deg := by
  rcases p with ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩
  rfl

variable {R deg}

/-- The full transcript of a round with the given message and challenge. -/
def roundTranscript (msg : R⦃≤ deg⦄[X]) (chal : R) : Generic.Transcript oracleRoles (round R deg) :=
  ⟨msg, ⟨chal, ⟨⟩⟩⟩

/-- The round polynomial recorded in a round transcript. -/
def roundMessage (tr : Generic.Transcript oracleRoles (round R deg)) : R⦃≤ deg⦄[X] := tr.1

/-- The challenge recorded in a round transcript. -/
def roundChallenge (tr : Generic.Transcript oracleRoles (round R deg)) : R := tr.2.1

/-- The message of a round transcript is the message it was built from. -/
@[simp] theorem roundMessage_roundTranscript (msg : R⦃≤ deg⦄[X]) (chal : R) :
    roundMessage (roundTranscript msg chal) = msg := rfl

/-- The challenge of a round transcript is the challenge it was built from. -/
@[simp] theorem roundChallenge_roundTranscript (msg : R⦃≤ deg⦄[X]) (chal : R) :
    roundChallenge (roundTranscript msg chal) = chal := rfl

/-- A round transcript is determined by its message and challenge. -/
theorem roundTranscript_eta (tr : Generic.Transcript oracleRoles (round R deg)) :
    roundTranscript (roundMessage tr) (roundChallenge tr) = tr := by
  rcases tr with ⟨msg, ⟨chal, ⟨⟩⟩⟩
  rfl

/-- Every round transcript projects to the unique shape path, whatever its moves. -/
theorem project_roundTranscript (msg : R⦃≤ deg⦄[X]) (chal : R) :
    Generic.Transcript.path (roundTranscript msg chal) = roundPath R deg :=
  roundPath_eq R deg _

/-- The verifier view of a round records the challenge and erases the message. -/
def viewChallenge {p : Path (round R deg)} (v : View (round R deg) p) : R := v.1.2.1

/-- The challenge in the view of a transcript is the transcript's challenge. -/
@[simp] theorem viewChallenge_toView (tr : Generic.Transcript oracleRoles (round R deg)) :
    viewChallenge (toView (round R deg) tr) = roundChallenge tr := rfl

/-- The challenge node of a round, named by shape branches alone. -/
def roundChallengeNode : ChallengeNode oracleRoles (round R deg) := ⟨.inr ⟨⟨⟩, .inl ⟨⟩⟩, rfl⟩

/-- The honest round strategy: send `msg`, then continue purely with the received challenge.

The slot at the challenge node and the leaf are `pure`. The only possibly effectful slot is the
first one, which is also `pure` here. -/
def roundProver {m : Type → Type} [Monad m] {Out : Generic.Transcript oracleRoles (round R deg) →
    Type}
    (msg : R⦃≤ deg⦄[X]) (next : (chal : R) → Out (roundTranscript msg chal)) :
    Focal oracleRoles m (round R deg) Out :=
  pure ⟨msg, pure fun chal => pure (next chal)⟩

/-- Projection of a round followed by a suffix erases the round's two private branches. -/
@[simp] theorem project_append_round {s : OracleProtocol} (msg : R⦃≤ deg⦄[X]) (chal : R)
    (tail : Generic.Transcript oracleRoles s) :
    Generic.Transcript.path (roles := oracleRoles) (s := ((round R deg).append fun _ => s)) ⟨msg,
      ⟨chal,
      tail⟩⟩ =
      ⟨⟨⟩, ⟨⟨⟩, tail.path⟩⟩ := rfl

section Run


/-- Splitting the shape of a round followed by a suffix recovers the suffix shape. -/
theorem split_round_suffix {s : OracleProtocol} (msg : R⦃≤ deg⦄[X]) (chal : R)
    (tail : Generic.Transcript oracleRoles s) :
    (Path.split (round R deg) (fun _ => s)
      (Generic.Transcript.path (roles := oracleRoles) (s := _) ⟨msg, ⟨chal, tail⟩⟩)).2 =
        tail.path := rfl

/-- The sampler of a round has a pure slot at the message node and draws at the challenge node. -/
theorem samplerEnd_round {m : Type → Type} [Monad m]
    (draw : (c : ChallengeNode oracleRoles (round R deg)) → m (challengeSpec oracleRoles _ c)) :
    samplerEnd oracleRoles (round R deg) draw =
      (pure fun _ => (fun chal => ⟨chal, ⟨⟩⟩) <$> draw roundChallengeNode :
        m ((_ : R⦃≤ deg⦄[X]) → m ((_ : R) × PUnit))) := rfl

/-- Running the honest round against the sampler draws once and records the honest message. -/
theorem run_roundProver {m : Type → Type} [Monad m] [LawfulMonad m]
    {Out : Generic.Transcript oracleRoles (round R deg) → Type}
    (msg : R⦃≤ deg⦄[X]) (next : (chal : R) → Out (roundTranscript msg chal))
    (draw : (c : ChallengeNode oracleRoles (round R deg)) → m (challengeSpec oracleRoles _ c)) :
    Interaction.TwoParty.Lens.run (round R deg) (roundProver msg next)
        (sampler oracleRoles (round R deg) draw) =
      (fun chal => ⟨roundTranscript msg chal, next chal, ⟨⟩⟩) <$> draw roundChallengeNode := by
  unfold roundProver roundTranscript round at *
  rw [← bind_pure (Interaction.TwoParty.Lens.run _ _ (sampler oracleRoles _ draw))]
  erw [run_sampler_sender rfl]
  change ((pure (f := m) ⟨msg, pure (f := m) fun chal => pure (f := m) (next chal)⟩ :
    Focal oracleRoles m
      (.liftBind (.oracle (R⦃≤ deg⦄[X]) inferInstance) fun _ =>
        .liftBind (.challenge R) fun _ => .pure ⟨⟩) Out) >>= _) = _
  erw [LawfulMonad.pure_bind]
  erw [run_sampler_receiver rfl]
  erw [LawfulMonad.pure_bind]
  simp only [sampler, samplerEnd, roundChallengeNode,
    PureEnd.toStrategy, PureEnd.mapOutput]
  let result (chal : R) : (tr : Generic.Transcript oracleRoles _) × Out tr × PUnit :=
    ⟨⟨msg, ⟨chal, ⟨⟩⟩⟩, next chal, ⟨⟩⟩
  refine Eq.trans (b := (draw roundChallengeNode >>= fun chal => pure (result chal))) ?_ ?_
  · refine bind_congr fun (chal : R) => ?_
    erw [run_done]
    simp only [LawfulMonad.pure_bind, result]
  · exact LawfulMonad.bind_pure_comp result (draw roundChallengeNode)


end Run

section Routing
variable {s : OracleProtocol}

/-- The view of a round followed by `s` splits into the round's view and the view of `s`. -/
theorem split_toView_round (msg : R⦃≤ deg⦄[X]) (chal : R) (tail : Generic.Transcript oracleRoles s)
    :
    View.split (round R deg) (fun _ => s) _
        (toView ((round R deg).append fun _ => s) ⟨msg, ⟨chal, tail⟩⟩) =
      (toView (round R deg) ⟨msg, ⟨chal, ⟨⟩⟩⟩, toView s tail) := by
  have h := TranscriptAt.split_val viewRoles (round R deg) (fun _ => s) _
    (show TranscriptAt viewRoles _ _ from
      toView ((round R deg).append fun _ => s) ⟨msg, ⟨chal, tail⟩⟩)
  exact Prod.ext (Subtype.ext h.1) (Subtype.ext (eq_of_heq h.2))


variable (inputs : OracleBundle)

/-- The first round of a transcript of a round followed by `s`. -/
def appendHead (tr : Generic.Transcript oracleRoles ((round R deg).append fun _ => s)) :
    Generic.Transcript oracleRoles (round R deg) :=
  ⟨tr.1, ⟨tr.2.1, ⟨⟩⟩⟩

/-- The transcript of `s` after the first round. -/
def appendTail (tr : Generic.Transcript oracleRoles ((round R deg).append fun _ => s)) :
    Generic.Transcript oracleRoles s :=
  tr.2.2

/-- The first round of a run of a round followed by `s` sees the inputs and its own message. -/
theorem prefixRoute_round (x : inputs.Data) (msg : R⦃≤ deg⦄[X]) (chal : R)
    (tail : Generic.Transcript oracleRoles s) :
    (OracleVerifier.prefixRoute (inputOracles := inputs) (protocol₁ := round R deg) (protocol₂ :=
      fun _ => s)
        (Generic.Transcript.path (roles := oracleRoles) (s := _) ⟨msg, ⟨chal, tail⟩⟩)).f
        ((x, oracleMessages ((round R deg).append fun _ => s) ⟨msg, ⟨chal, tail⟩⟩)) =
      (x, oracleMessages (round R deg) ⟨msg, ⟨chal, ⟨⟩⟩⟩) := by
  rfl

end Routing

end Sumcheck
