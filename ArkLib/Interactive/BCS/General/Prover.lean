/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.General.Verifier
public import ArkLib.Interactive.Oracle.Reduction

/-!
# The prover compiled by general BCS

The compiled prover runs the source prover. When the source prover sends an oracle message that the
commit plan keeps, the compiled prover sends it as well. When the source prover sends an oracle
message that the plan commits to, the compiled prover runs the committer on this message and keeps
what the committer returns (`CommitterStates`). After the last source message it runs the source
verifier on the source messages, which it knows, and records the queries. It sends the true answers
to the queries on committed messages as its claims (`claimsFor`). Then it runs the prover of the
opening phase.

## Main definitions

* `commitProver s k next P`: the source prover `P` with the committers in place of the committed
  oracle messages, followed by the prover `next`.
* `claimsThenOpeningProver s phase V stmt data`: the prover of the claims message and of the opening
  phase.
* `compile s phase R`: the compiled reduction, with this prover and the verifier of
  `ArkLib.Interactive.BCS.General.Verifier`.

## Implementation notes

The source prover uses only private coins. The committers and the opening prover may also query
`ambient`. The compiled prover queries `ambient` during the commit phase of each message, at the
position of the message in the source protocol.

All definitions in this file are computable.

## References

* [Ben-Sasson, E., Chiesa, A., and Spooner, N., *Interactive Oracle Proofs*][BCS16]
* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Construction 24.1.1.

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive.BCS.General

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {X : Type} {I : OracleInterface X}
  {p : OracleProtocolSpec} {S W T U A D : Type} {B : OracleBundle}

/-- Send the source oracle message `x` if it is kept, and run the committer on `x` if it is
committed. Then continue with `next` at what the committer returns. -/
def CommitChoice.commitProver : (choice : CommitChoice ambient I) →
    (k : choice.Commitment → OracleProtocolSpec) → X →
    ((state : choice.CommitterState) →
      OracleProverStrategy (unifSpec + ambient) (k state.toView.toCommitment) (fun _ => D)) →
    OracleProverStrategy (unifSpec + ambient) (choice.commitPhase k) (fun _ => D)
  | .keep, _, x, next => pure ⟨x, next ⟨⟩⟩
  | .commit F _, k, x, next =>
    OracleProverStrategy.andThen F.commitProtocolSpec k (F.committer x) fun tr aux => next ⟨tr, aux⟩

/-- Run the source prover `P` with the committers in place of the committed oracle messages, and
then the prover `next`. The prover `next` receives the source view, all source oracle messages, what
the committers returned, and the output of `P`. -/
def commitProver : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) →
    (k : (r : Path p) → Commitments s r → OracleProtocolSpec) →
    ((v : ViewTranscript p) → (oracleMessageBundle p v.path).Data →
      (states : CommitterStates s v.path) → A →
      OracleProverStrategy (unifSpec + ambient) (k v.path states.toViews.toCommitments)
        (fun _ => D)) →
    OracleProverStrategy unifSpec p (fun _ => A) →
    OracleProverStrategy (unifSpec + ambient) (commitPhase s k) (fun _ => D)
  | .pure _, _, _, next, P =>
    Strategy.joinSlot (next ⟨⟩ () ⟨⟩ <$> liftCompLeft (show ProbComp A from P))
  | .liftBind (.message _) rest, s, k, next, P => do
    let ⟨x, tail⟩ ← liftCompLeft (show ProbComp _ from P)
    pure ⟨x, commitProver (p := rest x) (s x) (fun r commitments => k ⟨x, r⟩ commitments)
      (fun v => next ⟨x, v⟩) tail⟩
  | .liftBind (.challenge _) rest, s, k, next, P => do
    let respond ← liftCompLeft (show ProbComp _ from P)
    pure fun c => commitProver (p := rest ()) s (fun r commitments => k ⟨(), r⟩ commitments)
      (fun v => next ⟨c, v⟩) (respond c)
  | .liftBind (.oracle _ _) rest, s, k, next, P =>
    Strategy.joinSlot ((fun sent => s.1.commitProver
        (fun commitment => commitPhase (p := rest ()) s.2
          fun r commitments => k ⟨(), r⟩ (commitment, commitments)) sent.1
        fun state => commitProver (p := rest ()) s.2
          (fun r commitments => k ⟨(), r⟩ (state.toView.toCommitment, commitments))
          (fun v messages states => next ⟨(), v⟩ (sent.1, messages) (state, states)) sent.2) <$>
      liftCompLeft (show ProbComp _ from P))

variable (s : CommitPlan ambient p) (phase : OpeningPhase s)

/-- The queries that the source verifier `V` makes to the source oracle messages `messages`, in
order and with repetitions. -/
def sourceQueries {output : OracleBundle} (V : OracleVerifier p S T B output) (stmt : S)
    (data : B.Data) (v : ViewTranscript p) (messages : (oracleMessageBundle p v.path).Data) :
    List (oracleMessageBundle p v.path).Query :=
  OracleVerifier.messageReads (V.verifyWithLog stmt v (data, messages)).2

/-- The honest prover after the commit phases. It runs the source verifier on the source messages,
sends the true answers to the queries on committed messages, and proves them in the opening phase.
It returns `out`. -/
def claimsThenOpeningProver (V : OracleVerifier p S T B .empty) (stmt : S) (data : B.Data)
    (v : ViewTranscript p) (messages : (oracleMessageBundle p v.path).Data)
    (states : CommitterStates s v.path) (out : D) :
    OracleProverStrategy (unifSpec + ambient)
      (claimsThenOpening s phase v.path states.toViews.toCommitments) (fun _ => D) :=
  let c := claimsFor s v.path messages (sourceQueries V stmt data v messages)
  pure ⟨c, Strategy.mapOutput (fun _ _ => out) (phase.prover v.path messages states c)⟩

/-- **The general BCS compiler.** The compiled reduction runs the commit plan `s` and the opening
phase `phase`. Its prover is `commitProver` followed by `claimsThenOpeningProver`, and its verifier
is `verifier`. The input oracles of the source reduction stay input oracles, and the source
reduction has no output oracles. -/
def compile (R : OracleReduction p S B W T .empty U) :
    AmbientOracleReduction ambient (protocolWith s phase) S B W T .empty U where
  prover stmt data wit := commitProver s (claimsThenOpening s phase)
    (claimsThenOpeningProver s phase R.verifier stmt data) (R.prover stmt data wit)
  verifier := verifier s phase R.verifier

end Interactive.BCS.General
