/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.General.InteractiveCommitment

/-!
# Commit plans

The general BCS compiler decides for every oracle message of the source protocol whether the prover
commits to it or keeps sending it as an oracle message. A `CommitChoice` is the decision for one
oracle message, and a `CommitPlan` gives a decision to every oracle message of a protocol. If every
oracle message is kept, the commit phases are the source protocol itself, and the complete compiled
protocol adds only a claims message that contains no claim. Committing to every oracle message with
a functional commitment is the construction of [ChiesaYogev2024, Construction 24.1.1].

Along one path of the source protocol, a commit plan determines what the compiled protocol contains:
the commitments, the claims about the committed messages, and the oracles that the compiled verifier
can query in place of the source oracle messages.

## Main definitions

* `CommitChoice ambient I`: keep one oracle message, or commit to it.
* `CommitPlan ambient p`: a commit choice for every oracle message of `p`.
* `CommitPlan.keepAll`: the plan that keeps every oracle message.
* `Commitments s r`: the public messages of the commit phases along the source path `r`.
* `CommitmentViews s r`: the verifier's views of the commit phases along `r`, which also contain
  the challenges.
* `Claims s r`: one batch of claimed answers for each committed oracle message along `r`.
* `commitmentOracles s r commitments`: the oracles of the compiled protocol that stand for the
  source oracle messages along `r`.
* `CommitterStates s r`: what the honest prover keeps from the commit phases along `r`.
  `CommitterStates.toViews` and `CommitterStates.oracles` are the part of them that the verifier can
  read and query.

## Implementation notes

A protocol spec depends on public messages and never on a challenge, so the protocol that follows a
commit phase is indexed by `Commitments`. An opening verifier also needs the challenges of the
commit phase, for example an out-of-domain point, so it reads `CommitmentViews`.
`CommitmentViews.toCommitments` forgets the challenges. For a kept oracle message both are trivial.

`CommitPlan` and `PerOracle` are `implicit_reducible` so that the elaborator sees their value at
each move of a concrete protocol, as `BCS.Schemes` and `BCS.PerOracle` are.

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
  {p : OracleProtocolSpec}

/-! ### The choice for one oracle message -/

/-- What the compiler does with one oracle message that has the interface `I`. -/
inductive CommitChoice (ambient : OracleSpec.{0, 0} ι) {X : Type} (I : OracleInterface X) :
    Type 1 where
  /-- The prover sends the message as an oracle message, as in the source protocol. -/
  | keep : CommitChoice ambient I
  /-- The prover commits to the message with `commitment`. The compiled verifier compares queries
  with `queryEq` to look up the claimed answers. -/
  | commit (commitment : InteractiveCommitment ambient X I) (queryEq : DecidableEq I.Query) :
      CommitChoice ambient I

namespace CommitChoice

/-- The public messages of the commit phase, which later protocol specs may depend on. A kept oracle
message has none. -/
@[implicit_reducible]
def Commitment : CommitChoice ambient I → Type
  | .keep => PUnit
  | .commit F _ => Path F.commitProtocolSpec

/-- What the verifier sees of the commit phase: its public messages and its challenges. Of a kept
oracle message it sees nothing. -/
@[implicit_reducible]
def CommitmentView : CommitChoice ambient I → Type
  | .keep => PUnit
  | .commit F _ => ViewTranscript F.commitProtocolSpec

/-- The public messages in the verifier's view of the commit phase. -/
def CommitmentView.toCommitment : {choice : CommitChoice ambient I} → choice.CommitmentView →
    choice.Commitment
  | .keep, _ => ⟨⟩
  | .commit _ _, view => view.path

/-- The claims that the prover sends about one oracle message: a batch of claimed answers if it is
committed, and nothing if it is kept, since the verifier can query a kept message. -/
@[implicit_reducible]
def Claim : CommitChoice ambient I → Type
  | .keep => PUnit
  | .commit _ _ => BCS.Claim I

/-- The oracles of the compiled protocol that stand for one source oracle message: the message
itself if it is kept, and the oracle messages of its commit phase if it is committed. -/
@[implicit_reducible]
def commitmentOracles : (choice : CommitChoice ambient I) → choice.Commitment → OracleBundle
  | .keep, _ => OracleBundle.of X I
  | .commit F _, commitment => oracleMessageBundle F.commitProtocolSpec commitment

/-- What the honest prover keeps from the commit phase of one oracle message: the full transcript of
the commit phase and the private state of the committer. It keeps nothing for a kept message. -/
@[implicit_reducible]
def CommitterState : CommitChoice ambient I → Type
  | .keep => PUnit
  | .commit F _ => (tr : OracleTranscript F.commitProtocolSpec) × F.Aux tr

/-- What the verifier sees of the commit phase that ended in the given state of the committer. -/
def CommitterState.toView : {choice : CommitChoice ambient I} → choice.CommitterState →
    choice.CommitmentView
  | .keep, _ => ⟨⟩
  | .commit F _, state => Interactive.toView F.commitProtocolSpec state.1

/-- The data of the oracles that stand for the source oracle message `x`: the message itself if it
is kept, and the oracle messages that the committer sent if it is committed. -/
def CommitterState.oracles : {choice : CommitChoice ambient I} → (x : X) →
    (state : choice.CommitterState) →
      (choice.commitmentOracles state.toView.toCommitment).Data
  | .keep, x, _ => x
  | .commit F _, _, state => viewMessages F.commitProtocolSpec state.1

end CommitChoice

/-! ### The choices for a protocol -/

/-- A commit choice for every oracle message of a protocol. The choice may depend on the public
messages sent before the oracle message. -/
@[implicit_reducible]
def CommitPlan (ambient : OracleSpec.{0, 0} ι) : OracleProtocolSpec → Type 1
  | .pure _ => PUnit
  | .liftBind (.message X) next => (x : X) → CommitPlan ambient (next x)
  | .liftBind (.challenge _) next => CommitPlan ambient (next ())
  | .liftBind (.oracle _ I) next => CommitChoice ambient I × CommitPlan ambient (next ())

/-- The commit plan that keeps every oracle message. -/
def CommitPlan.keepAll : (p : OracleProtocolSpec) → CommitPlan ambient p
  | .pure _ => ⟨⟩
  | .liftBind (.message _) next => fun x => keepAll (next x)
  | .liftBind (.challenge _) next => keepAll (next ())
  | .liftBind (.oracle _ _) next => (.keep, keepAll (next ()))

/-- One entry for each oracle message on the source path `r`, in path order. The type of an entry is
given by `Entry` at the commit choice for that message. -/
@[implicit_reducible]
def PerOracle (Entry : {X : Type} → {I : OracleInterface X} → CommitChoice ambient I → Type) :
    {p : OracleProtocolSpec} → CommitPlan ambient p → Path p → Type
  | .pure _, _, _ => PUnit
  | .liftBind (.message _) next, s, ⟨x, r⟩ => PerOracle Entry (p := next x) (s x) r
  | .liftBind (.challenge _) next, s, ⟨_, r⟩ => PerOracle Entry (p := next ()) s r
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩ =>
    Entry s.1 × PerOracle Entry (p := next ()) s.2 r

/-- The public messages of the commit phases along the source path `r`. -/
abbrev Commitments (s : CommitPlan ambient p) (r : Path p) : Type :=
  PerOracle CommitChoice.Commitment s r

/-- The verifier's views of the commit phases along the source path `r`. -/
abbrev CommitmentViews (s : CommitPlan ambient p) (r : Path p) : Type :=
  PerOracle CommitChoice.CommitmentView s r

/-- The claims about the committed oracle messages along the source path `r`, with one batch for
each of them. -/
abbrev Claims (s : CommitPlan ambient p) (r : Path p) : Type :=
  PerOracle CommitChoice.Claim s r

/-- The public messages in the verifier's views of the commit phases. -/
def CommitmentViews.toCommitments : {p : OracleProtocolSpec} → {s : CommitPlan ambient p} →
    {r : Path p} → CommitmentViews s r → Commitments s r
  | .pure _, _, _, _ => ⟨⟩
  | .liftBind (.message _) next, _, ⟨x, _⟩, views => toCommitments (p := next x) views
  | .liftBind (.challenge _) next, _, ⟨_, _⟩, views => toCommitments (p := next ()) views
  | .liftBind (.oracle _ _) next, _, ⟨_, _⟩, views =>
    (views.1.toCommitment, toCommitments (p := next ()) views.2)

/-- The oracles of the compiled protocol that stand for the source oracle messages along the source
path `r`, in path order (`CommitChoice.commitmentOracles` at each oracle message). -/
@[implicit_reducible]
def commitmentOracles : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) → (r : Path p) →
    Commitments s r → OracleBundle
  | .pure _, _, _, _ => OracleBundle.empty
  | .liftBind (.message _) next, s, ⟨x, r⟩, commitments =>
    commitmentOracles (p := next x) (s x) r commitments
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, commitments =>
    commitmentOracles (p := next ()) s r commitments
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, commitments =>
    (s.1.commitmentOracles commitments.1).sum (commitmentOracles (p := next ()) s.2 r commitments.2)

/-- What the honest prover keeps from the commit phases along the source path `r`. -/
abbrev CommitterStates (s : CommitPlan ambient p) (r : Path p) : Type :=
  PerOracle CommitChoice.CommitterState s r

/-- What the verifier sees of the commit phases that ended in the given states of the committers. -/
def CommitterStates.toViews : {p : OracleProtocolSpec} → {s : CommitPlan ambient p} →
    {r : Path p} → CommitterStates s r → CommitmentViews s r
  | .pure _, _, _, _ => ⟨⟩
  | .liftBind (.message _) next, _, ⟨x, _⟩, states => toViews (p := next x) states
  | .liftBind (.challenge _) next, _, ⟨_, _⟩, states => toViews (p := next ()) states
  | .liftBind (.oracle _ _) next, _, ⟨_, _⟩, states =>
    (states.1.toView, toViews (p := next ()) states.2)

/-- The data of the commitment oracles after an honest run of the commit phases along `r`. A kept
source message is read from `messages`, and the oracle messages of a commit phase are read from the
state of its committer. -/
def CommitterStates.oracles : {p : OracleProtocolSpec} → {s : CommitPlan ambient p} →
    {r : Path p} → (messages : (oracleMessageBundle p r).Data) → (states : CommitterStates s r) →
      (commitmentOracles s r states.toViews.toCommitments).Data
  | .pure _, _, _, _, _ => ()
  | .liftBind (.message _) next, _, ⟨x, _⟩, messages, states =>
    oracles (p := next x) messages states
  | .liftBind (.challenge _) next, _, ⟨_, _⟩, messages, states =>
    oracles (p := next ()) messages states
  | .liftBind (.oracle _ _) next, _, ⟨_, _⟩, messages, states =>
    (states.1.oracles messages.1, oracles (p := next ()) messages.2 states.2)

end Interactive.BCS.General
