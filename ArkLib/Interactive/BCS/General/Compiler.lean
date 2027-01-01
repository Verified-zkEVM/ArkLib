/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.General.OpeningPhase

/-!
# The protocol compiled by general BCS

The general BCS compiler turns an oracle protocol `p` into another oracle protocol, following a
commit plan `s`. It has three parts, in this order.

1. **Commit phases.** The source protocol runs, and each oracle message that `s` commits to is
   replaced by the commit phase of its commitment. Kept oracle messages, public messages and
   challenges stay as they are.
2. **Claims.** One public message lists, for each committed oracle message, the queries of the
   source verifier and the claimed answers.
3. **Opening phase.** A protocol proves the claims.

This file defines the compiled protocol spec and reads its runs. `parse` recovers from a view of the
compiled protocol a view of the source protocol, the views of the commit phases, and the view of
what follows. `route` splits the oracle messages of the compiled protocol in the same way: into the
oracles that stand for the source oracle messages and the oracle messages of what follows. The file
contains no prover, no verifier and no security statement.

## Main definitions

* `commitPhase s k`: the source protocol with its commit phases, followed by `k`.
* `protocolWith s phase`: the compiled protocol with the opening phase `phase`.
* `protocol s`: the compiled protocol that opens the committed messages one after the other.
* `parse`: split a view of `commitPhase s k`.
* `route`: split the oracle messages along a view of `commitPhase s k`.

## Main statements

* `protocolWith_sequential_eq_protocol`: with the sequential opening phase, `protocolWith` is
  `protocol`.
* `commitPhase_keepAll`: if every oracle message is kept, the commit phases are the source protocol.

## Implementation notes

`commitPhase` takes the continuation `k` as an argument, because what follows depends on the source
path and on the commitments that occur inside the commit phases.

`parse` and `route` act on views rather than on paths. The compiled verifier receives a view, and
the two parts of a split view have definitionally the paths that the types of `route` mention. A
split of the path would agree with them only up to an equality proof. `splitOracleMessages` makes
the same choice.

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

/-! ### One oracle message -/

namespace CommitChoice

/-- What the compiled protocol does in place of one source oracle message, followed by `k`. A kept
message is sent as an oracle message. For a committed message the commit phase runs. -/
def commitPhase : (choice : CommitChoice ambient I) → (choice.Commitment → OracleProtocolSpec) →
    OracleProtocolSpec
  | .keep, k => .oracle X I (k ⟨⟩)
  | .commit F _, k => F.commitProtocolSpec.append k

/-- Split a view of `choice.commitPhase k` into the view of the commit phase and the view of what
follows. -/
def parse : (choice : CommitChoice ambient I) → (k : choice.Commitment → OracleProtocolSpec) →
    ViewTranscript (choice.commitPhase k) →
      (view : choice.CommitmentView) × ViewTranscript (k view.toCommitment)
  | .keep, _, ⟨_, rest⟩ => ⟨⟨⟩, rest⟩
  | .commit F _, k, v => Generic.Transcript.split F.commitProtocolSpec k v

/-- Split the oracle messages along a view of `choice.commitPhase k` into the oracles that stand for
the source oracle message and the oracle messages of what follows. -/
def route : (choice : CommitChoice ambient I) → (k : choice.Commitment → OracleProtocolSpec) →
    (v : ViewTranscript (choice.commitPhase k)) →
    OracleMap (oracleMessageBundle (choice.commitPhase k) v.path)
      ((choice.commitmentOracles (choice.parse k v).1.toCommitment).sum
        (oracleMessageBundle (k (choice.parse k v).1.toCommitment) (choice.parse k v).2.path))
  | .keep, _, ⟨_, _⟩ => OracleMap.id _
  | .commit F _, k, v => splitOracleMessages F.commitProtocolSpec k v

end CommitChoice

/-! ### The compiled protocol -/

/-- The source protocol with the commit phase of each committed oracle message in place of that
message, followed by `k` at the source path and the commitments of the run. Kept oracle messages,
public messages and challenges stay as they are. -/
def commitPhase : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) →
    ((r : Path p) → Commitments s r → OracleProtocolSpec) → OracleProtocolSpec
  | .pure _, _, k => k ⟨⟩ ⟨⟩
  | .liftBind (.message X) next, s, k =>
    .message X fun x => commitPhase (p := next x) (s x) fun r commitments => k ⟨x, r⟩ commitments
  | .liftBind (.challenge C) next, s, k =>
    .challenge C (commitPhase (p := next ()) s fun r commitments => k ⟨(), r⟩ commitments)
  | .liftBind (.oracle _ _) next, s, k =>
    s.1.commitPhase fun commitment => commitPhase (p := next ()) s.2
      fun r commitments => k ⟨(), r⟩ (commitment, commitments)

/-- The compiled protocol with the opening phase `phase`: the commit phases, one public message with
all claims, and the opening protocol for these claims. -/
def protocolWith (s : CommitPlan ambient p) (phase : OpeningPhase s) : OracleProtocolSpec :=
  commitPhase s fun r commitments => .message (Claims s r) (phase.spec r commitments)

/-- The compiled protocol that opens the committed messages one after the other, in the order of the
source protocol. -/
def protocol (s : CommitPlan ambient p) : OracleProtocolSpec :=
  commitPhase s fun r commitments => .message (Claims s r) (sequentialOpenings s r commitments)

/-- With the sequential opening phase, the compiled protocol opens the committed messages one after
the other. -/
theorem protocolWith_sequential_eq_protocol (s : CommitPlan ambient p) :
    protocolWith s (sequentialOpeningPhase s) = protocol s := rfl

/-- If every oracle message is kept, `commitPhase` is the source protocol followed by the
continuation. -/
theorem commitPhase_keepAll : (p : OracleProtocolSpec) → (k : Path p → OracleProtocolSpec) →
    commitPhase (CommitPlan.keepAll (ambient := ambient) p) (fun r _ => k r) = p.append k
  | .pure _, _ => rfl
  | .liftBind (.message X) next, k =>
    congrArg (FreeM.liftBind (P := OraclePoly) (OraclePos.message X))
      (funext fun x => commitPhase_keepAll (next x) fun r => k ⟨x, r⟩)
  | .liftBind (.challenge C) next, k =>
    congrArg (FreeM.liftBind (P := OraclePoly) (OraclePos.challenge C))
      (funext fun _ => commitPhase_keepAll (next ()) fun r => k ⟨(), r⟩)
  | .liftBind (.oracle X I) next, k =>
    congrArg (FreeM.liftBind (P := OraclePoly) (OraclePos.oracle X I))
      (funext fun _ => commitPhase_keepAll (next ()) fun r => k ⟨(), r⟩)

/-! ### Reading a run of the compiled protocol -/

/-- Split a view of `commitPhase s k` into the view of the source protocol, the views of the commit
phases and the view of the continuation. It assumes nothing about the prover. -/
def parse : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) →
    (k : (r : Path p) → Commitments s r → OracleProtocolSpec) →
    ViewTranscript (commitPhase s k) →
      (v : ViewTranscript p) × (views : CommitmentViews s v.path) ×
        ViewTranscript (k v.path views.toCommitments)
  | .pure _, _, _, rest => ⟨⟨⟩, ⟨⟩, rest⟩
  | .liftBind (.message _) next, s, k, ⟨x, rest⟩ =>
    let ⟨v, views, tail⟩ := parse (p := next x) (s x)
      (fun r commitments => k ⟨x, r⟩ commitments) rest
    ⟨⟨x, v⟩, views, tail⟩
  | .liftBind (.challenge _) next, s, k, ⟨c, rest⟩ =>
    let ⟨v, views, tail⟩ := parse (p := next ()) s
      (fun r commitments => k ⟨(), r⟩ commitments) rest
    ⟨⟨c, v⟩, views, tail⟩
  | .liftBind (.oracle _ _) next, s, k, compiled =>
    let ⟨view, rest⟩ := s.1.parse _ compiled
    let ⟨v, views, tail⟩ := parse (p := next ()) s.2
      (fun r commitments => k ⟨(), r⟩ (view.toCommitment, commitments)) rest
    ⟨⟨(), v⟩, (view, views), tail⟩

/-- Split the oracle messages along a view of `commitPhase s k` into the oracles that stand for the
source oracle messages (`commitmentOracles`) and the oracle messages of the continuation. The
compiled verifier answers the queries of the opening verifier through this map. -/
def route : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) →
    (k : (r : Path p) → Commitments s r → OracleProtocolSpec) →
    (v : ViewTranscript (commitPhase s k)) →
    OracleMap (oracleMessageBundle (commitPhase s k) v.path)
      ((commitmentOracles s (parse s k v).1.path (parse s k v).2.1.toCommitments).sum
        (oracleMessageBundle (k (parse s k v).1.path (parse s k v).2.1.toCommitments)
          (parse s k v).2.2.path))
  | .pure _, _, _, _ => OracleMap.emptyLeft _
  | .liftBind (.message _) next, s, k, ⟨x, rest⟩ =>
    route (p := next x) (s x) (fun r commitments => k ⟨x, r⟩ commitments) rest
  | .liftBind (.challenge _) next, s, k, ⟨_, rest⟩ =>
    route (p := next ()) s (fun r commitments => k ⟨(), r⟩ commitments) rest
  | .liftBind (.oracle _ _) next, s, k, compiled =>
    let first := s.1.route (fun commitment => commitPhase (p := next ()) s.2
      fun r commitments => k ⟨(), r⟩ (commitment, commitments)) compiled
    let rest := route (p := next ()) s.2
      (fun r commitments => k ⟨(), r⟩ ((s.1.parse _ compiled).1.toCommitment, commitments))
      (s.1.parse _ compiled).2
    (OracleMap.sumAssocSymm _ _ _).comp (((OracleMap.id _).par rest).comp first)

end Interactive.BCS.General
