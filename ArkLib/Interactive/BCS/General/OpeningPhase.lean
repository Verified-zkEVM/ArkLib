/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.General.CommitPlan

/-!
# Opening phases

After the commit phases and the claims, the compiled prover must prove that the claimed answers are
the answers of the committed messages. An `OpeningPhase` is one protocol that proves all claims of a
source path. Its verifier queries the oracle messages of the commit phases as input oracles.

`sequentialOpeningPhase` runs the opening protocols of the committed oracle messages one after the
other, in the order in which the source protocol sends the messages. This is the opening phase of
[ChiesaYogev2024, Construction 24.1.1]. An opening phase may instead prove claims about several
committed messages at once, for example through a random linear combination.

## Main definitions

* `OpeningPhase s`: an opening protocol and its verifier for every source path, all commitments and
  all claims of the commit plan `s`.
* `CommitChoice.openProtocolSpec`, `CommitChoice.openVerifier`: the opening protocol and the
  opening verifier for one oracle message. Both are trivial for a kept message.
* `sequentialOpenings`, `sequentialOpenVerifier`: the opening protocols in source order, and their
  verifier.
* `sequentialOpeningPhase`: the two together as an opening phase.

## Implementation notes

The opening protocol is indexed by the public messages of the commit phases, and its verifier reads
the views of the commit phases, which also contain the challenges. See the notes of
`ArkLib.Interactive.BCS.General.CommitPlan`.

Each verifier in the sequence sees only the oracles of its own commit phase, while the whole phase
has the oracles of all commit phases as input oracles. `AmbientOracleVerifier.passThrough` hands the
oracles of the later commit phases on to the later verifiers.

## References

* [Ben-Sasson, E., Chiesa, A., and Spooner, N., *Interactive Oracle Proofs*][BCS16]
* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Construction 24.1.1.
* [Chiesa, A., Guan, Z., Knabenhans, C., and Yu, Z.,
  *On the Fiat–Shamir Security of Succinct Arguments from Functional Commitments*][CGKY25]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive.BCS.General

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {X : Type} {I : OracleInterface X}
  {p : OracleProtocolSpec}

/-- One protocol that proves all claims along a source path, with its verifier. -/
structure OpeningPhase (s : CommitPlan ambient p) where
  /-- The opening protocol. It may depend on the public messages of the source path and of the
  commit phases, and on the claims. -/
  spec : (r : Path p) → Commitments s r → Claims s r → OracleProtocolSpec
  /-- The verifier of the opening protocol. It reads the source path, the views of the commit phases
  and the claims, and it queries the commitment oracles as input oracles. It accepts with output
  `PUnit.unit` or rejects. -/
  verifier : (r : Path p) → (views : CommitmentViews s r) → (c : Claims s r) →
    AmbientOracleVerifier ambient (spec r views.toCommitments c) PUnit PUnit
      (commitmentOracles s r views.toCommitments) OracleBundle.empty

/-! ### The opening of one oracle message -/

namespace CommitChoice

/-- The opening protocol for the claims about one oracle message. A kept oracle message has no
claims and its opening protocol is empty. -/
def openProtocolSpec : (choice : CommitChoice ambient I) → choice.Commitment → choice.Claim →
    OracleProtocolSpec
  | .keep, _, _ => .done
  | .commit F _, commitment, c => F.openProtocolSpec commitment c

/-- The opening verifier for the claims about one oracle message. It accepts at once if the message
is kept. -/
def openVerifier : (choice : CommitChoice ambient I) → (view : choice.CommitmentView) →
    (c : choice.Claim) →
    AmbientOracleVerifier ambient (choice.openProtocolSpec view.toCommitment c) PUnit PUnit
      (choice.commitmentOracles view.toCommitment) OracleBundle.empty
  | .keep, _, _ => ⟨fun _ _ => pure ⟨⟩, fun _ _ => OracleMap.toEmpty _⟩
  | .commit F _, view, c => F.openVerifier view c

end CommitChoice

/-! ### Sequential openings -/

/-- The opening protocols of the committed oracle messages along the source path, one after the
other in path order. Each of them proves the claims about its own message. -/
def sequentialOpenings : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) → (r : Path p) →
    Commitments s r → Claims s r → OracleProtocolSpec
  | .pure _, _, _, _, _ => .done
  | .liftBind (.message _) next, s, ⟨x, r⟩, commitments, c =>
    sequentialOpenings (p := next x) (s x) r commitments c
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, commitments, c =>
    sequentialOpenings (p := next ()) s r commitments c
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, commitments, c =>
    (s.1.openProtocolSpec commitments.1 c.1).append fun _ =>
      sequentialOpenings (p := next ()) s.2 r commitments.2 c.2

/-- The verifier of `sequentialOpenings`. It runs the opening verifiers in the same order, each on
its part of the view and with the oracles of its own commit phase, and rejects as soon as one of
them rejects. -/
def sequentialOpenVerifier : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) →
    (r : Path p) → (views : CommitmentViews s r) → (c : Claims s r) →
    AmbientOracleVerifier ambient (sequentialOpenings s r views.toCommitments c) PUnit PUnit
      (commitmentOracles s r views.toCommitments) OracleBundle.empty
  | .pure _, _, _, _, _ => ⟨fun _ _ => pure ⟨⟩, fun _ _ => OracleMap.toEmpty _⟩
  | .liftBind (.message _) next, s, ⟨x, r⟩, views, c =>
    sequentialOpenVerifier (p := next x) (s x) r views c
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, views, c =>
    sequentialOpenVerifier (p := next ()) s r views c
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, views, c =>
    ((s.1.openVerifier views.1 c.1).passThrough _).append
      (fun _ => sequentialOpenVerifier (p := next ()) s.2 r views.2 c.2) (.ofEmpty _ _)

/-- The sequential opening phase: every committed oracle message is opened on its own, in the order
of the source protocol. -/
def sequentialOpeningPhase (s : CommitPlan ambient p) : OpeningPhase s where
  spec := sequentialOpenings s
  verifier := sequentialOpenVerifier s

end Interactive.BCS.General
