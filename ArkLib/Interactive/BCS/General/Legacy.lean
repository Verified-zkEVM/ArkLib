/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.Compiler
public import ArkLib.Interactive.BCS.General.Compiler

/-!
# BCS with functional commitments as a special case of general BCS

`ArkLib.Interactive.BCS.Compiler` commits to every oracle message with a functional commitment and
compiles an oracle protocol to a plain protocol (`BCS.protocol`). This file proves that it is the
special case of the general compiler in which the commit plan commits to every oracle message with
`InteractiveCommitment.ofFunctionalCommitment` and the opening phase is the sequential one.

## Main definitions

* `CommitPlan.ofSchemes`: the commit plan that commits to every oracle message with the functional
  commitment that `BCS.Schemes` assigns to it.

## Main statements

* `protocolWith_ofSchemes_eq_toOracle_protocol`: the two compiled protocols are equal, when the
  plain one is read as an oracle protocol without oracle messages.
* `toPlain_protocolWith_ofSchemes_eq_protocol`: the same as an equality of plain protocols.

## Implementation notes

The general compiler returns an `OracleProtocolSpec` and `BCS.protocol` returns a `ProtocolSpec`.
The first theorem compares them through `ProtocolSpec.toOracle`, which states in addition that the
general protocol has no oracle message in this case. `OracleProtocolSpec.toPlain` in the second
theorem would also turn an oracle message into a public one.

The two claims messages have equal types (`claims_ofSchemes_eq`), but the types are equal only by
recursion on the source protocol. The lemmas about openings therefore relate claims by `HEq`.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Construction 24.1.1.

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

/-- Reading plain protocols as oracle protocols commutes with running one after the other. -/
theorem ProtocolSpec.toOracle_append (q₂ : ProtocolSpec) : (q₁ : ProtocolSpec) →
    toOracle (q₁.append fun _ => q₂) = q₁.toOracle.append fun _ => q₂.toOracle
  | .pure _ => rfl
  | .liftBind (.message X) next =>
    congrArg (FreeM.liftBind (P := OraclePoly) (OraclePos.message X))
      (funext fun x => toOracle_append q₂ (next x))
  | .liftBind (.challenge C) next =>
    congrArg (FreeM.liftBind (P := OraclePoly) (OraclePos.challenge C))
      (funext fun _ => toOracle_append q₂ (next ⟨⟩))

namespace BCS.General

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι}

/-- The commit plan that commits to every oracle message with the functional commitment, the public
parameters and the query comparison that `s` assigns to it. -/
@[implicit_reducible]
def CommitPlan.ofSchemes : {p : OracleProtocolSpec} → BCS.Schemes ambient p → CommitPlan ambient p
  | .pure _, _ => ⟨⟩
  | .liftBind (.message _) next, s => fun x => ofSchemes (p := next x) (s x)
  | .liftBind (.challenge _) next, s => ofSchemes (p := next ()) s
  | .liftBind (.oracle _ _) next, s =>
    (.commit (.ofFunctionalCommitment s.1.fc s.1.pp) s.1.eqQ, ofSchemes (p := next ()) s.2)

/-- The claims for the commit plan `CommitPlan.ofSchemes s` are the claims for `s`. -/
theorem claims_ofSchemes_eq : {p : OracleProtocolSpec} → (s : BCS.Schemes ambient p) →
    (r : Path p) → Claims (CommitPlan.ofSchemes s) r = BCS.Claims s r
  | .pure _, _, _ => rfl
  | .liftBind (.message _) next, s, ⟨x, r⟩ => claims_ofSchemes_eq (p := next x) (s x) r
  | .liftBind (.challenge _) next, s, ⟨_, r⟩ => claims_ofSchemes_eq (p := next ()) s r
  | .liftBind (.oracle _ I) next, s, ⟨_, r⟩ =>
    congrArg (BCS.Claim I × ·) (claims_ofSchemes_eq (p := next ()) s.2 r)

/-- Pairs that are equal up to an equality of the second types have equal components. -/
private theorem fst_eq_and_snd_heq {A B B' : Type} (types : B = B') {c : A × B} {c' : A × B'}
    (h : HEq c c') : c.1 = c'.1 ∧ HEq c.2 c'.2 := by
  subst types
  cases h
  exact ⟨rfl, HEq.rfl⟩

/-- Two protocols that start with a public message are equal if the message types are equal and the
protocols agree after equal messages. -/
private theorem message_congr {A A' : Type} (types : A = A') {k : A → OracleProtocolSpec}
    {k' : A' → OracleProtocolSpec} (h : ∀ x x', HEq x x' → k x = k' x') :
    OracleProtocolSpec.message A k = OracleProtocolSpec.message A' k' := by
  subst types
  exact congrArg (OracleProtocolSpec.message A) (funext fun x => h x x HEq.rfl)

/-- On equal claims, the sequential openings for `CommitPlan.ofSchemes s` are the openings for
`s`. -/
theorem sequentialOpenings_ofSchemes_eq : {p : OracleProtocolSpec} →
    (s : BCS.Schemes ambient p) → (r : Path p) →
    (commitments : Commitments (CommitPlan.ofSchemes s) r) →
    (c : Claims (CommitPlan.ofSchemes s) r) → (c' : BCS.Claims s r) → HEq c c' →
    sequentialOpenings (CommitPlan.ofSchemes s) r commitments c = (BCS.openings s r c').toOracle
  | .pure _, _, _, _, _, _, _ => rfl
  | .liftBind (.message _) next, s, ⟨x, r⟩, commitments, c, c', h =>
    sequentialOpenings_ofSchemes_eq (p := next x) (s x) r commitments c c' h
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, commitments, c, c', h =>
    sequentialOpenings_ofSchemes_eq (p := next ()) s r commitments c c' h
  | .liftBind (.oracle _ I) next, s, ⟨_, r⟩, commitments, c, c', h => by
    obtain ⟨first, rest⟩ :=
      fst_eq_and_snd_heq (A := BCS.Claim I) (claims_ofSchemes_eq (p := next ()) s.2 r) h
    refine Eq.trans ?_ (ProtocolSpec.toOracle_append _ _).symm
    refine congrArg₂ (fun (q₁ q₂ : OracleProtocolSpec) => q₁.append fun _ => q₂) ?_
      (sequentialOpenings_ofSchemes_eq (p := next ()) s.2 r commitments.2 c.2 c'.2 rest)
    exact congrArg
      (fun claim : BCS.Claim I => (s.1.fc.sequentialBatch.openProtocolSpec claim.1).toOracle) first

/-- If the continuations agree, the commit phases for `CommitPlan.ofSchemes s` are the commit phase
of `BCS.commitPhase` for `s`. -/
theorem commitPhase_ofSchemes_eq : {p : OracleProtocolSpec} → (s : BCS.Schemes ambient p) →
    (k : (r : Path p) → Commitments (CommitPlan.ofSchemes s) r → OracleProtocolSpec) →
    (k' : Path p → ProtocolSpec) → (∀ r commitments, k r commitments = (k' r).toOracle) →
    commitPhase (CommitPlan.ofSchemes s) k = (BCS.commitPhase s k').toOracle
  | .pure _, _, _, _, h => h _ _
  | .liftBind (.message X) next, s, k, k', h =>
    congrArg (FreeM.liftBind (P := OraclePoly) (OraclePos.message X)) (funext fun x =>
      commitPhase_ofSchemes_eq (p := next x) (s x) (fun r commitments => k ⟨x, r⟩ commitments)
        (fun r => k' ⟨x, r⟩) fun r commitments => h ⟨x, r⟩ commitments)
  | .liftBind (.challenge C) next, s, k, k', h =>
    congrArg (FreeM.liftBind (P := OraclePoly) (OraclePos.challenge C)) (funext fun _ =>
      commitPhase_ofSchemes_eq (p := next ()) s (fun r commitments => k ⟨(), r⟩ commitments)
        (fun r => k' ⟨(), r⟩) fun r commitments => h ⟨(), r⟩ commitments)
  | .liftBind (.oracle _ _) next, s, k, k', h =>
    congrArg (FreeM.liftBind (P := OraclePoly) (OraclePos.message s.1.fc.Cm)) (funext fun cm =>
      commitPhase_ofSchemes_eq (p := next ()) s.2
        (fun r commitments => k ⟨(), r⟩ (⟨cm, ⟨⟩⟩, commitments))
        (fun r => k' ⟨(), r⟩) fun r commitments => h ⟨(), r⟩ (⟨cm, ⟨⟩⟩, commitments))

/-- BCS with functional commitments is a special case of general BCS. If the commit plan commits to
every oracle message with its functional commitment and the openings run one after the other, the
general compiled protocol is `BCS.protocol s`. In particular it has no oracle message. -/
theorem protocolWith_ofSchemes_eq_toOracle_protocol {p : OracleProtocolSpec}
    (s : BCS.Schemes ambient p) :
    protocolWith (CommitPlan.ofSchemes s) (sequentialOpeningPhase _) =
      (BCS.protocol s).toOracle :=
  commitPhase_ofSchemes_eq s _ _ fun r commitments =>
    message_congr (claims_ofSchemes_eq s r) fun c c' h =>
      sequentialOpenings_ofSchemes_eq s r commitments c c' h

/-- BCS with functional commitments is a special case of general BCS, as an equality of plain
protocols. -/
theorem toPlain_protocolWith_ofSchemes_eq_protocol {p : OracleProtocolSpec}
    (s : BCS.Schemes ambient p) :
    (protocolWith (CommitPlan.ofSchemes s) (sequentialOpeningPhase _)).toPlain =
      BCS.protocol s := by
  rw [protocolWith_ofSchemes_eq_toOracle_protocol, ProtocolSpec.toPlain_toOracle]

end BCS.General

end Interactive
