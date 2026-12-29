/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.ProtocolSpec

/-!
# Fixed schedules for duplex-sponge soundness proofs

A static protocol fixes the direction and type of every move before execution. The soundness
proof uses this embedding into the native protocol tree to index verifier messages by position
and to recover their positions from the lengths of encoded sponge traces.

## Main definitions

* `StaticProtocol.toProtocol`: embed the fixed schedule in the native interaction tree.
* `StaticProtocol.challengePosition`: index a verifier-message node in schedule order.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

namespace Interactive.DuplexSponge

open Interaction PFunctor FreeM Interaction.TwoParty.Lens

/-- A finite protocol whose later move types do not depend on prover messages. -/
inductive StaticProtocol : Type 1 where
  | done : StaticProtocol
  | message (X : Type) (tail : StaticProtocol) : StaticProtocol
  | challenge (C : Type) (tail : StaticProtocol) : StaticProtocol

namespace StaticProtocol

/-- Embed a static schedule in the interaction tree. -/
def toProtocol : StaticProtocol → ProtocolSpec
  | .done => .done
  | .message X tail => .message X fun _ => tail.toProtocol
  | .challenge C tail => .challenge C tail.toProtocol

/-- The finite number of verifier-challenge positions in a static schedule. -/
def challengeCount : StaticProtocol → Nat
  | .done => 0
  | .message _ tail => tail.challengeCount
  | .challenge _ tail => tail.challengeCount + 1

/-- Forget the preceding prover-message values of a challenge node and keep its fixed position. -/
def challengePosition : (schedule : StaticProtocol) →
    ChallengeNode plainRoles schedule.toProtocol → Fin schedule.challengeCount
  | .done, node => node.val.elim
  | .message _ _, ⟨.inl (), h⟩ => nomatch h
  | .message _ tail, ⟨.inr ⟨_, node⟩, h⟩ =>
      tail.challengePosition ⟨node, h⟩
  | .challenge _ _, ⟨.inl (), _⟩ => ⟨0, Nat.zero_lt_succ _⟩
  | .challenge _ tail, ⟨.inr ⟨⟨⟩, node⟩, h⟩ =>
      (tail.challengePosition ⟨node, h⟩).succ

end StaticProtocol

end Interactive.DuplexSponge
