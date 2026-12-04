/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Protocol

/-!
# Static protocols for duplex-sponge Fiat–Shamir

A static protocol fixes the direction and type of every move before execution. It embeds into
the interaction tree and can start or end with either party. The proof-only DSFS prover
uses this schedule to stop after the last prover message, as in [CO25, Construction 4.3].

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
def toProtocol : StaticProtocol → Protocol
  | .done => .done
  | .message X tail => .message X fun _ => tail.toProtocol
  | .challenge C tail => .challenge C tail.toProtocol

/-- Whether the schedule still has a prover message. -/
def hasMessage : StaticProtocol → Bool
  | .done => false
  | .message _ _ => true
  | .challenge _ tail => tail.hasMessage

/-- Whether a verifier challenge precedes some later prover message. -/
def hasChallengeBeforeMessage : StaticProtocol → Bool
  | .done => false
  | .message _ tail => tail.hasChallengeBeforeMessage
  | .challenge _ tail => tail.hasMessage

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

/-- The unique path through a suffix containing only verifier challenges. -/
def pathWithoutMessages : (schedule : StaticProtocol) →
    schedule.hasMessage = false → Path schedule.toProtocol
  | .done, _ => ⟨⟩
  | .message _ _, h => by cases h
  | .challenge _ tail, h => ⟨⟨⟩, tail.pathWithoutMessages h⟩

end StaticProtocol

end Interactive.DuplexSponge
