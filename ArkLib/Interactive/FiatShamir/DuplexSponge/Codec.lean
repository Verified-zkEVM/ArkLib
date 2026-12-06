/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Protocol

/-!
# Duplex-sponge codecs for interaction protocols

Message and challenge nodes are indexed by their occurrence in the interaction tree. This
allows the codec to follow protocols that start or end with either party and to depend on
earlier prover messages, without fixing a round schedule.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open Interaction.TwoParty.Lens

/-- An occurrence of a prover-message node in an interaction protocol. -/
abbrev MessageNode (protocol : Protocol) :=
  {node : Node protocol // owner plainRoles (node.position protocol) = .sender}

/-- Fixed-length encodings for prover messages and decodings for verifier challenges. -/
structure Codec (protocol : Protocol) (U : Type) where
  /-- Encoded length at each prover-message occurrence. -/
  messageSize : MessageNode protocol → Nat
  /-- Encoded length at each verifier-challenge occurrence. -/
  challengeSize : ChallengeNode plainRoles protocol → Nat
  /-- Encode a prover message at its occurrence. -/
  encode : (node : MessageNode protocol) →
    Move plainRoles (node.val.position protocol) → Vector U (messageSize node)
  /-- The message encoding preserves the original message. -/
  encode_injective : ∀ node, Function.Injective (encode node)
  /-- Decode squeezed units into a verifier challenge at its occurrence. -/
  decode : (node : ChallengeNode plainRoles protocol) →
    Vector U (challengeSize node) → Move plainRoles (node.val.position protocol)
  /-- Every verifier challenge has an encoded preimage. -/
  decode_surjective : ∀ node, Function.Surjective (decode node)

namespace Codec

/-- Restrict a codec to the subtree selected by one protocol branch. -/
def child {U : Type} {a : PlainPos} {next : PlainPoly.B a → Protocol}
    (parent : Codec (.liftBind a next) U) (branch : PlainPoly.B a) :
    Codec (next branch) U where
  messageSize node := parent.messageSize ⟨.inr ⟨branch, node.val⟩, node.property⟩
  challengeSize node := parent.challengeSize ⟨.inr ⟨branch, node.val⟩, node.property⟩
  encode node := parent.encode ⟨.inr ⟨branch, node.val⟩, node.property⟩
  encode_injective node := parent.encode_injective ⟨.inr ⟨branch, node.val⟩, node.property⟩
  decode node := parent.decode ⟨.inr ⟨branch, node.val⟩, node.property⟩
  decode_surjective node :=
    parent.decode_surjective ⟨.inr ⟨branch, node.val⟩, node.property⟩

end Codec

end Interactive.DuplexSponge
