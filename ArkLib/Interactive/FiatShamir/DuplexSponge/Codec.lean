/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Devon Tuma
-/
module

public import ArkLib.Interactive.ProtocolSpec

/-!
# Duplex-sponge codecs for interaction protocols

Prover and verifier messages are indexed by their occurrence in the interaction tree. The
codec follows protocols that start or end with either party, and its encoded lengths can
depend on earlier prover messages. Parsing recovers prover messages from their encodings.
The decoder is surjective so that the simulator can sample a preimage of each verifier message.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25],
  Definition 4.1 and Lemma 3.2.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open Interaction.TwoParty.Lens

/-- An occurrence of a prover-message node in an interaction protocol. -/
abbrev MessageNode (protocol : ProtocolSpec) :=
  {node : Node protocol // owner plainRoles (node.position protocol) = .sender}

/-- Fixed-length encodings for prover messages and decodings for verifier challenges. -/
structure Codec (protocol : ProtocolSpec) (U : Type) where
  /-- Encoded length at each prover-message occurrence. -/
  messageSize : MessageNode protocol → Nat
  /-- Encoded length at each verifier-challenge occurrence. -/
  challengeSize : ChallengeNode plainRoles protocol → Nat
  /-- Encode a prover message at its occurrence. -/
  encode : (node : MessageNode protocol) →
    Move plainRoles (node.val.position protocol) → Vector U (messageSize node)
  /-- Parse a prover message from its encoding. Reject words outside the image of `encode`. -/
  parse : (node : MessageNode protocol) →
    Vector U (messageSize node) → Option (Move plainRoles (node.val.position protocol))
  /-- Parsing an encoded message recovers that message. -/
  parse_encode : ∀ node message, parse node (encode node message) = some message
  /-- A successful parse encodes back to the original word. -/
  encode_of_parse_eq_some : ∀ node word message,
    parse node word = some message → encode node message = word
  /-- Decode squeezed units into a verifier challenge at its occurrence. -/
  decode : (node : ChallengeNode plainRoles protocol) →
    Vector U (challengeSize node) → Move plainRoles (node.val.position protocol)
  /-- Every verifier message has a preimage from which the simulator can sample. -/
  decode_surjective : ∀ node, Function.Surjective (decode node)

namespace Codec

/-- Encodings are injective because each encoded message parses to its original value. -/
theorem encode_injective {U : Type} {protocol : ProtocolSpec} (codec : Codec protocol U)
    (node : MessageNode protocol) : Function.Injective (codec.encode node) := by
  intro x y h
  exact Option.some.inj (by simpa only [codec.parse_encode] using congrArg (codec.parse node) h)

/-- Restrict a codec to the subtree selected by one protocol branch. -/
def child {U : Type} {a : PlainPos} {next : PlainPoly.B a → ProtocolSpec}
    (parent : Codec (.liftBind a next) U) (branch : PlainPoly.B a) :
    Codec (next branch) U where
  messageSize node := parent.messageSize ⟨.inr ⟨branch, node.val⟩, node.property⟩
  challengeSize node := parent.challengeSize ⟨.inr ⟨branch, node.val⟩, node.property⟩
  encode node := parent.encode ⟨.inr ⟨branch, node.val⟩, node.property⟩
  parse node := parent.parse ⟨.inr ⟨branch, node.val⟩, node.property⟩
  parse_encode node := parent.parse_encode ⟨.inr ⟨branch, node.val⟩, node.property⟩
  encode_of_parse_eq_some node :=
    parent.encode_of_parse_eq_some ⟨.inr ⟨branch, node.val⟩, node.property⟩
  decode node := parent.decode ⟨.inr ⟨branch, node.val⟩, node.property⟩
  decode_surjective node :=
    parent.decode_surjective ⟨.inr ⟨branch, node.val⟩, node.property⟩

end Codec

end Interactive.DuplexSponge
