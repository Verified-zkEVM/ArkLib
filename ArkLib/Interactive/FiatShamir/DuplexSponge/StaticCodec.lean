/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Codec
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.StaticProtocol

/-!
# Position-indexed codec for static protocols

[CO25, Construction 4.3] fixes the encoding and decoding function at each move position. The
generic tree codec can depend on earlier prover messages; this recursive codec records the
stronger fixed-position condition that the soundness proof uses to parse squeeze inputs: the
encoded size and the encoder or decoder at each position do not depend on earlier messages.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

namespace Interactive.DuplexSponge

open Interaction PFunctor FreeM Interaction.TwoParty.Lens

/-- One encoder or decoder per fixed move of a static protocol. -/
inductive StaticCodec (U : Type) : StaticProtocol → Type 1 where
  | done : StaticCodec U .done
  | message {X : Type} {tail : StaticProtocol} (size : Nat)
      (encode : X → Vector U size) (parse : Vector U size → Option X)
      (parse_encode : ∀ x, parse (encode x) = some x)
      (encode_of_parse_eq_some : ∀ {v x}, parse v = some x → encode x = v)
      (next : StaticCodec U tail) : StaticCodec U (.message X tail)
  | challenge {C : Type} {tail : StaticProtocol} (size : Nat)
      (decode : Vector U size → C) (decode_surjective : Function.Surjective decode)
      (next : StaticCodec U tail) : StaticCodec U (.challenge C tail)

namespace StaticCodec

variable {U : Type}

/-- Interpret one fixed-position codec as a codec at every interaction-tree node. -/
def toCodec : (schedule : StaticProtocol) → StaticCodec U schedule →
    Codec schedule.toProtocol U
  | .done, .done =>
      { messageSize := fun node => node.val.elim
        challengeSize := fun node => node.val.elim
        encode := fun node => node.val.elim
        parse := fun node => node.val.elim
        parse_encode := fun node => node.val.elim
        encode_of_parse_eq_some := fun node => node.val.elim
        decode := fun node => node.val.elim
        decode_surjective := fun node => node.val.elim }
  | .message _ tail, .message size encode parse parse_encode encode_of_parse_eq_some next =>
      let tailCodec := toCodec tail next
      { messageSize := fun ⟨node, h⟩ =>
          match node with
          | .inl _ => size
          | .inr ⟨_, node⟩ => tailCodec.messageSize ⟨node, h⟩
        challengeSize := fun ⟨node, h⟩ =>
          match node with
          | .inl _ => nomatch h
          | .inr ⟨_, node⟩ => tailCodec.challengeSize ⟨node, h⟩
        encode := fun ⟨node, h⟩ move =>
          match node with
          | .inl _ => encode move
          | .inr ⟨_, node⟩ => tailCodec.encode ⟨node, h⟩ move
        parse := fun ⟨node, h⟩ word =>
          match node with
          | .inl _ => parse word
          | .inr ⟨_, node⟩ => tailCodec.parse ⟨node, h⟩ word
        parse_encode := fun ⟨node, h⟩ move =>
          match node with
          | .inl _ => parse_encode move
          | .inr ⟨_, node⟩ => tailCodec.parse_encode ⟨node, h⟩ move
        encode_of_parse_eq_some := fun ⟨node, h⟩ word move hp =>
          match node with
          | .inl _ => encode_of_parse_eq_some hp
          | .inr ⟨_, node⟩ => tailCodec.encode_of_parse_eq_some ⟨node, h⟩ word move hp
        decode := fun ⟨node, h⟩ =>
          match node with
          | .inl _ => nomatch h
          | .inr ⟨_, node⟩ => tailCodec.decode ⟨node, h⟩
        decode_surjective := fun ⟨node, h⟩ =>
          match node with
          | .inl _ => nomatch h
          | .inr ⟨_, node⟩ => tailCodec.decode_surjective ⟨node, h⟩ }
  | .challenge _ tail, .challenge size decode surj next =>
      let tailCodec := toCodec tail next
      { messageSize := fun ⟨node, h⟩ =>
          match node with
          | .inl _ => nomatch h
          | .inr ⟨⟨⟩, node⟩ => tailCodec.messageSize ⟨node, h⟩
        challengeSize := fun ⟨node, h⟩ =>
          match node with
          | .inl _ => size
          | .inr ⟨⟨⟩, node⟩ => tailCodec.challengeSize ⟨node, h⟩
        encode := fun ⟨node, h⟩ =>
          match node with
          | .inl _ => nomatch h
          | .inr ⟨⟨⟩, node⟩ => tailCodec.encode ⟨node, h⟩
        parse := fun ⟨node, h⟩ =>
          match node with
          | .inl _ => nomatch h
          | .inr ⟨⟨⟩, node⟩ => tailCodec.parse ⟨node, h⟩
        parse_encode := fun ⟨node, h⟩ =>
          match node with
          | .inl _ => nomatch h
          | .inr ⟨⟨⟩, node⟩ => tailCodec.parse_encode ⟨node, h⟩
        encode_of_parse_eq_some := fun ⟨node, h⟩ =>
          match node with
          | .inl _ => nomatch h
          | .inr ⟨⟨⟩, node⟩ => tailCodec.encode_of_parse_eq_some ⟨node, h⟩
        decode := fun ⟨node, h⟩ move =>
          match node with
          | .inl _ => decode move
          | .inr ⟨⟨⟩, node⟩ => tailCodec.decode ⟨node, h⟩ move
        decode_surjective := fun ⟨node, h⟩ =>
          match node with
          | .inl _ => surj
          | .inr ⟨⟨⟩, node⟩ => tailCodec.decode_surjective ⟨node, h⟩ }

end StaticCodec

end Interactive.DuplexSponge
