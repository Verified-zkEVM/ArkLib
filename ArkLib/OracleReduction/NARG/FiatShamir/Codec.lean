/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Devon Tuma
-/
module

public import ArkLib.OracleReduction.ProtocolSpec.Basic
public import CompPoly.Data.Classes.Serialize

/-!
# Duplex-sponge Fiat–Shamir codecs

This module defines the message-length interfaces and the round-indexed codec for
encoding prover messages and decoding verifier messages.
-/

@[expose] public section

namespace ProtocolSpec

/-- **[CO25, Definition 4.1]** Type class for protocol specifications to specify the size of each
  message as a natural number (to be interpreted as a vector of units `U` of the given size for some
  sponge unit `U`).

  `U`-independent so that size-only helpers stay free of the unit parameter.
  `Codec pSpec U` extends this class. -/
class HasProverMessageSize {n : ℕ} (pSpec : ProtocolSpec n) where
  /-- The number of sponge units in the encoded prover message. -/
  proverMessageSize : pSpec.MessageIdx → Nat

export HasProverMessageSize (proverMessageSize)

/-- **[CO25, Definition 4.1]** Type class for protocol specifications to specify the size of each
  verifier message as a natural number (to be interpreted as a vector of units `U` of the given size
  for some sponge unit `U`).

  The length is independent of the sponge alphabet. `Codec pSpec U` extends this class. -/
class HasVerifierMessageSize {n : ℕ} (pSpec : ProtocolSpec n) where
  /-- The number of sponge units squeezed before decoding the verifier message. -/
  verifierMessageSize : pSpec.ChallengeIdx → Nat

export HasVerifierMessageSize (verifierMessageSize)

/-- **[CO25, Definition 4.1]** Per-round encoding and decoding for duplex-sponge Fiat–Shamir.

Each prover message has an injective fixed-length encoding, and each verifier-message decoder
is surjective. The size classes record the lengths independently of the sponge alphabet.
The projection instances supply the corresponding `Serialize` and `Deserialize` instances,
and `Codec.mk'` assembles a codec from those instances and their laws.
-/
class Codec {n : ℕ} (pSpec : ProtocolSpec n) (U : Type)
    extends HasProverMessageSize pSpec, HasVerifierMessageSize pSpec where
  /-- **[CO25, Definition 4.1]** `φᵢ : M_{P,i} → Σ^{ℓ_P(i)}` — prover message encoder. -/
  encode : (i : pSpec.MessageIdx) → pSpec.Message i → Vector U (proverMessageSize i)
  encode_injective : ∀ i, Function.Injective (encode i) -- `φᵢ` is injective
  /-- **[CO25, Definition 4.1]** `ψᵢ : Σ^{ℓ_V(i)} → M_{V,i}` — verifier message decoder. -/
  decode : (i : pSpec.ChallengeIdx) → Vector U (verifierMessageSize i) → pSpec.Challenge i
  /-- **[CO25, Lemma 3.2 and §5.8]** For every `i`, `decode i` is surjective: every verifier
    message has at least one encoded preimage. Required for the `ψ⁻¹` sampler in the Section 5.8
    reduction. -/
  decode_surjective : ∀ i, Function.Surjective (decode i)

namespace Codec

variable {n : ℕ} {pSpec : ProtocolSpec n} {U : Type}

/-- Use the codec’s round encoder to serialize a prover message. -/
instance (priority := high) instSerializeMessage [c : Codec pSpec U] (i : pSpec.MessageIdx) :
    Serialize (pSpec.Message i) (Vector U (proverMessageSize i)) where
  serialize := c.encode i

/-- Use the codec’s round decoder to deserialize a verifier challenge. -/
instance (priority := high) instDeserializeChallenge [c : Codec pSpec U] (i : pSpec.ChallengeIdx) :
    Deserialize (pSpec.Challenge i) (Vector U (verifierMessageSize i)) where
  deserialize := c.decode i

/-- Assemble the codec in **[CO25, Definition 4.1]** from `Serialize` and `Deserialize`
instances and their laws. -/
@[instance_reducible]
def mk' {n : ℕ} (pSpec : ProtocolSpec n) (U : Type)
    (mSize : pSpec.MessageIdx → Nat) (cSize : pSpec.ChallengeIdx → Nat)
    [serMsg : ∀ i, Serialize (pSpec.Message i) (Vector U (mSize i))]
    [serMsgInj : ∀ i, Serialize.IsInjective (pSpec.Message i) (Vector U (mSize i))]
    [decVMsg : ∀ i, Deserialize (pSpec.Challenge i) (Vector U (cSize i))]
    (decVMsgSurj : ∀ i, Function.Surjective ((decVMsg i).deserialize)) :
    Codec pSpec U where
  proverMessageSize := mSize
  verifierMessageSize := cSize
  encode := fun i => (serMsg i).serialize
  encode_injective := fun i => (serMsgInj i).serialize_inj
  decode := fun i => (decVMsg i).deserialize
  decode_surjective := decVMsgSurj

end Codec

end ProtocolSpec
