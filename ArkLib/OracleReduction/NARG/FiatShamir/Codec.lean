/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Devon Tuma
-/
module

public import ArkLib.Data.Classes.CloseToUniform
public import ArkLib.OracleReduction.ProtocolSpec.Basic
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.EvalDist.DiscreteTVDistFintype

/-!
# Duplex-sponge Fiat–Shamir codecs

This module defines the message-length interfaces, the round-indexed codec, and the salt
encoding shared with the canonical Fiat–Shamir oracle.
-/

@[expose] public section

namespace ProtocolSpec

/-- **[CO25, Definition 4.1]** Type class for protocol specifications to specify the size of each
  message as a natural number (to be interpreted as a vector of units `U` of the given size for some
  sponge unit `U`).

  `U`-independent so that size-only helpers (e.g. `numPermQueriesProverMessage`) stay free of the
  unit parameter. `Codec pSpec U` extends this class. -/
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
is surjective with an explicit total-variation bias bound. The size classes record the lengths
independently of the sponge alphabet. The projection instances supply the corresponding
`Serialize` and `Deserialize` instances, and `Codec.mk'` assembles a codec from those
instances and the decoding hypotheses.
-/
class Codec {n : ℕ} (pSpec : ProtocolSpec n) (U : Type)
    extends HasProverMessageSize pSpec, HasVerifierMessageSize pSpec where
  /-- **[CO25, Definition 4.1]** `φᵢ : M_{P,i} → Σ^{ℓ_P(i)}` — prover message encoder. -/
  encode : (i : pSpec.MessageIdx) → pSpec.Message i → Vector U (proverMessageSize i)
  encode_injective : ∀ i, Function.Injective (encode i) -- `φᵢ` is injective
  /-- **[CO25, Definition 4.1]** `ψᵢ : Σ^{ℓ_V(i)} → M_{V,i}` — verifier message decoder. -/
  decode : (i : pSpec.ChallengeIdx) → Vector U (verifierMessageSize i) → pSpec.Challenge i
  /-- **[CO25, Definition 4.1]** The bias `ε_{cdc,i}` of the decoder `ψᵢ`. -/
  decodingBias : pSpec.ChallengeIdx → NNReal -- `ε_cdc`
  /-- **[CO25, Definition 4.1]** For every `i`, `decode i` is ε-biased in total variation:
    `discreteTVDist (𝒰 M_{V,i}) (decode_i <$> 𝒰 Σ^{ℓ_V(i)}) ≤ decodingBias i`
    ([CO25, Definition 4.1]). Every `SampleableType` instance samples uniformly, so the statement
    does not depend on the chosen samplers. -/
  decode_isBiased : ∀ (i : pSpec.ChallengeIdx)
      [SampleableType (Vector U (verifierMessageSize i))] [SampleableType (pSpec.Challenge i)],
      discreteTVDist ($ᵗ (pSpec.Challenge i)) (decode i <$> ($ᵗ (Vector U (verifierMessageSize i))))
        ≤ decodingBias i
  /-- **[CO25, Definition 4.1]** For every `i`, `decode i` is surjective: every verifier message has
    at least one encoded preimage. Required for the `ψ⁻¹` sampler in the Section 5.8 reduction. -/
  decode_surjective : ∀ i, Function.Surjective (decode i)

namespace Codec

variable {n : ℕ} {pSpec : ProtocolSpec n} {U : Type}

instance (priority := high) instSerializeMessage [c : Codec pSpec U] (i : pSpec.MessageIdx) :
    Serialize (pSpec.Message i) (Vector U (proverMessageSize i)) where
  serialize := c.encode i

instance (priority := high) instDeserializeChallenge [c : Codec pSpec U] (i : pSpec.ChallengeIdx) :
    Deserialize (pSpec.Challenge i) (Vector U (verifierMessageSize i)) where
  deserialize := c.decode i

section FromSerialization

open MeasureTheory ProbabilityTheory

/-- Finite message alphabets and vectors use the discrete measurable space. -/
local instance (α : Type) : MeasurableSpace α := ⊤

/-- A `Deserialize.CloseToUniform` decoder is `ε / 2`-close to uniform in total variation.
The class bounds the L1 distance of the point masses, which is twice the total variation; this
is the normalization that CO25's codec bias `ε_cdc` (a total variation bound) needs. -/
private theorem discreteTVDist_uniform_deserialize_le {α β : Type} [Fintype α] [Fintype β]
    [SampleableType α] [SampleableType β] [Deserialize α β]
    [h : Deserialize.CloseToUniform α β] :
    discreteTVDist ($ᵗ α) (Deserialize.deserialize <$> ($ᵗ β)) ≤ (h.ε : ℝ) / 2 := by
  unfold discreteTVDist measureTVDist
  refine (Measure.statDist_eq_half_sum_abs _ _).le.trans
    (div_le_div_of_nonneg_right (le_of_eq_of_le ?_ h.ε_close) zero_le_two)
  rw [evalDist_map_of_discrete, SampleableType.evalDist_uniformSample,
    SampleableType.evalDist_uniformSample]

/-- Assemble the codec in **[CO25, Definition 4.1]** from `Serialize` and `Deserialize`
instances and their laws. The deserializer's `CloseToUniform.ε` bounds the L1 distance
of the point masses, so the total-variation bias is `ε / 2`. -/
@[instance_reducible]
noncomputable def mk' {n : ℕ} (pSpec : ProtocolSpec n) (U : Type)
    (mSize : pSpec.MessageIdx → Nat) (cSize : pSpec.ChallengeIdx → Nat)
    [∀ i, Fintype (Vector U (cSize i))] [∀ i, Nonempty (Vector U (cSize i))]
    [∀ i, Fintype (pSpec.Challenge i)] [∀ i, Nonempty (pSpec.Challenge i)]
    [serMsg : ∀ i, Serialize (pSpec.Message i) (Vector U (mSize i))]
    [serMsgInj : ∀ i, Serialize.IsInjective (pSpec.Message i) (Vector U (mSize i))]
    [decVMsg : ∀ i, Deserialize (pSpec.Challenge i) (Vector U (cSize i))]
    [decVMsgUniform : ∀ i, Deserialize.CloseToUniform (pSpec.Challenge i) (Vector U (cSize i))]
    (decVMsgSurj : ∀ i, Function.Surjective ((decVMsg i).deserialize)) :
    Codec pSpec U where
  proverMessageSize := mSize
  verifierMessageSize := cSize
  encode := fun i => (serMsg i).serialize
  encode_injective := fun i => (serMsgInj i).serialize_inj
  decode := fun i => (decVMsg i).deserialize
  decodingBias := fun i => (decVMsgUniform i).ε / 2
  decode_isBiased := fun i => by
    refine (discreteTVDist_uniform_deserialize_le
      (h := decVMsgUniform i)).trans (le_of_eq ?_)
    simp
  decode_surjective := decVMsgSurj

end FromSerialization

end Codec

end ProtocolSpec
