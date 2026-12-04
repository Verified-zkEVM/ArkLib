/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Devon Tuma
-/
module

public import ArkLib.Data.Classes.CloseToUniform
public import ArkLib.OracleReduction.NARG.FiatShamir.Codec
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.EvalDist.DiscreteTVDistFintype

/-!
# Decoder bias for duplex-sponge Fiat–Shamir

A bound is attached to the decoder of a specified codec and measured in total variation.

## Main definitions

* `ProtocolSpec.Codec.DecoderBias` gives a bound for each verifier-message round.
* `ProtocolSpec.Codec.DecoderBias.ofCloseToUniform` converts the deserializer's L1 bound
  to a total-variation bound.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

open OracleComp MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProtocolSpec.Codec

variable {n : ℕ} {pSpec : ProtocolSpec n} {U : Type}

/-- **[CO25, Definition 4.1]** Per-round total-variation bounds for the decoder of `codec`. -/
structure DecoderBias (codec : Codec pSpec U) where
  /-- The bound `ε_{cdc,i}` for the verifier message at round `i`. -/
  bound : pSpec.ChallengeIdx → ℝ≥0
  /-- Decoding a uniform word yields a verifier message within `bound i` of uniform. -/
  decode_isBiased : ∀ (i : pSpec.ChallengeIdx)
      [SampleableType (Vector U (codec.verifierMessageSize i))]
      [SampleableType (pSpec.Challenge i)],
      discreteTVDist ($ᵗ (pSpec.Challenge i))
        (codec.decode i <$> ($ᵗ (Vector U (codec.verifierMessageSize i)))) ≤ bound i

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

/-- The total-variation bias is half the L1 bound supplied by each deserializer. -/
noncomputable def DecoderBias.ofCloseToUniform [codec : Codec pSpec U]
    [∀ i, Fintype (Vector U (codec.verifierMessageSize i))]
    [∀ i, Nonempty (Vector U (codec.verifierMessageSize i))]
    [∀ i, Fintype (pSpec.Challenge i)] [∀ i, Nonempty (pSpec.Challenge i)]
    [uniformity : ∀ i, Deserialize.CloseToUniform
      (pSpec.Challenge i) (Vector U (codec.verifierMessageSize i))] : DecoderBias codec where
  bound := fun i => (uniformity i).ε / 2
  decode_isBiased := fun i => by
    refine (discreteTVDist_uniform_deserialize_le (h := uniformity i)).trans (le_of_eq ?_)
    simp

end ProtocolSpec.Codec
