/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Codec
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.EvalDist.DiscreteTVDistFintype
public import VCVio.OracleComp.EvalDist.DiscreteTVDistBind

/-!
# Decoder bias for duplex-sponge Fiat–Shamir

The codec bias is the total-variation distance between a uniform verifier message and the
decoding of a uniform encoded word. `Codec.PathBias` bounds the bias at each node by a shared
sequence of allowances, in verifier-message order. A path with fewer verifier messages uses a
prefix of that sequence.

## Main definitions

* `Codec.PositionBudget`: a shared sequence of allowances covering every protocol branch.
* `Codec.PathBias`: nodewise decoder-bias bounds with one budget for the whole protocol.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

open OracleComp MeasureTheory ProbabilityTheory Interaction PFunctor FreeM Interaction.TwoParty.Lens
open scoped NNReal

namespace Interactive.DuplexSponge.Codec

variable {U : Type}

local instance (α : Type) : MeasurableSpace α := ⊤

/-- The list covers a nodewise cost along every path. Each verifier message consumes the next
allowance. At a prover message, every continuation receives the same remaining allowances. -/
def PositionBudget : (protocol : ProtocolSpec) →
    (ChallengeNode plainRoles protocol → ℝ≥0) → List ℝ≥0 → Prop
  | .pure _, _, _ => True
  | .liftBind (.message _) rest, bound, allowances =>
      ∀ x, PositionBudget (rest x) (fun node => bound (ChallengeNode.child x node)) allowances
  | .liftBind (.challenge _) _, _, [] => False
  | .liftBind (.challenge _) rest, bound, allowance :: allowances =>
      bound ⟨.inl (), rfl⟩ ≤ allowance ∧
        PositionBudget (rest ()) (fun node => bound (ChallengeNode.child () node)) allowances

/-- Bounds the bias of decoding a uniform word at each verifier-message node.
The shared allowances give a finite budget even when the type of all verifier-message nodes
is infinite. -/
structure PathBias (protocol : ProtocolSpec)
    (codec : Codec protocol U) [sampleUnit : SampleableType U]
    [sampleChallenge : ∀ node, SampleableType (challengeSpec plainRoles protocol node)] where
  /-- The total-variation bound at each verifier-message node. -/
  bound : ChallengeNode plainRoles protocol → ℝ≥0
  /-- One allowance per verifier-message position. -/
  allowances : List ℝ≥0
  /-- Every branch's node bounds fit within the allowances. -/
  covers : PositionBudget protocol bound allowances
  /-- Decoding a uniform word is within the node's bound of a uniform verifier message. -/
  decode_isBiased : ∀ node : ChallengeNode plainRoles protocol,
    discreteTVDist ($ᵗ (challengeSpec plainRoles protocol node))
      (codec.decode node <$> ($ᵗ (Vector U (codec.challengeSize node)))) ≤ bound node

/-- Upper bound on the sum of the decoder biases incurred along any protocol path. -/
def PathBias.total {protocol : ProtocolSpec} {codec : Codec protocol U} [SampleableType U]
    [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
    (bias : PathBias protocol codec) : ℝ≥0 :=
  bias.allowances.sum

/-- A decoder-bias bound holds for any other uniform unit sampler, since both samplers have
the same distribution. -/
def PathBias.withUnitSampler {protocol : ProtocolSpec} {codec : Codec protocol U}
    {sampleChallenge : ∀ node, SampleableType (challengeSpec plainRoles protocol node)}
    (sampleUnit sampleUnit' : SampleableType U)
    (bias : @PathBias U protocol codec sampleUnit sampleChallenge) :
    @PathBias U protocol codec sampleUnit' sampleChallenge where
  bound := @PathBias.bound U protocol codec sampleUnit sampleChallenge bias
  allowances := @PathBias.allowances U protocol codec sampleUnit sampleChallenge bias
  covers := @PathBias.covers U protocol codec sampleUnit sampleChallenge bias
  decode_isBiased node := by
    refine (le_of_eq ?_).trans
      (@PathBias.decode_isBiased U protocol codec sampleUnit sampleChallenge bias node)
    refine discreteTVDist.congr_evalDistEq EvalDistEq.rfl (EvalDistEq.map_congr _ ?_)
    exact EvalDistEq.of_evalDist_eq (SampleableType.evalDist_uniformSample_inst_irrel _ _)

end Interactive.DuplexSponge.Codec
