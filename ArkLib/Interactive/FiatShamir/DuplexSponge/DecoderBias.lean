/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Data.Classes.CloseToUniform
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Codec
public import ArkLib.Interactive.Security.Implications.RoundByRound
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
* `Codec.PathBias.total`: sum of the allowances along any protocol path.
* `Codec.PathBias.max`: maximum allowance across all verifier-message positions.
* `Codec.PathBias.ofCloseToUniform`: converts nodewise `Deserialize.CloseToUniform` L1 bounds
  into total-variation bounds (`ε / 2`).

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

/-- Maximum decoder-bias allowance across all verifier-message positions. -/
def PathBias.max {protocol : ProtocolSpec} {codec : Codec protocol U} [SampleableType U]
    [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
    (bias : PathBias protocol codec) : ℝ≥0 :=
  bias.allowances.foldl Max.max 0

private theorem le_foldl_max (a : ℝ≥0) (xs : List ℝ≥0) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih (max a x))

private theorem PositionBudget.bound_le_foldl_max_aux :
    ∀ {protocol : ProtocolSpec} {bound : ChallengeNode plainRoles protocol → ℝ≥0}
      {allowances : List ℝ≥0} (acc : ℝ≥0),
      PositionBudget protocol bound allowances →
      ∀ node, bound node ≤ allowances.foldl max acc
  | .pure _, _, _, _, _, node => node.val.elim
  | .liftBind (.message _) _, _, _, _, _, ⟨.inl (), h⟩ => nomatch h
  | .liftBind (.message _) _, _, _, acc, covers, ⟨.inr ⟨x, node⟩, h⟩ =>
      PositionBudget.bound_le_foldl_max_aux acc (covers x) ⟨node, h⟩
  | .liftBind (.challenge _) _, _, [], _, covers, _ => False.elim covers
  | .liftBind (.challenge _) _, _, allowance :: allowances, acc, covers, ⟨.inl (), h⟩ => by
      cases h
      exact covers.1.trans ((le_max_right acc allowance).trans
        (le_foldl_max (max acc allowance) allowances))
  | .liftBind (.challenge _) _, _, allowance :: _, acc, covers, ⟨.inr ⟨(), node⟩, h⟩ =>
      PositionBudget.bound_le_foldl_max_aux (max acc allowance) covers.2 ⟨node, h⟩

/-- Every node bound covered by `PositionBudget` is at most the maximum allowance. -/
theorem PositionBudget.bound_le_foldl_max {protocol : ProtocolSpec}
    {bound : ChallengeNode plainRoles protocol → ℝ≥0} {allowances : List ℝ≥0}
    (covers : PositionBudget protocol bound allowances)
    (node : ChallengeNode plainRoles protocol) :
    bound node ≤ allowances.foldl max 0 :=
  PositionBudget.bound_le_foldl_max_aux 0 covers node

/-- Every node's decoder-bias bound is at most `bias.max`. -/
theorem PathBias.bound_le_max {protocol : ProtocolSpec} {codec : Codec protocol U}
    [SampleableType U] [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
    (bias : PathBias protocol codec) (node : ChallengeNode plainRoles protocol) :
    bias.bound node ≤ bias.max :=
  bias.covers.bound_le_foldl_max node

/-- Along any protocol path, the sum of the node bounds covered by `PositionBudget` is at most
`allowances.sum`. -/
theorem PositionBudget.sum_path_le :
    ∀ {protocol : ProtocolSpec} {bound : ChallengeNode plainRoles protocol → ℝ≥0}
      {allowances : List ℝ≥0},
      PositionBudget protocol bound allowances →
      ∀ path : Path protocol,
        ∑ node ∈ challengeNodesOn plainRoles protocol path, bound node ≤ allowances.sum
  | .pure _, _, _, _, _ => by rw [challengeNodesOn_pure]; simp
  | .liftBind (.message _) _, _, _, covers, ⟨x, path⟩ => by
      rw [sum_challengeNodesOn_sender rfl]
      exact PositionBudget.sum_path_le (covers x) path
  | .liftBind (.challenge _) _, _, [], covers, _ => False.elim covers
  | .liftBind (.challenge _) _, _, _ :: _, covers, ⟨⟨⟩, path⟩ => by
      rw [sum_challengeNodesOn_receiver rfl, List.sum_cons]
      exact add_le_add covers.1 (PositionBudget.sum_path_le covers.2 path)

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

/-- A `Deserialize.CloseToUniform` decoder is `ε / 2`-close to uniform in total variation.
The class bounds the L1 distance of the point masses, which is twice the total variation. -/
theorem discreteTVDist_uniform_deserialize_le {α β : Type} [Fintype α] [Fintype β]
    [SampleableType α] [SampleableType β] [Deserialize α β]
    [h : Deserialize.CloseToUniform α β] :
    discreteTVDist ($ᵗ α) (Deserialize.deserialize <$> ($ᵗ β)) ≤ (h.ε : ℝ) / 2 := by
  unfold discreteTVDist measureTVDist
  refine (Measure.statDist_eq_half_sum_abs _ _).le.trans
    (div_le_div_of_nonneg_right (le_of_eq_of_le ?_ h.ε_close) zero_le_two)
  rw [evalDist_map_of_discrete, SampleableType.evalDist_uniformSample,
    SampleableType.evalDist_uniformSample]

/-- Construct a `PathBias` from nodewise `Deserialize.CloseToUniform` bounds, halving each L1
bound into a total-variation bound. -/
noncomputable def PathBias.ofCloseToUniform {protocol : ProtocolSpec}
    (codec : Codec protocol U) [SampleableType U]
    [∀ node, Fintype (Vector U (codec.challengeSize node))]
    [∀ node, Fintype (challengeSpec plainRoles protocol node)]
    [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
    [∀ node, Deserialize (challengeSpec plainRoles protocol node)
      (Vector U (codec.challengeSize node))]
    (uniformity : ∀ node, Deserialize.CloseToUniform
      (challengeSpec plainRoles protocol node) (Vector U (codec.challengeSize node)))
    (hdecode : ∀ node, codec.decode node =
      Deserialize.deserialize (α := challengeSpec plainRoles protocol node))
    (allowances : List ℝ≥0)
    (covers : PositionBudget protocol (fun node => (uniformity node).ε / 2) allowances) :
    PathBias protocol codec where
  bound := fun node => (uniformity node).ε / 2
  allowances := allowances
  covers := covers
  decode_isBiased := fun node => by
    rw [hdecode node]
    refine (discreteTVDist_uniform_deserialize_le
      (α := challengeSpec plainRoles protocol node)
      (β := Vector U (codec.challengeSize node))
      (h := uniformity node)).trans (le_of_eq ?_)
    simp

end Interactive.DuplexSponge.Codec
