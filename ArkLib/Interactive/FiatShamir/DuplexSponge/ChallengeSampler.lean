/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Codec
public import VCVio.OracleComp.Constructions.UniformPreimage

/-!
# Conditional challenge-preimage samplers for duplex-sponge codecs

`ChallengeSampler` packages an executable conditional sampler for the decoder fibers at every
challenge node of a protocol. Both the zero-knowledge simulator and the concrete
duplex-to-standard prover (`d2sProver`) accept a `ChallengeSampler` explicitly so callers can
supply a direct sampler without enumerating finite decoder fibers.

`preimageSampler` is a noncomputable mathematical reference law defined for any finite unit
alphabet `[Fintype U]`. `SamplesUniformPreimages` states that a concrete sampler matches
`preimageSampler` in distribution at every challenge node and challenge value.

## Main definitions

* `ChallengeSampler`: executable decoder-fiber samplers at every challenge node.
* `ChallengeSampler.child`: restriction of a sampler to a protocol subtree.
* `ChallengeSampler.uniform`: concrete fiber-enumerating sampler when enumerations are provided.
* `preimageSampler`: mathematical reference law for uniform decoder preimages.
* `SamplesUniformPreimages`: distributional uniformity law for a `ChallengeSampler`.

## Main statements

* `samplesUniformPreimages_uniform`: `ChallengeSampler.uniform` satisfies
  `SamplesUniformPreimages`.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open Interaction.TwoParty.Lens OracleComp OracleSpec

/-- Executable conditional samplers for the decoder fibers at challenge nodes. -/
structure ChallengeSampler {U : Type} (protocol : ProtocolSpec) (codec : Codec protocol U) where
  sample : (node : ChallengeNode plainRoles protocol) →
    (challenge : Move plainRoles (node.val.position protocol)) →
    ProbComp {encoded : Vector U (codec.challengeSize node) //
      codec.decode node encoded = challenge}

/-- Restrict the challenge sampler to the selected subtree. -/
def ChallengeSampler.child {U : Type} {a : PlainPos} {next : PlainPoly.B a → ProtocolSpec}
    {codec : Codec (.liftBind a next) U} (sampler : ChallengeSampler (.liftBind a next) codec)
    (branch : PlainPoly.B a) : ChallengeSampler (next branch) (codec.child branch) where
  sample node challenge := sampler.sample ⟨.inr ⟨branch, node.val⟩, node.property⟩ challenge

/-- Uniformly choose an encoded preimage at each challenge node using concrete enumerations. -/
def ChallengeSampler.uniform {U : Type} {protocol : ProtocolSpec} (codec : Codec protocol U)
    [∀ node : ChallengeNode plainRoles protocol,
      DecidableEq (Move plainRoles (node.val.position protocol))]
    [∀ node : ChallengeNode plainRoles protocol,
      FinEnum (Vector U (codec.challengeSize node))] :
    ChallengeSampler protocol codec where
  sample node challenge := by
    letI : Nonempty {encoded : Vector U (codec.challengeSize node) //
        codec.decode node encoded = challenge} := by
      obtain ⟨encoded, h⟩ := codec.decode_surjective node challenge
      exact ⟨⟨encoded, h⟩⟩
    letI : DecidablePred (fun encoded : Vector U (codec.challengeSize node) =>
        codec.decode node encoded = challenge) := fun _ => inferInstance
    letI : FinEnum {encoded : Vector U (codec.challengeSize node) //
        codec.decode node encoded = challenge} := inferInstance
    letI : SampleableType {encoded : Vector U (codec.challengeSize node) //
        codec.decode node encoded = challenge} := FinEnum.SampleableType _
    exact uniformSample _

/-- Mathematical reference law for uniformly sampling a preimage of a challenge under the
decoder. Noncomputable through `UniformPreimage.sampleUniformPreimage`; executable callers
supply a `ChallengeSampler` directly instead. -/
noncomputable def preimageSampler {U : Type} [Fintype U] {protocol : ProtocolSpec}
    (codec : Codec protocol U) (node : ChallengeNode plainRoles protocol)
    (challenge : Move plainRoles (node.val.position protocol)) :
    ProbComp (Vector U (codec.challengeSize node)) := by
  classical
  exact UniformPreimage.sampleUniformPreimage (codec.decode node) challenge
    (UniformPreimage.preimage_nonempty _ (codec.decode_surjective node) challenge)

/-- The challenge sampler draws a uniform encoded preimage of each challenge. -/
def SamplesUniformPreimages {U : Type} [Fintype U] {protocol : ProtocolSpec}
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec) : Prop :=
  ∀ node challenge, Subtype.val <$> sampler.sample node challenge =ᵈ
    preimageSampler codec node challenge

/-- The uniform challenge sampler draws uniform decoder preimages. -/
theorem samplesUniformPreimages_uniform {U : Type} [Fintype U] {protocol : ProtocolSpec}
    (codec : Codec protocol U)
    [∀ node : ChallengeNode plainRoles protocol,
      DecidableEq (Move plainRoles (node.val.position protocol))]
    [∀ node : ChallengeNode plainRoles protocol,
      FinEnum (Vector U (codec.challengeSize node))] :
    SamplesUniformPreimages codec (ChallengeSampler.uniform codec) := by
  intro node challenge
  unfold ChallengeSampler.uniform preimageSampler UniformPreimage.sampleUniformPreimage
  dsimp only
  refine EvalDistEq.map ?_ Subtype.val
  have key : ∀ (α : Type) (i₁ i₂ : SampleableType α),
      @uniformSample α i₁ =ᵈ @uniformSample α i₂ := fun α i₁ i₂ => by
    have h :=
      @SampleableType.map_uniformSample_evalDistEq_of_bijective α α i₁ i₂ id Function.bijective_id
    rw [LawfulFunctor.id_map] at h
    exact h
  exact key _ _ _

end Interactive.DuplexSponge
