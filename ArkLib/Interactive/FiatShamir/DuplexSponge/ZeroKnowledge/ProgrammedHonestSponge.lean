/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.HonestInteraction
public import ArkLib.Interactive.FiatShamir.DuplexSponge.DecoderBias
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Nondegeneracy
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Simulator
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.ProgrammedSqueeze
public import VCVio.OracleComp.Constructions.UniformPreimage
public import VCVio.OracleComp.EvalDist.DiscreteTVDistBind

/-!
# Honest sponge runs with programmed challenge squeezes

For a fixed permutation `p`, `hybridSponge` runs the source prover like the DSFS prover, with
message absorption answered by `p` and every challenge squeeze answered by fresh uniform states
that are recorded as a program. `simulatedSponge` instead draws each challenge, samples an
encoded preimage, and programs it with `programBlocks`, exactly as the simulator does on an
honest transcript. Its law is an honest interaction followed by the simulator's compilation.
-/

@[expose] public section

namespace Interactive.DuplexSponge.ProgrammedHonestSponge

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
  HonestInteraction ProgrammedSqueeze
open scoped NNReal

variable {ι : Type} {ambient : OracleSpec ι}

section Sponge

variable {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [FinEnum U] [Nonempty U]

/-- Forward permutation calls answered by a fixed permutation. -/
def fixedForward (p : Equiv.Perm (CanonicalSpongeState U)) :
    QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp :=
  ⟨fun x => pure (p x)⟩

/-- Private coins pass through and forward permutation calls use a fixed permutation. -/
def coinsForward (p : Equiv.Perm (CanonicalSpongeState U)) :
    QueryImpl (unifSpec + forwardPermutationOracle (CanonicalSpongeState U)) ProbComp :=
  QueryImpl.id' unifSpec + fixedForward p

/-- The simulator's transcript compilation against a fixed permutation. -/
def compileFixed (p : Equiv.Perm (CanonicalSpongeState U)) (protocol : ProtocolSpec)
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    (tr : Transcript protocol) (sponge : CanonicalDuplexSponge U) :
    ProbComp (Option (PermutationProgram U)) :=
  simulateQ (coinsForward p) (compileTranscriptSponge protocol codec sampler tr sponge)

/-- Record the fresh states answering challenge squeezes during the full honest walk. -/
noncomputable def hybridSponge (impl : QueryImpl (unifSpec + ambient) ProbComp)
    (p : Equiv.Perm (CanonicalSpongeState U)) :
    (protocol : ProtocolSpec) → (codec : Codec protocol U) →
    {ProverOut : Transcript protocol → Type} →
    ProverStrategy (unifSpec + ambient) protocol ProverOut →
    CanonicalDuplexSponge U → ProbComp (Path protocol × PermutationProgram U)
  | .pure _, _, _, prover, _ => do
    let _ ← simulateQ impl prover
    pure (⟨⟩, [])
  | .liftBind (.message X) rest, codec, _, prover, sponge => do
    let step ← simulateQ impl prover
    let root : MessageNode (.message X rest) := ⟨.inl (), rfl⟩
    let next ← simulateQ (fixedForward p) (sponge.absorb (codec.encode root step.1).toList)
    let r ← hybridSponge impl p (rest step.1) (codec.child step.1) step.2 next
    pure (⟨step.1, r.1⟩, r.2)
  | .liftBind (.challenge C) rest, codec, _, prover, sponge => do
    let continuations ← simulateQ impl prover
    let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl (), rfl⟩
    let squeezed ← recordedSqueeze sponge (codec.challengeSize root)
    let r ← hybridSponge impl p (rest ()) (codec.child ())
      (continuations (codec.decode root squeezed.1)) squeezed.2.sponge
    pure (⟨⟨⟩, r.1⟩, squeezed.2.program ++ r.2)

/-- Run the source prover with drawn challenges, programming their encoded preimages. -/
def simulatedSponge (impl : QueryImpl (unifSpec + ambient) ProbComp)
    (p : Equiv.Perm (CanonicalSpongeState U)) :
    (protocol : ProtocolSpec) → (codec : Codec protocol U) →
    ChallengeSampler protocol codec →
    {ProverOut : Transcript protocol → Type} →
    ProverStrategy (unifSpec + ambient) protocol ProverOut →
    ((c : ChallengeNode plainRoles protocol) → ProbComp (challengeSpec plainRoles protocol c)) →
    CanonicalDuplexSponge U → ProbComp (Path protocol × PermutationProgram U)
  | .pure _, _, _, _, prover, _, _ => do
    let _ ← simulateQ impl prover
    pure (⟨⟩, [])
  | .liftBind (.message X) rest, codec, sampler, _, prover, draw, sponge => do
    let step ← simulateQ impl prover
    let root : MessageNode (.message X rest) := ⟨.inl (), rfl⟩
    let next ← simulateQ (fixedForward p) (sponge.absorb (codec.encode root step.1).toList)
    let r ← simulatedSponge impl p (rest step.1) (codec.child step.1)
      (sampler.child step.1) step.2 (fun c => draw ⟨.inr ⟨step.1, c.val⟩, c.property⟩) next
    pure (⟨step.1, r.1⟩, r.2)
  | .liftBind (.challenge C) rest, codec, sampler, _, prover, draw, sponge => do
    let continuations ← simulateQ impl prover
    let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl (), rfl⟩
    let challenge ← draw root
    let encoded ← sampler.sample root challenge
    let output ← programBlocks (codec.challengeSize root) sponge encoded.val
    let r ← simulatedSponge impl p (rest ()) (codec.child ()) (sampler.child ())
      (continuations challenge) (fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩) output.sponge
    pure (⟨⟨⟩, r.1⟩, output.program ++ r.2)

omit [VCVCompatible U] in
private theorem compileFixed_message (p : Equiv.Perm (CanonicalSpongeState U)) {X : Type}
    {rest : X → ProtocolSpec} (codec : Codec (.message X rest) U)
    (sampler : ChallengeSampler (.message X rest) codec)
    (message : X) (tr : Transcript (rest message)) (sponge : CanonicalDuplexSponge U) :
    compileFixed p (.message X rest) codec sampler ⟨message, tr⟩ sponge = (do
      let next ← simulateQ (fixedForward p)
        (sponge.absorb (codec.encode ⟨.inl (), rfl⟩ message).toList)
      compileFixed p (rest message) (codec.child message) (sampler.child message) tr next) := by
  simp [compileFixed, compileTranscriptSponge, coinsForward, QueryImpl.simulateQ_add_liftM_right]

omit [VCVCompatible U] in
private theorem compileFixed_challenge (p : Equiv.Perm (CanonicalSpongeState U)) {C : Type}
    {rest : Unit → ProtocolSpec} (codec : Codec (.liftBind (.challenge C) rest) U)
    (sampler : ChallengeSampler (.liftBind (.challenge C) rest) codec)
    (challenge : C) (tr : Transcript (rest ())) (sponge : CanonicalDuplexSponge U)
    (hcursor : sponge.squeezePos = Fin.last (SpongeSize.R U)) :
    compileFixed p (.liftBind (.challenge C) rest) codec sampler ⟨challenge, tr⟩ sponge = (do
      let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl (), rfl⟩
      let encoded ← sampler.sample root challenge
      let output ← programBlocks (codec.challengeSize root) sponge encoded.val
      let some following ← compileFixed p (rest ()) (codec.child ()) (sampler.child ()) tr
        output.sponge | pure none
      pure (some (output.program ++ following))) := by
  simp only [compileFixed, compileTranscriptSponge, coinsForward, hcursor, ne_eq, not_true_eq_false,
    and_false, ↓reduceIte, simulateQ_bind, QueryImpl.simulateQ_add_liftM_left, simulateQ_id']
  refine bind_congr fun encoded => ?_
  refine bind_congr fun output => ?_
  refine bind_congr fun x => ?_
  cases x <;> rfl

omit [VCVCompatible U] [FinEnum U] [Nonempty U] in
/-- Absorption leaves the squeeze cursor exhausted when the input is nonempty or the cursor
was already exhausted. -/
theorem absorb_squeezePos (p : Equiv.Perm (CanonicalSpongeState U)) :
    (xs : List U) → (sponge : CanonicalDuplexSponge U) →
    (xs ≠ [] ∨ sponge.squeezePos = Fin.last (SpongeSize.R U)) →
    ∀ x ∈ support (simulateQ (fixedForward p) (sponge.absorb xs)),
      x.squeezePos = Fin.last (SpongeSize.R U)
  | [], sponge, h, x, hx => by
    simp only [DuplexSponge.absorb, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx
    simpa using h
  | a :: xs, sponge, _, x, hx => by
    unfold DuplexSponge.absorb at hx
    split_ifs at hx
    · rw [simulateQ_bind, mem_support_bind_iff] at hx
      obtain ⟨_, _, hx⟩ := hx
      exact absorb_squeezePos p xs _ (Or.inr rfl) x hx
    · exact absorb_squeezePos p xs _ (Or.inr rfl) x hx

omit [VCVCompatible U] in
/-- Interleaved simulation and honest interaction followed by compilation have the same law
whenever the codec satisfies `Codec.AlignedFrom` and starts with an exhausted squeeze cursor when
`fresh = true`. -/
theorem simulatedSponge_evalDistEq (impl : QueryImpl (unifSpec + ambient) ProbComp)
    (p : Equiv.Perm (CanonicalSpongeState U)) :
    (protocol : ProtocolSpec) → (codec : Codec protocol U) →
    (sampler : ChallengeSampler protocol codec) →
    {ProverOut : Transcript protocol → Type} →
    (prover : ProverStrategy (unifSpec + ambient) protocol ProverOut) →
    (draw : (c : ChallengeNode plainRoles protocol) →
      ProbComp (challengeSpec plainRoles protocol c)) →
    (sponge : CanonicalDuplexSponge U) →
    (fresh : Bool) →
    Codec.AlignedFrom protocol fresh codec →
    (fresh = true → sponge.squeezePos = Fin.last (SpongeSize.R U)) →
    some <$> simulatedSponge impl p protocol codec sampler prover draw sponge =ᵈ (do
      let tr ← interact impl protocol prover draw
      let some program ← compileFixed p protocol codec sampler tr sponge | pure none
      pure (some (tr.path, program)))
  | .pure u, codec, sampler, _, prover, draw, sponge, _, _, _ => by
    cases u
    have h : compileFixed p ProtocolSpec.done codec sampler ⟨⟩ sponge = pure (some []) := rfl
    simp only [simulatedSponge, interact, _root_.map_bind, LawfulApplicative.map_pure, bind_assoc,
      LawfulMonad.pure_bind, h]
    exact EvalDistEq.rfl
  | .liftBind (.message X) rest, codec, sampler, _, prover, draw, sponge, fresh, halign,
      hcursor => by
    simp only [interact, simulatedSponge, compileFixed_message, _root_.map_bind,
      LawfulApplicative.map_pure, bind_assoc, LawfulMonad.pure_bind]
    refine EvalDistEq.bind_right _ fun step => ?_
    refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_bind_swap _ _ _).symm
    rw [evalDistEq_iff_evalDist_eq]
    refine @OracleComp.evalDist_bind_congr_of_support _ _ _ _ ⊤ _ _ _ _ _ fun next hnext => ?_
    have hnextPos :
        (fresh || decide (0 < codec.messageSize ⟨.inl (), rfl⟩)) = true →
          next.squeezePos = Fin.last (SpongeSize.R U) := by
      intro hflag
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hflag
      rcases hflag with hfresh | hpos
      · exact absorb_squeezePos p _ sponge (Or.inr (hcursor hfresh)) next hnext
      · have hne : (codec.encode ⟨.inl (), rfl⟩ step.1).toList ≠ [] := by
          intro hnil
          have hlen := congrArg List.length hnil
          simp only [Vector.length_toList, List.length_nil] at hlen
          omega
        exact absorb_squeezePos p _ sponge (Or.inl hne) next hnext
    have h := (simulatedSponge_evalDistEq impl p (rest step.1) (codec.child step.1)
      (sampler.child step.1) step.2 (fun c => draw ⟨.inr ⟨step.1, c.val⟩, c.property⟩)
      next (fresh || decide (0 < codec.messageSize ⟨.inl (), rfl⟩)) (halign step.1)
      hnextPos).bind_left
      (fun r => (pure (Option.map (fun r => ((⟨step.1, r.1⟩ : Path (ProtocolSpec.message X rest)),
        r.2)) r) : ProbComp _))
    refine Eq.trans ?_ (Eq.trans (evalDistEq_iff_evalDist_eq.mp h) ?_)
    · exact congrArg (fun m => @evalDist _ _ _ ⊤ m)
        (by simp only [bind_map_left, Option.map_some])
    · exact congrArg (fun m => @evalDist _ _ _ ⊤ m) (by
        simp only [bind_assoc]
        refine bind_congr fun tr => bind_congr fun x => ?_
        cases x <;> rfl)
  | .liftBind (.challenge C) rest, codec, sampler, _, prover, draw, sponge, fresh, halign,
      hcursor => by
    simp only [interact, simulatedSponge, _root_.map_bind, LawfulApplicative.map_pure, bind_assoc,
      LawfulMonad.pure_bind]
    refine EvalDistEq.bind_right _ fun continuations => ?_
    refine EvalDistEq.bind_right _ fun challenge => ?_
    simp only [compileFixed_challenge (rest := rest) p codec sampler challenge _ sponge
      (hcursor halign.1), bind_assoc]
    refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_bind_swap _ _ _).symm
    refine EvalDistEq.bind_right _ fun encoded => ?_
    refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_bind_swap _ _ _).symm
    refine EvalDistEq.bind_right _ fun output => ?_
    have h := (simulatedSponge_evalDistEq impl p (rest ()) (codec.child ()) (sampler.child ())
      (continuations challenge) (fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩)
      output.sponge false halign.2 (fun h => nomatch h)).bind_left
      (fun r => (pure (Option.map (fun r =>
        ((⟨⟨⟩, r.1⟩ : Path (.liftBind (.challenge C) rest : ProtocolSpec)),
          output.program ++ r.2)) r) : ProbComp _))
    rw [evalDistEq_iff_evalDist_eq]
    refine Eq.trans ?_ (Eq.trans (evalDistEq_iff_evalDist_eq.mp h) ?_)
    · exact congrArg (fun m => @evalDist _ _ _ ⊤ m)
        (by simp only [bind_map_left, Option.map_some])
    · exact congrArg (fun m => @evalDist _ _ _ ⊤ m) (by
        simp only [bind_assoc]
        refine bind_congr fun tr => bind_congr fun x => ?_
        cases x <;> simp only [LawfulMonad.pure_bind, Option.map_none, Option.map_some]
        rfl)

end Sponge

section Bias

variable {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [FinEnum U] [Nonempty U]

noncomputable local instance : SampleableType U := SampleableType.ofFintype _

/-- A uniformly sampled preimage of a challenge under the decoder. Noncomputable through
`UniformPreimage.sampleUniformPreimage`; the simulator uses the executable
`ChallengeSampler.uniform` instead. -/
noncomputable def preimageSampler {protocol : ProtocolSpec} (codec : Codec protocol U)
    (node : ChallengeNode plainRoles protocol)
    (challenge : Move plainRoles (node.val.position protocol)) :
    ProbComp (Vector U (codec.challengeSize node)) := by
  classical
  exact UniformPreimage.sampleUniformPreimage (codec.decode node) challenge
    (UniformPreimage.preimage_nonempty _ (codec.decode_surjective node) challenge)

/-- The challenge sampler draws a uniform encoded preimage of each challenge. -/
def SamplesUniformPreimages {protocol : ProtocolSpec} (codec : Codec protocol U)
    (sampler : ChallengeSampler protocol codec) : Prop :=
  ∀ node challenge, Subtype.val <$> sampler.sample node challenge =ᵈ
    preimageSampler codec node challenge

omit [SpongeUnit U] [SpongeSize U] [FinEnum U] [Nonempty U] in
/-- The uniform challenge sampler draws uniform decoder preimages. -/
theorem samplesUniformPreimages_uniform {protocol : ProtocolSpec} (codec : Codec protocol U)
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

omit [SpongeUnit U] [SpongeSize U] [FinEnum U] in
/-- Drawing a challenge and then a uniform preimage, rather than a uniform encoded word, costs
the distance between the drawn challenge and the decoded uniform word. -/
private theorem tv_uniform_decode_preimage_le {protocol : ProtocolSpec} (codec : Codec protocol U)
    (node : ChallengeNode plainRoles protocol)
    (draw : ProbComp (Move plainRoles (node.val.position protocol))) {β : Type}
    (next : Move plainRoles (node.val.position protocol) →
      Vector U (codec.challengeSize node) → ProbComp β) :
    discreteTVDist
      (do
        let encoded ← $ᵗ (Vector U (codec.challengeSize node))
        next (codec.decode node encoded) encoded)
      (do
        let challenge ← draw
        let encoded ← preimageSampler codec node challenge
        next challenge encoded) ≤
      discreteTVDist (codec.decode node <$> ($ᵗ (Vector U (codec.challengeSize node)))) draw := by
  classical
  let : MeasurableSpace β := ⊤
  have hobserve := UniformPreimage.bind_uniform_fiber_observe (codec.decode node) next
  rw [discreteTVDist.congr_evalDistEq (evalDistEq_iff_evalDist_eq.mpr hobserve.symm)
    EvalDistEq.rfl]
  have h := discreteTVDist.bind_le
    (codec.decode node <$> ($ᵗ (Vector U (codec.challengeSize node)))) draw
    (fun challenge => preimageSampler codec node challenge >>= next challenge)
  rw [bind_map_left] at h
  exact h
/-- The decoder bias accumulates along each possible full walk whenever the codec satisfies
`Codec.AlignedFrom` and starts with an exhausted cursor when `fresh = true`. -/
theorem hybridSponge_tv_simulatedSponge_le (impl : QueryImpl (unifSpec + ambient) ProbComp)
    (p : Equiv.Perm (CanonicalSpongeState U)) :
    (protocol : ProtocolSpec) → (codec : Codec protocol U) →
    (sampler : ChallengeSampler protocol codec) →
    {ProverOut : Transcript protocol → Type} →
    (prover : ProverStrategy (unifSpec + ambient) protocol ProverOut) →
    (draw : (c : ChallengeNode plainRoles protocol) →
      ProbComp (challengeSpec plainRoles protocol c)) →
    (sponge : CanonicalDuplexSponge U) →
    (bound : ChallengeNode plainRoles protocol → ℝ≥0) →
    (allowances : List ℝ≥0) →
    SamplesUniformPreimages codec sampler →
    (∀ node, discreteTVDist (codec.decode node <$> ($ᵗ (Vector U (codec.challengeSize node))))
      (draw node) ≤ bound node) →
    Codec.PositionBudget protocol bound allowances →
    (fresh : Bool) →
    Codec.AlignedFrom protocol fresh codec →
    (fresh = true → sponge.squeezePos = Fin.last (SpongeSize.R U)) →
    discreteTVDist (hybridSponge impl p protocol codec prover sponge)
      (simulatedSponge impl p protocol codec sampler prover draw sponge) ≤ allowances.sum
  | .pure _, _, _, _, _, _, _, _, allowances, _, _, _, _, _, _ => by
    simpa only [hybridSponge, simulatedSponge, discreteTVDist.self] using
      (NNReal.coe_nonneg allowances.sum)
  | .liftBind (.message X) rest, codec, sampler, _, prover, draw, sponge, bound, allowances,
      hsampler, hdraw, hcover, fresh, halign, hcursor => by
    have hnonneg : (0 : ℝ) ≤ allowances.sum := NNReal.coe_nonneg _
    simp only [hybridSponge, simulatedSponge]
    refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ hnonneg fun step => ?_
    refine discreteTVDist.bind_bind_le_of_support _ _ _ _ fun next hnext => ?_
    refine (discreteTVDist.bind_le _ _ _).trans ?_
    have hnextPos :
        (fresh || decide (0 < codec.messageSize ⟨.inl (), rfl⟩)) = true →
          next.squeezePos = Fin.last (SpongeSize.R U) := by
      intro hflag
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hflag
      rcases hflag with hfresh | hpos
      · exact absorb_squeezePos p _ sponge (Or.inr (hcursor hfresh)) next hnext
      · have hne : (codec.encode ⟨.inl (), rfl⟩ step.1).toList ≠ [] := by
          intro hnil
          have hlen := congrArg List.length hnil
          simp only [Vector.length_toList, List.length_nil] at hlen
          omega
        exact absorb_squeezePos p _ sponge (Or.inl hne) next hnext
    exact hybridSponge_tv_simulatedSponge_le impl p (rest step.1) (codec.child step.1)
      (sampler.child step.1) step.2 _ next
      (fun node => bound ⟨.inr ⟨step.1, node.val⟩, node.property⟩) allowances
      (fun node challenge => hsampler ⟨.inr ⟨step.1, node.val⟩, node.property⟩ challenge)
      (fun node => hdraw ⟨.inr ⟨step.1, node.val⟩, node.property⟩)
      (hcover step.1) (fresh || decide (0 < codec.messageSize ⟨.inl (), rfl⟩)) (halign step.1)
      hnextPos
  | .liftBind (.challenge C) rest, codec, sampler, _, prover, draw, sponge, bound, allowances,
      hsampler, hdraw, hcover, _, halign, hcursor => by
    cases allowances with
    | nil => exact False.elim hcover
    | cons head tail =>
      have hnonneg : (0 : ℝ) ≤ (head :: tail : List ℝ≥0).sum := NNReal.coe_nonneg _
      have haligned := hcursor halign.1
      simp only [hybridSponge, simulatedSponge]
      refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ hnonneg fun continuations => ?_
      let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl (), rfl⟩
      let len := codec.challengeSize root
      let keep (challenge : C) (output : ProgramBlocksOutput U) := do
        let r ← simulatedSponge impl p (rest ()) (codec.child ()) (sampler.child ())
          (continuations challenge) (fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩) output.sponge
        pure ((⟨⟨⟩, r.1⟩ : Path (.liftBind (.challenge C) rest : ProtocolSpec)),
          output.program ++ r.2)
      let mixed : ProbComp
          (Path (.liftBind (.challenge C) rest : ProtocolSpec) × PermutationProgram U) := do
        let encoded ← $ᵗ (Vector U len)
        let output ← programBlocks len sponge encoded
        keep (codec.decode root encoded) output
      rw [List.sum_cons, NNReal.coe_add, add_comm]
      refine (discreteTVDist.triangle _ mixed _).trans (add_le_add ?_ ?_)
      · let : MeasurableSpace
            (Path (.liftBind (.challenge C) rest : ProtocolSpec) × PermutationProgram U) := ⊤
        have hlaw := evalDist_uniform_programBlocks_bind len sponge (Or.inl haligned)
          (fun encoded output => do
            let r ← hybridSponge impl p (rest ()) (codec.child ())
              (continuations (codec.decode root encoded)) output.sponge
            pure ((⟨⟨⟩, r.1⟩ : Path (.liftBind (.challenge C) rest : ProtocolSpec)),
              output.program ++ r.2))
        refine le_of_eq_of_le (discreteTVDist.congr_evalDistEq
          (evalDistEq_iff_evalDist_eq.mpr hlaw.symm) EvalDistEq.rfl) ?_
        have hnonneg' : (0 : ℝ) ≤ tail.sum := NNReal.coe_nonneg _
        refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ hnonneg' fun encoded => ?_
        refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ hnonneg' fun output => ?_
        refine (discreteTVDist.bind_le _ _ _).trans ?_
        refine hybridSponge_tv_simulatedSponge_le impl p (rest ()) (codec.child ())
          (sampler.child ()) _ _ output.sponge
          (fun node => bound ⟨.inr ⟨(), node.val⟩, node.property⟩) tail
          (fun node challenge => hsampler ⟨.inr ⟨(), node.val⟩, node.property⟩ challenge)
          (fun node => hdraw ⟨.inr ⟨(), node.val⟩, node.property⟩) hcover.2 false halign.2
          (fun h => nomatch h)
      · refine le_of_eq_of_le ?_ ((tv_uniform_decode_preimage_le codec root (draw root)
          fun challenge encoded => do
            let output ← programBlocks len sponge encoded
            keep challenge output).trans ((hdraw root).trans (by exact_mod_cast hcover.1)))
        refine discreteTVDist.congr_evalDistEq EvalDistEq.rfl ?_
        refine EvalDistEq.bind_right _ fun challenge => ?_
        have h := (hsampler root challenge).bind_left fun encoded => do
          let output ← programBlocks len sponge encoded
          keep challenge output
        rw [bind_map_left] at h
        exact h

end Bias

end Interactive.DuplexSponge.ProgrammedHonestSponge
