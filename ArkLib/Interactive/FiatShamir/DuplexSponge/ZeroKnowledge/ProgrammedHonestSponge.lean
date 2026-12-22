/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.HonestInteraction
public import ArkLib.Interactive.FiatShamir.DuplexSponge.DecoderBias
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Simulator
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.ProgrammedSqueeze
public import VCVio.OracleComp.Constructions.UniformPreimage
public import VCVio.OracleComp.EvalDist.DiscreteTVDistBind

/-!
# Honest sponge runs with programmed challenge squeezes

For a fixed permutation `p`, `hybridSponge` runs the source prover like the DSFS prover, with
message absorption answered by `p` and every challenge squeeze answered by fresh uniform states
that are recorded as a program. `simulatedSponge` instead draws each challenge, samples an
encoded preimage, and feeds it into the open partial rate buffer `SpongeBuffer`, exactly as the
simulator does on an honest transcript. Its law is an honest interaction followed by the
simulator's compilation, with no cursor-alignment restriction.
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
    (tr : Transcript protocol) (buf : SpongeBuffer U) :
    ProbComp (PermutationProgram U) :=
  simulateQ (coinsForward p) (compileTranscriptSponge protocol codec sampler tr buf)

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
      (continuations (codec.decode root squeezed.1)) squeezed.2.1
    pure (⟨⟨⟩, r.1⟩, squeezed.2.2 ++ r.2)

/-- Run the source prover with drawn challenges, programming their encoded preimages into the
open partial rate buffer `SpongeBuffer`. -/
def simulatedSponge (impl : QueryImpl (unifSpec + ambient) ProbComp)
    (p : Equiv.Perm (CanonicalSpongeState U)) :
    (protocol : ProtocolSpec) → (codec : Codec protocol U) →
    ChallengeSampler protocol codec →
    {ProverOut : Transcript protocol → Type} →
    ProverStrategy (unifSpec + ambient) protocol ProverOut →
    ((c : ChallengeNode plainRoles protocol) → ProbComp (challengeSpec plainRoles protocol c)) →
    SpongeBuffer U → ProbComp (Path protocol × PermutationProgram U)
  | .pure _, _, _, _, prover, _, buf => do
    let _ ← simulateQ impl prover
    let (_, edge) ← flushBuffer buf
    pure (⟨⟩, edge)
  | .liftBind (.message X) rest, codec, sampler, _, prover, draw, buf => do
    let step ← simulateQ impl prover
    let root : MessageNode (.message X rest) := ⟨.inl (), rfl⟩
    if codec.messageSize root = 0 then
      let r ← simulatedSponge impl p (rest step.1) (codec.child step.1)
        (sampler.child step.1) step.2 (fun c => draw ⟨.inr ⟨step.1, c.val⟩, c.property⟩) buf
      pure (⟨step.1, r.1⟩, r.2)
    else
      let (sponge, edge) ← flushBuffer buf
      let next ← simulateQ (fixedForward p) (sponge.absorb (codec.encode root step.1).toList)
      let r ← simulatedSponge impl p (rest step.1) (codec.child step.1)
        (sampler.child step.1) step.2 (fun c => draw ⟨.inr ⟨step.1, c.val⟩, c.property⟩)
        (.closed next)
      pure (⟨step.1, r.1⟩, edge ++ r.2)
  | .liftBind (.challenge C) rest, codec, sampler, _, prover, draw, buf => do
    let continuations ← simulateQ impl prover
    let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl (), rfl⟩
    let challenge ← draw root
    let encoded ← sampler.sample root challenge
    let (buf', edge) ← pushBuffer buf encoded.val.toList
    let r ← simulatedSponge impl p (rest ()) (codec.child ()) (sampler.child ())
      (continuations challenge) (fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩) buf'
    pure (⟨⟨⟩, r.1⟩, edge ++ r.2)

omit [VCVCompatible U] in
private theorem compileFixed_message_zero (p : Equiv.Perm (CanonicalSpongeState U)) {X : Type}
    {rest : X → ProtocolSpec} (codec : Codec (.liftBind (.message X) rest) U)
    (sampler : ChallengeSampler (.liftBind (.message X) rest) codec)
    (message : X) (tr : Transcript (rest message)) (buf : SpongeBuffer U)
    (hzero : codec.messageSize ⟨.inl (), rfl⟩ = 0) :
    compileFixed p (.liftBind (.message X) rest) codec sampler ⟨message, tr⟩ buf =
      compileFixed p (rest message) (codec.child message) (sampler.child message) tr buf := by
  unfold compileFixed
  rw [compileTranscriptSponge]
  dsimp only
  rw [ite_eq_left hzero]

omit [VCVCompatible U] in
private theorem compileFixed_message_pos (p : Equiv.Perm (CanonicalSpongeState U)) {X : Type}
    {rest : X → ProtocolSpec} (codec : Codec (.liftBind (.message X) rest) U)
    (sampler : ChallengeSampler (.liftBind (.message X) rest) codec)
    (message : X) (tr : Transcript (rest message)) (buf : SpongeBuffer U)
    (hpos : codec.messageSize ⟨.inl (), rfl⟩ ≠ 0) :
    compileFixed p (.liftBind (.message X) rest) codec sampler ⟨message, tr⟩ buf = (do
      let (sponge, edge) ← flushBuffer buf
      let next ← simulateQ (fixedForward p)
        (sponge.absorb (codec.encode ⟨.inl (), rfl⟩ message).toList)
      let following ← compileFixed p (rest message) (codec.child message) (sampler.child message)
        tr (.closed next)
      pure (edge ++ following)) := by
  unfold compileFixed
  rw [compileTranscriptSponge]
  dsimp only
  rw [ite_eq_right hpos]
  simp [coinsForward, QueryImpl.simulateQ_add_liftM_left,
    QueryImpl.simulateQ_add_liftM_right, simulateQ_id']

omit [VCVCompatible U] in
private theorem compileFixed_challenge (p : Equiv.Perm (CanonicalSpongeState U)) {C : Type}
    {rest : PlainPoly.B (PlainPos.challenge C) → ProtocolSpec}
    (codec : Codec (.liftBind (.challenge C) rest) U)
    (sampler : ChallengeSampler (.liftBind (.challenge C) rest) codec)
    (challenge : C) (tr : Transcript (rest ())) (buf : SpongeBuffer U) :
    compileFixed p (.liftBind (.challenge C) rest) codec sampler ⟨challenge, tr⟩ buf = (do
      let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl (), rfl⟩
      let encoded ← sampler.sample root challenge
      let (buf', edge) ← pushBuffer buf encoded.val.toList
      let following ← compileFixed p (rest ()) (codec.child ()) (sampler.child ()) tr buf'
      pure (edge ++ following)) := by
  unfold compileFixed
  rw [compileTranscriptSponge]
  simp [coinsForward, QueryImpl.simulateQ_add_liftM_left, simulateQ_id']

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

omit [VCVCompatible U] [FinEnum U] [Nonempty U] in
/-- A nonempty absorb ignores the incoming `squeezePos`. -/
private theorem absorb_congr_squeezePos {s₁ s₂ : CanonicalDuplexSponge U} {xs : List U}
    (hne : xs ≠ []) (hstate : s₁.state = s₂.state) (habsorb : s₁.absorbPos = s₂.absorbPos) :
    s₁.absorb xs = s₂.absorb xs := by
  cases s₁
  cases s₂
  dsimp only at hstate habsorb
  subst hstate
  subst habsorb
  cases xs with
  | nil => exact absurd rfl hne
  | cons x xs => rfl

omit [VCVCompatible U] in
/-- Interleaved buffered simulation and honest interaction followed by buffered compilation have
the exact same law for every `ProtocolSpec` tree and every `Codec`. -/
theorem simulatedSponge_evalDistEq (impl : QueryImpl (unifSpec + ambient) ProbComp)
    (p : Equiv.Perm (CanonicalSpongeState U)) :
    (protocol : ProtocolSpec) → (codec : Codec protocol U) →
    (sampler : ChallengeSampler protocol codec) →
    {ProverOut : Transcript protocol → Type} →
    (prover : ProverStrategy (unifSpec + ambient) protocol ProverOut) →
    (draw : (c : ChallengeNode plainRoles protocol) →
      ProbComp (challengeSpec plainRoles protocol c)) →
    (buf : SpongeBuffer U) →
    simulatedSponge impl p protocol codec sampler prover draw buf =ᵈ (do
      let tr ← interact impl protocol prover draw
      let program ← compileFixed p protocol codec sampler tr buf
      pure (tr.path, program))
  | .pure u, codec, sampler, _, prover, draw, buf => by
    cases u
    have h : compileFixed p ProtocolSpec.done codec sampler ⟨⟩ buf =
        (do let (_, e) ← flushBuffer buf; pure e) := by
      simp [compileFixed, compileTranscriptSponge, coinsForward,
        QueryImpl.simulateQ_add_liftM_left, simulateQ_id']
    simp only [simulatedSponge, interact, bind_assoc, LawfulMonad.pure_bind, h]
    exact EvalDistEq.rfl
  | .liftBind (.message X) rest, codec, sampler, _, prover, draw, buf => by
    simp only [interact, simulatedSponge, bind_assoc, LawfulMonad.pure_bind]
    refine EvalDistEq.bind_right _ fun step => ?_
    let root : MessageNode (.liftBind (.message X) rest) := ⟨.inl (), rfl⟩
    by_cases hzero : codec.messageSize root = 0
    · simp only [root, ite_eq_left hzero]
      simp_rw [compileFixed_message_zero p codec sampler step.1 _ buf hzero]
      have h := (simulatedSponge_evalDistEq impl p (rest step.1) (codec.child step.1)
        (sampler.child step.1) step.2 (fun c => draw ⟨.inr ⟨step.1, c.val⟩, c.property⟩)
        buf).bind_left
        (fun r => (pure ((⟨step.1, r.1⟩ :
          (FreeM.liftBind (PlainPos.message X) rest : ProtocolSpec).Path), r.2) : ProbComp _))
      simp only [bind_assoc, LawfulMonad.pure_bind] at h ⊢
      exact h
    · simp only [root, ite_eq_right hzero]
      simp_rw [compileFixed_message_pos p codec sampler step.1 _ buf hzero]
      simp only [bind_assoc, LawfulMonad.pure_bind]
      refine EvalDistEq.trans ?_
        (OracleComp.EvalDistEq.bind_bind_swap _ (flushBuffer buf) _).symm
      refine EvalDistEq.bind_right _ fun ⟨sponge, edge⟩ => ?_
      refine EvalDistEq.trans ?_
        (OracleComp.EvalDistEq.bind_bind_swap _
          (simulateQ (fixedForward p) (sponge.absorb (codec.encode root step.1).toList)) _).symm
      refine EvalDistEq.bind_right _ fun next => ?_
      have h := (simulatedSponge_evalDistEq impl p (rest step.1) (codec.child step.1)
        (sampler.child step.1) step.2 (fun c => draw ⟨.inr ⟨step.1, c.val⟩, c.property⟩)
        (.closed next)).bind_left
        (fun r => (pure ((⟨step.1, r.1⟩ :
          (FreeM.liftBind (PlainPos.message X) rest : ProtocolSpec).Path), edge ++ r.2) :
          ProbComp _))
      simp only [bind_assoc, LawfulMonad.pure_bind] at h ⊢
      exact h
  | .liftBind (.challenge C) rest, codec, sampler, _, prover, draw, buf => by
    simp only [interact, simulatedSponge, bind_assoc, LawfulMonad.pure_bind]
    refine EvalDistEq.bind_right _ fun continuations => ?_
    refine EvalDistEq.bind_right _ fun challenge => ?_
    simp_rw [compileFixed_challenge p codec sampler challenge _ buf]
    simp only [bind_assoc, LawfulMonad.pure_bind]
    refine EvalDistEq.trans ?_
      (OracleComp.EvalDistEq.bind_bind_swap _
        (sampler.sample ⟨.inl (), rfl⟩ challenge) _).symm
    refine EvalDistEq.bind_right _ fun encoded => ?_
    refine EvalDistEq.trans ?_
      (OracleComp.EvalDistEq.bind_bind_swap _
        (pushBuffer buf encoded.val.toList) _).symm
    refine EvalDistEq.bind_right _ fun ⟨buf', edge⟩ => ?_
    have h := (simulatedSponge_evalDistEq impl p (rest ()) (codec.child ()) (sampler.child ())
      (continuations challenge) (fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩) buf').bind_left
      (fun r => (pure ((⟨⟨⟩, r.1⟩ :
        (FreeM.liftBind (PlainPos.challenge C) rest : ProtocolSpec).Path), edge ++ r.2) :
        ProbComp _))
    simp only [bind_assoc, LawfulMonad.pure_bind] at h ⊢
    exact h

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

omit [VCVCompatible U] in
/-- Materializing a buffer and flushing it have the same distribution up to resetting
`squeezePos`. -/
private theorem closedInvariant_pushBuffer (buf : SpongeBuffer U) (units : List U)
    (hclosed : ∀ s, buf = .closed s → s.squeezePos = Fin.last (SpongeSize.R U))
    {buf' : SpongeBuffer U} {edge : PermutationProgram U}
    (hmem : (buf', edge) ∈ support (pushBuffer buf units)) :
    ∀ s, buf' = .closed s → s.squeezePos = Fin.last (SpongeSize.R U) := by
  have hfull : ∀ (n : ℕ) (s₀ : CanonicalSpongeState U) (us : List U)
      {b : SpongeBuffer U} {e : PermutationProgram U}, us.length = n →
      (b, e) ∈ support (pushFullBlocks s₀ us) →
      ∀ s, b = .closed s → s.squeezePos = Fin.last (SpongeSize.R U) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro s₀ us b e hlen hb s hEq
      rw [pushFullBlocks] at hb
      split_ifs at hb with hge
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
        obtain ⟨cap, -, p, hp, hEqPair⟩ := hb
        have hb1 : b = p.1 := congrArg Prod.fst hEqPair
        rw [hb1] at hEq
        refine ih (us.drop (SpongeSize.R U)).length ?_ _ (us.drop (SpongeSize.R U)) rfl hp s hEq
        simp only [List.length_drop, hlen]
        have := SpongeSize.R_pos U
        omega
      · simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hb
        rw [hb.1] at hEq
        unfold mkSpongeBuffer at hEq
        split_ifs at hEq
        cases hEq
        rfl
  cases units with
  | nil =>
    simp only [pushBuffer, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rw [hmem.1]
    exact hclosed
  | cons u us =>
    cases buf with
    | closed sponge => exact hfull _ sponge.state (u :: us) rfl hmem
    | openBuf pendingIn rem hpos hlt => exact hfull _ pendingIn (rem ++ u :: us) rfl hmem

/-- **Buffered decoder-bias bound for arbitrary schedules.** Materializing any `SpongeBuffer`
and running `hybridSponge` differs from running `simulatedSponge` by at most the accumulated
decoder bias along every path, with no `Codec.AlignedFrom` or `ChallengesAligned` assumption. -/
theorem hybridSponge_tv_simulatedSponge_le (impl : QueryImpl (unifSpec + ambient) ProbComp)
    (p : Equiv.Perm (CanonicalSpongeState U)) :
    (protocol : ProtocolSpec) → (codec : Codec protocol U) →
    (sampler : ChallengeSampler protocol codec) →
    {ProverOut : Transcript protocol → Type} →
    (prover : ProverStrategy (unifSpec + ambient) protocol ProverOut) →
    (draw : (c : ChallengeNode plainRoles protocol) →
      ProbComp (challengeSpec plainRoles protocol c)) →
    (buf : SpongeBuffer U) →
    (bound : ChallengeNode plainRoles protocol → ℝ≥0) →
    (allowances : List ℝ≥0) →
    SamplesUniformPreimages codec sampler →
    (∀ node, discreteTVDist (codec.decode node <$> ($ᵗ (Vector U (codec.challengeSize node))))
      (draw node) ≤ bound node) →
    Codec.PositionBudget protocol bound allowances →
    (∀ s, buf = .closed s → s.squeezePos = Fin.last (SpongeSize.R U)) →
    discreteTVDist
      (do
        let (sponge, extra) ← materializeBuf buf
        let r ← hybridSponge impl p protocol codec prover sponge
        pure (r.1, extra ++ r.2))
      (simulatedSponge impl p protocol codec sampler prover draw buf) ≤ allowances.sum
  | .pure u, _, _, _, prover, _, buf, _, allowances, _, _, _, _ => by
    cases u
    have hnonneg : (0 : ℝ) ≤ allowances.sum := NNReal.coe_nonneg _
    have hswap : (do
        let (sponge, extra) ← materializeBuf buf
        let _ ← simulateQ impl prover
        pure ((⟨⟩ : Path ProtocolSpec.done), extra)) =ᵈ
      (do
        let _ ← simulateQ impl prover
        let (_, extra) ← flushBuffer buf
        pure ((⟨⟩ : Path ProtocolSpec.done), extra)) := by
      refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
      refine EvalDistEq.bind_right _ fun _ => ?_
      have hf := (flushBuffer_evalDistEq_materializeBuf buf).bind_left
        (fun x => (pure ((⟨⟩ : Path ProtocolSpec.done), x.2) : ProbComp _))
      simp only [bind_map_left] at hf
      exact hf.symm
    simp only [hybridSponge, simulatedSponge, bind_assoc, LawfulMonad.pure_bind,
      List.append_nil]
    rw [discreteTVDist.congr_evalDistEq hswap EvalDistEq.rfl, discreteTVDist.self]
    exact hnonneg
  | .liftBind (.message X) rest, codec, sampler, _, prover, draw, buf, bound, allowances,
      hsampler, hdraw, hcover, hclosed => by
    have hnonneg : (0 : ℝ) ≤ allowances.sum := NNReal.coe_nonneg _
    let root : MessageNode (.liftBind (.message X) rest) := ⟨.inl (), rfl⟩
    simp only [hybridSponge, simulatedSponge]
    have hswap : (do
        let x ← materializeBuf buf
        let r ← (do
          let step ← simulateQ impl prover
          let next ← simulateQ (fixedForward p)
            (x.1.absorb (codec.encode ⟨.inl (), rfl⟩ step.1).toList)
          let r ← hybridSponge impl p (rest step.1) (codec.child step.1) step.2 next
          pure ((⟨step.1, r.1⟩ :
            (FreeM.liftBind (PlainPos.message X) rest : ProtocolSpec).Path), r.2))
        pure (r.1, x.2 ++ r.2)) =ᵈ
      (do
        let step ← simulateQ impl prover
        let x ← materializeBuf buf
        let next ← simulateQ (fixedForward p)
          (x.1.absorb (codec.encode ⟨.inl (), rfl⟩ step.1).toList)
        let r ← hybridSponge impl p (rest step.1) (codec.child step.1) step.2 next
        pure ((⟨step.1, r.1⟩ :
          (FreeM.liftBind (PlainPos.message X) rest : ProtocolSpec).Path), x.2 ++ r.2)) := by
      have hs := OracleComp.EvalDistEq.bind_bind_swap
        (materializeBuf buf) (simulateQ impl prover)
        (fun x step => do
          let next ← simulateQ (fixedForward p)
            (x.1.absorb (codec.encode ⟨.inl (), rfl⟩ step.1).toList)
          let r ← hybridSponge impl p (rest step.1) (codec.child step.1) step.2 next
          pure ((⟨step.1, r.1⟩ :
            (FreeM.liftBind (PlainPos.message X) rest : ProtocolSpec).Path), x.2 ++ r.2))
      simpa only [bind_assoc, LawfulMonad.pure_bind] using hs
    refine (le_of_eq (discreteTVDist.congr_evalDistEq hswap EvalDistEq.rfl)).trans ?_
    refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ hnonneg fun step => ?_
    by_cases hzero : codec.messageSize root = 0
    · have hnil : (codec.encode root step.1).toList = [] := by
        apply List.eq_nil_of_length_eq_zero
        simp [hzero]
      simp only [root, ite_eq_left hzero, hnil, DuplexSponge.absorb, simulateQ_pure,
        LawfulMonad.pure_bind]
      have hassoc : (do
          let x ← materializeBuf buf
          let r ← hybridSponge impl p (rest step.1) (codec.child step.1) step.2 x.1
          pure ((⟨step.1, r.1⟩ :
            (FreeM.liftBind (PlainPos.message X) rest : ProtocolSpec).Path), x.2 ++ r.2)) =
        ((do
          let x ← materializeBuf buf
          let r ← hybridSponge impl p (rest step.1) (codec.child step.1) step.2 x.1
          pure (r.1, x.2 ++ r.2)) >>= fun r =>
            pure ((⟨step.1, r.1⟩ :
              (FreeM.liftBind (PlainPos.message X) rest : ProtocolSpec).Path), r.2)) := by
        simp only [bind_assoc, LawfulMonad.pure_bind]
      rw [hassoc]
      let mx := do
        let x ← materializeBuf buf
        let r ← hybridSponge impl p (rest step.1) (codec.child step.1) step.2 x.1
        pure (r.1, x.2 ++ r.2)
      let my := simulatedSponge impl p (rest step.1) (codec.child step.1) (sampler.child step.1)
        step.2 (fun c => draw ⟨.inr ⟨step.1, c.val⟩, c.property⟩) buf
      let f : (rest step.1).Path × PermutationProgram U →
          ProbComp ((FreeM.liftBind (PlainPos.message X) rest : ProtocolSpec).Path ×
            PermutationProgram U) :=
        fun r => pure (⟨step.1, r.1⟩, r.2)
      have hbl : discreteTVDist (mx >>= f) (my >>= f) ≤ discreteTVDist mx my :=
        discreteTVDist.bind_le mx my f
      exact hbl.trans (hybridSponge_tv_simulatedSponge_le impl p (rest step.1) (codec.child step.1)
        (sampler.child step.1) step.2 _ buf
        (fun node => bound ⟨.inr ⟨step.1, node.val⟩, node.property⟩) allowances
        (fun node challenge => hsampler ⟨.inr ⟨step.1, node.val⟩, node.property⟩ challenge)
        (fun node => hdraw ⟨.inr ⟨step.1, node.val⟩, node.property⟩)
        (hcover step.1) hclosed)
    · simp only [root, ite_eq_right hzero]
      have hne : (codec.encode root step.1).toList ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        simp only [Vector.length_toList, List.length_nil] at hlen
        exact hzero hlen
      have hflush : (do
          let (sponge, extra) ← materializeBuf buf
          let next ← simulateQ (fixedForward p) (sponge.absorb (codec.encode root step.1).toList)
          let r ← hybridSponge impl p (rest step.1) (codec.child step.1) step.2 next
          pure ((⟨step.1, r.1⟩ :
            (FreeM.liftBind (PlainPos.message X) rest : ProtocolSpec).Path),
            extra ++ r.2)) =ᵈ
        (do
          let (sponge, extra) ← flushBuffer buf
          let next ← simulateQ (fixedForward p) (sponge.absorb (codec.encode root step.1).toList)
          let r ← hybridSponge impl p (rest step.1) (codec.child step.1) step.2 next
          pure ((⟨step.1, r.1⟩ :
            (FreeM.liftBind (PlainPos.message X) rest : ProtocolSpec).Path),
            extra ++ r.2)) := by
        have hf := (flushBuffer_evalDistEq_materializeBuf buf).bind_left
          (fun x => do
            let next ← simulateQ (fixedForward p) (x.1.absorb (codec.encode root step.1).toList)
            let r ← hybridSponge impl p (rest step.1) (codec.child step.1) step.2 next
            pure ((⟨step.1, r.1⟩ :
              (FreeM.liftBind (PlainPos.message X) rest : ProtocolSpec).Path), x.2 ++ r.2))
        simp only [bind_map_left] at hf
        refine EvalDistEq.trans ?_ hf.symm
        refine EvalDistEq.bind_right _ fun ⟨sponge, extra⟩ => ?_
        cases buf with
        | closed s => exact EvalDistEq.rfl
        | openBuf pendingIn rem hpos hlt =>
          dsimp only
          rw [absorb_congr_squeezePos (s₁ := sponge)
            (s₂ := { sponge with squeezePos := Fin.last (SpongeSize.R U) }) hne rfl rfl]
      rw [discreteTVDist.congr_evalDistEq hflush EvalDistEq.rfl]
      refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ hnonneg fun ⟨sponge, extra⟩ => ?_
      refine discreteTVDist.bind_bind_le_of_support _ _ _ _ fun next hnext => ?_
      refine (discreteTVDist.bind_le _ _ _).trans ?_
      have hnextClosed : ∀ s, SpongeBuffer.closed next = .closed s →
          s.squeezePos = Fin.last (SpongeSize.R U) := by
        intro s hs
        cases hs
        exact absorb_squeezePos p _ sponge (Or.inl hne) next hnext
      have hrec := hybridSponge_tv_simulatedSponge_le impl p (rest step.1) (codec.child step.1)
        (sampler.child step.1) step.2 _ (.closed next)
        (fun node => bound ⟨.inr ⟨step.1, node.val⟩, node.property⟩) allowances
        (fun node challenge => hsampler ⟨.inr ⟨step.1, node.val⟩, node.property⟩ challenge)
        (fun node => hdraw ⟨.inr ⟨step.1, node.val⟩, node.property⟩)
        (hcover step.1) hnextClosed
      simpa only [materializeBuf, LawfulMonad.pure_bind, List.nil_append, Prod.mk.eta,
        _root_.bind_pure] using hrec
  | .liftBind (.challenge C) rest, codec, sampler, _, prover, draw, buf, bound, allowances,
      hsampler, hdraw, hcover, hclosed => by
    cases allowances with
    | nil => exact False.elim hcover
    | cons head tail =>
      have hnonneg : (0 : ℝ) ≤ (head :: tail : List ℝ≥0).sum := NNReal.coe_nonneg _
      simp only [hybridSponge, simulatedSponge]
      have hswap : (do
          let x ← materializeBuf buf
          let r ← (do
            let continuations ← simulateQ impl prover
            let squeezed ← recordedSqueeze x.1 (codec.challengeSize ⟨.inl (), rfl⟩)
            let r ← hybridSponge impl p (rest ()) (codec.child ())
              (continuations (codec.decode ⟨.inl (), rfl⟩ squeezed.1)) squeezed.2.1
            pure ((⟨⟨⟩, r.1⟩ : Path (.liftBind (.challenge C) rest : ProtocolSpec)),
              squeezed.2.2 ++ r.2))
          pure (r.1, x.2 ++ r.2)) =ᵈ
        (do
          let continuations ← simulateQ impl prover
          let x ← materializeBuf buf
          let squeezed ← recordedSqueeze x.1 (codec.challengeSize ⟨.inl (), rfl⟩)
          let r ← hybridSponge impl p (rest ()) (codec.child ())
            (continuations (codec.decode ⟨.inl (), rfl⟩ squeezed.1)) squeezed.2.1
          pure ((⟨⟨⟩, r.1⟩ : Path (.liftBind (.challenge C) rest : ProtocolSpec)),
            (x.2 ++ squeezed.2.2) ++ r.2)) := by
        have hs := OracleComp.EvalDistEq.bind_bind_swap
          (materializeBuf buf) (simulateQ impl prover)
          (fun x continuations => do
            let squeezed ← recordedSqueeze x.1 (codec.challengeSize ⟨.inl (), rfl⟩)
            let r ← hybridSponge impl p (rest ()) (codec.child ())
              (continuations (codec.decode ⟨.inl (), rfl⟩ squeezed.1)) squeezed.2.1
            pure ((⟨⟨⟩, r.1⟩ :
              (FreeM.liftBind (PlainPos.challenge C) rest : ProtocolSpec).Path),
              (x.2 ++ squeezed.2.2) ++ r.2))
        simpa only [bind_assoc, LawfulMonad.pure_bind, List.append_assoc] using hs
      refine (le_of_eq (discreteTVDist.congr_evalDistEq hswap EvalDistEq.rfl)).trans ?_
      refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ hnonneg fun continuations => ?_
      let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl (), rfl⟩
      let len := codec.challengeSize root
      let keep (challenge : C) (buf' : SpongeBuffer U) (edge : PermutationProgram U) := do
        let r ← simulatedSponge impl p (rest ()) (codec.child ()) (sampler.child ())
          (continuations challenge) (fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩) buf'
        pure ((⟨⟨⟩, r.1⟩ : Path (.liftBind (.challenge C) rest : ProtocolSpec)), edge ++ r.2)
      let mixed : ProbComp
          (Path (.liftBind (.challenge C) rest : ProtocolSpec) × PermutationProgram U) := do
        let encoded ← $ᵗ (Vector U len)
        let (buf', edge) ← pushBuffer buf encoded.toList
        keep (codec.decode root encoded) buf' edge
      rw [List.sum_cons, NNReal.coe_add, add_comm]
      refine (discreteTVDist.triangle _ mixed _).trans (add_le_add ?_ ?_)
      · let : MeasurableSpace
            (Path (.liftBind (.challenge C) rest : ProtocolSpec) × PermutationProgram U) := ⊤
        have hlaw := evalDist_uniform_pushBuffer_materialize_bind buf len hclosed
          (fun encoded sponge' edges => do
            let r ← hybridSponge impl p (rest ()) (codec.child ())
              (continuations (codec.decode root encoded)) sponge'
            pure ((⟨⟨⟩, r.1⟩ : Path (.liftBind (.challenge C) rest : ProtocolSpec)),
              edges ++ r.2))
        refine le_of_eq_of_le (discreteTVDist.congr_evalDistEq
          (evalDistEq_iff_evalDist_eq.mpr hlaw.symm) EvalDistEq.rfl) ?_
        have hnonneg' : (0 : ℝ) ≤ tail.sum := NNReal.coe_nonneg _
        refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ hnonneg' fun encoded => ?_
        refine discreteTVDist.bind_bind_le_of_support _ _ _ _ fun ⟨buf', edge⟩ hbuf' => ?_
        have hassoc : (do
            let (sponge', extra) ← materializeBuf buf'
            let r ← hybridSponge impl p (rest ()) (codec.child ())
              (continuations (codec.decode root encoded)) sponge'
            pure ((⟨⟨⟩, r.1⟩ : Path (.liftBind (.challenge C) rest : ProtocolSpec)),
              (edge ++ extra) ++ r.2)) =
          ((do
            let (sponge', extra) ← materializeBuf buf'
            let r ← hybridSponge impl p (rest ()) (codec.child ())
              (continuations (codec.decode root encoded)) sponge'
            pure (r.1, extra ++ r.2)) >>= fun r =>
              pure ((⟨⟨⟩, r.1⟩ : Path (.liftBind (.challenge C) rest : ProtocolSpec)),
                edge ++ r.2)) := by
          simp only [bind_assoc, LawfulMonad.pure_bind, List.append_assoc]
        dsimp only
        rw [hassoc]
        refine (discreteTVDist.bind_le _ _ _).trans ?_
        exact hybridSponge_tv_simulatedSponge_le impl p (rest ()) (codec.child ())
          (sampler.child ()) _ _ buf'
          (fun node => bound ⟨.inr ⟨(), node.val⟩, node.property⟩) tail
          (fun node challenge => hsampler ⟨.inr ⟨(), node.val⟩, node.property⟩ challenge)
          (fun node => hdraw ⟨.inr ⟨(), node.val⟩, node.property⟩) hcover.2
          (closedInvariant_pushBuffer buf encoded.toList hclosed hbuf')
      · refine le_of_eq_of_le ?_ ((tv_uniform_decode_preimage_le codec root (draw root)
          fun challenge encoded => do
            let (buf', edge) ← pushBuffer buf encoded.toList
            keep challenge buf' edge).trans ((hdraw root).trans (by exact_mod_cast hcover.1)))
        refine discreteTVDist.congr_evalDistEq EvalDistEq.rfl ?_
        refine EvalDistEq.bind_right _ fun challenge => ?_
        have h := (hsampler root challenge).bind_left fun encoded => do
          let (buf', edge) ← pushBuffer buf encoded.toList
          keep challenge buf' edge
        rw [bind_map_left] at h
        exact h

end Bias

end Interactive.DuplexSponge.ProgrammedHonestSponge
