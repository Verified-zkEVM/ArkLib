/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.HonestInteraction
public import ArkLib.Interactive.FiatShamir.DuplexSponge.DecoderBias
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

/-! ## Static schedules and transcripts -/

private theorem protocolHasMessage_toProtocol :
    (schedule : StaticProtocol) → protocolHasMessage schedule.toProtocol = schedule.hasMessage
  | .done => rfl
  | .message _ _ => rfl
  | .challenge _ tail => protocolHasMessage_toProtocol tail

private theorem transcriptChallengeBeforeMessage_toProtocol :
    (schedule : StaticProtocol) → (tr : Transcript plainRoles schedule.toProtocol) →
    transcriptChallengeBeforeMessage schedule.toProtocol tr =
      schedule.hasChallengeBeforeMessage
  | .done, _ => rfl
  | .message _ tail, tr => transcriptChallengeBeforeMessage_toProtocol tail tr.2
  | .challenge _ tail, _ => protocolHasMessage_toProtocol tail

/-- A suffix without prover messages has exactly one path. -/
private theorem path_eq_pathWithoutMessages :
    (schedule : StaticProtocol) → (h : schedule.hasMessage = false) →
    (path : Path schedule.toProtocol) → path = schedule.pathWithoutMessages h
  | .done, _, _ => rfl
  | .message _ _, h, _ => by cases h
  | .challenge _ tail, h, path => by
    obtain ⟨⟨⟩, rest⟩ := path
    rw [path_eq_pathWithoutMessages tail h rest]
    rfl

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
def compileFixed (p : Equiv.Perm (CanonicalSpongeState U)) (protocol : Protocol)
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    (tr : Transcript plainRoles protocol) (sponge : CanonicalDuplexSponge U) :
    ProbComp (PermutationProgram U) :=
  simulateQ (coinsForward p) (compileTranscriptSponge protocol codec sampler tr sponge)

/-- The honest prover with message absorption answered by `p` and challenge squeezes answered
by recorded fresh uniform states. Like the DSFS prover, it stops at a challenge after which no
prover message remains. A proof device, noncomputable through `recordedSqueeze`. -/
noncomputable def hybridSponge (impl : QueryImpl (unifSpec + ambient) ProbComp)
    (p : Equiv.Perm (CanonicalSpongeState U)) :
    (schedule : StaticProtocol) → (codec : Codec schedule.toProtocol U) →
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type} →
    Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut →
    CanonicalDuplexSponge U → ProbComp (Path schedule.toProtocol × PermutationProgram U)
  | .done, _, _, _, _ => pure (⟨⟩, [])
  | .message X tail, codec, _, prover, sponge => do
    let step ← simulateQ impl prover
    let root : MessageNode (StaticProtocol.message X tail).toProtocol := ⟨.inl (), rfl⟩
    let next ← if tail.hasChallengeBeforeMessage then
      simulateQ (fixedForward p) (sponge.absorb (codec.encode root step.1).toList)
    else pure sponge
    let rest ← hybridSponge impl p tail (codec.child step.1) step.2 next
    pure (⟨step.1, rest.1⟩, rest.2)
  | .challenge C tail, codec, _, prover, sponge =>
    if h : tail.hasMessage = false then pure (⟨⟨⟩, tail.pathWithoutMessages h⟩, [])
    else do
      let continuations ← simulateQ impl prover
      let root : ChallengeNode plainRoles (StaticProtocol.challenge C tail).toProtocol :=
        ⟨.inl (), rfl⟩
      let squeezed ← recordedSqueeze sponge (codec.challengeSize root)
      let rest ← hybridSponge impl p tail (codec.child ())
        (continuations (codec.decode root squeezed.1)) squeezed.2.sponge
      pure (⟨⟨⟩, rest.1⟩, squeezed.2.program ++ rest.2)

/-- The honest prover against drawn challenges, programming a sampled encoded preimage of each
challenge exactly as the simulator does. -/
def simulatedSponge (impl : QueryImpl (unifSpec + ambient) ProbComp)
    (p : Equiv.Perm (CanonicalSpongeState U)) :
    (schedule : StaticProtocol) → (codec : Codec schedule.toProtocol U) →
    ChallengeSampler schedule.toProtocol codec →
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type} →
    Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut →
    ((c : ChallengeNode plainRoles schedule.toProtocol) →
      ProbComp (challengeSpec plainRoles schedule.toProtocol c)) →
    CanonicalDuplexSponge U → ProbComp (Path schedule.toProtocol × PermutationProgram U)
  | .done, _, _, _, _, _, _ => pure (⟨⟩, [])
  | .message X tail, codec, sampler, _, prover, draw, sponge => do
    let step ← simulateQ impl prover
    let root : MessageNode (StaticProtocol.message X tail).toProtocol := ⟨.inl (), rfl⟩
    let next ← if tail.hasChallengeBeforeMessage then
      simulateQ (fixedForward p) (sponge.absorb (codec.encode root step.1).toList)
    else pure sponge
    let rest ← simulatedSponge impl p tail (codec.child step.1) (sampler.child step.1) step.2
      (fun c => draw ⟨.inr ⟨step.1, c.val⟩, c.property⟩) next
    pure (⟨step.1, rest.1⟩, rest.2)
  | .challenge C tail, codec, sampler, _, prover, draw, sponge =>
    if h : tail.hasMessage = false then pure (⟨⟨⟩, tail.pathWithoutMessages h⟩, [])
    else do
      let continuations ← simulateQ impl prover
      let root : ChallengeNode plainRoles (StaticProtocol.challenge C tail).toProtocol :=
        ⟨.inl (), rfl⟩
      let challenge ← draw root
      let encoded ← sampler.sample root challenge
      let output ← programBlocks (codec.challengeSize root) sponge encoded.val
      let rest ← simulatedSponge impl p tail (codec.child ()) (sampler.child ())
        (continuations challenge) (fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩) output.sponge
      pure (⟨⟨⟩, rest.1⟩, output.program ++ rest.2)

end Sponge

/-! ## Unfolding at static schedules -/

section Unfold

variable (impl : QueryImpl (unifSpec + ambient) ProbComp)

private theorem interact_done
    {ProverOut : Transcript plainRoles StaticProtocol.done.toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient) StaticProtocol.done.toProtocol ProverOut)
    (draw : (c : ChallengeNode plainRoles StaticProtocol.done.toProtocol) →
      ProbComp (challengeSpec plainRoles StaticProtocol.done.toProtocol c)) :
    interact impl StaticProtocol.done.toProtocol prover draw =
      (do let _ ← simulateQ impl prover; pure ⟨⟩) := rfl

private theorem interact_message {X : Type} {tail : StaticProtocol}
    {ProverOut : Transcript plainRoles (StaticProtocol.message X tail).toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient) (StaticProtocol.message X tail).toProtocol
      ProverOut)
    (draw : (c : ChallengeNode plainRoles (StaticProtocol.message X tail).toProtocol) →
      ProbComp (challengeSpec plainRoles (StaticProtocol.message X tail).toProtocol c)) :
    interact impl (StaticProtocol.message X tail).toProtocol prover draw = (do
      let step ← simulateQ impl prover
      let rest ← interact impl tail.toProtocol step.2
        fun c => draw ⟨.inr ⟨step.1, c.val⟩, c.property⟩
      pure ⟨step.1, rest⟩) := rfl

private theorem interact_challenge {C : Type} {tail : StaticProtocol}
    {ProverOut : Transcript plainRoles (StaticProtocol.challenge C tail).toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient) (StaticProtocol.challenge C tail).toProtocol
      ProverOut)
    (draw : (c : ChallengeNode plainRoles (StaticProtocol.challenge C tail).toProtocol) →
      ProbComp (challengeSpec plainRoles (StaticProtocol.challenge C tail).toProtocol c)) :
    interact impl (StaticProtocol.challenge C tail).toProtocol prover draw = (do
      let continuations ← simulateQ impl prover
      let challenge ← draw ⟨.inl (), rfl⟩
      let rest ← interact impl tail.toProtocol (continuations challenge)
        fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩
      pure ⟨challenge, rest⟩) := rfl

private theorem interact_done_bind {β : Type}
    {ProverOut : Transcript plainRoles StaticProtocol.done.toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient) StaticProtocol.done.toProtocol ProverOut)
    (draw : (c : ChallengeNode plainRoles StaticProtocol.done.toProtocol) →
      ProbComp (challengeSpec plainRoles StaticProtocol.done.toProtocol c))
    (g : Transcript plainRoles StaticProtocol.done.toProtocol → ProbComp β) :
    interact impl StaticProtocol.done.toProtocol prover draw >>= g =
      (do let _ ← simulateQ impl prover; g ⟨⟩) := by
  rw [interact_done, bind_assoc]
  exact bind_congr fun _ => LawfulMonad.pure_bind _ _

private theorem interact_message_bind {β : Type} {X : Type} {tail : StaticProtocol}
    {ProverOut : Transcript plainRoles (StaticProtocol.message X tail).toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient) (StaticProtocol.message X tail).toProtocol
      ProverOut)
    (draw : (c : ChallengeNode plainRoles (StaticProtocol.message X tail).toProtocol) →
      ProbComp (challengeSpec plainRoles (StaticProtocol.message X tail).toProtocol c))
    (g : Transcript plainRoles (StaticProtocol.message X tail).toProtocol → ProbComp β) :
    interact impl (StaticProtocol.message X tail).toProtocol prover draw >>= g = (do
      let step ← simulateQ impl prover
      let rest ← interact impl tail.toProtocol step.2
        fun c => draw ⟨.inr ⟨step.1, c.val⟩, c.property⟩
      g ⟨step.1, rest⟩) := by
  rw [interact_message, bind_assoc]
  refine bind_congr fun step => ?_
  rw [bind_assoc]
  exact bind_congr fun rest => LawfulMonad.pure_bind _ _

private theorem interact_challenge_bind {β : Type} {C : Type} {tail : StaticProtocol}
    {ProverOut : Transcript plainRoles (StaticProtocol.challenge C tail).toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient) (StaticProtocol.challenge C tail).toProtocol
      ProverOut)
    (draw : (c : ChallengeNode plainRoles (StaticProtocol.challenge C tail).toProtocol) →
      ProbComp (challengeSpec plainRoles (StaticProtocol.challenge C tail).toProtocol c))
    (g : Transcript plainRoles (StaticProtocol.challenge C tail).toProtocol → ProbComp β) :
    interact impl (StaticProtocol.challenge C tail).toProtocol prover draw >>= g = (do
      let continuations ← simulateQ impl prover
      let challenge ← draw ⟨.inl (), rfl⟩
      let rest ← interact impl tail.toProtocol (continuations challenge)
        fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩
      g ⟨challenge, rest⟩) := by
  rw [interact_challenge, bind_assoc]
  refine bind_congr fun continuations => ?_
  rw [bind_assoc]
  refine bind_congr fun challenge => ?_
  rw [bind_assoc]
  exact bind_congr fun rest => LawfulMonad.pure_bind _ _

end Unfold

section CompileUnfold

variable {U : Type} [SpongeUnit U] [SpongeSize U] [FinEnum U] [Nonempty U]

private theorem compileFixed_message (p : Equiv.Perm (CanonicalSpongeState U)) {X : Type}
    {tail : StaticProtocol} (codec : Codec (StaticProtocol.message X tail).toProtocol U)
    (sampler : ChallengeSampler (StaticProtocol.message X tail).toProtocol codec)
    (message : X) (rest : Transcript plainRoles tail.toProtocol)
    (sponge : CanonicalDuplexSponge U) :
    compileFixed p (StaticProtocol.message X tail).toProtocol codec sampler
      (⟨message, rest⟩ : Transcript plainRoles (StaticProtocol.message X tail).toProtocol)
      sponge = (do
      let root : MessageNode (StaticProtocol.message X tail).toProtocol := ⟨.inl (), rfl⟩
      let next ← if tail.hasChallengeBeforeMessage then
        simulateQ (fixedForward p) (sponge.absorb (codec.encode root message).toList)
      else pure sponge
      compileFixed p tail.toProtocol (codec.child message) (sampler.child message) rest next) := by
  change simulateQ (coinsForward p) (do
      let next ← if transcriptChallengeBeforeMessage tail.toProtocol rest then
        liftM (sponge.absorb (codec.encode ⟨.inl (), rfl⟩ message).toList)
      else pure sponge
      compileTranscriptSponge tail.toProtocol (codec.child message) (sampler.child message)
        rest next) = _
  rw [transcriptChallengeBeforeMessage_toProtocol]
  split <;> rename_i h <;>
    simp [h, coinsForward, compileFixed, QueryImpl.simulateQ_add_liftM_right]

private theorem compileFixed_challenge (p : Equiv.Perm (CanonicalSpongeState U)) {C : Type}
    {tail : StaticProtocol} (codec : Codec (StaticProtocol.challenge C tail).toProtocol U)
    (sampler : ChallengeSampler (StaticProtocol.challenge C tail).toProtocol codec)
    (challenge : challengeSpec plainRoles (StaticProtocol.challenge C tail).toProtocol
      ⟨.inl (), rfl⟩) (rest : Transcript plainRoles tail.toProtocol)
    (sponge : CanonicalDuplexSponge U) :
    compileFixed p (StaticProtocol.challenge C tail).toProtocol codec sampler
      (⟨challenge, rest⟩ : Transcript plainRoles (StaticProtocol.challenge C tail).toProtocol)
      sponge =
      if tail.hasMessage then do
        let root : ChallengeNode plainRoles (StaticProtocol.challenge C tail).toProtocol :=
          ⟨.inl (), rfl⟩
        let encoded ← sampler.sample root challenge
        let output ← programBlocks (codec.challengeSize root) sponge encoded.val
        let following ← compileFixed p tail.toProtocol (codec.child ()) (sampler.child ()) rest
          output.sponge
        pure (output.program ++ following)
      else pure [] := by
  change simulateQ (coinsForward p) (if protocolHasMessage tail.toProtocol then do
      let encoded ← liftM (sampler.sample ⟨.inl (), rfl⟩ challenge)
      let result ← liftM (programBlocks (codec.challengeSize ⟨.inl (), rfl⟩) sponge encoded.val)
      let following ← compileTranscriptSponge tail.toProtocol (codec.child ())
        (sampler.child ()) rest result.sponge
      pure (result.program ++ following)
    else pure []) = _
  rw [protocolHasMessage_toProtocol]
  split <;> simp [coinsForward, compileFixed, QueryImpl.simulateQ_add_liftM_left]

end CompileUnfold

/-! ## The simulated sponge is an honest interaction followed by compilation -/

section Compile

variable {U : Type} [SpongeUnit U] [SpongeSize U] [FinEnum U] [Nonempty U]

/-- Drawing each challenge during the honest run and programming a sampled preimage is equal
in distribution to running the honest interaction first and then compiling its transcript.
Prover steps that the DSFS prover never executes are discarded without effect. -/
theorem simulatedSponge_evalDistEq (impl : QueryImpl (unifSpec + ambient) ProbComp)
    (p : Equiv.Perm (CanonicalSpongeState U)) :
    (schedule : StaticProtocol) → (codec : Codec schedule.toProtocol U) →
    (sampler : ChallengeSampler schedule.toProtocol codec) →
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type} →
    (prover : Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut) →
    (draw : (c : ChallengeNode plainRoles schedule.toProtocol) →
      ProbComp (challengeSpec plainRoles schedule.toProtocol c)) →
    (sponge : CanonicalDuplexSponge U) →
    simulatedSponge impl p schedule codec sampler prover draw sponge =ᵈ (do
      let tr ← interact impl schedule.toProtocol prover draw
      let program ← compileFixed p schedule.toProtocol codec sampler tr sponge
      pure (tr.path, program))
  | .done, codec, sampler, _, prover, draw, sponge => by
    rw [interact_done_bind]
    exact (OracleComp.EvalDistEq.bind_const _ _).symm
  | .message X tail, codec, sampler, _, prover, draw, sponge => by
    rw [interact_message_bind]
    simp only [simulatedSponge, compileFixed_message]
    refine EvalDistEq.bind_right _ fun step => ?_
    cases hc : tail.hasChallengeBeforeMessage
    · simp only [Bool.false_eq_true, ite_false, LawfulMonad.pure_bind]
      have h := (simulatedSponge_evalDistEq impl p tail (codec.child step.1)
        (sampler.child step.1) step.2 (fun c => draw ⟨.inr ⟨step.1, c.val⟩, c.property⟩)
        sponge).bind_left (fun r =>
        (pure ((⟨step.1, r.1⟩ : Path (StaticProtocol.message X tail).toProtocol), r.2) :
          ProbComp _))
      simp only [bind_assoc, LawfulMonad.pure_bind] at h
      exact h
    · simp only [ite_true, bind_assoc]
      refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_bind_swap _ _ _).symm
      refine EvalDistEq.bind_right _ fun next => ?_
      have h := (simulatedSponge_evalDistEq impl p tail (codec.child step.1)
        (sampler.child step.1) step.2 (fun c => draw ⟨.inr ⟨step.1, c.val⟩, c.property⟩)
        next).bind_left (fun r =>
        (pure ((⟨step.1, r.1⟩ : Path (StaticProtocol.message X tail).toProtocol), r.2) :
          ProbComp _))
      simp only [bind_assoc, LawfulMonad.pure_bind] at h
      exact h
  | .challenge C tail, codec, sampler, _, prover, draw, sponge => by
    rw [interact_challenge_bind]
    by_cases hmsg : tail.hasMessage = false
    · simp only [simulatedSponge, hmsg, dite_true, LawfulMonad.pure_bind,
        compileFixed_challenge, Bool.false_eq_true, ite_false]
      refine EvalDistEq.symm ?_
      refine EvalDistEq.trans (EvalDistEq.bind_right _ fun _ => ?_)
        (OracleComp.EvalDistEq.bind_const _ _)
      refine EvalDistEq.trans (EvalDistEq.bind_right _ fun challenge => ?_)
        (OracleComp.EvalDistEq.bind_const _ _)
      refine EvalDistEq.trans (EvalDistEq.bind_right _ fun rest => ?_)
        (OracleComp.EvalDistEq.bind_const _ _)
      have h := path_eq_pathWithoutMessages (.challenge C tail) hmsg
        (Transcript.path (⟨challenge, rest⟩ :
          Transcript plainRoles (StaticProtocol.challenge C tail).toProtocol))
      exact h ▸ EvalDistEq.rfl
    · have htrue : tail.hasMessage = true := by simpa using hmsg
      simp only [simulatedSponge, hmsg, bind_assoc, LawfulMonad.pure_bind,
        compileFixed_challenge, ite_true]
      refine EvalDistEq.bind_right _ fun continuations => ?_
      refine EvalDistEq.bind_right _ fun challenge => ?_
      refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_bind_swap _ _ _).symm
      refine EvalDistEq.bind_right _ fun encoded => ?_
      refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_bind_swap _ _ _).symm
      refine EvalDistEq.bind_right _ fun output => ?_
      have h := (simulatedSponge_evalDistEq impl p tail (codec.child ()) (sampler.child ())
        (continuations challenge) (fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩)
        output.sponge).bind_left
        (fun r => (pure ((⟨⟨⟩, r.1⟩ : Path (StaticProtocol.challenge C tail).toProtocol),
          output.program ++ r.2) : ProbComp _))
      simp only [bind_assoc, LawfulMonad.pure_bind] at h
      exact h

end Compile

/-! ## Decoder bias between recorded squeezing and simulated programming -/

/-- Consecutive challenges are separated: after two adjacent challenges no prover message
remains. With positive message encodings, every challenge squeeze that the DSFS prover programs
then starts at an exhausted squeeze cursor. The alternation condition of `NondegenerateRounds`
implies it. -/
def ChallengesSeparated : StaticProtocol → Prop
  | .done => True
  | .message _ tail => ChallengesSeparated tail
  | .challenge _ tail =>
      (∀ C' tail', tail = .challenge C' tail' → tail'.hasMessage = false) ∧
        ChallengesSeparated tail

/-- The schedule starts with a challenge whose squeeze the DSFS prover programs. -/
def StartsWithProgrammedChallenge : StaticProtocol → Prop
  | .challenge _ tail => tail.hasMessage = true
  | _ => False

section Bias

variable {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [FinEnum U] [Nonempty U]

noncomputable local instance : SampleableType U := SampleableType.ofFintype _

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

/-- A uniformly sampled preimage of a challenge under the decoder. Noncomputable through
`UniformPreimage.sampleUniformPreimage`; the simulator uses the executable
`ChallengeSampler.uniform` instead. -/
noncomputable def preimageSampler {protocol : Protocol} (codec : Codec protocol U)
    (node : ChallengeNode plainRoles protocol)
    (challenge : Move plainRoles (node.val.position protocol)) :
    ProbComp (Vector U (codec.challengeSize node)) := by
  classical
  exact UniformPreimage.sampleUniformPreimage (codec.decode node) challenge
    (UniformPreimage.preimage_nonempty _ (codec.decode_surjective node) challenge)

/-- The challenge sampler draws a uniform encoded preimage of each challenge. -/
def SamplesUniformPreimages {protocol : Protocol} (codec : Codec protocol U)
    (sampler : ChallengeSampler protocol codec) : Prop :=
  ∀ node challenge, Subtype.val <$> sampler.sample node challenge =ᵈ
    preimageSampler codec node challenge

omit [SpongeUnit U] [SpongeSize U] [FinEnum U] [Nonempty U] in
/-- The uniform challenge sampler draws uniform decoder preimages. -/
theorem samplesUniformPreimages_uniform {protocol : Protocol} (codec : Codec protocol U)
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
private theorem tv_uniform_decode_preimage_le {protocol : Protocol} (codec : Codec protocol U)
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

/-- A programmed challenge is a challenge before a message. -/
private theorem hasChallengeBeforeMessage_of_starts {tail : StaticProtocol}
    (hstart : StartsWithProgrammedChallenge tail) : tail.hasChallengeBeforeMessage = true := by
  cases tail with
  | done => exact hstart.elim
  | message _ _ => exact hstart.elim
  | challenge _ _ => exact hstart

/-- After a separated challenge, the next challenge is not programmed. -/
private theorem not_startsWithProgrammedChallenge {tail : StaticProtocol}
    (hsep : ∀ C' tail', tail = .challenge C' tail' → tail'.hasMessage = false) :
    ¬ StartsWithProgrammedChallenge tail := by
  intro hstart
  cases tail with
  | done => exact hstart
  | message _ _ => exact hstart
  | challenge C' tail' =>
    have hfalse := hsep C' tail' rfl
    have hstart' : tail'.hasMessage = true := hstart
    rw [hfalse] at hstart'
    exact absurd hstart' (by decide)

/-- Recorded fresh squeezing and simulated programming differ by at most the sum of the
decoder biases against the challenge draws. Each programmed squeeze starts at an exhausted
cursor, which the schedule assumptions maintain. -/
theorem hybridSponge_tv_simulatedSponge_le (impl : QueryImpl (unifSpec + ambient) ProbComp)
    (p : Equiv.Perm (CanonicalSpongeState U)) :
    (schedule : StaticProtocol) → (codec : Codec schedule.toProtocol U) →
    (sampler : ChallengeSampler schedule.toProtocol codec) →
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type} →
    (prover : Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut) →
    (draw : (c : ChallengeNode plainRoles schedule.toProtocol) →
      ProbComp (challengeSpec plainRoles schedule.toProtocol c)) →
    (sponge : CanonicalDuplexSponge U) →
    (bound : Fin schedule.challengeCount → ℝ≥0) →
    SamplesUniformPreimages codec sampler →
    (∀ node, discreteTVDist (codec.decode node <$> ($ᵗ (Vector U (codec.challengeSize node))))
      (draw node) ≤ bound (schedule.challengePosition node)) →
    ChallengesSeparated schedule →
    (∀ node : MessageNode schedule.toProtocol, 0 < codec.messageSize node) →
    (StartsWithProgrammedChallenge schedule →
      sponge.squeezePos = Fin.last (SpongeSize.R U)) →
    discreteTVDist (hybridSponge impl p schedule codec prover sponge)
      (simulatedSponge impl p schedule codec sampler prover draw sponge) ≤
      ∑ i, (bound i : ℝ)
  | .done, _, _, _, _, _, _, bound, _, _, _, _, _ => by
    simp only [hybridSponge, simulatedSponge, discreteTVDist.self]
    exact Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  | .message X tail, codec, sampler, _, prover, draw, sponge, bound, hsampler, hdraw, hsep,
      hsize, _ => by
    have hnonneg : (0 : ℝ) ≤ ∑ i, (bound i : ℝ) :=
      Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
    simp only [hybridSponge, simulatedSponge]
    refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ hnonneg fun step => ?_
    have hne : (codec.encode ⟨.inl (), rfl⟩ step.1).toList ≠ [] := by
      have hpos := hsize ⟨.inl (), rfl⟩
      intro hnil
      have hlen := congrArg List.length hnil
      simp only [Vector.length_toList, List.length_nil] at hlen
      omega
    cases hcbm : tail.hasChallengeBeforeMessage
    · simp only [Bool.false_eq_true, ite_false, LawfulMonad.pure_bind]
      refine (discreteTVDist.bind_le _ _ _).trans ?_
      refine hybridSponge_tv_simulatedSponge_le impl p tail (codec.child step.1)
        (sampler.child step.1) step.2 _ sponge bound
        (fun node challenge => hsampler ⟨.inr ⟨step.1, node.val⟩, node.property⟩ challenge)
        (fun node => hdraw ⟨.inr ⟨step.1, node.val⟩, node.property⟩) hsep
        (fun node => hsize ⟨.inr ⟨step.1, node.val⟩, node.property⟩) fun hstart => ?_
      rw [hasChallengeBeforeMessage_of_starts hstart] at hcbm
      exact absurd hcbm (by decide)
    · simp only [ite_true]
      refine discreteTVDist.bind_bind_le_of_support _ _ _ _ fun next hnext => ?_
      refine (discreteTVDist.bind_le _ _ _).trans ?_
      exact hybridSponge_tv_simulatedSponge_le impl p tail (codec.child step.1)
        (sampler.child step.1) step.2 _ next bound
        (fun node challenge => hsampler ⟨.inr ⟨step.1, node.val⟩, node.property⟩ challenge)
        (fun node => hdraw ⟨.inr ⟨step.1, node.val⟩, node.property⟩) hsep
        (fun node => hsize ⟨.inr ⟨step.1, node.val⟩, node.property⟩)
        fun _ => absorb_squeezePos p _ sponge (Or.inl hne) next hnext
  | .challenge C tail, codec, sampler, _, prover, draw, sponge, bound, hsampler, hdraw, hsep,
      hsize, halign => by
    have hnonneg : (0 : ℝ) ≤ ∑ i, (bound i : ℝ) :=
      Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
    by_cases hmsg : tail.hasMessage = false
    · simp only [hybridSponge, simulatedSponge, hmsg, dite_true, discreteTVDist.self]
      exact hnonneg
    have htrue : tail.hasMessage = true := by simpa using hmsg
    have haligned := halign htrue
    simp only [hybridSponge, simulatedSponge, hmsg]
    refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ hnonneg fun continuations => ?_
    let root : ChallengeNode plainRoles (StaticProtocol.challenge C tail).toProtocol :=
      ⟨.inl (), rfl⟩
    let len := codec.challengeSize root
    let rest (challenge : C) (output : ProgramBlocksOutput U) := do
      let r ← simulatedSponge impl p tail (codec.child ()) (sampler.child ())
        (continuations challenge) (fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩) output.sponge
      pure ((⟨⟨⟩, r.1⟩ : Path (StaticProtocol.challenge C tail).toProtocol),
        output.program ++ r.2)
    let mixed : ProbComp (Path (StaticProtocol.challenge C tail).toProtocol ×
        PermutationProgram U) := do
      let encoded ← $ᵗ (Vector U len)
      let output ← programBlocks len sponge encoded
      rest (codec.decode root encoded) output
    have hsum : ∑ i, (bound i : ℝ) = (bound ⟨0, Nat.zero_lt_succ _⟩ : ℝ) +
        ∑ i : Fin tail.challengeCount, (bound i.succ : ℝ) :=
      Fin.sum_univ_succ (n := tail.challengeCount) fun i => (bound i : ℝ)
    rw [hsum, add_comm]
    refine (discreteTVDist.triangle _ mixed _).trans (add_le_add ?_ ?_)
    · -- recorded squeezing has the law of uniform programming; then the tails differ
      let : MeasurableSpace (Path (StaticProtocol.challenge C tail).toProtocol ×
        PermutationProgram U) := ⊤
      have hlaw := evalDist_uniform_programBlocks_bind len sponge (Or.inl haligned)
        (fun encoded output => do
          let r ← hybridSponge impl p tail (codec.child ())
            (continuations (codec.decode root encoded)) output.sponge
          pure ((⟨⟨⟩, r.1⟩ : Path (StaticProtocol.challenge C tail).toProtocol),
            output.program ++ r.2))
      refine le_of_eq_of_le (discreteTVDist.congr_evalDistEq
        (evalDistEq_iff_evalDist_eq.mpr hlaw.symm) EvalDistEq.rfl) ?_
      have hnonneg' : (0 : ℝ) ≤ ∑ i : Fin tail.challengeCount, (bound i.succ : ℝ) :=
        Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
      refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ hnonneg' fun encoded => ?_
      refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ hnonneg' fun output => ?_
      refine (discreteTVDist.bind_le _ _ _).trans ?_
      refine hybridSponge_tv_simulatedSponge_le impl p tail (codec.child ()) (sampler.child ())
        _ _ output.sponge (fun i => bound i.succ)
        (fun node challenge => hsampler ⟨.inr ⟨(), node.val⟩, node.property⟩ challenge)
        (fun node => hdraw ⟨.inr ⟨(), node.val⟩, node.property⟩) hsep.2
        (fun node => hsize ⟨.inr ⟨(), node.val⟩, node.property⟩)
        (fun hstart => (not_startsWithProgrammedChallenge hsep.1 hstart).elim)
    · -- the challenge draw against the decoded uniform word
      refine le_of_eq_of_le ?_ ((tv_uniform_decode_preimage_le codec root (draw root)
        fun challenge encoded => do
          let output ← programBlocks len sponge encoded
          rest challenge output).trans (hdraw root))
      refine discreteTVDist.congr_evalDistEq EvalDistEq.rfl ?_
      refine EvalDistEq.bind_right _ fun challenge => ?_
      have h := (hsampler root challenge).bind_left fun encoded => do
        let output ← programBlocks len sponge encoded
        rest challenge output
      rw [bind_map_left] at h
      exact h

end Bias

end Interactive.DuplexSponge.ProgrammedHonestSponge
