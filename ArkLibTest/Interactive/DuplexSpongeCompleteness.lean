/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/

import ArkLib.Interactive.FiatShamir.DuplexSponge.Completeness

/-! Instantiate completeness of the duplex-sponge compiler on two small reductions.

The first reduction has one verifier message and outputs it. Its completeness at zero error
carries over to the compiled reduction for a fixed sponge.

The second reduction is an echo proof. The prover sends a message, receives a challenge and sends
the challenge back, and the verifier checks the echo. Its perfect completeness is proved with fresh
uniform challenges and then carried over to the compiled reduction, both for a fixed sponge and
against `randomSpongeOracle`.

Parts of this file were produced with Codex. The echo section was produced with Claude Code.
-/

namespace Interactive.Tests.DuplexSpongeCompleteness

open Interactive.DuplexSponge OracleComp OracleSpec MeasureTheory

private instance : SpongeSize UInt8 where
  N := 2
  R := 1

private abbrev Word := Vector UInt8 1

private def protocol : ProtocolSpec := .challenge Word .done

private def noMessage {α : Sort _} (node : MessageNode protocol) : α :=
  match node with
  | ⟨.inl (), h⟩ => nomatch h
  | ⟨.inr ⟨(), q⟩, _⟩ => nomatch q

private def codec : DuplexSponge.Codec protocol UInt8 where
  messageSize _ := 1
  challengeSize _ := 1
  encode := fun node => noMessage node
  parse := fun node => noMessage node
  parse_encode := fun node => noMessage node
  encode_of_parse_eq_some := fun node => noMessage node
  decode
    | ⟨.inl (), _⟩, word => word
    | ⟨.inr ⟨(), q⟩, _⟩, _ => nomatch q
  decode_surjective
    | ⟨.inl (), _⟩ => Function.surjective_id
    | ⟨.inr ⟨(), q⟩, _⟩ => nomatch q

private def source : Interactive.Reduction emptySpec protocol Unit Unit Word Unit where
  prover _ _ := pure (fun msg => pure (msg, ()))
  verifier.verify _ tr := pure tr.1

private abbrev world : StatefulOracle unifSpec emptySpec := .empty

private theorem source_complete (f : DuplexSpongeOracleFamily Unit UInt8) (salt : Vector UInt8 2) :
    ∀ stmt, source.completeness (fixedChallengeWorld world f codec stmt salt)
      {x ∈ (Set.univ : Set (Unit × Unit)) | x.1 = stmt} Set.univ 0 := by
  intro stmt s w _
  cases stmt
  cases s
  cases w
  let : MeasurableSpace (Outcome plainRoles protocol (fun _ => Word × Unit) Word) := ⊤
  let oracle := fixedChallengeWorld world f codec () salt
  change 1 - 0 ≤ 𝒟[oracle.experiment (source.runOutcome () ())] _
  simp only [oracle, fixedChallengeWorld, StatefulOracle.experiment_eq_map_experimentWithState,
    ← StatefulOracle.experimentWithState_simulateQ]
  rw [simulateQ_runOutcome_fixedChallenge]
  generalize fixedForwardImpl f.realizationAnswer = forward
  generalize fixedSpongeStart f () salt = sponge
  simp only [source, protocol, ProtocolSpec.challenge, ProtocolSpec.done,
    runProverTranscript]
  let root : ChallengeNode plainRoles protocol := ⟨.inl (), rfl⟩
  let msg := codec.decode root
    (evalWithAnswerFn forward (sponge.squeeze (codec.challengeSize root))).1
  let obs : Outcome plainRoles protocol (fun _ => Word × Unit) Word :=
    ⟨⟨msg, ()⟩, (msg, ()), some msg⟩
  change 1 - 0 ≤ 𝒟[(pure obs : ProbComp _)] {z | OutputJudgement.ofPair.honest Set.univ z}
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro z hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact OutputJudgement.ofPair_honest_iff.mpr ⟨msg, rfl, rfl, Set.mem_univ _⟩

example (f : DuplexSpongeOracleFamily Unit UInt8) (salt : Vector UInt8 2) :
    (Reduction.duplexSpongeFiatShamir source codec 2 (pure salt)).completeness
      ((fixedSpongeWorld world f).prod (.fresh _)) Set.univ Set.univ 0 :=
  Reduction.duplexSpongeFiatShamir_completeness_fixed source world f codec salt
    (source_complete f salt)

/-! ### Echo proof -/

namespace Echo

local instance : SampleableType UInt8 :=
  SampleableType.ofEquiv
    (⟨UInt8.ofFin, UInt8.toFin, by intro i; simp, by intro u; simp⟩ : Fin 256 ≃ UInt8)

local instance : VCVCompatible Unit where
local instance : VCVCompatible UInt8 where

/-- A prover message, a verifier challenge, and a second prover message. -/
private abbrev protocol : ProtocolSpec :=
  .liftBind (.message Word) fun _ => .liftBind (.challenge Word) fun _ =>
    .liftBind (.message Word) fun _ => .pure ⟨⟩

/-- Every message and challenge is one sponge unit. -/
private def codec : DuplexSponge.Codec protocol UInt8 where
  messageSize _ := 1
  challengeSize _ := 1
  encode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => v
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩ => v
    | .inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩⟩ => nomatch node
  parse := fun ⟨node, h⟩ word =>
    match node with
    | .inl _ => some word
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩ => some word
    | .inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩⟩ => nomatch node
  parse_encode := fun ⟨node, h⟩ _ =>
    match node with
    | .inl _ => rfl
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩ => rfl
    | .inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩⟩ => nomatch node
  encode_of_parse_eq_some := fun ⟨node, h⟩ _ _ hparse =>
    match node with
    | .inl _ => (Option.some.inj hparse).symm
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩ => (Option.some.inj hparse).symm
    | .inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩⟩ => nomatch node
  decode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨_, .inl _⟩ => v
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  decode_surjective := fun ⟨node, h⟩ =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨_, .inl _⟩ => Function.surjective_id
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node

/-- The prover sends 13, receives a challenge, and echoes it. The verifier checks the echo. -/
private def source : Interactive.Proof emptySpec protocol Unit Unit where
  prover _ _ := pure ⟨#v[13], pure fun challenge => pure ⟨challenge, pure ((), ())⟩⟩
  verifier.verify _ tr :=
    let challenge : Word := tr.2.1
    if challenge == tr.2.2.1 then pure () else failure

/-- Uniform sampling at the one challenge node. -/
private instance : ∀ c, SampleableType (challengeSpec plainRoles protocol c) :=
  fun ⟨node, h⟩ =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨_, .inl _⟩ => inferInstanceAs (SampleableType Word)
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node

/-- The challenge node, reached after the prover sends 13. -/
private abbrev root : ChallengeNode plainRoles protocol := ⟨.inr ⟨#v[13], .inl ⟨⟩⟩, rfl⟩

/-- The honest run draws one challenge `c` and produces the transcript `13, c, c`. -/
private theorem source_run :
    Interaction.TwoParty.Lens.run protocol
        ((source.prover () ()).simulate
          (QueryImpl.proverWithCoins (chal := challengeSpec plainRoles protocol)))
        (sampler plainRoles protocol QueryImpl.challengeWithCoins) =
      (fun c : (challengeSpec plainRoles protocol).Range root =>
        (⟨⟨#v[13], c, c, ⟨⟩⟩, ((), ()), ()⟩ :
          (_ : Transcript protocol) × (Unit × Unit) × Unit)) <$>
        QueryImpl.challengeWithCoins (ambient := emptySpec) root := by
  rfl

/-- The echo proof is perfectly complete with fresh uniform challenges. -/
private theorem source_complete :
    source.completeness (world.prod (.fresh _)) Set.univ Set.univ 0 := by
  rintro ⟨⟩ ⟨⟩ _
  let : MeasurableSpace (Outcome plainRoles protocol (fun _ => Unit × Unit) Unit) := ⊤
  change 1 - 0 ≤ 𝒟[(world.prod (.fresh _)).experiment (source.runOutcome () ())] _
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro o ho
    have ho := StatefulOracle.support_experiment_subset _ _ ho
    rw [Reduction.runOutcome, Verifier.runWithCoins, source_run] at ho
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ho
    obtain ⟨x, hx, v, hv, rfl⟩ := ho
    rw [_root_.support_map] at hx
    obtain ⟨c, -, rfl⟩ := hx
    simp only [Verifier.liftWorld_self, source] at hv
    have hcc : (show Word from c) == (show Word from c) := beq_self_eq_true _
    simp only [hcc, ↓reduceIte, OptionT.run_pure, simulateQ_pure, support_pure,
      Set.mem_singleton_iff] at hv
    subst hv
    exact OutputJudgement.ofPair_honest_iff.mpr ⟨(), rfl, rfl, Set.mem_univ _⟩

/-- The compiled echo proof is perfectly complete for every fixed sponge and salt. -/
example (f : DuplexSpongeOracleFamily Unit UInt8) (salt : Vector UInt8 2) :
    (Reduction.duplexSpongeFiatShamir source codec 2 (pure salt)).completeness
      ((fixedSpongeWorld world f).prod (.fresh _)) Set.univ Set.univ 0 :=
  Reduction.duplexSpongeFiatShamir_perfectCompleteness_fixed source world f codec salt
    source_complete

/-- The compiled echo proof is perfectly complete against a random sponge and a uniform salt. -/
example :
    (Reduction.duplexSpongeFiatShamir source codec 2 (liftM ($ᵗ Vector UInt8 2))).completeness
      ((world.prod (randomSpongeOracle Unit UInt8)).prod (.fresh _)) Set.univ Set.univ 0 :=
  Reduction.duplexSpongeFiatShamir_perfectCompleteness source world codec ($ᵗ Vector UInt8 2)
    source_complete

end Echo

end Interactive.Tests.DuplexSpongeCompleteness
