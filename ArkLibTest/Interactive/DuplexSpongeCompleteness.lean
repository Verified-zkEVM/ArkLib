/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/

import ArkLib.Interactive.FiatShamir.DuplexSponge.Completeness

/-! Instantiate completeness at zero error for a reduction whose output is the verifier message.

Parts of this file were produced with Codex.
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

end Interactive.Tests.DuplexSpongeCompleteness
