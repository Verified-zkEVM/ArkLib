/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.HistoryReadout
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.NativeDirect

/-!
# Reading the verifier view from completed word histories

On a collision-free prefix, the sampled sponge table replays the verifier's view. The completed
histories retain all the rate units read by that prefix, so reading the word cache gives the same
verifier view. Both decisions run in the same ambient state. After transport to the native game,
presampling allows the sponge reconstruction to be dropped.

## Main result

* `prEvent_historySoundness_le_nativeWordDirect` bounds the collision-free history game by
  the native word game with the direct verifier.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM D2SQuery MeasureTheory
open Interaction.TwoParty.Lens
open scoped ENNReal

variable {ι StmtIn StmtOut U : Type} {ambient : OracleSpec ι}
  [SpongeSize U] [SpongeUnit U] {δ : Nat} {protocol : ProtocolSpec}

local notation "Public" => unifSpec + (ambient + duplexSpongeOracle StmtIn U)
local notation "Word" c => challengeWordSpec StmtIn U δ c

private abbrev SoundnessView (StmtIn U : Type) [SpongeUnit U] [SpongeSize U]
    (δ : Nat) (protocol : ProtocolSpec) :=
  Σ input : StmtIn × Proof U δ protocol,
    TranscriptAt plainRoles protocol input.2.2 × CanonicalDuplexSponge U

private def soundnessView (codec : Codec protocol U) (stmt : StmtIn) (proof : Proof U δ protocol) :
    OracleComp (duplexSpongeOracle StmtIn U)
      (TranscriptAt plainRoles protocol proof.2 × CanonicalDuplexSponge U) :=
  simulateQ forwardSpongeToFull (completeFromStart protocol codec stmt proof.1 proof.2)

private def soundnessPrefix (codec : Codec protocol U)
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    OracleComp Public (SoundnessView StmtIn U δ protocol) := do
  let (stmt, ⟨proof, _⟩) ← adv.nargProgram
  let run ← liftComp (soundnessView codec stmt proof) Public
  pure ⟨(stmt, proof), run⟩

private def soundnessDecision
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (stmt : StmtIn) (proof : Proof U δ protocol) (view : TranscriptAt plainRoles protocol proof.2) :
    OracleComp ambient (Option (StmtIn × StmtOut)) :=
  Option.map (stmt, ·) <$> (V.verify stmt view.val).run

private theorem dsfsSoundnessCore_eq_prefix
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    dsfsSoundnessCore V codec adv =
      (soundnessPrefix codec adv >>= fun run =>
        liftComp (soundnessDecision V run.1.1 run.1.2 run.2.1) Public) := by
  unfold dsfsSoundnessCore soundnessPrefix
  simp only [bind_assoc, LawfulMonad.pure_bind]
  apply bind_congr
  rintro ⟨stmt, proof, out⟩
  rw [duplexSpongeFiatShamir_verify_run_eq_completeFromStart, liftComp_bind, bind_assoc]
  have hS := liftComp_liftComp (spec₁ := duplexSpongeOracle StmtIn U)
    (spec₂ := ambient + duplexSpongeOracle StmtIn U) (spec₃ := Public)
    (i₁₂ := inferInstance) (i₂₃ := inferInstance) (i₁₃ := inferInstance)
    (fun _ => rfl) (soundnessView codec stmt proof)
  have hA (v : TranscriptAt plainRoles protocol proof.2) :=
    liftComp_liftComp (spec₁ := ambient)
      (spec₂ := ambient + duplexSpongeOracle StmtIn U) (spec₃ := Public)
      (i₁₂ := inferInstance) (i₂₃ := inferInstance) (i₁₃ := inferInstance)
      (fun _ => rfl) ((V.verify stmt v.val).run)
  change ((liftComp (liftComp (soundnessView codec stmt proof)
    (ambient + duplexSpongeOracle StmtIn U)) Public) >>= _) = _
  rw [hS]
  exact bind_congr fun r => by
    rw [hA, soundnessDecision, liftComp_map, map_eq_pure_bind]

section Replay

variable [DecidableEq StmtIn] [DecidableEq U] [∀ n, SampleableType (Vector U n)]

private theorem soundnessPrefix_replay {σ : Type} (codec : Codec protocol U)
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut)
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (start : σ × HistoryState StmtIn U δ protocol)
    (z : SoundnessView StmtIn U δ protocol × (σ × HistoryState StmtIn U δ protocol))
    (hz : z ∈ support ((simulateQ (gameImpl ambientImpl (historyImpl codec))
      (soundnessPrefix codec adv)).run start))
    (hfresh : z.2.2.table.QueriesFresh) (hcf : z.2.2.table.CollisionFree) :
    simulateQ (spongeTableImpl z.2.2.table)
      (completeFromStart protocol codec z.1.1.1 z.1.1.2.1 z.1.1.2.2) = some z.1.2 := by
  simp only [soundnessPrefix, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨⟨⟨stmt, proof, out⟩, next⟩, _, run, hr, rfl⟩ := hz
  exact (historyGameRun_replay codec ambientImpl
    (completeFromStart protocol codec stmt proof.1 proof.2) next run hr).2 hfresh hcf

end Replay

section Cache

variable [DecidableEq StmtIn] [VCVCompatible U] [∀ n, SampleableType (Vector U n)]
  (schedule : StaticProtocol) (sc : StaticCodec U schedule)
  [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]


local notation "C" => StaticCodec.toCodec schedule sc

private theorem completedWordView_eq_replay
    (haligned : sc.ChallengesAligned)
    (state : HistoryState StmtIn U δ schedule.toProtocol)
    (hv : HistoryState.Valid schedule sc state) (hcf : state.table.CollisionFree)
    (run : SoundnessView StmtIn U δ schedule.toProtocol)
    (hreplay : simulateQ (spongeTableImpl state.table)
      (completeFromStart schedule.toProtocol C run.1.1 run.1.2.1 run.1.2.2) = some run.2)
    (filled : TrackedWordState StmtIn U δ C)
    (hf : filled ∈ support (completeHistoryState C state))
    (r : TranscriptAt plainRoles schedule.toProtocol run.1.2.2 × (Word C).QueryCache)
    (hr : r ∈ support ((simulateQ (wordSampler C).withCaching
      (wordViewProgram C run.1.1 run.1.2)).run filled.cache)) :
    r.1 = run.2.1 := by
  rw [completeHistoryState, _root_.support_map] at hf
  obtain ⟨cache, hc, rfl⟩ := hf
  have hinv := hv.2 hcf
  have hrates := fillHistories_cacheRatesAgree schedule sc haligned hv.1 hcf hinv.1 hinv.2 hc
  have hdecode := fillHistories_cacheDecodes C hinv.1.keys hc
  have hle := cacheGrows_simulateQ (get := id) (wordSampler C).withCaching
    (fun key => cacheGrows_withCaching key) _ cache.1 r hr
  have hdec : CacheDecodes C r.2 :=
    simulateQ_run_preservesInv (wordSampler C).withCaching (CacheDecodes C)
      (fun _ _ h _ hz => (cacheDecodes_withCaching (wordSampler_decodes C) h hz).1)
      _ cache.1 hdecode r hr
  exact (verifierView_eq_of_cacheRatesAgree schedule sc haligned hrates hle hdec _ _ hreplay
    (QueryImpl.simulateQ_toPartialImpl_snd_of_mem_support_run_simulateQ_withCaching
      (wordSampler C) _ hr)).symm

private def runSoundnessDecision
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (stmt : StmtIn) (proof : Proof U δ protocol)
    (view : TranscriptAt plainRoles protocol proof.2) (a : world.State) :
    ProbComp (Option (StmtIn × StmtOut)) :=
  (simulateQ world.impl (soundnessDecision V stmt proof view)).run' a

private def runWordDecision
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U) (world : StatefulOracle unifSpec ambient)
    (stmt : StmtIn) (proof : Proof U δ protocol) (a : world.State)
    (cache : (Word codec).QueryCache)
    [DecidableEq (ChallengeNode plainRoles protocol)] :
    ProbComp (Option (StmtIn × StmtOut)) := do
  let v ← (simulateQ (wordSampler codec).withCaching (wordViewProgram codec stmt proof)).run cache
  runSoundnessDecision V world stmt proof v.1 a

private theorem prEvent_historySoundness_eq_completed
    (haligned : sc.ChallengesAligned) (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) → Type}
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut)
    (start : world.State) (event : Option (StmtIn × StmtOut) → Prop) :
    Pr{let z ← (simulateQ (gameImpl world.impl (historyImpl (δ := δ) C))
      (dsfsSoundnessCore V C adv)).run (start, {})}[event z.1 ∧ z.2.2.table.CollisionFree] =
    Pr{let z ← (simulateQ (gameImpl world.impl (historyImpl (δ := δ) C))
          (soundnessPrefix C adv)).run (start, {})
       let filled ← completeHistoryState C z.2.2
       let verdict ← runWordDecision V C world z.1.1.1 z.1.1.2 z.2.1 filled.cache}[
          event verdict ∧ z.2.2.table.CollisionFree] := by
  rw [dsfsSoundnessCore_eq_prefix, simulateQ_bind, StateT.run_bind]
  simp only [_root_.map_bind]
  refine prEvent_bind_congr_of_support _ _ _ fun z hz => ?_
  rw [run_liftComp_ambient]
  simp only [Functor.map_map]
  by_cases hcf : z.2.2.table.CollisionFree
  · simp only [hcf, and_true]
    let run := z.1
    have hv := historyImpl_run_valid schedule sc haligned world.impl _ start z hz
    have hr := soundnessPrefix_replay C adv world.impl (start, {}) z hz hv.1.queriesFresh hcf
    rw [prEvent_bind_congr_of_support (completeHistoryState C z.2.2) _
      (fun _ => (fun verdict => event verdict) <$>
        runSoundnessDecision V world run.1.1 run.1.2 run.2.1 z.2.1)]
    · rw [OracleComp.prEvent_bind_const]
      simp only [run, runSoundnessDecision, StateT.run'_eq, Functor.map_map]
    · intro filled hf
      simp only [runWordDecision, _root_.map_bind]
      rw [prEvent_bind_congr_of_support _ _ (fun _ => (fun verdict => event verdict) <$>
        runSoundnessDecision V world run.1.1 run.1.2 run.2.1 z.2.1)]
      · rw [OracleComp.prEvent_bind_const]
      · intro r hw
        rw [completedWordView_eq_replay schedule sc haligned z.2.2 hv hcf run hr filled hf r hw]
  · simp only [hcf, and_false]
    simp

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [VCVCompatible U]
  [∀ n, SampleableType (Vector U n)] in
private theorem runSoundnessDecision_eq
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (stmt : StmtIn) (proof : Proof U δ protocol)
    (view : TranscriptAt plainRoles protocol proof.2) (a : world.State) :
    runSoundnessDecision V world stmt proof view a =
      Option.map (stmt, ·) <$>
        (simulateQ world.impl (V.verify stmt view.val).run).run' a := by
  simp only [runSoundnessDecision, soundnessDecision, StateT.run'_eq, simulateQ_map, StateT.run_map,
    Functor.map_map]

private theorem nativeSoundnessWord_eq_run
    (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) → Type}
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut) :
    (do
      let a ← world.init
      let z ← (simulateQ (gameImpl world.impl (trackedTotalImpl C (uniformWordSource C)))
        (soundnessPrefix C adv)).run (a, ⟨[], {}, ∅, false⟩)
      runWordDecision V C world z.1.1.1 z.1.1.2 z.2.1 z.2.2.cache) =ᵈ
    playNativeWordGame C world (wordSampler C) (nativeWordDirectProgram V C adv) := by
  refine EvalDistEq.trans ?_ (playNativeWordGame_nativeWordDirect_eq_run C world
    (wordSampler C) (uniformWordSource C) (fun _ => rfl) (fun _ => rfl) V adv).symm
  refine EvalDistEq.bind_right _ fun a => ?_
  have hproject := simulateQ_trackedTotal_project (δ := δ) C (uniformWordSource C) world.impl
    (soundnessPrefix C adv) (a, ⟨[], {}, ∅, false⟩)
  refine EvalDistEq.trans (my := do
    let z ← (simulateQ (gameImpl world.impl (cachedTotalImpl C (uniformWordSource C)))
      (soundnessPrefix C adv)).run (a, ({}, ∅))
    runWordDecision V C world z.1.1.1 z.1.1.2 z.2.1 z.2.2.2) ?_ ?_
  · simpa only [bind_map_left, Prod.map_fst, Prod.map_snd, id_eq] using
      hproject.symm.bind_left (fun z => runWordDecision V C world z.1.1.1 z.1.1.2 z.2.1 z.2.2.2)
  · simp only [soundnessPrefix, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
      bind_assoc, LawfulMonad.pure_bind, runWordDecision]
    refine EvalDistEq.bind_right _ fun z => ?_
    obtain ⟨⟨stmt, proof, out⟩, state⟩ := z
    have h := cachedTotalRun_erase C (wordSampler C) (uniformWordSource C)
      (fun _ => rfl) (fun _ => rfl) world.impl (soundnessView C stmt proof)
      (wordViewProgram C stmt proof) (fun v a => runSoundnessDecision V world stmt proof v a)
      state
    simpa only [runSoundnessDecision_eq, map_eq_pure_bind] using h

/-- On collision-free executions, the soundness outcome of the history game is dominated by
the concrete D2S adversary followed by the direct word verifier. -/
theorem prEvent_historySoundness_le_nativeWordDirect
    (haligned : sc.ChallengesAligned) (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) → Type}
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut)
    (event : Option (StmtIn × StmtOut) → Prop) :
    Pr{let z ← playGame world (historyImpl (δ := δ) C) {} (dsfsSoundnessCore V C adv)}[
        event z.1 ∧ z.2.table.CollisionFree] ≤
      Pr{let z ← playNativeWordGame C world (wordSampler C) (nativeWordDirectProgram V C adv)}[
        event z] := by
  rw [← (nativeSoundnessWord_eq_run schedule sc world V adv).prEvent_eq event]
  simp only [playGame, _root_.map_bind]
  refine prEvent_bind_mono_of_support _ _ _ fun a _ => ?_
  have h := completedHistoryGame_prEvent_and_collisionFree_le (δ := δ) schedule sc haligned
    world.impl (soundnessPrefix C adv) a (fun z =>
      runWordDecision V C world z.1.1.1 z.1.1.2 z.2.1 z.2.2.cache) event
  have he := prEvent_historySoundness_eq_completed schedule sc haligned world V adv a event
  simp only [prEvent_norm, LawfulMonad.bind_pure_comp] at he h ⊢
  exact he.le.trans h

end Cache

end Interactive.DuplexSponge
