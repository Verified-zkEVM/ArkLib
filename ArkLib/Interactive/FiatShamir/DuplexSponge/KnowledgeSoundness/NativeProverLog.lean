/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.DecoderBiasHop
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.Extractor

/-!
# Public query logs of the concrete D2S prover

The native codec bridge issues one Fiat–Shamir query for each source verifier-message query,
including a memo hit. Public logs retain those queries and ambient replies in chronological
order. The finite fiber sampler uses private coins, which do not enter the public log.

## Main results

* `d2sProgram_logged_evalDistEq` compares the total native prover’s public log and final FS
  and ambient states to running the total wrapper against the cached challenge-word source.
* `d2sAlgo_logged_evalDistEq` gives the same comparison for the wrapper with explicit abort.
* `canonicalLoggedPhases_evalDistEq` compares two successive phases, retaining their separate
  logs and carrying one codec memo across both runs.
* `cachedWordSource_run_log_cache_isSome_iff` describes the final word-cache domain.
-/

@[expose] public section
namespace Interactive.DuplexSponge
open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

private theorem withQueryLog_simulateQ_stateful_project
    {ι κ σ α β : Type} {spec : OracleSpec ι} {target : OracleSpec κ}
    (inner : QueryImpl spec (StateT σ (OracleComp target)))
    (sourceLog : QueryLog spec → List β) (targetLog : QueryLog target → List β)
    (hsourceNil : sourceLog [] = []) (htargetNil : targetLog [] = [])
    (hsourceAppend : ∀ s t, sourceLog (s ++ t) = sourceLog s ++ sourceLog t)
    (htargetAppend : ∀ s t, targetLog (s ++ t) = targetLog s ++ targetLog t)
    (hstep : ∀ q state, (fun z => ((z.1.1, targetLog z.2), z.1.2)) <$>
      ((inner q).run state).withQueryLog =
        (fun z => ((z.1, sourceLog [⟨q, z.1⟩]), z.2)) <$> (inner q).run state)
    (program : OracleComp spec α) (state : σ) :
    (fun z => ((z.1.1, targetLog z.2), z.1.2)) <$>
      ((simulateQ inner program).run state).withQueryLog =
        (fun z => ((z.1.1, sourceLog z.1.2), z.2)) <$>
          (simulateQ inner program.withQueryLog).run state := by
  induction program using OracleComp.inductionOn generalizing state with
  | pure x => simp [hsourceNil, htargetNil]
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      withQueryLog_bind, withQueryLog_query, _root_.map_bind,
      bind_assoc, LawfulMonad.pure_bind, Functor.map_map, Prod.map, id_eq,
      htargetAppend]
    have h := congrArg (fun z => z >>= fun r =>
      (fun a => ((a.1.1, r.1.2 ++ targetLog a.2), a.1.2)) <$>
        ((simulateQ inner (next r.1.1)).run r.2).withQueryLog) (hstep q state)
    simp only [bind_map_left] at h
    refine h.trans ?_
    refine bind_congr fun r => ?_
    have htail := congrArg (Functor.map (fun z =>
      ((z.1.1, sourceLog [⟨q, r.1⟩] ++ z.1.2), z.2))) (ih r.1 r.2)
    simpa only [simulateQ_map, StateT.run_map, Functor.map_map, Function.comp_def,
      Prod.map, id_eq, hsourceAppend] using htail


variable {ι StmtIn U : Type} {ambient : OracleSpec ι} {δ : Nat} {protocol : ProtocolSpec}
  [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)]
  [Fintype U]

local notation "Key" => StmtIn × Vector U δ × ChallengeNode plainRoles protocol
local notation "FS" =>
  unifSpec + (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
local notation "UnSalted" => unifSpec + (ambient + TraceTransform.targetSpec StmtIn U δ protocol)
local notation "Source" => TraceTransform.targetSpec StmtIn U δ protocol + unifSpec
local notation "WSpec" c => challengeWordSpec StmtIn U δ c
local notation "FullSpec" c => unifSpec + (ambient + WSpec c)
local notation "Memo" c => TraceTransform.Memo StmtIn U δ c
local notation "WC" c => OracleSpec.QueryCache (WSpec c)
local notation "KC" =>
  OracleSpec.QueryCache (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))

local notation "Public" => ambient + TraceTransform.targetSpec StmtIn U δ protocol
local notation "SaltedPublic" => ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)

/-- Drop private coins and retain the decoded verifier message at each word-query occurrence. -/
def decodedWordLog (codec : Codec protocol U) (log : QueryLog (FullSpec codec)) :
    QueryLog Public :=
  log.publicQueries.map fun
  | ⟨.inl q, answer⟩ => ⟨.inl q, answer⟩
  | ⟨.inr key, answer⟩ => ⟨.inr key, answer.1⟩

private def sourcePublicLog (log : QueryLog Source) : QueryLog Public :=
  log.fst.map fun entry => ⟨.inr entry.1, entry.2⟩

omit [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)]
  [Fintype U] in
private theorem codecSource_withQueryLog {α : Type} (p : OracleComp Source α) :
    (fun z => (z.1, z.2.publicQueries)) <$>
      (simulateQ (codecSource (ambient := ambient)) p).withQueryLog =
        simulateQ codecSource
          ((fun z => (z.1, sourcePublicLog (ambient := ambient) z.2)) <$> p.withQueryLog) := by
  apply withQueryLog_simulateQ_project codecSource sourcePublicLog QueryLog.publicQueries
    rfl rfl
    (by intros; simp only [sourcePublicLog, QueryLog.fst_append, List.map_append])
    (by intros; exact QueryLog.snd_append _ _)
  rintro (key | n)
  · change _ = (fun r => (r, ([⟨.inr key, r⟩] : QueryLog Public))) <$>
      (query (spec := UnSalted) (.inr (.inr key)) : OracleComp UnSalted _)
    change (fun z => (z.1, z.2.publicQueries)) <$>
      (query (spec := UnSalted) (.inr (.inr key)) : OracleComp UnSalted _).withQueryLog = _
    erw [withQueryLog_query]
    simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
    rfl
  · change (fun z => (z.1, z.2.publicQueries)) <$>
      (query (spec := UnSalted) (.inl n) : OracleComp UnSalted _).withQueryLog =
      (fun r => (r, ([] : QueryLog Public))) <$>
        (query (spec := UnSalted) (.inl n) : OracleComp UnSalted _)
    erw [withQueryLog_query]
    simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
    rfl

omit [Fintype U] in
private theorem codecBridge_log_step (codec : Codec protocol U)
    (sampler : ChallengeSampler protocol codec) (key : Key) (memo : Memo codec) :
    (fun z => ((z.1.1, sourcePublicLog (ambient := ambient) z.2), z.1.2)) <$>
      (((codecBridge codec sampler key).run memo) :
        OracleComp Source ((WSpec codec).Range key × Memo codec)).withQueryLog =
      (fun z => ((z.1, ([⟨.inr key, z.1.1⟩] : QueryLog Public)), z.2)) <$>
        (((codecBridge codec sampler key).run memo) :
          OracleComp Source ((WSpec codec).Range key × Memo codec)) := by
  simp only [codecBridge, StateT.run_bind, StateT.run_lift, StateT.run_get,
    LawfulMonad.pure_bind, bind_assoc]
  rw [withQueryLog_bind]
  erw [withQueryLog_query (spec := Source) (.inl key)]
  simp only [bind_assoc, LawfulMonad.pure_bind, _root_.map_bind]
  congr 1
  funext answer
  cases hm : memo.dlookup key with
  | some word =>
    rfl
  | none =>
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_set,
      LawfulMonad.pure_bind, bind_assoc, Functor.map_map]
    let p := sampler.sample key.2.2 answer
    let K : {encoded : Vector U (codec.challengeSize key.2.2) //
        codec.decode key.2.2 encoded = answer} → (WSpec codec).Range key × Memo codec :=
      fun word => ((answer, word.val), memo ++ [⟨key, word.val⟩])
    change (fun z => ((z.1.1, sourcePublicLog
      (⟨.inl key, answer⟩ :: z.2)), z.1.2)) <$>
      ((liftComp p Source >>= fun w => pure (K w))).withQueryLog =
        (fun z => ((z.1, ([⟨.inr key, z.1.1⟩] : QueryLog Public)), z.2)) <$>
          (liftComp p Source >>= fun w => pure (K w))
    rw [withQueryLog_bind]
    simp only [withQueryLog_pure, LawfulApplicative.map_pure,
      _root_.map_bind, Prod.map, id_eq, List.append_nil]
    have h := congrArg (Functor.map (fun z : {encoded : Vector U (codec.challengeSize key.2.2) //
          codec.decode key.2.2 encoded = answer} ×
        QueryLog (TraceTransform.targetSpec StmtIn U δ protocol) =>
      (((K z.1).1, (⟨.inr key, answer⟩ :: z.2.map
        (fun e => ⟨.inr e.1, e.2⟩) : QueryLog Public)), (K z.1).2)))
      (fst_withQueryLog_liftComp_right
        (publicSpec := TraceTransform.targetSpec StmtIn U δ protocol) p)
    simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind, List.map_nil] at h
    simpa only [sourcePublicLog, QueryLog.fst, List.filterMap_cons, List.map_cons,
      K] using h


omit [Fintype U] in
private theorem nativeCodecImpl_log_step (codec : Codec protocol U)
    (sampler : ChallengeSampler protocol codec)
    (q : (FullSpec codec).Domain) (memo : Memo codec) :
    (fun z => ((z.1.1, z.2.publicQueries), z.1.2)) <$>
      (((nativeCodecImpl codec sampler) q).run memo).withQueryLog =
      (fun z => ((z.1, decodedWordLog codec [⟨q, z.1⟩]), z.2)) <$>
        (((nativeCodecImpl codec sampler) q).run memo) := by
  rcases q with n | q | key
  · have h : (((nativeCodecImpl codec sampler) (.inl n)).run memo) =
        (fun x => (x, memo)) <$> (query (spec := UnSalted) (.inl n) : OracleComp UnSalted _) := by
      change ((StateT.lift (query (spec := UnSalted) (.inl n)) :
        StateT (Memo codec) (OracleComp UnSalted) _).run memo) = _
      rw [StateT.run_lift, LawfulMonad.bind_pure_comp]
    rw [h, withQueryLog_map]
    erw [withQueryLog_query (spec := UnSalted) (.inl n)]
    rw [← LawfulMonad.bind_pure_comp]
    simp only [Functor.map_map]
    rfl
  · have h : (((nativeCodecImpl codec sampler) (.inr (.inl q))).run memo) =
        (fun x => (x, memo)) <$>
          (query (spec := UnSalted) (.inr (.inl q)) : OracleComp UnSalted _) := by
      change ((StateT.lift (query (spec := UnSalted) (.inr (.inl q))) :
        StateT (Memo codec) (OracleComp UnSalted) _).run memo) = _
      rw [StateT.run_lift, LawfulMonad.bind_pure_comp]
    rw [h, withQueryLog_map]
    erw [withQueryLog_query (spec := UnSalted) (.inr (.inl q))]
    rw [← LawfulMonad.bind_pure_comp]
    simp only [Functor.map_map]
    rfl
  · let p := (codecBridge codec sampler key).run memo
    change (fun z => ((z.1.1, z.2.publicQueries), z.1.2)) <$>
      (simulateQ codecSource p).withQueryLog =
      (fun z => ((z.1, decodedWordLog codec [⟨.inr (.inr key), z.1⟩]), z.2)) <$>
        simulateQ codecSource p
    let rezip := fun z : (((WSpec codec).Range key × Memo codec) × QueryLog Public) =>
      ((z.1.1, z.2), z.1.2)
    have hr := congrArg (Functor.map rezip) (codecSource_withQueryLog (ambient := ambient) p)
    simp only [simulateQ_map, Functor.map_map] at hr ⊢
    refine hr.trans ?_
    rw [← simulateQ_map]
    have hs := codecBridge_log_step (ambient := ambient) codec sampler key memo
    rw [hs, simulateQ_map]
    rfl


omit [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)]
  [Fintype U] in
private theorem saltedSource_log {α : Type} (p : OracleComp UnSalted α) :
    (fun z => (z.1, z.2.publicQueries)) <$>
      (simulateQ saltedSource p : OracleComp FS α).withQueryLog =
        simulateQ saltedSource
          ((fun z => (z.1, saltedLog z.2.publicQueries)) <$> p.withQueryLog) := by
  apply withQueryLog_simulateQ_project saltedSource
    (fun z => saltedLog z.publicQueries) QueryLog.publicQueries rfl rfl
    (by intros; simp only [saltedLog, QueryLog.publicQueries, QueryLog.snd_append, List.map_append])
    (by intros; apply QueryLog.snd_append)
  rintro (n | q | key)
  · change (fun z => (z.1, z.2.publicQueries)) <$>
      (query (spec := FS) (.inl n) : OracleComp FS _).withQueryLog = _
    erw [withQueryLog_query (spec := FS) (.inl n)]
    simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
    rfl
  · change (fun z => (z.1, z.2.publicQueries)) <$>
      (query (spec := FS) (.inr (.inl q)) : OracleComp FS _).withQueryLog = _
    erw [withQueryLog_query (spec := FS) (.inr (.inl q))]
    simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
    rfl
  · change (fun z => (z.1, z.2.publicQueries)) <$>
      (show OracleComp FS _ from
        (query (spec := FS) (.inr (.inr (key.1, saltedNode key.2.1 key.2.2)))) >>= fun a =>
          pure (challengeOfKeyed key a)).withQueryLog = _
    rw [withQueryLog_bind]
    erw [withQueryLog_query]
    simp only [withQueryLog_pure, map_eq_pure_bind,
      bind_assoc, LawfulMonad.pure_bind, List.append_nil, Prod.map, id_eq]
    rfl

omit [Fintype U] in
/-- Every verifier-message word in the recorded source log is retained in the final cache. -/
theorem cachedWordSource_run_log_cache (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (WSpec codec) ProbComp)
    {α : Type} (p : OracleComp (FullSpec codec) α)
    (state : world.State × (WSpec codec).QueryCache) :
    ∀ z ∈ support ((simulateQ (cachedWordSourceImpl codec world sampler) p.withQueryLog).run state),
      state.2 ≤ z.2.2 ∧
        ∀ (key : (WSpec codec).Domain) (word : (WSpec codec).Range key),
          (⟨.inr (.inr key), word⟩ : Sigma (FullSpec codec)) ∈ z.1.2 →
            z.2.2 key = some word := by
  induction p using OracleComp.inductionOn generalizing state with
  | pure a =>
    intro z hz
    simp only [withQueryLog_pure, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst z
    simp
  | query_bind q next ih =>
    intro z hz
    simp only [withQueryLog_bind, withQueryLog_query, bind_assoc, LawfulMonad.pure_bind,
      simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_map, StateT.run_map,
      mem_support_bind_iff, _root_.support_map, Set.mem_image] at hz
    obtain ⟨first, hf, last, hl, rfl⟩ := hz
    have hl' := ih first.1 first.2 last hl
    have hstep : state.2 ≤ first.2.2 ∧
        ∀ (key : (WSpec codec).Domain) (word : (WSpec codec).Range key),
          (⟨q, first.1⟩ : Sigma (FullSpec codec)) = ⟨.inr (.inr key), word⟩ →
            first.2.2 key = some word := by
      rcases q with n | q | q
      · change first ∈ support ((fun u => (u, state)) <$>
          (query (spec := unifSpec) n : ProbComp _)) at hf
        rw [_root_.support_map] at hf
        obtain ⟨_, _, rfl⟩ := hf
        exact ⟨le_rfl, fun _ _ h => by cases h⟩
      · rcases state with ⟨a, c⟩
        change first ∈ support ((fun u => (u.1, (u.2, c))) <$> (world.impl q).run a) at hf
        rw [_root_.support_map] at hf
        obtain ⟨_, _, rfl⟩ := hf
        exact ⟨le_rfl, fun _ _ h => by cases h⟩
      · rcases state with ⟨a, c⟩
        change first ∈ support ((fun u => (u.1, (a, u.2))) <$>
          (sampler.withCaching q).run c) at hf
        rw [_root_.support_map] at hf
        obtain ⟨u, hu, rfl⟩ := hf
        refine ⟨QueryImpl.withCaching_cache_le sampler _ _ u hu, ?_⟩
        intro key word he
        have hk : q = key := Sum.inr.inj (Sum.inr.inj (congrArg Sigma.fst he))
        subst key
        have hw : u.1 = word := eq_of_heq (Sigma.mk.inj_iff.mp he).2
        subst word
        exact QueryImpl.withCaching_run_caches sampler q c u hu
    refine ⟨hstep.1.trans hl'.1, ?_⟩
    intro key word hw
    change (⟨.inr (.inr key), word⟩ : Sigma (FullSpec codec)) ∈
      (⟨q, first.1⟩ :: last.1.2) at hw
    rcases List.mem_cons.mp hw with hw | hw
    · exact hl'.1 (hstep.2 key word hw.symm)
    · exact hl'.2 key word hw


/-- Retain the unsalted key of a verifier-message word query in the source log. -/
def sourceWordKey (codec : Codec protocol U) : Sigma (FullSpec codec) → Option Key
  | ⟨.inr (.inr key), _⟩ => some key
  | _ => none

omit [Fintype U] in
/-- The final word cache contains exactly the initial keys and the logged word-query keys. -/
theorem cachedWordSource_run_log_cache_isSome_iff (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (WSpec codec) ProbComp)
    {α : Type} (p : OracleComp (FullSpec codec) α)
    (state : world.State × (WSpec codec).QueryCache) :
    ∀ z ∈ support ((simulateQ (cachedWordSourceImpl codec world sampler) p.withQueryLog).run state),
      ∀ key : (WSpec codec).Domain, (z.2.2 key).isSome ↔
        (state.2 key).isSome ∨ key ∈ z.1.2.filterMap (sourceWordKey codec) := by
  induction p using OracleComp.inductionOn generalizing state with
  | pure a =>
    intro z hz
    simp only [withQueryLog_pure, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst z
    simp
  | query_bind q next ih =>
    intro z hz key
    simp only [withQueryLog_bind, withQueryLog_query, bind_assoc, LawfulMonad.pure_bind,
      simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_map, StateT.run_map,
      mem_support_bind_iff, _root_.support_map, Set.mem_image] at hz
    obtain ⟨first, hf, last, hl, rfl⟩ := hz
    have hstep : (first.2.2 key).isSome ↔
        (state.2 key).isSome ∨ key ∈
          ([⟨q, first.1⟩] : QueryLog (FullSpec codec)).filterMap (sourceWordKey codec) := by
      rcases q with n | q | q
      · change first ∈ support ((fun u => (u, state)) <$>
          (query (spec := unifSpec) n : ProbComp _)) at hf
        rw [_root_.support_map] at hf
        obtain ⟨_, _, rfl⟩ := hf
        simp [sourceWordKey]
      · rcases state with ⟨a, c⟩
        change first ∈ support ((fun u => (u.1, (u.2, c))) <$> (world.impl q).run a) at hf
        rw [_root_.support_map] at hf
        obtain ⟨_, _, rfl⟩ := hf
        simp [sourceWordKey]
      · rcases state with ⟨a, c⟩
        change first ∈ support ((fun u => (u.1, (a, u.2))) <$>
          (sampler.withCaching q).run c) at hf
        rw [_root_.support_map] at hf
        obtain ⟨u, hu, rfl⟩ := hf
        change (u.2 key).isSome ↔ (c key).isSome ∨ key ∈
          ([⟨.inr (.inr q), u.1⟩] : QueryLog (FullSpec codec)).filterMap (sourceWordKey codec)
        rw [QueryImpl.withCaching_run_eq_cacheQuery sampler hu]
        by_cases hk : key = q
        · subst key
          simp [sourceWordKey]
        · simp [sourceWordKey, hk]
    change (last.2.2 key).isSome ↔ (state.2 key).isSome ∨
      key ∈ (([⟨q, first.1⟩] : QueryLog (FullSpec codec)) ++ last.1.2).filterMap
        (sourceWordKey codec)
    rw [ih first.1 first.2 last hl key, hstep, List.filterMap_append, List.mem_append, or_assoc]

omit [Fintype U] in
/-- With an empty initial cache, every retained key comes from the actual source log. -/
theorem cachedWordSource_run_log_empty_cache_isSome_iff (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (WSpec codec) ProbComp)
    {α : Type} (p : OracleComp (FullSpec codec) α) (a : world.State) :
    ∀ z ∈ support ((simulateQ (cachedWordSourceImpl codec world sampler) p.withQueryLog).run
        (a, ∅)), ∀ key : (WSpec codec).Domain,
        (z.2.2 key).isSome ↔ key ∈ z.1.2.filterMap (sourceWordKey codec) := by
  intro z hz key
  simpa using cachedWordSource_run_log_cache_isSome_iff codec world sampler p (a, ∅) z hz key


variable
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ node : ChallengeNode plainRoles protocol,
    SampleableType (Move plainRoles (node.val.position protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]

/-- Run a phase through the codec bridge, keeping its memo and actual public FS log. -/
def canonicalLoggedPhase (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    {α : Type} (program : OracleComp (FullSpec codec) α) (memo : Memo codec) :
    OracleComp FS ((α × QueryLog SaltedPublic) × Memo codec) :=
  (fun z => ((z.1.1, z.2.publicQueries), z.1.2)) <$>
    (simulateQ saltedSource
      ((simulateQ (nativeCodecImpl codec sampler) program).run memo)).withQueryLog

omit [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [Fintype U]
  [∀ node : ChallengeNode plainRoles protocol,
    SampleableType (Move plainRoles (node.val.position protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)] in
private theorem canonicalLoggedPhase_eq (codec : Codec protocol U)
    (sampler : ChallengeSampler protocol codec) {α : Type}
    (program : OracleComp (FullSpec codec) α) (memo : Memo codec) :
    canonicalLoggedPhase codec sampler program memo =
      (fun z => ((z.1.1, saltedLog (decodedWordLog codec z.1.2)), z.2)) <$>
        simulateQ saltedSource ((simulateQ (nativeCodecImpl codec sampler) program.withQueryLog).run
          memo) := by
  have hs := saltedSource_log ((simulateQ (nativeCodecImpl codec sampler) program).run memo)
  have hs' := congrArg (Functor.map (fun z : (α × Memo codec) ×
      QueryLog SaltedPublic => ((z.1.1, z.2), z.1.2))) hs
  simp only [canonicalLoggedPhase, simulateQ_map, Functor.map_map] at hs' ⊢
  refine hs'.trans ?_
  rw [← simulateQ_map, ← simulateQ_map]
  congr 1
  have h := withQueryLog_simulateQ_stateful_project (nativeCodecImpl codec sampler)
    (decodedWordLog codec) QueryLog.publicQueries rfl rfl
    (by intros; simp only [decodedWordLog, QueryLog.publicQueries,
      QueryLog.snd_append, List.map_append])
    (by intros; exact QueryLog.snd_append _ _) (nativeCodecImpl_log_step codec sampler) program memo
  have h' := congrArg (Functor.map (fun z : (α × QueryLog Public) × Memo codec =>
    ((z.1.1, saltedLog z.1.2), z.2))) h
  simpa only [Functor.map_map] using h'

/-- A phase preserves the public chronological log, including repeated word keys. The
canonical keyed cache at the end of the phase agrees with the final encoded-word memo. -/
theorem canonicalLoggedPhase_evalDistEq (codec : Codec protocol U)
    (sampler : ChallengeSampler protocol codec) (hsampler : SamplesUniformPreimages codec sampler)
    (world : StatefulOracle unifSpec ambient) {α : Type}
    (program : OracleComp (FullSpec codec) α) (memo : Memo codec) (a : world.State) :
    (fun z => (z.1.1, (z.2.1, memoWordCache codec z.1.2, z.2.2))) <$>
      (simulateQ (fsGameImpl world) (canonicalLoggedPhase codec sampler program memo)).run
        (a, keyedCacheOf (memoWordCache codec memo)) =ᵈ
      (fun z => ((z.1.1, saltedLog (decodedWordLog codec z.1.2)),
        (z.2.1, z.2.2, keyedCacheOf z.2.2))) <$>
        (simulateQ (cachedWordSourceImpl codec world (challengeSampler codec))
          program.withQueryLog).run (a, memoWordCache codec memo) := by
  rw [canonicalLoggedPhase_eq, simulateQ_map, StateT.run_map, Functor.map_map,
    ← QueryImpl.simulateQ_compose]
  have h := (nativeCodecImpl_saltedSource_run_evalDistEq codec sampler hsampler world
    program.withQueryLog memo a).map
      (fun z => ((z.1.1, saltedLog (decodedWordLog codec z.1.2)), z.2))
  simpa only [Functor.map_map] using h


private theorem canonicalLoggedPhase_cache (codec : Codec protocol U)
    (sampler : ChallengeSampler protocol codec) (hsampler : SamplesUniformPreimages codec sampler)
    (world : StatefulOracle unifSpec ambient) {α : Type}
    (program : OracleComp (FullSpec codec) α) (memo : Memo codec) (a : world.State)
    {z : ((α × QueryLog SaltedPublic) × Memo codec) × (world.State × KC)}
    (hz : z ∈ support ((simulateQ (fsGameImpl world)
      (canonicalLoggedPhase codec sampler program memo)).run
        (a, keyedCacheOf (memoWordCache codec memo)))) :
    z.2.2 = keyedCacheOf (memoWordCache codec z.1.2) := by
  have h := canonicalLoggedPhase_evalDistEq codec sampler hsampler world program memo a
  have hr : (z.1.1, (z.2.1, memoWordCache codec z.1.2, z.2.2)) ∈ support
      ((fun y => (y.1.1, (y.2.1, memoWordCache codec y.1.2, y.2.2))) <$>
        (simulateQ (fsGameImpl world) (canonicalLoggedPhase codec sampler program memo)).run
          (a, keyedCacheOf (memoWordCache codec memo))) := by
    rw [_root_.support_map]
    exact ⟨z, hz, rfl⟩
  rw [support_eq_of_evalDistEq h, _root_.support_map] at hr
  obtain ⟨x, _, he⟩ := hr
  have hword := congrArg (fun k => k.2.2.1) he
  have hkey := congrArg (fun k => k.2.2.2) he
  exact hkey.symm.trans (congrArg keyedCacheOf hword)

/-- Run the two phases with one canonical codec memo and separate actual public logs. -/
def canonicalLoggedPhases (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    {α β : Type}
    (first : OracleComp (FullSpec codec) α) (second : α → OracleComp (FullSpec codec) β)
    (memo : Memo codec) :
    OracleComp FS (((α × QueryLog SaltedPublic) ×
      (β × QueryLog SaltedPublic)) × Memo codec) := do
  let p ← canonicalLoggedPhase codec sampler first memo
  let v ← canonicalLoggedPhase codec sampler (second p.1.1) p.2
  pure ((p.1, v.1), v.2)

/-- Run both phases in one cached word source. Read the canonical log after each phase so that
repeat queries and the phase boundary are retained. -/
def wordLoggedPhases (codec : Codec protocol U) (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (WSpec codec) ProbComp) {α β : Type}
    (first : OracleComp (FullSpec codec) α) (second : α → OracleComp (FullSpec codec) β)
    (state : world.State × WC codec) :
    ProbComp (((α × QueryLog SaltedPublic) ×
      (β × QueryLog SaltedPublic)) × (world.State × WC codec)) := do
  let impl := cachedWordSourceImpl codec world sampler
  let p ← (simulateQ impl first.withQueryLog).run state
  let v ← (simulateQ impl (second p.1.1).withQueryLog).run p.2
  pure (((p.1.1, saltedLog (decodedWordLog codec p.1.2)),
    (v.1.1, saltedLog (decodedWordLog codec v.1.2))), v.2)

/-- Changing from the decoded word oracle to canonical salted keys keeps both logs and states.
A phase can return an explicit abort, including queries made before that abort. -/
theorem canonicalLoggedPhases_evalDistEq (codec : Codec protocol U)
    (sampler : ChallengeSampler protocol codec) (hsampler : SamplesUniformPreimages codec sampler)
    (world : StatefulOracle unifSpec ambient) {α β : Type}
    (first : OracleComp (FullSpec codec) α) (second : α → OracleComp (FullSpec codec) β)
    (memo : Memo codec) (a : world.State) :
    (fun z => (z.1.1, (z.2.1, memoWordCache codec z.1.2, z.2.2))) <$>
      (simulateQ (fsGameImpl world) (canonicalLoggedPhases codec sampler first second memo)).run
        (a, keyedCacheOf (memoWordCache codec memo)) =ᵈ
      (fun z => (z.1, (z.2.1, z.2.2, keyedCacheOf z.2.2))) <$>
        wordLoggedPhases codec world (challengeSampler codec) first second
          (a, memoWordCache codec memo) := by
  let finish (z : (α × QueryLog SaltedPublic) × (world.State × (WC codec) × KC)) :=
    (fun v => ((z.1, (v.1.1, saltedLog (decodedWordLog codec v.1.2))),
      (v.2.1, v.2.2, keyedCacheOf v.2.2))) <$>
      (simulateQ (cachedWordSourceImpl codec world (challengeSampler codec))
        (second z.1.1).withQueryLog).run (z.2.1, z.2.2.1)
  simp only [canonicalLoggedPhases, wordLoggedPhases, simulateQ_bind, StateT.run_bind,
    simulateQ_pure, StateT.run_pure, _root_.map_bind, LawfulApplicative.map_pure]
  refine (EvalDistEq.bind_congr_of_support _ (g := fun z =>
    finish (z.1.1, (z.2.1, memoWordCache codec z.1.2, z.2.2))) (fun z hz => ?_)).trans ?_
  · have h := canonicalLoggedPhase_cache codec sampler hsampler world first memo a hz
    have he : z.2 = (z.2.1, keyedCacheOf (memoWordCache codec z.1.2)) := Prod.ext rfl h
    have hv := (canonicalLoggedPhase_evalDistEq codec sampler hsampler world (second z.1.1.1)
      z.1.2 z.2.1).map (fun v => ((z.1.1, v.1), v.2))
    rw [← he] at hv
    simpa only [finish, Functor.map_map, LawfulMonad.bind_pure_comp] using hv
  · have h := canonicalLoggedPhase_evalDistEq codec sampler hsampler world first memo a
    simpa only [finish, bind_map_left, LawfulMonad.bind_pure_comp] using h.bind_left finish

/-- Run the native codec bridge in the salted FS game and retain its actual public query log.
The cache side preserves the chronological word log and includes every memo-hit query. -/
theorem codecTransform_saltedSource_logged_evalDistEq (codec : Codec protocol U)
    (sampler : ChallengeSampler protocol codec) (hsampler : SamplesUniformPreimages codec sampler)
    (world : StatefulOracle unifSpec ambient) {α : Type}
    (p : OracleComp (FullSpec codec) α) (a : world.State) :
    (simulateQ (fsGameImpl world) ((fun z => (z.1, z.2.publicQueries)) <$>
      (simulateQ (saltedSource (δ := δ)) (codecTransform codec sampler p)).withQueryLog)).run
        (a, ∅) =ᵈ
      (fun z => ((z.1.1, saltedLog (decodedWordLog codec z.1.2)),
        (z.2.1, keyedCacheOf z.2.2))) <$>
        (simulateQ (cachedWordSourceImpl codec world (challengeSampler codec))
          p.withQueryLog).run (a, ∅) := by
  have hempty : memoWordCache codec ([] : Memo codec) = ∅ := by
    ext key
    rfl
  have h := (canonicalLoggedPhase_evalDistEq codec sampler hsampler world p [] a).map
    (fun z => (z.1, (z.2.1, z.2.2.2)))
  simp only [codecTransform_eq_nativeCodecImpl, simulateQ_map, withQueryLog_map,
    StateT.run_map, Functor.map_map]
  simpa only [hempty, keyedCacheOf_empty, canonicalLoggedPhase, simulateQ_map, StateT.run_map,
    Functor.map_map] using h

variable [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)]

/-- Public logging of `d2sProgram` retains precisely the ambient and decoded source replies,
including repeated FS keys, and the final state of both the ambient world and FS oracle. -/
theorem d2sProgram_logged_evalDistEq (codec : Codec protocol U)
    (sampler : ChallengeSampler protocol codec) (hsampler : SamplesUniformPreimages codec sampler)
    (world : StatefulOracle unifSpec ambient) {α : Type}
    (p : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (a : world.State) :
    (simulateQ (fsGameImpl world) ((fun z => (z.1, z.2.publicQueries)) <$>
      (d2sProgram (δ := δ) codec sampler p).withQueryLog)).run (a, ∅) =ᵈ
      (fun z => ((z.1.1, saltedLog (decodedWordLog codec z.1.2)),
        (z.2.1, keyedCacheOf z.2.2))) <$>
        (simulateQ (cachedWordSourceImpl codec world (challengeSampler codec))
          (D2SQuery.transformTotal codec p).withQueryLog).run (a, ∅) := by
  exact codecTransform_saltedSource_logged_evalDistEq codec sampler hsampler world _ a


/-- The FS public log of the partial wrapper records queries up to an abort, if it aborts. -/
theorem d2sAlgo_logged_evalDistEq (codec : Codec protocol U)
    (sampler : ChallengeSampler protocol codec) (hsampler : SamplesUniformPreimages codec sampler)
    (world : StatefulOracle unifSpec ambient) {α : Type}
    (p : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (a : world.State) :
    (simulateQ (fsGameImpl world) ((fun z => (z.1, z.2.publicQueries)) <$>
      (simulateQ (saltedSource (δ := δ))
        (d2sAlgo (δ := δ) codec sampler p).run).withQueryLog)).run (a, ∅) =ᵈ
      (fun z => ((z.1.1, saltedLog (decodedWordLog codec z.1.2)),
        (z.2.1, keyedCacheOf z.2.2))) <$>
        (simulateQ (cachedWordSourceImpl codec world (challengeSampler codec))
          (D2SQuery.transform codec p).run.withQueryLog).run (a, ∅) := by
  exact codecTransform_saltedSource_logged_evalDistEq codec sampler hsampler world _ a

end Interactive.DuplexSponge
