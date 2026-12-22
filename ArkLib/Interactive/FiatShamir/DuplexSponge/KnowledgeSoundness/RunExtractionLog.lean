/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.RunExtractionCoupling

/-!
# Invariant preservation for the ghost eager-lazy trace wrapper

Proves that `cachedEagerLazyTraceImpl` (and `gameEagerLazyTraceImpl`) preserve `EagerLazyTraceInv`:

* `GhostRel codec st pc oc` and `CacheDecodes codec oc`;
* `tbl = tableOfLog rawLog` and (while unaborted)
  `st.wrapper.table = occurrenceTable (rawLog.map (false, ·))`;
* whenever `tbl.CollisionFree` and unaborted: `SpongeTable.Records st.wrapper.table tbl`,
  `LazyPendingKeys`, every pending entry has `tbl.forwardLookup l.output = none`, `SeenSpec`, and
  `TraceStateAgree` (matching `traceFromCacheRunState` on any collision-free extension of `tbl`
  and any cache extension of `oc`).
-/

@[expose] public section

namespace Interactive.DuplexSponge.RunExtraction

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open DuplexSpongeFS ProverTransform DSTraceStorage D2SQuery TraceTransform LazyRun
open RunTraceReplay

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec}

/-! ## Log-derived sponge tables and `TraceStateAgree` -/

section LogTables

variable [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]

/-- Sampled-answer sponge table obtained by replaying a chronological public query log. -/
def tableOfLog (log : (ambient + duplexSpongeOracle StmtIn U).QueryLog) :
    SpongeTable StmtIn U :=
  log.foldl (fun tbl e => match e with
    | ⟨.inr q, ans⟩ => recordSample tbl (SpongeTableEntry.ofQuery q ans)
    | _ => tbl) []

omit [SpongeUnit U] [DecidableEq (ChallengeNode plainRoles protocol)] in
theorem tableOfLog_append_ambient
    (log : (ambient + duplexSpongeOracle StmtIn U).QueryLog)
    (q : ambient.Domain) (ans : ambient.Range q) :
    tableOfLog (log ++ [⟨.inl q, ans⟩]) = tableOfLog log := by
  simp [tableOfLog]

omit [SpongeUnit U] [DecidableEq (ChallengeNode plainRoles protocol)] in
theorem tableOfLog_append_sponge
    (log : (ambient + duplexSpongeOracle StmtIn U).QueryLog)
    (q : (duplexSpongeOracle StmtIn U).Domain) (ans : (duplexSpongeOracle StmtIn U).Range q) :
    tableOfLog (log ++ [⟨.inr q, ans⟩]) =
      recordSample (tableOfLog log) (SpongeTableEntry.ofQuery q ans) := by
  simp [tableOfLog]

omit [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] in
theorem occurrenceTable_append_ambient (tag : Bool)
    (log : (ambient + duplexSpongeOracle StmtIn U).QueryLog)
    (q : ambient.Domain) (ans : ambient.Range q) :
    occurrenceTable ((log ++ [(⟨.inl q, ans⟩ : Sigma (ambient + duplexSpongeOracle StmtIn U))]).map
        (tag, ·)) =
      occurrenceTable (log.map (tag, ·)) := by
  rw [List.map_append, List.map_singleton]
  simp [occurrenceTable, List.filterMap_append]

omit [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] in
theorem occurrenceTable_append_sponge (tag : Bool)
    (log : (ambient + duplexSpongeOracle StmtIn U).QueryLog)
    (q : (duplexSpongeOracle StmtIn U).Domain) (ans : (duplexSpongeOracle StmtIn U).Range q) :
    occurrenceTable ((log ++ [(⟨.inr q, ans⟩ : Sigma (ambient + duplexSpongeOracle StmtIn U))]).map
        (tag, ·)) =
      SpongeTableEntry.ofQuery q ans :: occurrenceTable (log.map (tag, ·)) := by
  rw [List.map_append, List.map_singleton]
  simp [occurrenceTable, List.filterMap_append]

omit [SpongeUnit U] [DecidableEq (ChallengeNode plainRoles protocol)] in
theorem recordSample_collisionFree_inv {table : SpongeTable StmtIn U}
    {entry : SpongeTableEntry StmtIn U}
    (h : (recordSample table entry).CollisionFree) :
    table.CollisionFree := by
  cases entry <;> simp only [recordSample] at h <;> split at h
  all_goals first | exact h | exact h.2.2

omit [SpongeUnit U] [DecidableEq (ChallengeNode plainRoles protocol)] in
theorem recorded_of_recordSample_hash {table : SpongeTable StmtIn U}
    {stmt : StmtIn} {cap : Vector U (SpongeSize.C U)}
    (heq : ∀ c, table.hashLookup stmt = some c → c = cap) :
    SpongeTable.Recorded table (.hash stmt cap) (recordSample table (.hash stmt cap)) := by
  cases h : table.hashLookup stmt with
  | none =>
    simp only [recordSample, h, Option.isSome_none, Bool.false_eq_true, ite_false]
    exact .hash_fresh h
  | some c =>
    have hc : c = cap := heq c h
    subst hc
    simp only [recordSample, h, Option.isSome_some, ite_true]
    exact .hash_cached h

omit [SpongeUnit U] [DecidableEq (ChallengeNode plainRoles protocol)] in
theorem recorded_of_recordSample_forward {table : SpongeTable StmtIn U}
    {input output : CanonicalSpongeState U}
    (heq : ∀ out, table.forwardLookup input = some out → out = output) :
    SpongeTable.Recorded table (.forward input output)
      (recordSample table (.forward input output)) := by
  cases h : table.forwardLookup input with
  | none =>
    simp only [recordSample, h, Option.isSome_none, Bool.false_eq_true, ite_false]
    exact .forward_fresh h
  | some out =>
    have ho : out = output := heq out h
    subst ho
    simp only [recordSample, h, Option.isSome_some, ite_true]
    exact .forward_cached h

omit [SpongeUnit U] [DecidableEq (ChallengeNode plainRoles protocol)] in
theorem recorded_of_recordSample_inverse {table : SpongeTable StmtIn U}
    {input output : CanonicalSpongeState U}
    (heq : ∀ inp, table.inverseLookup output = some inp → inp = input) :
    SpongeTable.Recorded table (.inverse input output)
      (recordSample table (.inverse input output)) := by
  cases h : table.inverseLookup output with
  | none =>
    simp only [recordSample, h, Option.isSome_none, Bool.false_eq_true, ite_false]
    exact .inverse_fresh h
  | some inp =>
    have hi : inp = input := heq inp h
    subst hi
    simp only [recordSample, h, Option.isSome_some, ite_true]
    exact .inverse_cached h

/-- The ghost `pOcLog` and `seen` agree with `traceFromCacheRunState` under any collision-free
extension `all` of `tbl` and any cache extension `ocFinal` of `oc`. -/
def TraceStateAgree (codec : Codec protocol U)
    (tbl : SpongeTable StmtIn U)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (rawLog : (ambient + duplexSpongeOracle StmtIn U).QueryLog)
    (pOcLog : QueryLog (ambient + targetSpec StmtIn U δ protocol))
    (seen : List (CanonicalSpongeState U)) : Prop :=
  ∀ (all newer : SpongeTable StmtIn U)
    (ocFinal : (challengeWordSpec StmtIn U δ codec).QueryCache),
    SpongeTable.Records all (newer ++ tbl) →
    SpongeTable.CollisionFree (newer ++ tbl) →
    oc ≤ ocFinal →
    traceFromCacheRunState codec all ocFinal (rawLog.map (false, ·)) [] =
      some (pOcLog.map (false, ·), seen)

/-- Bundled invariant preserved at every step of `gameEagerLazyTraceImpl`. -/
structure EagerLazyTraceInv (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (st : LazyTotalState StmtIn U δ codec)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (tbl : SpongeTable StmtIn U)
    (seen : List (CanonicalSpongeState U))
    (rawLog : (ambient + duplexSpongeOracle StmtIn U).QueryLog)
    (pOcLog : QueryLog (ambient + targetSpec StmtIn U δ protocol)) : Prop where
  ghost : GhostRel codec st pc oc
  decodes : CacheDecodes codec oc
  tblEq : tbl = tableOfLog rawLog
  good : st.aborted = false →
    st.wrapper.table = occurrenceTable (rawLog.map (false, ·)) ∧
    (tbl.CollisionFree →
      SpongeTable.Records st.wrapper.table tbl ∧
      LazyPendingKeys codec st.wrapper.pending tbl seen ∧
      (∀ l ∈ st.wrapper.pending, tbl.forwardLookup l.output = none) ∧
      SeenSpec codec st.wrapper.pending tbl seen ∧
      TraceStateAgree codec tbl oc rawLog pOcLog seen)

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
theorem EagerLazyTraceInv.empty (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))] :
    EagerLazyTraceInv (StmtIn := StmtIn) (U := U) (ambient := ambient) (δ := δ) codec
      {} ∅ ∅ [] [] [] [] where
  ghost := ⟨PackCacheRel.empty codec, fun _ h => nomatch h⟩
  decodes := fun _ _ h => by cases h
  tblEq := rfl
  good := fun _ =>
    ⟨rfl, fun _ =>
      ⟨SpongeTable.Records.nil,
       ⟨by simp, List.nodup_nil⟩,
       by simp,
       ⟨by simp, fun key _ _ h => by
          simp [honestSqueezeInput, SpongeTable.hashLookup] at h⟩,
       fun _ _ _ _ _ _ => rfl⟩⟩

end LogTables

/-! ## Step-level preservation helpers -/

section StepPreservation

variable [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ n, SampleableType (Vector U n)]

omit [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)] in
private theorem withCaching_le {codec : Codec protocol U}
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)
    {k : (challengeWordSpec StmtIn U δ codec).Domain}
    {c : (challengeWordSpec StmtIn U δ codec).QueryCache}
    {w : (challengeWordSpec StmtIn U δ codec).Range k ×
      (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hw : w ∈ support ((sampler.withCaching k).run c)) :
    c ≤ w.2 := by
  have heq := QueryImpl.withCaching_run_eq_cacheQuery sampler hw
  intro k' v hv
  rw [heq]
  by_cases h : k' = k
  · subst h
    have hv' : c k' = some v := hv
    rw [QueryImpl.withCaching_run_some sampler hv', support_pure, Set.mem_singleton_iff] at hw
    have hw2 : w.2 = c := congrArg Prod.snd hw
    rw [← heq, hw2]
    exact hv'
  · simp [QueryCache.cacheQuery_of_ne _ _ h, hv]

omit [SpongeSize U] [SpongeUnit U] in
theorem queryCachedEntriesList_mono_dom (codec : Codec protocol U)
    (stmt : StmtIn) (salt : Vector U δ) (es : List (RunEntry codec))
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    {z : List U × (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hz : z ∈ support ((queryCachedEntriesList codec (wordSampler codec) stmt salt es).run oc)) :
    oc ≤ z.2 ∧ (CacheDecodes codec oc → CacheDecodes codec z.2) ∧
      ∀ e ∈ es, (z.2 (stmt, salt, e.node)).isSome := by
  induction es generalizing oc z with
  | nil =>
    simp only [queryCachedEntriesList, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨le_rfl, id, fun _ h => nomatch h⟩
  | cons e es ih =>
    simp only [queryCachedEntriesList, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨⟨_, _⟩, c₁⟩, hw, hrest⟩ := hz
    have hle1 : oc ≤ c₁ := withCaching_le (wordSampler codec) hw
    have hdec1 : CacheDecodes codec oc → CacheDecodes codec c₁ := fun hd =>
      (cacheDecodes_withCaching (wordSampler_decodes codec) hd hw).1
    have hdom1 : (c₁ (stmt, salt, e.node)).isSome := by
      have hw' := QueryImpl.withCaching_run_eq_cacheQuery (wordSampler codec) hw
      change c₁ = _ at hw'
      rw [hw', QueryCache.cacheQuery_self]
      rfl
    dsimp only at hrest
    rw [StateT.run_bind, mem_support_bind_iff] at hrest
    obtain ⟨tl, htl, hzEq⟩ := hrest
    rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hzEq
    obtain ⟨hle2, hdec2, hdom2⟩ := ih c₁ htl
    rw [hzEq]
    refine ⟨hle1.trans hle2, fun hd => hdec2 (hdec1 hd), fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · cases hce : c₁ (stmt, salt, x.node) with
      | none => simp [hce] at hdom1
      | some v => rw [hle2 hce]; rfl
    · exact hdom2 x hx'

theorem run_lazyRun_mono_decodes {α : Type} (codec : Codec protocol U)
    (prog : LazyRun.Run StmtIn U δ codec α) (sw : LazyState StmtIn U δ codec)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    {z : Option (α × LazyState StmtIn U δ codec) ×
      (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hz : z ∈ support ((simulateQ (rawCachedWordSource codec (wordSampler codec))
      ((prog.run sw).run)).run oc)) :
    oc ≤ z.2 ∧ (CacheDecodes codec oc → CacheDecodes codec z.2) := by
  generalize ((prog.run sw).run) = p at hz
  induction p using OracleComp.inductionOn generalizing oc z with
  | pure _ =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact ⟨le_rfl, id⟩
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hrest⟩ := hz
    rcases t with key | n
    · have hle1 : oc ≤ w.2 := withCaching_le (wordSampler codec) hw
      have hdec1 : CacheDecodes codec oc → CacheDecodes codec w.2 := fun hd =>
        (cacheDecodes_withCaching (wordSampler_decodes codec) hd hw).1
      obtain ⟨hle2, hdec2⟩ := ih w.1 w.2 hrest
      exact ⟨hle1.trans hle2, fun hd => hdec2 (hdec1 hd)⟩
    · simp only [rawCachedWordSource, QueryImpl.mk_apply, StateT.run_lift,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨_, _, heq⟩ := hw
      have hwc : w.2 = oc := by rw [heq]
      rw [hwc] at hrest
      exact ih _ oc hrest

omit [SpongeUnit U] in
theorem run_lazyFallback_eq (codec : Codec protocol U)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    {z : (duplexSpongeOracle StmtIn U).Range q ×
      (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hz : z ∈ support ((simulateQ (rawCachedWordSource codec (wordSampler codec))
      (LazyRun.fallback codec q)).run oc)) :
    z.2 = oc := by
  rw [run_fallback_eq, _root_.support_map] at hz
  obtain ⟨_, _, heq⟩ := hz
  rw [← heq]

omit [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ n, SampleableType (Vector U n)] in
private theorem forwardLookup_none_of_cap_not_mem {tbl : SpongeTable StmtIn U}
    {s : CanonicalSpongeState U} (h : s.capacitySegment ∉ tbl.capacities) :
    tbl.forwardLookup s = none := by
  cases hfl : tbl.forwardLookup s with
  | none => rfl
  | some o =>
    rcases SpongeTable.mem_of_forwardLookup_eq_some hfl with hm | hm
    · exact absurd (SpongeTable.mem_capacities hm
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))) h
    · exact absurd (SpongeTable.mem_capacities hm (List.mem_cons_self ..)) h

omit [DecidableEq (ChallengeNode plainRoles protocol)] [∀ n, SampleableType (Vector U n)] in
private theorem pend_fl_preserved_non_forward (codec : Codec protocol U)
    {pending : List (LazyTailEntry StmtIn U δ codec)}
    {tbl next : SpongeTable StmtIn U} {entry : SpongeTableEntry StmtIn U}
    (hstep : SpongeTable.Recorded tbl entry next)
    (hcfNext : next.CollisionFree)
    (hcapPend : ∀ l ∈ pending, l.output.capacitySegment ∈ tbl.capacities)
    (hflNone : ∀ l ∈ pending, tbl.forwardLookup l.output = none)
    (hnotIn : ∀ input output, entry = .forward input output →
      ∀ l ∈ pending, l.output ≠ input) :
    ∀ l ∈ pending, next.forwardLookup l.output = none := by
  intro l hl
  cases hstep with
  | hash_cached _ | hash_fresh _ | inverse_cached _ => exact hflNone l hl
  | inverse_fresh _ =>
    rename_i inp out _
    have hne : l.output ≠ inp := fun heq => hcfNext.1 (heq ▸ hcapPend l hl)
    rw [SpongeTable.forwardLookup, List.findSome?_cons]
    simp only [SpongeTableEntry.edge?, Ne.symm hne, ite_false]
    exact hflNone l hl
  | forward_cached _ => exact hflNone l hl
  | forward_fresh _ =>
    rename_i inp out _
    have hne : l.output ≠ inp := hnotIn inp out rfl l hl
    rw [SpongeTable.forwardLookup, List.findSome?_cons]
    simp only [SpongeTableEntry.edge?, Ne.symm hne, ite_false]
    exact hflNone l hl

private theorem run_lazyHash_step (codec : Codec protocol U)
    (stmt : StmtIn) (sw : LazyState StmtIn U δ codec)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    {tbl : SpongeTable StmtIn U} (hrec : SpongeTable.Records sw.table tbl)
    {ans w oc'}
    (hres : (some (ans, w), oc') ∈ support
      ((simulateQ (rawCachedWordSource codec (wordSampler codec))
        (((LazyRun.hash codec stmt).run sw).run)).run oc)) :
    w = { sw with table := .hash stmt ans :: sw.table } ∧
      ∀ c, tbl.hashLookup stmt = some c → c = ans := by
  have hi := hrec.hashIndex_inlu_eq stmt
  change TraceTableOps.inlu sw.index.h stmt = tbl.hashLookup stmt at hi
  unfold LazyRun.hash at hres
  cases hin : TraceTableOps.inlu sw.index.h stmt with
  | some cap =>
    simp only [hin, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
      OptionT.run_pure, LawfulMonad.pure_bind, simulateQ_pure, support_pure,
      Set.mem_singleton_iff] at hres
    cases hres
    exact ⟨rfl, fun c hc => Option.some.inj (hc.symm.trans (hi.symm.trans hin))⟩
  | none =>
    simp only [hin, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
      OptionT.run_bind, OptionT.run_pure, Option.elimM, LawfulMonad.pure_bind,
      Option.elim_some, simulateQ_bind, simulateQ_pure, run_ogRoute_sample, bind_map_left,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
    obtain ⟨_, _, heq⟩ := hres
    cases heq
    exact ⟨rfl, fun c hc => by rw [hi] at hin; rw [hc] at hin; cases hin⟩

private theorem run_lazyHash_w (codec : Codec protocol U)
    (stmt : StmtIn) (sw : LazyState StmtIn U δ codec)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    {ans w oc'}
    (hres : (some (ans, w), oc') ∈ support
      ((simulateQ (rawCachedWordSource codec (wordSampler codec))
        (((LazyRun.hash codec stmt).run sw).run)).run oc)) :
    w = { sw with table := .hash stmt ans :: sw.table } := by
  unfold LazyRun.hash at hres
  cases hin : TraceTableOps.inlu sw.index.h stmt with
  | some cap =>
    simp only [hin, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
      OptionT.run_pure, LawfulMonad.pure_bind, simulateQ_pure, support_pure,
      Set.mem_singleton_iff] at hres
    cases hres; rfl
  | none =>
    simp only [hin, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
      OptionT.run_bind, OptionT.run_pure, Option.elimM, LawfulMonad.pure_bind,
      Option.elim_some, simulateQ_bind, simulateQ_pure, run_ogRoute_sample, bind_map_left,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
    obtain ⟨_, _, heq⟩ := hres; cases heq; rfl

private theorem run_lazyOrdForward_w (codec : Codec protocol U)
    (input : CanonicalSpongeState U) (sw : LazyState StmtIn U δ codec)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    {ans w oc'}
    (hres : (some (ans, w), oc') ∈ support
      ((simulateQ (rawCachedWordSource codec (wordSampler codec))
        (((LazyRun.ordinaryForward codec input).run sw).run)).run oc)) :
    w = { sw with table := .forward input ans :: sw.table } := by
  unfold LazyRun.ordinaryForward at hres
  cases hin : TraceTableOps.inlu sw.index.p input with
  | some out =>
    simp only [hin, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
      OptionT.run_pure, LawfulMonad.pure_bind, simulateQ_pure, support_pure,
      Set.mem_singleton_iff] at hres
    cases hres; rfl
  | none =>
    simp only [hin, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
      OptionT.run_bind, OptionT.run_pure, Option.elimM, LawfulMonad.pure_bind,
      Option.elim_some, simulateQ_bind, simulateQ_pure, run_ogRoute_sample, bind_map_left,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
    obtain ⟨_, _, heq⟩ := hres; cases heq; rfl

private theorem run_lazyOrdForward_match (codec : Codec protocol U)
    (input : CanonicalSpongeState U) (sw : LazyState StmtIn U δ codec)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    {tbl : SpongeTable StmtIn U} (hrec : SpongeTable.Records sw.table tbl)
    (hcf : tbl.CollisionFree) {ans w oc'}
    (hres : (some (ans, w), oc') ∈ support
      ((simulateQ (rawCachedWordSource codec (wordSampler codec))
        (((LazyRun.ordinaryForward codec input).run sw).run)).run oc)) :
    ∀ o, tbl.forwardLookup input = some o → o = ans := by
  have hi := hrec.permutationIndex_inlu_eq hcf input
  change TraceTableOps.inlu sw.index.p input = tbl.forwardLookup input at hi
  unfold LazyRun.ordinaryForward at hres
  cases hin : TraceTableOps.inlu sw.index.p input with
  | some out =>
    simp only [hin, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
      OptionT.run_pure, LawfulMonad.pure_bind, simulateQ_pure, support_pure,
      Set.mem_singleton_iff] at hres
    cases hres
    intro o ho; exact Option.some.inj (ho.symm.trans (hi.symm.trans hin))
  | none =>
    intro o ho; rw [hi] at hin; rw [ho] at hin; cases hin

private theorem run_lazyInverse_w (codec : Codec protocol U)
    (output : CanonicalSpongeState U) (sw : LazyState StmtIn U δ codec)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    {ans w oc'}
    (hres : (some (ans, w), oc') ∈ support
      ((simulateQ (rawCachedWordSource codec (wordSampler codec))
        (((LazyRun.inverse codec output).run sw).run)).run oc)) :
    w = { sw with table := .inverse ans output :: sw.table } := by
  unfold LazyRun.inverse at hres
  cases hin : TraceTableOps.outlu sw.index.p output with
  | some inp =>
    simp only [hin, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
      OptionT.run_pure, LawfulMonad.pure_bind, simulateQ_pure, support_pure,
      Set.mem_singleton_iff] at hres
    cases hres; rfl
  | none =>
    simp only [hin, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
      OptionT.run_bind, OptionT.run_pure, Option.elimM, LawfulMonad.pure_bind,
      Option.elim_some, simulateQ_bind, simulateQ_pure, run_ogRoute_sample, bind_map_left,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
    obtain ⟨_, _, heq⟩ := hres; cases heq; rfl

private theorem run_lazyInverse_match (codec : Codec protocol U)
    (output : CanonicalSpongeState U) (sw : LazyState StmtIn U δ codec)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    {tbl : SpongeTable StmtIn U} (hrec : SpongeTable.Records sw.table tbl)
    (hcf : tbl.CollisionFree) {ans w oc'}
    (hres : (some (ans, w), oc') ∈ support
      ((simulateQ (rawCachedWordSource codec (wordSampler codec))
        (((LazyRun.inverse codec output).run sw).run)).run oc)) :
    ∀ inp, tbl.inverseLookup output = some inp → inp = ans := by
  have hi := hrec.permutationIndex_outlu_eq hcf output
  change TraceTableOps.outlu sw.index.p output = tbl.inverseLookup output at hi
  unfold LazyRun.inverse at hres
  cases hin : TraceTableOps.outlu sw.index.p output with
  | some inp' =>
    simp only [hin, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
      OptionT.run_pure, LawfulMonad.pure_bind, simulateQ_pure, support_pure,
      Set.mem_singleton_iff] at hres
    cases hres
    intro inp hi'; exact Option.some.inj (hi'.symm.trans (hi.symm.trans hin))
  | none =>
    intro inp hi'; rw [hi] at hin; rw [hi'] at hin; cases hin

omit [DecidableEq (ChallengeNode plainRoles protocol)] [∀ n, SampleableType (Vector U n)] in
private theorem traceAgree_append_noop (codec : Codec protocol U)
    {tbl tbl' : SpongeTable StmtIn U}
    {oc oc' : (challengeWordSpec StmtIn U δ codec).QueryCache}
    {rawLog : (ambient + duplexSpongeOracle StmtIn U).QueryLog}
    {pOcLog : QueryLog (ambient + targetSpec StmtIn U δ protocol)}
    {seen : List (CanonicalSpongeState U)}
    (q : (duplexSpongeOracle StmtIn U).Domain) (ans : (duplexSpongeOracle StmtIn U).Range q)
    (hstep : SpongeTable.Recorded tbl (SpongeTableEntry.ofQuery q ans) tbl')
    (hleOc : oc ≤ oc')
    (hagree : TraceStateAgree codec tbl oc rawLog pOcLog seen)
    (hlast : ∀ (all newer : SpongeTable StmtIn U)
      (ocFinal : (challengeWordSpec StmtIn U δ codec).QueryCache),
      SpongeTable.Records all (newer ++ tbl') →
      SpongeTable.CollisionFree (newer ++ tbl') →
      oc' ≤ ocFinal →
      traceFromCacheRunState (ambient := ambient) codec all ocFinal
        [(false, ⟨.inr q, ans⟩)] seen = some ([], seen)) :
    TraceStateAgree codec tbl' oc' (rawLog ++ [⟨.inr q, ans⟩]) pOcLog seen := by
  intro all newer ocFinal hall hcf hle
  obtain ⟨newEntries, hnew⟩ := hstep.extends
  have hall' : SpongeTable.Records all ((newer ++ newEntries) ++ tbl) := by
    rwa [List.append_assoc, ← hnew]
  have hcf' : SpongeTable.CollisionFree ((newer ++ newEntries) ++ tbl) := by
    rwa [List.append_assoc, ← hnew]
  have h1 := hagree all (newer ++ newEntries) ocFinal hall' hcf' (hleOc.trans hle)
  rw [List.map_append, List.map_singleton, traceFromCacheRunState_snoc _ _ _ _ _ _ h1,
    hlast all newer ocFinal hall hcf hle]
  simp

omit [DecidableEq (ChallengeNode plainRoles protocol)] [∀ n, SampleableType (Vector U n)] in
private theorem traceAgree_append_emit (codec : Codec protocol U)
    {tbl tbl' : SpongeTable StmtIn U}
    {oc oc' : (challengeWordSpec StmtIn U δ codec).QueryCache}
    {rawLog : (ambient + duplexSpongeOracle StmtIn U).QueryLog}
    {pOcLog : QueryLog (ambient + targetSpec StmtIn U δ protocol)}
    {seen seen' : List (CanonicalSpongeState U)}
    (input output : CanonicalSpongeState U)
    (key : SqueezeKey StmtIn U δ (packSpec protocol codec))
    (hstep : SpongeTable.Recorded tbl (.forward input output) tbl')
    (hleOc : oc ≤ oc')
    (hagree : TraceStateAgree codec tbl oc rawLog pOcLog seen)
    (hdom : ∀ e ∈ blockEntries codec key.node key.block,
      (oc' (key.stmt, key.salt, e.node)).isSome)
    (hbt : ∀ (all newer : SpongeTable StmtIn U),
      SpongeTable.Records all (newer ++ tbl') →
      SpongeTable.CollisionFree (newer ++ tbl') →
      backtrackSqueezeKey (δ := δ) (packCodec protocol codec) all input = .some key)
    (hnotskip : ¬(key.block ≠ 0 ∧ input ∈ seen))
    (hseen' : seen' = if key.block ≠ 0 then input :: seen else seen) :
    let add := blockEntriesLog (ambient := ambient) codec oc' key.stmt key.salt
      (blockEntries codec key.node key.block)
    TraceStateAgree codec tbl' oc' (rawLog ++ [⟨.inr (.inr (.inl input)), output⟩])
      (pOcLog ++ add) seen' := by
  intro add all newer ocFinal hall hcf hle
  obtain ⟨newEntries, hnew⟩ := hstep.extends
  have hall' : SpongeTable.Records all ((newer ++ newEntries) ++ tbl) := by
    rwa [List.append_assoc, ← hnew]
  have hcf' : SpongeTable.CollisionFree ((newer ++ newEntries) ++ tbl) := by
    rwa [List.append_assoc, ← hnew]
  have h1 := hagree all (newer ++ newEntries) ocFinal hall' hcf' (hleOc.trans hle)
  rw [List.map_append, List.map_singleton, traceFromCacheRunState_snoc _ _ _ _ _ _ h1]
  have hk := hbt all newer hall hcf
  have hmap := mapM_cache_eq_blockEntriesLog (ambient := ambient) codec
    (oc := oc') (oc' := ocFinal) false
    key.stmt key.salt (blockEntries codec key.node key.block) hdom
    (fun e he => by
      have hs := hdom e he
      cases hce : oc' (key.stmt, key.salt, e.node) with
      | none => simp [hce] at hs
      | some v =>
        have hfv : ocFinal.toFn (key.stmt, key.salt, e.node) = some v := hle hce
        exact hfv)
  have hsingle : traceFromCacheRunState (ambient := ambient) codec all ocFinal
      [(false, ⟨.inr (.inr (.inl input)), output⟩)] seen =
      some (add.map (false, ·), seen') := by
    have hsf : (!false && decide (key.block ≠ 0) && decide (input ∈ seen)) = false := by
      by_cases hb : key.block = 0 <;> by_cases hi : input ∈ seen <;> simp_all
    dsimp only [traceFromCacheRunState]
    rw [hk]
    simp only [hsf, Bool.false_eq_true, ↓reduceIte]
    have hmap' : (blockEntries codec key.node key.block).mapM (fun (e : RunEntry codec) =>
        (ocFinal (key.stmt, key.salt, e.node)).map fun r =>
          (false, (⟨.inr (key.stmt, key.salt, e.node), r.1⟩ :
            Sigma (ambient + targetSpec StmtIn U δ protocol)))) =
      some (add.map (false, ·)) := hmap
    rw [show (blockEntries codec key.node key.block).mapM (fun (e : RunEntry codec) =>
        Option.map (fun reply =>
          (false, (⟨.inr (key.stmt, key.salt, e.node), reply.1⟩ :
            Sigma (ambient + targetSpec StmtIn U δ protocol))))
          (ocFinal.toFn (key.stmt, key.salt, e.node))) =
      some (add.map (false, ·)) from hmap']
    simp only [List.append_nil]
    congr 2
    rw [hseen']
    by_cases hb : key.block = 0 <;> simp [hb]
  rw [hsingle, Option.map_some, List.map_append]

omit [DecidableEq (ChallengeNode plainRoles protocol)] [∀ n, SampleableType (Vector U n)] in
private theorem pending_seen_preserved_emit (codec : Codec protocol U)
    {pending pendingBase : List (LazyTailEntry StmtIn U δ codec)}
    {tbl : SpongeTable StmtIn U} {seen seen' : List (CanonicalSpongeState U)}
    {input output : CanonicalSpongeState U}
    {stmt : StmtIn} {salt : Vector U δ}
    {packNode : ChallengeNode plainRoles (packSpec protocol codec)}
    {block : Nat} {carry : List U}
    (hflNone : tbl.forwardLookup input = none)
    (hcfNext : SpongeTable.CollisionFree (SpongeTableEntry.forward input output :: tbl))
    (hfresh : tbl.QueriesFresh)
    (hkey : honestSqueezeInput (packCodec protocol codec) tbl
      ⟨stmt, salt, packNode, block⟩ = some input)
    (hbase : ∀ l, l ∈ pendingBase ↔
      l ∈ pending ∧ ¬(block ≠ 0 ∧ l.output = input))
    (hseen' : seen' = if block ≠ 0 then input :: seen else seen)
    (hpk : LazyPendingKeys codec pending tbl seen)
    (hflPend : ∀ l ∈ pending, tbl.forwardLookup l.output = none)
    (hss : SeenSpec codec pending tbl seen)
    (hndBase : (pendingBase.map LazyTailEntry.output).Nodup)
    (hnotInBase : ∀ l ∈ pendingBase, l.output ≠ input)
    (hnoSeenInBase : ∀ l ∈ pendingBase, l.output ∉ seen') :
    let nextTbl : SpongeTable StmtIn U := SpongeTableEntry.forward input output :: tbl
    let nextPend :=
      if (block + 1) * SpongeSize.R U < (packCodec protocol codec).challengeSize packNode then
        let entry : LazyTailEntry StmtIn U δ codec :=
          ⟨output, stmt, salt, packNode, block + 1, carry⟩
        if block = 0 then pendingBase ++ [entry] else entry :: pendingBase
      else pendingBase
    LazyPendingKeys codec nextPend nextTbl seen' ∧
      (∀ l ∈ nextPend, nextTbl.forwardLookup l.output = none) ∧
      SeenSpec codec nextPend nextTbl seen' := by
  intro nextTbl nextPend
  have hfrNext : SpongeTable.QueriesFresh nextTbl := ⟨hflNone, hfresh⟩
  have hup : ∀ {k : SqueezeKey StmtIn U δ (packSpec protocol codec)} {s},
      honestSqueezeInput (packCodec protocol codec) tbl k = some s →
      honestSqueezeInput (packCodec protocol codec) nextTbl k = some s :=
    fun h => honestSqueezeInput_append (packCodec protocol codec)
      (newer := [.forward input output]) hfrNext hcfNext h
  have houtNotCap : output.capacitySegment ∉ tbl.capacities := hcfNext.1
  have houtNotSeen : output ∉ seen := fun hs => by
    obtain ⟨k, _, hh, _, _⟩ := hss.1 output hs
    obtain ⟨e, hm, hcap⟩ := honestSqueezeInput_anchor_cap codec hcfNext.2.2 hh
    exact houtNotCap (SpongeTable.mem_capacities hm (hcap ▸ List.mem_cons_self ..))
  have houtNotIn : output ≠ input := fun heq => by
    subst heq
    obtain ⟨e, hm, hcap⟩ := honestSqueezeInput_anchor_cap codec hcfNext.2.2 hkey
    exact houtNotCap (SpongeTable.mem_capacities hm (hcap ▸ List.mem_cons_self ..))
  have houtNotSeen' : output ∉ seen' := by
    rw [hseen']; by_cases hb : block = 0 <;> simp [hb, houtNotSeen, houtNotIn]
  have houtNotBase : output ∉ pendingBase.map LazyTailEntry.output := by
    intro hm
    obtain ⟨l, hl, hlo⟩ := List.mem_map.mp hm
    obtain ⟨_, hh, _⟩ := hpk.1 l ((hbase l).mp hl).1
    obtain ⟨e, hmE, hcap⟩ := honestSqueezeInput_anchor_cap codec hcfNext.2.2 hh
    exact houtNotCap (hlo ▸ SpongeTable.mem_capacities hmE (hcap ▸ List.mem_cons_self ..))
  have hmemNext : ∀ l, l ∈ nextPend →
      l ∈ pendingBase ∨
        ((block + 1) * SpongeSize.R U < (packCodec protocol codec).challengeSize packNode ∧
          l = ⟨output, stmt, salt, packNode, block + 1, carry⟩) := by
    intro l hl
    dsimp only [nextPend] at hl
    by_cases hbd : (block + 1) * SpongeSize.R U <
        (packCodec protocol codec).challengeSize packNode
    · simp only [hbd, ite_true] at hl
      by_cases hb0 : block = 0
      · subst hb0
        simp only [ite_true, List.mem_append, List.mem_singleton] at hl
        rcases hl with hl | rfl
        · exact Or.inl hl
        · exact Or.inr ⟨hbd, rfl⟩
      · simp only [hb0, ite_false, List.mem_cons] at hl
        rcases hl with rfl | hl
        · exact Or.inr ⟨hbd, rfl⟩
        · exact Or.inl hl
    · simp only [hbd, ite_false] at hl
      exact Or.inl hl
  refine ⟨⟨fun l hl => ?_, ?_⟩, fun l hl => ?_, ⟨fun s hs => ?_, fun k s hb hh => ?_⟩⟩
  · rcases hmemNext l hl with hlB | ⟨hbd, rfl⟩
    · obtain ⟨hb, hh, _⟩ := hpk.1 l ((hbase l).mp hlB).1
      exact ⟨hb, hup hh, hnoSeenInBase l hlB⟩
    · refine ⟨Nat.succ_pos _, ?_, houtNotSeen'⟩
      exact honestSqueezeInput_succ_of_forward codec (hup hkey) hbd (by
        simp [nextTbl, SpongeTable.forwardLookup, SpongeTableEntry.edge?])
  · dsimp only [nextPend]
    by_cases hbd : (block + 1) * SpongeSize.R U <
        (packCodec protocol codec).challengeSize packNode
    · simp only [hbd, ite_true]
      by_cases hb0 : block = 0
      · simp only [hb0, ite_true, List.map_append, List.map_singleton, List.nodup_append]
        exact ⟨hndBase, List.nodup_singleton _, fun x hx y hy => by
          simp only [List.mem_singleton] at hy; subst hy; exact fun heq => houtNotBase (heq ▸ hx)⟩
      · simp only [hb0, ite_false, List.map_cons, List.nodup_cons]
        exact ⟨houtNotBase, hndBase⟩
    · simp only [hbd, ite_false]; exact hndBase
  · rcases hmemNext l hl with hlB | ⟨_, rfl⟩
    · have hlP := ((hbase l).mp hlB).1
      have hne : l.output ≠ input := hnotInBase l hlB
      dsimp only [nextTbl]
      rw [SpongeTable.forwardLookup, List.findSome?_cons]
      simp only [SpongeTableEntry.edge?, Ne.symm hne, ite_false]
      exact hflPend l hlP
    · dsimp only [nextTbl]
      rw [SpongeTable.forwardLookup, List.findSome?_cons]
      simp only [SpongeTableEntry.edge?, Ne.symm houtNotIn, ite_false]
      exact forwardLookup_none_of_cap_not_mem houtNotCap
  · have hnotPend : s ∉ nextPend.map LazyTailEntry.output := fun hm => by
      obtain ⟨l, hl, hlo⟩ := List.mem_map.mp hm
      rcases hmemNext l hl with hlB | ⟨_, rfl⟩
      · exact hnoSeenInBase l hlB (hlo ▸ hs)
      · dsimp only at hlo; exact houtNotSeen' (hlo ▸ hs)
    rw [hseen'] at hs
    by_cases hb0 : block = 0
    · simp only [hb0, ne_eq, not_true_eq_false, ite_false] at hs
      obtain ⟨k, hb, hh, _, hfl⟩ := hss.1 s hs
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hfl
      have hfl' := SpongeTable.forwardLookup_append (newer := [.forward input output])
        hfrNext hcfNext ho
      exact ⟨k, hb, hup hh, hnotPend, by
        dsimp only [nextTbl]
        rw [show _ :: tbl = [.forward input output] ++ tbl from rfl, hfl']; rfl⟩
    · simp only [hb0, ne_eq, not_false_eq_true, ite_true, List.mem_cons] at hs
      rcases hs with rfl | hsOld
      · exact ⟨⟨stmt, salt, packNode, block⟩, Nat.pos_of_ne_zero hb0, hup hkey, hnotPend, by
          dsimp only [nextTbl]; rw [SpongeTable.forwardLookup, List.findSome?_cons]
          simp [SpongeTableEntry.edge?]⟩
      · obtain ⟨k, hb, hh, _, hfl⟩ := hss.1 s hsOld
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hfl
        have hfl' := SpongeTable.forwardLookup_append (newer := [.forward input output])
          hfrNext hcfNext ho
        exact ⟨k, hb, hup hh, hnotPend, by
          dsimp only [nextTbl]
          rw [show _ :: tbl = [.forward input output] ++ tbl from rfl, hfl']; rfl⟩
  · rcases honestSqueezeInput_pos_of_fresh_forward codec hfrNext hcfNext hb hh with hold | ⟨rfl, hp⟩
    · rcases hss.2 k s hb hold with hS | hP
      · left; rw [hseen']; by_cases hb0 : block = 0 <;> simp [hb0, hS]
      · obtain ⟨l, hlP, hlo⟩ := List.mem_map.mp hP
        by_cases hhit : block ≠ 0 ∧ l.output = input
        · left; rw [hseen', ite_eq_left hhit.1, ← hlo, hhit.2]; exact List.mem_cons_self ..
        · right
          have hlB : l ∈ pendingBase := (hbase l).mpr ⟨hlP, hhit⟩
          have hlN : l ∈ nextPend := by
            dsimp only [nextPend]
            by_cases hbd : (block + 1) * SpongeSize.R U <
                (packCodec protocol codec).challengeSize packNode
            · simp only [hbd, ite_true]
              by_cases hb0 : block = 0 <;> simp [hb0, hlB]
            · simp only [hbd, ite_false]; exact hlB
          exact List.mem_map.mpr ⟨l, hlN, hlo⟩
    · right
      have hkEq := honestSqueezeInput_key_unique codec hcfNext.2.2 hp hkey
      have hbEq : k.block - 1 = block := congrArg SqueezeKey.block hkEq
      have hnEq : k.node = packNode := congrArg SqueezeKey.node hkEq
      have hbdK : k.block * SpongeSize.R U < (packCodec protocol codec).challengeSize k.node := by
        simp only [honestSqueezeInput, Option.bind_eq_bind, Option.bind_eq_some_iff] at hh
        obtain ⟨_, hg, _⟩ := hh
        by_contra hng; simp [hng] at hg
      have hbd : (block + 1) * SpongeSize.R U <
          (packCodec protocol codec).challengeSize packNode := by
        have : k.block = block + 1 := by omega
        rwa [← this, ← hnEq]
      dsimp only [nextPend]
      simp only [hbd, ite_true]
      by_cases hb0 : block = 0
      · subst hb0
        simp [List.map_append]
      · simp [hb0]

end StepPreservation

/-! ## Program-level invariant preservation -/

section ProgramInvs

variable [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ n, SampleableType (Vector U n)]

/-- `cachedEagerLazyTraceImpl` preserves `EagerLazyTraceInv` across every sponge query. -/
theorem cachedEagerLazyTraceImpl_preserves_invs (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (st : LazyTotalState StmtIn U δ codec)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (tbl : SpongeTable StmtIn U) (seen : List (CanonicalSpongeState U))
    (rawLog : (ambient + duplexSpongeOracle StmtIn U).QueryLog)
    (pOcLog : QueryLog (ambient + targetSpec StmtIn U δ protocol))
    (hinv : EagerLazyTraceInv codec st pc oc tbl seen rawLog pOcLog)
    {r} (hr : r ∈ support ((cachedEagerLazyTraceImpl codec q).run
      (st, pc, oc, tbl, seen, pOcLog))) :
    EagerLazyTraceInv codec r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1
      (rawLog ++ [⟨.inr q, r.1⟩]) r.2.2.2.2.2.2 := by
  have hrel' : GhostRel codec r.2.1 r.2.2.1 r.2.2.2.1 := by
    have hmem : (r.1, (r.2.1, r.2.2.1, r.2.2.2.1)) ∈
        support ((cachedEagerLazyGhostImpl codec q).run (st, pc, oc)) := by
      rw [← cachedEagerLazyTraceImpl_project_ghost codec q st pc oc tbl seen pOcLog,
        _root_.support_map]
      exact ⟨r, hr, rfl⟩
    exact cachedEagerLazyGhostImpl_preserves_ghostRel codec q st pc oc hinv.ghost hmem
  have htbl' : r.2.2.2.2.1 = tableOfLog (rawLog ++ [⟨.inr q, r.1⟩]) := by
    rw [cachedEagerLazyTraceImpl_tbl_eq codec q st pc oc tbl seen pOcLog hr,
      tableOfLog_append_sponge, hinv.tblEq]
  have hdec' : CacheDecodes codec r.2.2.2.1 := by
    cases ha : st.aborted
    · rcases q with stmt | input | output
      · simp only [cachedEagerLazyTraceImpl, StateT.run_mk, ha, Bool.false_eq_true, ite_false,
          mem_support_bind_iff] at hr
        obtain ⟨⟨res, oc'⟩, hres, hr'⟩ := hr
        have hd1 := (run_lazyRun_mono_decodes codec _ _ _ hres).2 hinv.decodes
        cases res with
        | some _ => simp only [support_pure, Set.mem_singleton_iff] at hr'; subst hr'; exact hd1
        | none =>
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
          obtain ⟨fb, hfb, rfl⟩ := hr'
          rwa [run_lazyFallback_eq codec _ _ hfb]
      · simp only [cachedEagerLazyTraceImpl, StateT.run_mk, ha, Bool.false_eq_true, ite_false] at hr
        cases hpop : popLazyTailByInput st.wrapper.pending input with
        | some pair =>
          rcases pair with ⟨tail, rest⟩
          simp only [hpop, mem_support_bind_iff] at hr
          obtain ⟨⟨res, oc'⟩, hres, hr'⟩ := hr
          have hd1 := (run_lazyRun_mono_decodes codec _ _ _ hres).2 hinv.decodes
          cases res with
          | some _ => simp only [support_pure, Set.mem_singleton_iff] at hr'; subst hr'; exact hd1
          | none =>
            simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
            obtain ⟨fb, hfb, rfl⟩ := hr'
            rwa [run_lazyFallback_eq codec _ _ hfb]
        | none =>
          rw [hpop] at hr
          cases hbt : backtrackSqueezeKey (δ := δ) (packCodec protocol codec)
              st.wrapper.table input with
          | err =>
            simp only [hbt, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
            obtain ⟨fb, hfb, rfl⟩ := hr
            rw [run_lazyFallback_eq codec _ _ hfb]; exact hinv.decodes
          | noResult =>
            simp only [hbt, mem_support_bind_iff] at hr
            obtain ⟨⟨res, oc'⟩, hres, hr'⟩ := hr
            have hd1 := (run_lazyRun_mono_decodes codec _ _ _ hres).2 hinv.decodes
            cases res with
            | some _ => simp only [support_pure, Set.mem_singleton_iff] at hr'; subst hr'; exact hd1
            | none =>
              simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
              obtain ⟨fb, hfb, rfl⟩ := hr'
              rwa [run_lazyFallback_eq codec _ _ hfb]
          | some key =>
            rw [hbt] at hr
            by_cases hk0 : key.block = 0
            · simp only [hk0, ite_true, mem_support_bind_iff] at hr
              obtain ⟨z0, hz0, z1, hz1, hr'⟩ := hr
              have hd2 := (queryCachedEntriesList_mono_dom codec _ _ _ _ hz1).2.1
                ((queryCachedEntriesList_mono_dom codec _ _ _ _ hz0).2.1 hinv.decodes)
              cases hin : TraceTableOps.inlu st.wrapper.index.p input with
              | some _ =>
                simp only [hin, support_pure, Set.mem_singleton_iff] at hr'; subst hr'; exact hd2
              | none =>
                simp only [hin, mem_support_bind_iff] at hr'
                obtain ⟨⟨res, oc3⟩, hres, hr''⟩ := hr'
                have hd3 := (run_lazyRun_mono_decodes codec _ _ _ hres).2 hd2
                cases res with
                | some _ =>
                  simp only [support_pure, Set.mem_singleton_iff] at hr''; subst hr''; exact hd3
                | none =>
                  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr''
                  obtain ⟨fb, hfb, rfl⟩ := hr''
                  rwa [run_lazyFallback_eq codec _ _ hfb]
            · simp only [hk0, ite_false, mem_support_bind_iff] at hr
              obtain ⟨⟨res, oc'⟩, hres, hr'⟩ := hr
              have hd1 := (run_lazyRun_mono_decodes codec _ _ _ hres).2 hinv.decodes
              cases res with
              | some _ =>
                simp only [support_pure, Set.mem_singleton_iff] at hr'; subst hr'; exact hd1
              | none =>
                simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
                obtain ⟨fb, hfb, rfl⟩ := hr'
                rwa [run_lazyFallback_eq codec _ _ hfb]
      · simp only [cachedEagerLazyTraceImpl, StateT.run_mk, ha, Bool.false_eq_true, ite_false,
          mem_support_bind_iff] at hr
        obtain ⟨⟨res, oc'⟩, hres, hr'⟩ := hr
        have hd1 := (run_lazyRun_mono_decodes codec _ _ _ hres).2 hinv.decodes
        cases res with
        | some _ => simp only [support_pure, Set.mem_singleton_iff] at hr'; subst hr'; exact hd1
        | none =>
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
          obtain ⟨fb, hfb, rfl⟩ := hr'
          rwa [run_lazyFallback_eq codec _ _ hfb]
    · rcases q with _ | _ | _ <;>
      · simp only [cachedEagerLazyTraceImpl, StateT.run_mk, ha, ite_true,
          mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
        obtain ⟨fb, hfb, rfl⟩ := hr
        rw [run_lazyFallback_eq codec _ _ hfb]; exact hinv.decodes
  refine ⟨hrel', hdec', htbl', fun habort' => ?_⟩
  cases ha : st.aborted
  · obtain ⟨hocc, hcfImp⟩ := hinv.good ha
    have hocc_eq : ∀ q' a', SpongeTableEntry.ofQuery q' a' :: st.wrapper.table =
        occurrenceTable ((rawLog ++ [(⟨.inr q', a'⟩ :
          Sigma (ambient + duplexSpongeOracle StmtIn U))]).map (false, ·)) := fun q' a' => by
      rw [occurrenceTable_append_sponge, hocc]
    rcases q with stmt | input | output
    · simp only [cachedEagerLazyTraceImpl, StateT.run_mk, ha, Bool.false_eq_true, ite_false,
        mem_support_bind_iff] at hr
      obtain ⟨⟨res, oc'⟩, hres, hr'⟩ := hr
      cases res with
      | none =>
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
        obtain ⟨_, _, rfl⟩ := hr'; cases habort'
      | some p =>
        rcases p with ⟨ans, w⟩
        simp only [support_pure, Set.mem_singleton_iff] at hr'
        subst hr'
        have hw := run_lazyHash_w codec stmt st.wrapper oc hres
        subst hw
        refine ⟨hocc_eq (.inl stmt) ans, fun hcf' => ?_⟩
        dsimp only at hcf'
        have hcf := recordSample_collisionFree_inv hcf'
        obtain ⟨hrec, hpk, hflPend, hss, hagree⟩ := hcfImp hcf
        have hmatch := (run_lazyHash_step codec stmt st.wrapper oc hrec hres).2
        have hstep := recorded_of_recordSample_hash hmatch
        have hrec' := hrec.cons hstep
        have hps := pending_seen_preserved_non_forward codec hstep
          hrec'.queriesFresh hcf'
          (fun key s hb hh => by
            cases hhl : tbl.hashLookup stmt with
            | some c =>
              have hc := hmatch c hhl; subst hc
              simpa [recordSample, hhl] using hh
            | none =>
              simp only [recordSample, hhl, Option.isSome_none, Bool.false_eq_true,
                ite_false] at hh hrec' hcf'
              exact honestSqueezeInput_pos_of_fresh_hash codec hrec'.queriesFresh hcf' hb hh)
          hpk hss
        have hflPend' := pend_fl_preserved_non_forward codec hstep hcf'
          (fun l hl => by
            obtain ⟨e, hm, hcap⟩ := honestSqueezeInput_anchor_cap codec hcf (hpk.1 l hl).2.1
            exact SpongeTable.mem_capacities hm (hcap ▸ List.mem_cons_self ..))
          hflPend (fun _ _ h => nomatch h)
        exact ⟨hrec', hps.1, hflPend', hps.2,
          traceAgree_append_noop codec (.inl stmt) ans hstep
            (run_lazyRun_mono_decodes codec _ _ _ hres).1 hagree
            fun _ _ _ _ _ _ => rfl⟩
    · simp only [cachedEagerLazyTraceImpl, StateT.run_mk, ha, Bool.false_eq_true, ite_false] at hr
      cases hpop : popLazyTailByInput st.wrapper.pending input with
      | some pair =>
        rcases pair with ⟨tail, rest⟩
        simp only [hpop, mem_support_bind_iff] at hr
        obtain ⟨⟨res, oc'⟩, hres, hr'⟩ := hr
        cases res with
        | none =>
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
          obtain ⟨_, _, rfl⟩ := hr'; cases habort'
        | some p =>
          rcases p with ⟨ans, w⟩
          simp only [support_pure, Set.mem_singleton_iff] at hr'
          subst hr'
          simp only [emitLazyBlock, StateT.run_bind, StateT.run_get, StateT.run_set,
            StateT.run_pure, OptionT.run_bind, OptionT.run_pure, Option.elimM,
            LawfulMonad.pure_bind, Option.elim_some, simulateQ_bind, simulateQ_pure,
            run_ogRoute_queryBlockEntries, run_ogRoute_sample, bind_map_left,
            mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
          obtain ⟨⟨queried, ocQ⟩, hqSup, pad, _, cap, _, heq⟩ := hres
          cases heq
          obtain ⟨hleQ, _, hdomQ⟩ := queryCachedEntriesList_mono_dom codec _ _ _ _ hqSup
          let ans : CanonicalSpongeState U :=
            d2sSynthesisState
              ⟨((tail.carry ++ queried).take (SpongeSize.R U) ++ pad.toList).toArray,
              by simp only [List.size_toArray, List.length_append, Vector.length_toList]
                 exact Nat.add_sub_of_le (List.length_take_le _ _)⟩ cap
          refine ⟨hocc_eq (.inr (.inl input)) ans, fun hcf' => ?_⟩
          dsimp only at hcf'
          have hcf := recordSample_collisionFree_inv hcf'
          obtain ⟨hrec, hpk, hflPend, hss, hagree⟩ := hcfImp hcf
          obtain ⟨hhit, hperm⟩ := popLazyTailByInput_some_perm codec hpop
          have hhitMem : tail ∈ st.wrapper.pending := hperm.symm.subset List.mem_cons_self
          obtain ⟨hbPos, hkeyIn, hnotSeen⟩ := hpk.1 tail hhitMem
          have hflNone : tbl.forwardLookup input = none := hhit ▸ hflPend tail hhitMem
          have hstep : SpongeTable.Recorded tbl (.forward input ans) (.forward input ans :: tbl) :=
            .forward_fresh hflNone
          have hrecEq : recordSample tbl (.forward input ans) = .forward input ans :: tbl := by
            simp [recordSample, hflNone]
          rw [hrecEq] at hcf'
          have hrec' := hrec.cons hstep
          have hndAll : (tail.output :: rest.map LazyTailEntry.output).Nodup :=
            (hperm.map LazyTailEntry.output).nodup_iff.mp hpk.2
          have hbase : ∀ l, l ∈ rest ↔
              l ∈ st.wrapper.pending ∧ ¬(tail.block ≠ 0 ∧ l.output = input) := fun l =>
            ⟨fun hl => ⟨hperm.symm.subset (List.mem_cons_of_mem _ hl), fun ⟨_, hlo⟩ =>
              (List.nodup_cons.mp hndAll).1 (by
                rw [hhit, ← hlo]; exact List.mem_map_of_mem hl)⟩,
             fun ⟨hlP, hne⟩ => by
              rcases List.mem_cons.mp (hperm.subset hlP) with rfl | hlR
              · exact absurd ⟨Nat.ne_of_gt hbPos, hhit⟩ hne
              · exact hlR⟩
          have hps := pending_seen_preserved_emit codec
            (carry := (tail.carry ++ queried).drop (SpongeSize.R U))
            hflNone hcf' hrec.queriesFresh
            (by simpa [hhit] using hkeyIn) hbase
            (by rw [ite_eq_left (Nat.ne_of_gt hbPos)]) hpk hflPend hss
            (List.nodup_cons.mp hndAll).2
            (fun l hl hlo => (List.nodup_cons.mp hndAll).1 (by
              rw [hhit, ← hlo]; exact List.mem_map_of_mem hl))
            (fun l hl => by
              have hne : l.output ≠ tail.output := fun heq =>
                (List.nodup_cons.mp hndAll).1 (heq ▸ List.mem_map_of_mem hl)
              rw [List.mem_cons, not_or]
              exact ⟨by rwa [← hhit], (hpk.1 l ((hbase l).mp hl).1).2.2⟩)
          have htag := traceAgree_append_emit (ambient := ambient) codec input ans
            ⟨tail.stmt, tail.salt, tail.packNode, tail.block⟩
            hstep hleQ hagree hdomQ
            (fun all newer hall hcfAll => by
              have hfr' : SpongeTable.QueriesFresh (SpongeTableEntry.forward input ans :: tbl) :=
                hrec'.queriesFresh
              have hup := honestSqueezeInput_append (packCodec protocol codec)
                hall.queriesFresh hcfAll
                (honestSqueezeInput_append (packCodec protocol codec)
                  (newer := [.forward input ans]) hfr' hcf'
                  (by simpa [hhit] using hkeyIn))
              exact Codec.backtrackSqueezeKey_eq_of_records (packCodec protocol codec)
                (packCodec_challengesAligned protocol codec) hcfAll hall _ input hup)
            (fun ⟨_, hs⟩ => hnotSeen (hhit ▸ hs))
            (by rw [ite_eq_left (Nat.ne_of_gt hbPos)])
          rw [hrecEq]
          exact ⟨hrec', by simpa [Nat.ne_of_gt hbPos] using hps.1,
            by simpa [Nat.ne_of_gt hbPos] using hps.2.1,
            by simpa [Nat.ne_of_gt hbPos] using hps.2.2,
            by simpa [Nat.ne_of_gt hbPos] using htag⟩
      | none =>
        rw [hpop] at hr
        cases hbt : backtrackSqueezeKey (δ := δ) (packCodec protocol codec)
            st.wrapper.table input with
        | err =>
          simp only [hbt, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
          obtain ⟨_, _, rfl⟩ := hr; cases habort'
        | noResult =>
          simp only [hbt, mem_support_bind_iff] at hr
          obtain ⟨⟨res, oc'⟩, hres, hr'⟩ := hr
          cases res with
          | none =>
            simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
            obtain ⟨_, _, rfl⟩ := hr'; cases habort'
          | some p =>
            rcases p with ⟨ans, w⟩
            simp only [support_pure, Set.mem_singleton_iff] at hr'
            subst hr'
            have hw := run_lazyOrdForward_w codec input st.wrapper oc hres
            subst hw
            refine ⟨hocc_eq (.inr (.inl input)) ans, fun hcf' => ?_⟩
            dsimp only at hcf'
            have hcf := recordSample_collisionFree_inv hcf'
            obtain ⟨hrec, hpk, hflPend, hss, hagree⟩ := hcfImp hcf
            have hmatch := run_lazyOrdForward_match codec input st.wrapper oc hrec hcf hres
            have hstep := recorded_of_recordSample_forward hmatch
            have hrec' := hrec.cons hstep
            have hps := pending_seen_preserved_non_forward codec hstep
              hrec'.queriesFresh hcf'
              (fun key s hb hh => by
                cases hfl : tbl.forwardLookup input with
                | some o =>
                  have ho := hmatch o hfl; subst ho
                  simpa [recordSample, hfl] using hh
                | none =>
                  simp only [recordSample, hfl, Option.isSome_none, Bool.false_eq_true,
                    ite_false] at hh hrec' hcf'
                  rcases honestSqueezeInput_pos_of_fresh_forward codec
                      hrec'.queriesFresh hcf' hb hh with h | ⟨_, hp⟩
                  · exact h
                  · have hbt' := Codec.backtrackSqueezeKey_eq_of_records
                      (packCodec protocol codec) (packCodec_challengesAligned protocol codec)
                      hcf hrec _ input hp
                    rw [hbt] at hbt'; cases hbt') hpk hss
            have hnotPend : input ∉ st.wrapper.pending.map LazyTailEntry.output :=
              (popLazyTailByInput_none_iff codec).mp hpop
            have hflPend' := pend_fl_preserved_non_forward codec hstep hcf'
              (fun l hl => by
                obtain ⟨e, hm, hcap⟩ := honestSqueezeInput_anchor_cap codec hcf (hpk.1 l hl).2.1
                exact SpongeTable.mem_capacities hm (hcap ▸ List.mem_cons_self ..))
              hflPend (fun inp _ heq l hl hlo => by
                cases heq; exact hnotPend (List.mem_map.mpr ⟨l, hl, hlo⟩))
            refine ⟨hrec', hps.1, hflPend', hps.2,
              traceAgree_append_noop codec (.inr (.inl input)) ans hstep
                (run_lazyRun_mono_decodes codec _ _ _ hres).1 hagree
                fun all newer _ hall hcfAll _ => ?_⟩
            have hbtAll := Codec.backtrackSqueezeKey_recorded_forward (δ := δ)
              (packCodec protocol codec)
              (packCodec_challengesAligned protocol codec) hrec hstep hall hcfAll
            rw [hbt] at hbtAll
            simp [traceFromCacheRunState, hbtAll]
        | some key =>
          rw [hbt] at hr
          by_cases hk0 : key.block = 0
          · simp only [hk0, ite_true, mem_support_bind_iff] at hr
            obtain ⟨z0, hz0, z1, hz1, hr'⟩ := hr
            obtain ⟨hle0, _, hdom0⟩ := queryCachedEntriesList_mono_dom codec _ _ _ _ hz0
            obtain ⟨hle1, _, _⟩ := queryCachedEntriesList_mono_dom codec _ _ _ _ hz1
            have hle01 : oc ≤ z1.2 := hle0.trans hle1
            have hdom01 : ∀ e ∈ blockEntries codec key.node 0,
                (z1.2 (key.stmt, key.salt, e.node)).isSome := fun e he => by
              cases hce : z0.2 (key.stmt, key.salt, e.node) with
              | none => have := hdom0 e he; simp [hce] at this
              | some v => rw [hle1 hce]; rfl
            cases hin : TraceTableOps.inlu st.wrapper.index.p input with
            | some out =>
              simp only [hin, support_pure, Set.mem_singleton_iff] at hr'
              subst hr'
              refine ⟨hocc_eq (.inr (.inl input)) out, fun hcf' => ?_⟩
              dsimp only at hcf'
              have hcf := recordSample_collisionFree_inv hcf'
              obtain ⟨hrec, hpk, hflPend, hss, hagree⟩ := hcfImp hcf
              have hfl : tbl.forwardLookup input = some out := by
                have hi := hrec.permutationIndex_inlu_eq hcf input
                change TraceTableOps.inlu st.wrapper.index.p input = tbl.forwardLookup input at hi
                exact hi.symm.trans hin
              have hstep : SpongeTable.Recorded tbl (.forward input out) tbl := .forward_cached hfl
              have hrecEq : recordSample tbl (.forward input out) = tbl := by
                simp [recordSample, hfl]
              have htag := traceAgree_append_emit (ambient := ambient) (seen' := seen) codec
                input out key
                hstep hle01 hagree (by simpa [hk0] using hdom01)
                (fun all newer hall hcfAll => by
                  have hbtAll := Codec.backtrackSqueezeKey_recorded_forward (δ := δ)
                    (packCodec protocol codec) (packCodec_challengesAligned protocol codec)
                    hrec hstep hall hcfAll
                  exact hbtAll.trans hbt)
                (fun ⟨hb, _⟩ => hb hk0) (by simp [hk0])
              rw [hrecEq]
              refine ⟨hrec.cons hstep, hpk, hflPend, hss, ?_⟩
              simpa [hk0] using htag
            | none =>
              simp only [hin, mem_support_bind_iff] at hr'
              obtain ⟨⟨res, oc3⟩, hres, hr''⟩ := hr'
              cases res with
              | none =>
                simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr''
                obtain ⟨_, _, rfl⟩ := hr''; cases habort'
              | some p =>
                rcases p with ⟨ans, w⟩
                simp only [support_pure, Set.mem_singleton_iff] at hr''
                subst hr''
                rw [run_emitLazyBlockZero] at hres
                simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
                obtain ⟨pad, _, cap, _, heq⟩ := hres
                cases heq
                refine ⟨hocc_eq (.inr (.inl input)) _, fun hcf' => ?_⟩
                dsimp only at hcf'
                have hcf := recordSample_collisionFree_inv hcf'
                obtain ⟨hrec, hpk, hflPend, hss, hagree⟩ := hcfImp hcf
                have hflNone : tbl.forwardLookup input = none := by
                  have hi := hrec.permutationIndex_inlu_eq hcf input
                  change TraceTableOps.inlu st.wrapper.index.p input =
                    tbl.forwardLookup input at hi
                  exact hi.symm.trans hin
                have hstep : SpongeTable.Recorded tbl
                    (.forward input (mkZeroOut z0.1 pad cap))
                    (.forward input (mkZeroOut z0.1 pad cap) :: tbl) :=
                  .forward_fresh hflNone
                have hrecEq : recordSample tbl (.forward input (mkZeroOut z0.1 pad cap)) =
                    .forward input (mkZeroOut z0.1 pad cap) :: tbl := by
                  simp [recordSample, hflNone]
                rw [hrecEq] at hcf'
                have hkeyHon : honestSqueezeInput (packCodec protocol codec) tbl
                    ⟨key.stmt, key.salt, key.node, 0⟩ = some input := by
                  have hk' := Codec.honestSqueezeInput_of_backtrackSqueezeKey
                    (packCodec protocol codec) (packCodec_challengesAligned protocol codec)
                    hrec hcf input key hbt
                  have hkeq : (⟨key.stmt, key.salt, key.node, 0⟩ :
                      SqueezeKey StmtIn U δ (packSpec protocol codec)) = key := by
                    cases key; dsimp only at hk0 ⊢; subst hk0; rfl
                  rwa [hkeq]
                have hnotPend : input ∉ st.wrapper.pending.map LazyTailEntry.output :=
                  (popLazyTailByInput_none_iff codec).mp hpop
                have hps := pending_seen_preserved_emit codec
                  (carry := z0.1.drop (SpongeSize.R U)) hflNone hcf' hrec.queriesFresh
                  hkeyHon (fun l => by simp) (by simp) hpk hflPend hss hpk.2
                  (fun l hl hlo => hnotPend (List.mem_map.mpr ⟨l, hl, hlo⟩))
                  (fun l hl => (hpk.1 l hl).2.2)
                have htag := traceAgree_append_emit (ambient := ambient) (seen' := seen) codec
                  input
                  (mkZeroOut z0.1 pad cap) key hstep hle01 hagree
                  (by simpa [hk0] using hdom01)
                  (fun all newer hall hcfAll => by
                    have hbtAll := Codec.backtrackSqueezeKey_recorded_forward (δ := δ)
                      (packCodec protocol codec) (packCodec_challengesAligned protocol codec)
                      hrec hstep hall hcfAll
                    exact hbtAll.trans hbt)
                  (fun ⟨hb, _⟩ => hb hk0) (by simp [hk0])
                rw [hrecEq]
                refine ⟨hrec.cons hstep,
                  by simpa [mkZeroSt, hk0] using hps.1,
                  by simpa [mkZeroSt, hk0] using hps.2.1,
                  by simpa [mkZeroSt, hk0] using hps.2.2,
                  by simpa [hk0] using htag⟩
          · simp only [hk0, ite_false, mem_support_bind_iff] at hr
            obtain ⟨⟨res, oc'⟩, hres, hr'⟩ := hr
            cases res with
            | none =>
              simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
              obtain ⟨_, _, rfl⟩ := hr'; cases habort'
            | some p =>
              rcases p with ⟨ans, w⟩
              simp only [support_pure, Set.mem_singleton_iff] at hr'
              subst hr'
              have hw := run_lazyOrdForward_w codec input st.wrapper oc hres
              subst hw
              refine ⟨hocc_eq (.inr (.inl input)) ans, fun hcf' => ?_⟩
              dsimp only at hcf'
              have hcf := recordSample_collisionFree_inv hcf'
              obtain ⟨hrec, hpk, hflPend, hss, hagree⟩ := hcfImp hcf
              have hmatch := run_lazyOrdForward_match codec input st.wrapper oc hrec hcf hres
              have hstep := recorded_of_recordSample_forward hmatch
              have hkeyHon := Codec.honestSqueezeInput_of_backtrackSqueezeKey
                (packCodec protocol codec) (packCodec_challengesAligned protocol codec)
                hrec hcf input key hbt
              have hnotPend : input ∉ st.wrapper.pending.map LazyTailEntry.output :=
                (popLazyTailByInput_none_iff codec).mp hpop
              have hinSeen : input ∈ seen :=
                (hss.2 key input (Nat.pos_of_ne_zero hk0) hkeyHon).resolve_right hnotPend
              obtain ⟨_, _, _, _, hflSome⟩ := hss.1 input hinSeen
              have hps := pending_seen_preserved_non_forward codec hstep
                (hrec.cons hstep).queriesFresh hcf'
                (fun k s hb hh => by
                  obtain ⟨o, hfl⟩ := Option.isSome_iff_exists.mp hflSome
                  have ho := hmatch o hfl; subst ho
                  simpa [recordSample, hfl] using hh) hpk hss
              have hflPend' := pend_fl_preserved_non_forward codec hstep hcf'
                (fun l hl => by
                  obtain ⟨e, hm, hcap⟩ := honestSqueezeInput_anchor_cap codec hcf (hpk.1 l hl).2.1
                  exact SpongeTable.mem_capacities hm (hcap ▸ List.mem_cons_self ..))
                hflPend (fun inp _ heq l hl hlo => by
                  cases heq; exact hnotPend (List.mem_map.mpr ⟨l, hl, hlo⟩))
              refine ⟨hrec.cons hstep, hps.1, hflPend', hps.2,
                traceAgree_append_noop codec (.inr (.inl input)) ans hstep
                  (run_lazyRun_mono_decodes codec _ _ _ hres).1 hagree
                  fun all newer _ hall hcfAll _ => ?_⟩
              have hbtAll := Codec.backtrackSqueezeKey_recorded_forward (δ := δ)
                (packCodec protocol codec)
                (packCodec_challengesAligned protocol codec) hrec hstep hall hcfAll
              rw [hbt] at hbtAll
              simp [traceFromCacheRunState, hbtAll, hk0, hinSeen]
    · simp only [cachedEagerLazyTraceImpl, StateT.run_mk, ha, Bool.false_eq_true, ite_false,
        mem_support_bind_iff] at hr
      obtain ⟨⟨res, oc'⟩, hres, hr'⟩ := hr
      cases res with
      | none =>
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
        obtain ⟨_, _, rfl⟩ := hr'; cases habort'
      | some p =>
        rcases p with ⟨ans, w⟩
        simp only [support_pure, Set.mem_singleton_iff] at hr'
        subst hr'
        have hw := run_lazyInverse_w codec output st.wrapper oc hres
        subst hw
        refine ⟨hocc_eq (.inr (.inr output)) ans, fun hcf' => ?_⟩
        dsimp only at hcf'
        have hcf := recordSample_collisionFree_inv hcf'
        obtain ⟨hrec, hpk, hflPend, hss, hagree⟩ := hcfImp hcf
        have hmatch := run_lazyInverse_match codec output st.wrapper oc hrec hcf hres
        have hstep := recorded_of_recordSample_inverse hmatch
        have hrec' := hrec.cons hstep
        have hps := pending_seen_preserved_non_forward codec hstep
          hrec'.queriesFresh hcf'
          (fun key s hb hh => by
            cases hil : tbl.inverseLookup output with
            | some inp =>
              have hi := hmatch inp hil; subst hi
              simpa [recordSample, hil] using hh
            | none =>
              simp only [recordSample, hil, Option.isSome_none, Bool.false_eq_true,
                ite_false] at hh hrec' hcf'
              exact honestSqueezeInput_pos_of_fresh_inverse codec
                hrec'.queriesFresh hcf' hb hh) hpk hss
        have hflPend' := pend_fl_preserved_non_forward codec hstep hcf'
          (fun l hl => by
            obtain ⟨e, hm, hcap⟩ := honestSqueezeInput_anchor_cap codec hcf (hpk.1 l hl).2.1
            exact SpongeTable.mem_capacities hm (hcap ▸ List.mem_cons_self ..))
          hflPend (fun _ _ h => nomatch h)
        exact ⟨hrec', hps.1, hflPend', hps.2,
          traceAgree_append_noop codec (.inr (.inr output)) ans hstep
            (run_lazyRun_mono_decodes codec _ _ _ hres).1 hagree
            fun _ _ _ _ _ _ => rfl⟩
  · rcases q with _ | _ | _ <;>
    · simp only [cachedEagerLazyTraceImpl, StateT.run_mk, ha, ite_true,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      obtain ⟨_, _, rfl⟩ := hr
      simp [ha] at habort'

/-- `gameEagerLazyTraceImpl` preserves `EagerLazyTraceInv` along any program execution. -/
theorem simulateQ_eagerLazyTrace_preserves_invs {α σ : Type}
    (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (worldImpl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (a : σ) (st : LazyTotalState StmtIn U δ codec)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (tbl : SpongeTable StmtIn U) (seen : List (CanonicalSpongeState U))
    (rawLog : (ambient + duplexSpongeOracle StmtIn U).QueryLog)
    (pOcLog : QueryLog (ambient + targetSpec StmtIn U δ protocol))
    (hinv : EagerLazyTraceInv codec st pc oc tbl seen rawLog pOcLog)
    {r} (hr : r ∈ support ((simulateQ (gameEagerLazyTraceImpl codec worldImpl)
      program.withQueryLog).run (a, (st, pc, oc, tbl, seen, pOcLog)))) :
    EagerLazyTraceInv codec r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2.1
      (rawLog ++ r.1.2.publicQueries) r.2.2.2.2.2.2.2 := by
  induction program using OracleComp.inductionOn
      generalizing a st pc oc tbl seen rawLog pOcLog r with
  | pure x =>
    simp only [withQueryLog_pure, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hr
    subst hr
    simpa [QueryLog.publicQueries, QueryLog.snd, List.filterMap_nil] using hinv
  | query_bind t next ih =>
    rw [withQueryLog_bind, withQueryLog_query] at hr
    simp only [bind_assoc, simulateQ_bind, simulateQ_map, simulateQ_query,
      OracleQuery.cont_query, OracleQuery.input_query, LawfulFunctor.id_map,
      StateT.run_bind, StateT.run_map, LawfulMonad.pure_bind, mem_support_bind_iff,
      _root_.support_map, Set.mem_image] at hr
    obtain ⟨w, hw, y, hy, hyeq⟩ := hr
    subst hyeq
    rcases t with n | q | q
    · simp only [gameEagerLazyTraceImpl, StateT.run_lift, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨v, _, rfl⟩ := hw
      have hih := ih v a st pc oc tbl seen rawLog pOcLog hinv hy
      simpa [QueryLog.publicQueries, QueryLog.snd] using hih
    · simp only [gameEagerLazyTraceImpl, StateT.run_mk, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨u, _, rfl⟩ := hw
      have hinv' : EagerLazyTraceInv codec st pc oc tbl seen
          (rawLog ++ [⟨.inl q, u.1⟩]) (pOcLog ++ [⟨.inl q, u.1⟩]) := by
        refine ⟨hinv.ghost, hinv.decodes, by rw [tableOfLog_append_ambient, hinv.tblEq],
          fun hab => ?_⟩
        obtain ⟨hocc, hcfImp⟩ := hinv.good hab
        refine ⟨by rw [occurrenceTable_append_ambient, hocc], fun hcf => ?_⟩
        obtain ⟨hrec, hpk, hfl, hss, hagree⟩ := hcfImp hcf
        refine ⟨hrec, hpk, hfl, hss, fun all newer ocFinal hall hcfAll hle => ?_⟩
        have h1 := hagree all newer ocFinal hall hcfAll hle
        rw [List.map_append, List.map_singleton, traceFromCacheRunState_snoc _ _ _ _ _ _ h1]
        simp [traceFromCacheRunState, List.map_append]
      have hih := ih u.1 u.2 st pc oc tbl seen (rawLog ++ [⟨.inl q, u.1⟩])
        (pOcLog ++ [⟨.inl q, u.1⟩]) hinv' hy
      simpa [QueryLog.publicQueries, QueryLog.snd, List.append_assoc] using hih
    · simp only [gameEagerLazyTraceImpl, StateT.run_mk, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨u, hu, rfl⟩ := hw
      have hinv' := cachedEagerLazyTraceImpl_preserves_invs codec q st pc oc tbl seen
        rawLog pOcLog hinv hu
      have hih := ih u.1 a u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2.1
        (rawLog ++ [⟨.inr q, u.1⟩]) u.2.2.2.2.2.2 hinv' hy
      simpa [QueryLog.publicQueries, QueryLog.snd, List.append_assoc] using hih

end ProgramInvs

end Interactive.DuplexSponge.RunExtraction
