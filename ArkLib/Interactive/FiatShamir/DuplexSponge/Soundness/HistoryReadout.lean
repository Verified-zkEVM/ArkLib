/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/

module
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.HistoryGame
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.VerifierCoupling

/-!
# Reading completed words at recorded permutation answers

When a history is completed, its recorded prefix stays fixed. Each answered squeeze input
in a collision-free table reads the corresponding block of the completed word.

## Main results

* `fillHistories_cacheDecodes` identifies the decoding stored at every cache entry.
* `fillHistories_cacheRatesAgree` establishes agreement between the completed cache and
  every recorded verifier-message block.
* `historyGameRun_replay` replays a forward verifier computation using the final sampled table.
-/

@[expose] public section
namespace Interactive.DuplexSponge.D2SQuery

open OracleComp OracleSpec Interaction PFunctor FreeM
open DuplexSpongeFS ProverTransform DSTraceStorage

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U]
  [DecidableEq StmtIn] [DecidableEq U] {δ : Nat} {protocol : ProtocolSpec}
  (codec : Codec protocol U)

omit [SpongeSize U] [DecidableEq StmtIn] [DecidableEq U] in
private theorem flatMap_getD_rate {rate : Nat} (blocks : List (Vector U rate))
    (b i : Nat) (hb : b < blocks.length) (hi : i < rate) :
    (blocks.flatMap Vector.toList).getD (b * rate + i) 0 = blocks[b][i] := by
  induction blocks generalizing b with
  | nil => simp at hb
  | cons block rest ih =>
    cases b with
    | zero =>
      have hi' : i < block.toList.length := by simpa using hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi',
        List.getElem?_eq_getElem hi']
    | succ b =>
      have hl : block.toList.length ≤ (b + 1) * rate + i := by
        simp only [Vector.length_toList, Nat.add_mul, Nat.one_mul]
        omega
      have hsub : (b + 1) * rate + i - block.toList.length = b * rate + i := by
        simp only [Vector.length_toList, Nat.add_mul, Nat.one_mul]
        omega
      simpa only [List.flatMap_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right hl,
        hsub, List.getElem_cons_succ] using ih b (by simpa using hb)

variable [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles protocol)]

omit [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- Every sampled completion keeps each delivered rate unit at its original index. -/
private theorem fill_preserves_rate
    (history : SqueezeHistory StmtIn U δ protocol)
    (selected : Vector U (codec.challengeSize history.key.2.2) ×
      Option (RateOnlyCacheEntry (U := U)))
    (hs : selected ∈ support (history.fill codec))
    (block i : Nat) (hb : block < history.outputs.length) (hi : i < SpongeSize.R U)
    (hidx : block * SpongeSize.R U + i < codec.challengeSize history.key.2.2) :
    selected.1[block * SpongeSize.R U + i] = (history.outputs[block]).rateSegment[i] := by
  simp only [SqueezeHistory.fill, mem_support_bind_iff, mem_support_pure_iff] at hs
  obtain ⟨completed, hc, rfl⟩ := hs
  obtain ⟨suffix, hblocks, _, _⟩ := RateOnlyTail.complete_support _ _ hc
  simp only [Vector.getElem_ofFn, hblocks]
  have hlen : block < (history.outputs.map CanonicalSpongeState.rateSegment ++ suffix).length := by
    simp only [List.length_append, List.length_map]
    omega
  have hbefore : block < (history.outputs.map CanonicalSpongeState.rateSegment).length := by
    simpa using hb
  rw [flatMap_getD_rate _ block i hlen hi, List.getElem_append_left hbefore, List.getElem_map]


private theorem fillHistories_select_support
    {histories : List (SqueezeHistory StmtIn U δ protocol)}
    (hkeys : (histories.map SqueezeHistory.key).Nodup)
    (history : SqueezeHistory StmtIn U δ protocol) (hm : history ∈ histories)
    {filled : (challengeWordSpec StmtIn U δ codec).QueryCache ×
      List (RateOnlyCacheEntry (U := U))}
    (hf : filled ∈ support (fillHistories codec histories)) :
    ∃ selected ∈ support (history.fill codec),
      filled.1 history.key = some (codec.decode history.key.2.2 selected.1, selected.1) := by
  obtain ⟨pre, post, rfl⟩ := List.mem_iff_append.mp hm
  have hn := List.nodup_append.mp
    (show (pre.map SqueezeHistory.key ++ history.key :: post.map SqueezeHistory.key).Nodup
      from by simpa only [List.map_append, List.map_cons] using hkeys)
  have hnkey : history.key ∉ pre.map SqueezeHistory.key :=
    fun hk => hn.2.2 _ hk _ List.mem_cons_self rfl
  have h : filled.1 ∈ support (Prod.fst <$> fillHistories codec (pre ++ history :: post)) := by
    rw [_root_.support_map]
    exact ⟨filled, hf, rfl⟩
  rw [support_eq_of_evalDistEq (fillHistories_cache_select codec pre post history hnkey)] at h
  simp only [mem_support_bind_iff, mem_support_pure_iff] at h
  obtain ⟨selected, hs, remainder, _, hre⟩ := h
  refine ⟨selected, hs, ?_⟩
  rw [hre]
  exact QueryCache.cacheQuery_self remainder.1 history.key
    (show (challengeWordSpec StmtIn U δ codec).Range history.key from
      (codec.decode history.key.2.2 selected.1, selected.1))


omit [SpongeUnit U] [DecidableEq StmtIn] [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem firstLookup_of_iterateLookup {table : SpongeTable StmtIn U}
    {start output : CanonicalSpongeState U} (block : Nat)
    (h : iterateLookup table (block + 1) start = some output) :
    ∃ first, table.forwardLookup start = some first := by
  rw [iterateLookup_succ'] at h
  cases hh : table.forwardLookup start with
  | none => simp [hh] at h
  | some answer => exact ⟨answer, rfl⟩


/-- The sampled cache stores each completed word together with its decoding. -/
theorem fillHistories_cacheDecodes
    {histories : List (SqueezeHistory StmtIn U δ protocol)}
    (hkeys : (histories.map SqueezeHistory.key).Nodup)
    {filled : (challengeWordSpec StmtIn U δ codec).QueryCache ×
      List (RateOnlyCacheEntry (U := U))}
    (hf : filled ∈ support (fillHistories codec histories)) :
    CacheDecodes codec filled.1 := by
  intro key answer ha
  have hmem := (fillHistories_key codec hf key).mp (by simp [ha])
  obtain ⟨history, hm, he⟩ := List.mem_map.mp hmem
  subst key
  obtain ⟨selected, _, hcache⟩ := fillHistories_select_support codec hkeys history hm hf
  have h := Option.some.inj (ha.symm.trans hcache)
  cases h
  rfl

section Static

variable (schedule : StaticProtocol) (sc : StaticCodec U schedule)
  [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]

local notation "C" => StaticCodec.toCodec schedule sc

/-- The completed histories agree with every answered block of the honest squeeze. -/
theorem fillHistories_cacheRatesAgree (haligned : sc.ChallengesAligned)
    {histories : List (SqueezeHistory StmtIn U δ schedule.toProtocol)}
    {occurrences table : SpongeTable StmtIn U}
    (hr : SpongeTable.Records occurrences table) (hcf : table.CollisionFree)
    (hvalid : HistoriesValid C histories table) (hcover : HistoryKeysCover C histories occurrences)
    {filled : (challengeWordSpec StmtIn U δ C).QueryCache ×
      List (RateOnlyCacheEntry (U := U))}
    (hf : filled ∈ support (fillHistories C histories)) :
    CacheRatesAgree C table filled.1 := by
  intro key input output hinput hout
  have hbound := ((StaticCodec.honestSqueezeInput_eq_some_iff schedule sc
    table key input).mp hinput).1
  have hlength : 0 < (C).challengeSize key.node := by omega
  simp only [honestSqueezeInput, Option.bind_eq_bind, Option.bind_eq_some_iff] at hinput
  obtain ⟨_, _, capacity, hc, started, hs, sponge, hsp, hrun⟩ := hinput
  have hout' : iterateLookup table (key.block + 1) sponge.state = some output := by
    simp [iterateLookup, hrun, hout]
  obtain ⟨first, hfirst⟩ := firstLookup_of_iterateLookup key.block hout'
  let firstKey := { key with block := 0 }
  have hfirstInput : honestSqueezeInput C table firstKey = some sponge.state := by
    simp only [honestSqueezeInput, Option.bind_eq_bind, Option.bind_eq_some_iff]
    exact ⟨(), by simp [firstKey, hlength], capacity, hc, started, hs, sponge, hsp, rfl⟩
  have hedge := hr.sampled_sublist.subset
    (StaticCodec.honestSqueezeInput_forward_mem schedule sc hcf hfirstInput hfirst)
  have hparse := StaticCodec.backtrackSqueezeKey_eq_of_records schedule sc haligned hcf
    hr firstKey sponge.state hfirstInput
  obtain ⟨history, hm, he⟩ := List.mem_map.mp
    (hcover sponge.state first hedge firstKey hparse rfl)
  have hv := hvalid.valid history hm
  have hstart : history.start = sponge.state := by
    have hh := hv.first
    rw [he] at hh
    exact Option.some.inj (hh.symm.trans hfirstInput)
  have hcount : key.block < Lookahead.numBlocks (U := U) ((C).challengeSize history.key.2.2) := by
    rw [he]
    change key.block < Lookahead.numBlocks (U := U) ((C).challengeSize key.node)
    have hR := SpongeSize.R_pos U
    rw [Lookahead.numBlocks, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hR, Nat.add_mul,
      Nat.one_mul]
    omega
  obtain ⟨hb, heq⟩ := hv.lookup_eq_output C hr.queriesFresh hcf key.block output hcount
    (hstart.symm ▸ hout')
  obtain ⟨selected, ht, hcache⟩ := fillHistories_select_support C hvalid.keys history hm hf
  have hkey : history.key = key.wordKey := he
  cases key with
  | mk stmt salt node block =>
    dsimp only [SqueezeKey.wordKey] at hkey
    rcases history with ⟨key, start, outputs, remaining⟩
    dsimp only at hkey
    subst key
    refine ⟨_, hcache, ?_⟩
    intro i hi hidx
    have hu := fill_preserves_rate C ⟨(stmt, salt, node), start, outputs, remaining⟩
      selected ht block i hb hi hidx
    dsimp only at hu
    rw [heq] at hu
    change output[i]'(Nat.lt_trans hi (SpongeSize.R_lt_N (U := U))) =
      selected.1[block * SpongeSize.R U + i]'hidx
    rw [hu]
    simp only [CanonicalSpongeState.rateSegment, CanonicalSpongeState.takeExact,
      Vector.getElem_cast, Vector.getElem_take]

end Static

end Interactive.DuplexSponge.D2SQuery

/-! ## Replaying a forward verifier computation -/

namespace Interactive.DuplexSponge.D2SQuery

open OracleComp OracleSpec Interaction PFunctor FreeM

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U] [∀ n, SampleableType (Vector U n)] {δ : Nat}
  {protocol : ProtocolSpec} (codec : Codec protocol U)

omit [SpongeUnit U] [∀ n, SampleableType (Vector U n)] in
private theorem recorded_hashLookup {table post : SpongeTable StmtIn U} {stmt : StmtIn}
    {capacity : Vector U (SpongeSize.C U)}
    (h : table.Recorded (.hash stmt capacity) post) : post.hashLookup stmt = some capacity := by
  cases h with
  | hash_cached h => exact h
  | hash_fresh _ => simp [SpongeTable.hashLookup]

omit [SpongeUnit U] [∀ n, SampleableType (Vector U n)] in
private theorem recorded_forwardLookup {table post : SpongeTable StmtIn U}
    {input output : CanonicalSpongeState U}
    (h : table.Recorded (.forward input output) post) : post.forwardLookup input = some output := by
  cases h with
  | forward_cached h => exact h
  | forward_fresh _ => simp [SpongeTable.forwardLookup, SpongeTableEntry.edge?]

/-- A forward program in the history game only extends its sampled table. A fresh,
collision-free final table replays all its answers, including those from the initial table. -/
theorem historyRun_replay {α : Type} (program : OracleComp (duplexSpongeForwardOracle StmtIn U) α) :
    ∀ (start : HistoryState StmtIn U δ protocol) (z : α × HistoryState StmtIn U δ protocol),
      z ∈ support ((simulateQ (historyImpl codec)
        (simulateQ forwardSpongeToFull program)).run start) →
      (∃ newer, z.2.table = newer ++ start.table) ∧
        (z.2.table.QueriesFresh → z.2.table.CollisionFree →
          simulateQ (spongeTableImpl z.2.table) program = some z.1) := by
  induction program using OracleComp.inductionOn with
  | pure a =>
    intro start z hz
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst z
    exact ⟨⟨[], rfl⟩, fun _ _ => rfl⟩
  | query_bind q next ih =>
    intro start z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, LawfulFunctor.id_map,
      OracleQuery.input_query, StateT.run_bind] at hz
    obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨⟨newer, hnewer⟩, hreplay⟩ := ih p.1 p.2 z hz
    have hstep : (∃ earlier, p.2.table = earlier ++ start.table) ∧
        (z.2.table.QueriesFresh → z.2.table.CollisionFree →
          spongeTableImpl z.2.table q = some p.1) := by
      rcases q with stmt | input
      · rw [show forwardSpongeToFull (.inl stmt) =
          query (spec := duplexSpongeOracle StmtIn U) (.inl stmt) from rfl] at hp
        simp only [HasQuery.instOfMonadLift_query, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, LawfulFunctor.id_map] at hp
        have hrecord := (historyStep_recorded codec (.inl stmt) start p hp).1
        refine ⟨hrecord.extends, fun hfresh _ => ?_⟩
        have hlookup := recorded_hashLookup hrecord
        change z.2.table.hashLookup stmt = some p.1
        rw [hnewer] at hfresh ⊢
        exact SpongeTable.hashLookup_append hfresh hlookup
      · rw [show forwardSpongeToFull (.inr input) =
          query (spec := duplexSpongeOracle StmtIn U) (.inr (.inl input)) from rfl] at hp
        simp only [HasQuery.instOfMonadLift_query, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, LawfulFunctor.id_map] at hp
        have hrecord := (historyStep_recorded codec (.inr (.inl input)) start p hp).1
        refine ⟨hrecord.extends, fun hfresh hcf => ?_⟩
        have hlookup := recorded_forwardLookup hrecord
        change z.2.table.forwardLookup input = some p.1
        rw [hnewer] at hfresh hcf ⊢
        exact SpongeTable.forwardLookup_append hfresh hcf hlookup
    obtain ⟨⟨earlier, hearlier⟩, hanswer⟩ := hstep
    refine ⟨⟨newer ++ earlier, by rw [hnewer, hearlier, List.append_assoc]⟩, fun hfresh hcf => ?_⟩
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, LawfulFunctor.id_map,
      OracleQuery.input_query, hanswer hfresh hcf, Option.bind_eq_bind, Option.bind_some]
    exact hreplay hfresh hcf

/-- The replay law holds also when the verifier's forward computation is lifted into the
history game with ambient state and private coins. -/
theorem historyGameRun_replay {σ α : Type} (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (duplexSpongeForwardOracle StmtIn U) α)
    (start : σ × HistoryState StmtIn U δ protocol)
    (z : α × (σ × HistoryState StmtIn U δ protocol))
    (hz : z ∈ support ((simulateQ (gameImpl ambientImpl (historyImpl codec))
      (liftComp (simulateQ forwardSpongeToFull program)
        (unifSpec + (ambient + duplexSpongeOracle StmtIn U)))).run start)) :
    (∃ newer, z.2.2.table = newer ++ start.2.table) ∧
      (z.2.2.table.QueriesFresh → z.2.2.table.CollisionFree →
        simulateQ (spongeTableImpl z.2.2.table) program = some z.1) := by
  rw [run_liftComp_sponge, _root_.support_map] at hz
  obtain ⟨result, hr, rfl⟩ := hz
  exact historyRun_replay codec program start.2 result hr

end Interactive.DuplexSponge.D2SQuery
