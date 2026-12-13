/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.Extractor
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.CollisionHazard
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.HistoryExecution

/-!
# Replaying the simulator on a query log

The simulator's state is a deterministic function of the sponge queries it answered and their
answers. Replaying its bookkeeping (`replaySpongeEntry`) on the logged sponge entries of a run
reproduces the simulator state of that run: one simulator step, under a source that forwards
private coins, ends in the replayed state, and a state projection that every step updates by a
fixed function of the query and its answer is that function folded over the query log.

## Main statements

* `replaySpongeLog_eq_of_mem_support`: in a game whose sponge handler is the simulator,
  replaying the public log of a program from the initial simulator state gives the final simulator
  state.
* `records_of_mem_support` relates the full occurrence log to the sampled table,
  so BackTrack can be justified without treating repeated queries as fresh samples.
* `TraceTransform.lookupOrLookAhead_of_recorded_chain` reads a complete verifier-message
  word from that log without additional randomness.
* `TraceTransform.lookAhead_evalDistEq_of_recorded_chain` samples only the unrecorded suffix
  when the logged chain is incomplete.
* `TraceTransform.lookupOrLookAhead_evalDistEq_history` identifies that sampling law with
  the shared source-word and pending-tail history kernel.
* `TraceTransform.Replay.d2sTrace_run_eq_replay` factors the concrete trace translator into
  chronological actions and their memoized LookAhead interpreter.
* `TraceTransform.d2sTrace_evalDistEq_fillHistories` proves that translating a fixed log has
  the same distribution as completing its recorded words first and reading the resulting cache.
* `TraceTransform.HistoriesCover.of_historyKeysCover` derives the required trace coverage
  from the execution invariant under the existing alignment and collision hypotheses.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

/-! ## Folding a state update over a query log -/

private theorem foldl_log_rel_of_mem_support {κ σ τ α : Type}
    {spec : OracleSpec.{0, 0} κ}
    (impl : QueryImpl spec (StateT σ ProbComp)) (R : τ → σ → Prop)
    (step : τ → Sigma spec → τ)
    (hstep : ∀ q state, ∀ z ∈ support ((impl q).run state),
      ∀ acc, R acc state → R (step acc ⟨q, z.1⟩) z.2)
    (program : OracleComp spec α) (state : σ) (acc : τ) (hacc : R acc state) :
    ∀ z ∈ support ((simulateQ impl program.withQueryLog).run state),
      R (z.1.2.foldl step acc) z.2 := by
  induction program using OracleComp.inductionOn generalizing state acc with
  | pure a =>
    intro z hz
    simp only [withQueryLog_pure, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact hacc
  | query_bind q next ih =>
    intro z hz
    rw [withQueryLog_bind, withQueryLog_query] at hz
    simp only [bind_assoc, simulateQ_bind, simulateQ_map, simulateQ_query,
      OracleQuery.cont_query, OracleQuery.input_query, LawfulFunctor.id_map, StateT.run_bind,
      StateT.run_map, mem_support_bind_iff, _root_.support_map, Set.mem_image] at hz
    obtain ⟨y, hy, w, hw, x, hx, rfl⟩ := hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ih y.1 y.2 (step acc ⟨q, y.1⟩) (hstep q state y hy acc hacc) x hx


/-- If every step of `impl` updates the projection `proj` of its state by `step` applied to the
query and its answer, then every run of a logged program ends in the projection obtained by
folding `step` over its query log. -/
private theorem foldl_log_eq_of_mem_support_withQueryLog {ι σ τ α : Type}
    {spec : OracleSpec.{0, 0} ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (proj : σ → τ)
    (step : τ → ((t : spec.Domain) × spec.Range t) → τ)
    (hstep : ∀ t s, ∀ z ∈ support ((impl t).run s), step (proj s) ⟨t, z.1⟩ = proj z.2)
    (oa : OracleComp spec α) (s : σ) :
    ∀ z ∈ support ((simulateQ impl oa.withQueryLog).run s),
      z.1.2.foldl step (proj s) = proj z.2 := by
  exact foldl_log_rel_of_mem_support impl (fun acc state => acc = proj state) step
    (fun q state z hz acc hacc => by simpa only [hacc] using hstep q state z hz)
    oa s (proj s) rfl

/-! ## The simulator step -/

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] {δ : Nat} {protocol : ProtocolSpec}

private theorem recordedSpongeEntry_of_mem_support {τ : Type} (codec : Codec protocol U)
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (q : (duplexSpongeOracle StmtIn U).Domain) (sim : SimulatorState StmtIn U δ protocol) (t : τ) :
    ∀ z ∈ support ((simulateQ source ((simulatorImpl codec q).run sim)).run t),
      SpongeTable.Recorded sim.table (SpongeTableEntry.ofQuery q z.1.1) z.1.2.table := by
  rcases q with stmt | input | output
  · change ∀ z ∈ support ((simulateQ source ((simulatorHash stmt).run sim)).run t), _
    rw [run_simulatorHash source hcoins]
    rcases h : sim.table.hashLookup stmt with _ | value <;> intro z hz <;> dsimp only at hz
    · rw [_root_.support_map] at hz
      obtain ⟨value, -, rfl⟩ := hz
      exact .hash_fresh h
    · rw [support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact .hash_cached h
  · change ∀ z ∈ support ((simulateQ source ((simulatorForward codec input).run sim)).run t), _
    rw [run_simulatorForward codec source hcoins]
    rcases h : sim.table.forwardLookup input with _ | output
    · rcases hk : freshSqueezeKey codec sim input with _ | key <;> intro z hz <;>
        dsimp only at hz
      · rw [_root_.support_map] at hz
        obtain ⟨output, -, rfl⟩ := hz
        exact .forward_fresh h
      · rw [mem_support_bind_iff] at hz
        obtain ⟨y, -, hz⟩ := hz
        rw [mem_support_bind_iff] at hz
        obtain ⟨capacity, -, hz⟩ := hz
        rw [support_pure, Set.mem_singleton_iff] at hz
        subst z
        exact .forward_fresh h
    · intro z hz
      dsimp only at hz
      rw [support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact .forward_cached h
  · change ∀ z ∈ support ((simulateQ source ((simulatorInverse output).run sim)).run t), _
    rw [run_simulatorInverse source hcoins]
    rcases h : sim.table.inverseLookup output with _ | input <;> intro z hz <;> dsimp only at hz
    · rw [_root_.support_map] at hz
      obtain ⟨input, -, rfl⟩ := hz
      exact .inverse_fresh h
    · rw [support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact .inverse_cached h

/-- Every result of one simulator step, under a source that forwards private coins, has the
replayed state of its answer. -/
private theorem replaySpongeEntry_of_mem_support {τ : Type} (codec : Codec protocol U)
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (q : (duplexSpongeOracle StmtIn U).Domain) (sim : SimulatorState StmtIn U δ protocol) (t : τ) :
    ∀ z ∈ support ((simulateQ source ((simulatorImpl codec q).run sim)).run t),
      replaySpongeEntry codec sim q z.1.1 = z.1.2 := by
  rcases q with stmt | input | output
  · change ∀ z ∈ support ((simulateQ source ((simulatorHash stmt).run sim)).run t), _
    rw [run_simulatorHash source hcoins]
    rcases h : sim.table.hashLookup stmt with _ | value <;> intro z hz <;> dsimp only at hz
    · rw [_root_.support_map] at hz
      obtain ⟨value, -, rfl⟩ := hz
      simp [replaySpongeEntry, h]
    · rw [support_pure, Set.mem_singleton_iff] at hz
      simp [hz, replaySpongeEntry, h]
  · change ∀ z ∈ support ((simulateQ source ((simulatorForward codec input).run sim)).run t), _
    rw [run_simulatorForward codec source hcoins]
    rcases h : sim.table.forwardLookup input with _ | output
    · rcases hk : freshSqueezeKey codec sim input with _ | key <;> intro z hz <;>
        dsimp only at hz
      · rw [_root_.support_map] at hz
        obtain ⟨output, -, rfl⟩ := hz
        simp [replaySpongeEntry, h, hk]
      · rw [mem_support_bind_iff] at hz
        obtain ⟨y, -, hz⟩ := hz
        rw [mem_support_bind_iff] at hz
        obtain ⟨capacity, -, hz⟩ := hz
        rw [support_pure, Set.mem_singleton_iff] at hz
        simp [hz, replaySpongeEntry, h, hk]
    · intro z hz
      dsimp only at hz
      rw [support_pure, Set.mem_singleton_iff] at hz
      simp [hz, replaySpongeEntry, h]
  · change ∀ z ∈ support ((simulateQ source ((simulatorInverse output).run sim)).run t), _
    rw [run_simulatorInverse source hcoins]
    rcases h : sim.table.inverseLookup output with _ | input <;> intro z hz <;> dsimp only at hz
    · rw [_root_.support_map] at hz
      obtain ⟨input, -, rfl⟩ := hz
      simp [replaySpongeEntry, h]
    · rw [support_pure, Set.mem_singleton_iff] at hz
      simp [hz, replaySpongeEntry, h]

/-! ## Whole runs -/

variable {ι : Type} {ambient : OracleSpec ι}

/-- Replay one entry of a full log of the game interface: private coins and world entries leave
the simulator state unchanged. -/
noncomputable def replayGameEntry (codec : Codec protocol U)
    (sim : SimulatorState StmtIn U δ protocol) :
    ((t : (unifSpec + (ambient + duplexSpongeOracle StmtIn U)).Domain) ×
      (unifSpec + (ambient + duplexSpongeOracle StmtIn U)).Range t) →
        SimulatorState StmtIn U δ protocol
  | ⟨.inl _, _⟩ => sim
  | ⟨.inr q, answer⟩ => replayLogEntry codec sim ⟨q, answer⟩

omit [∀ n, SampleableType (Vector U n)] in
/-- Folding the game replay over a full log is replaying its public log. -/
private theorem foldl_replayGameEntry (codec : Codec protocol U)
    (log : QueryLog (unifSpec + (ambient + duplexSpongeOracle StmtIn U)))
    (sim : SimulatorState StmtIn U δ protocol) :
    log.foldl (replayGameEntry codec) sim = replaySpongeLog codec sim log.publicQueries := by
  induction log generalizing sim with
  | nil => rfl
  | cons entry log ih =>
    rcases entry with ⟨n | q, answer⟩
    · exact ih sim
    · exact ih _

/-- In a game whose sponge handler is the simulator with a source that forwards private coins,
replaying the public log of a run from the initial simulator state gives the final simulator
state. -/
theorem replaySpongeLog_eq_of_mem_support {σ τ α : Type} (codec : Codec protocol U)
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (oa : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (s : σ × (SimulatorState StmtIn U δ protocol × τ)) :
    ∀ z ∈ support ((simulateQ (gameImpl ambientImpl (simulatorWith codec source))
        oa.withQueryLog).run s),
      replaySpongeLog codec s.2.1 z.1.2.publicQueries = z.2.2.1 := by
  intro z hz
  rw [← foldl_replayGameEntry]
  refine foldl_log_eq_of_mem_support_withQueryLog _ (fun s => s.2.1)
    (replayGameEntry codec) ?_ oa s z hz
  rintro (n | q | q) s y hy
  · simp only [gameImpl, StateT.run_lift, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hy
    obtain ⟨_, _, rfl⟩ := hy
    rfl
  · simp only [gameImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hy
    obtain ⟨_, _, rfl⟩ := hy
    rfl
  · simp only [gameImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    rw [run_simulatorWith, _root_.support_map] at hw
    obtain ⟨r, hr, rfl⟩ := hw
    exact replaySpongeEntry_of_mem_support codec source hcoins q s.2.1 s.2.2 r hr

/-- Append a public sponge occurrence, ignoring private coins and ambient queries.
The occurrence table stores the newest entry first. -/
def appendGameOccurrence (table : SpongeTable StmtIn U) :
    Sigma (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) → SpongeTable StmtIn U
  | ⟨.inr (.inr q), answer⟩ => SpongeTableEntry.ofQuery q answer :: table
  | _ => table

omit [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] in
/-- Folding the logged queries produces the same occurrence table as D2STrace's public-log
projection. The caller tag does not affect the scan table. -/
theorem foldl_appendGameOccurrence (log : QueryLog
    (unifSpec + (ambient + duplexSpongeOracle StmtIn U))) (tag : Bool)
    (occurrences : SpongeTable StmtIn U) :
    log.foldl appendGameOccurrence occurrences =
      TraceTransform.occurrenceTable (log.publicQueries.map (tag, ·)) ++ occurrences := by
  induction log generalizing occurrences with
  | nil => rfl
  | cons entry log ih =>
    rcases entry with ⟨coin | ambientQuery | spongeQuery, answer⟩
    · simpa [appendGameOccurrence, TraceTransform.occurrenceTable,
        QueryLog.publicQueries, QueryLog.snd] using ih occurrences
    · simpa [appendGameOccurrence, TraceTransform.occurrenceTable,
        QueryLog.publicQueries, QueryLog.snd] using ih occurrences
    · simpa [appendGameOccurrence, TraceTransform.occurrenceTable,
        QueryLog.publicQueries, QueryLog.snd, List.reverse_cons, List.append_assoc]
        using ih (SpongeTableEntry.ofQuery spongeQuery answer :: occurrences)


/-- A logged simulator run preserves the relation between all public occurrences and its
sampled-answer table. Repeated queries remain in the log and do not resample the table. -/
theorem records_of_mem_support {σ τ α : Type} (codec : Codec protocol U)
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (state : σ × (SimulatorState StmtIn U δ protocol × τ))
    (occurrences : SpongeTable StmtIn U) (hocc : SpongeTable.Records occurrences state.2.1.table) :
    ∀ z ∈ support ((simulateQ (gameImpl ambientImpl (simulatorWith codec source))
        program.withQueryLog).run state),
      SpongeTable.Records (z.1.2.foldl appendGameOccurrence occurrences) z.2.2.1.table := by
  refine foldl_log_rel_of_mem_support _
    (fun log s => SpongeTable.Records log s.2.1.table) appendGameOccurrence ?_
    program state occurrences hocc
  rintro (coin | ambientQuery | spongeQuery) state z hz log hlog
  · simp only [gameImpl, StateT.run_lift, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hlog
  · simp only [gameImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hlog
  · simp only [gameImpl, StateT.run_mk, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [run_simulatorWith, _root_.support_map] at hw
    obtain ⟨r, hr, rfl⟩ := hw
    exact .cons hlog (recordedSpongeEntry_of_mem_support codec source hcoins
      spongeQuery state.2.1 state.2.2 r hr)

/-- Starting with an empty sampled table, the public log passed to D2STrace records the
final simulator table, including every repeated query occurrence. -/
theorem occurrenceTable_records_of_mem_support {σ τ α : Type} (codec : Codec protocol U)
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (ambientState : σ) (sourceState : τ) (tag : Bool) :
    ∀ z ∈ support ((simulateQ (gameImpl ambientImpl (simulatorWith codec source))
        program.withQueryLog).run (ambientState, ({}, sourceState))),
      SpongeTable.Records
        (TraceTransform.occurrenceTable (z.1.2.publicQueries.map (tag, ·))) z.2.2.1.table := by
  intro z hz
  have h := records_of_mem_support codec ambientImpl source hcoins program
    (ambientState, ({}, sourceState)) [] .nil z hz
  simpa only [foldl_appendGameOccurrence (tag := tag), List.append_nil] using h

end Interactive.DuplexSponge

/-! ## Reading recorded verifier-message words -/

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open DuplexSpongeFS DSTraceStorage

variable {ι StmtIn U Tag : Type} {ambient : OracleSpec ι}
  [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]

namespace TraceTransform

/-- Every sampled forward edge has a forward occurrence in the public log. -/
theorem forward_mem_of_sampled {occurrences table : SpongeTable StmtIn U}
    (h : SpongeTable.Records occurrences table)
    {input output : CanonicalSpongeState U} (hfwd : .forward input output ∈ table) :
    .forward input output ∈ occurrences := by
  obtain ⟨pre, suffix, hlog, _⟩ := (h.forwardFirst input output).mpr hfwd
  apply (SpongeTable.forward_mem_toQueryLog occurrences input output).mp
  rw [hlog]
  exact List.mem_append_right _ (List.mem_cons_self ..)

/-- The forward occurrence index contains precisely the recorded forward pairs. -/
theorem mem_forwardTable_entries
    (log : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U))
    (input output : CanonicalSpongeState U) :
    (input, output) ∈ TraceTableOps.entries
      (ListBacked.DefaultTraceDelta.ofQueryLog (forwardTable log).toQueryLog).p ↔
      .forward input output ∈ occurrenceTable log := by
  have h := (TraceNabla.mem_entries_ofQueryLog
    (T_H := ListBacked.ListTraceTable StmtIn (Vector U (SpongeSize.C U)))
    (T_P := ListBacked.ListTraceTable (CanonicalSpongeState U) (CanonicalSpongeState U))
    (forwardTable log).toQueryLog).2 input output
  refine h.trans ?_
  rw [SpongeTable.forward_mem_toQueryLog, SpongeTable.inverse_mem_toQueryLog]
  simp only [forwardTable, List.mem_filter]
  simp

/-- The forward-only occurrence index returns a sampled forward edge. Repeated queries
do not create conflicting successors. An inverse-first edge cannot be an honest forward step. -/
theorem forwardTable_inlu {log : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U)}
    {table : SpongeTable StmtIn U} (hrecords : SpongeTable.Records (occurrenceTable log) table)
    (hcf : table.CollisionFree) {input output : CanonicalSpongeState U}
    (hfwd : .forward input output ∈ table) :
    TraceTableOps.inlu
      (ListBacked.DefaultTraceDelta.ofQueryLog (forwardTable log).toQueryLog).p input =
      some output := by
  let index := ListBacked.DefaultTraceDelta.ofQueryLog (forwardTable log).toQueryLog
  have hentries := mem_forwardTable_entries log
  rw [LawfulTraceTable.inlu_eq_some]
  rw [← TraceTableOps.mem_entries_iff_mem_toMultiSet]
  refine ⟨(hentries input output).mpr (forward_mem_of_sampled hrecords hfwd), ?_⟩
  intro other hother
  rw [← TraceTableOps.mem_entries_iff_mem_toMultiSet] at hother
  have hocc := (hentries input other).mp hother
  have hpair : (input, other) ∈ (occurrenceTable log).filterMap SpongeTableEntry.edge? :=
    List.mem_filterMap.mpr ⟨.forward input other, hocc, rfl⟩
  have hlookup := SpongeTable.forwardLookup_of_edge_mem hrecords.queriesFresh hcf
    ((hrecords.pair_mem input other).mp hpair)
  have hwanted := SpongeTable.forwardLookup_of_mem hrecords.queriesFresh hcf hfwd
  exact Option.some.inj (hlookup.symm.trans hwanted)

/-- LookAhead returns a complete recorded squeeze word without drawing fresh coins. -/
theorem lookAhead_of_recorded_chain
    {log : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U)}
    {table : SpongeTable StmtIn U} (hrecords : SpongeTable.Records (occurrenceTable log) table)
    (hcf : table.CollisionFree) (input : CanonicalSpongeState U)
    (outputs : List (CanonicalSpongeState U)) (length : Nat) (hne : outputs ≠ [])
    (hchain : (input :: outputs).IsChain (fun a b => .forward a b ∈ table))
    (hlen : outputs.length = Lookahead.numBlocks (U := U) length)
    (word : Vector U length)
    (hword : word.toList =
      ((outputs.map CanonicalSpongeState.rateSegment).flatMap Vector.toList).take length) :
    Lookahead.lookAhead
      (ListBacked.DefaultTraceDelta.ofQueryLog (forwardTable log).toQueryLog).p input length =
      pure (.some word) := by
  apply Lookahead.lookAhead_of_complete_chain _ input outputs length hne _ hlen word hword
  exact hchain.imp (fun _ _ hfwd =>
    ⟨forwardTable_inlu hrecords hcf hfwd, hcf.forward_cap_ne hfwd⟩)

/-- A complete recorded squeeze fills a missing trace-translation memo entry with its exact word. -/
theorem lookupOrLookAhead_of_recorded_chain {δ : Nat} {protocol : ProtocolSpec}
    [DecidableEq (ChallengeNode plainRoles protocol)]
    (codec : Codec protocol U)
    {log : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U)}
    {table : SpongeTable StmtIn U} (hrecords : SpongeTable.Records (occurrenceTable log) table)
    (hcf : table.CollisionFree) (input : CanonicalSpongeState U)
    (key : StmtIn × Vector U δ × ChallengeNode
      plainRoles protocol)
    (memo : Memo StmtIn U δ codec) (hcache : memo.dlookup key = none)
    (outputs : List (CanonicalSpongeState U)) (hne : outputs ≠ [])
    (hchain : (input :: outputs).IsChain (fun a b => .forward a b ∈ table))
    (hlen : outputs.length = Lookahead.numBlocks (U := U) (codec.challengeSize key.2.2))
    (word : Vector U (codec.challengeSize key.2.2))
    (hword : word.toList =
      ((outputs.map CanonicalSpongeState.rateSegment).flatMap Vector.toList).take
        (codec.challengeSize key.2.2)) :
    lookupOrLookAhead codec (forwardTable log) input key memo =
      pure (word, memo ++ [⟨key, word⟩]) := by
  have hlook := lookAhead_of_recorded_chain hrecords hcf input outputs _ hne hchain hlen word hword
  simp [lookupOrLookAhead, hcache, hlook]

/-- Without a sampled successor, the forward occurrence index has no successor either. -/
theorem forwardTable_successorCandidates_eq_nil
    {log : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U)}
    {table : SpongeTable StmtIn U} (hrecords : SpongeTable.Records (occurrenceTable log) table)
    (hcf : table.CollisionFree) (input : CanonicalSpongeState U)
    (hnone : table.forwardLookup input = none) :
    Lookahead.successorCandidates
      (ListBacked.DefaultTraceDelta.ofQueryLog (forwardTable log).toQueryLog).p input = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro output hmem
  rw [Lookahead.mem_successorCandidates_iff_mem_entries, mem_forwardTable_entries] at hmem
  have hpair : (input, output) ∈ (occurrenceTable log).filterMap SpongeTableEntry.edge? :=
    List.mem_filterMap.mpr ⟨.forward input output, hmem, rfl⟩
  have hlookup := SpongeTable.forwardLookup_of_edge_mem hrecords.queriesFresh hcf
    ((hrecords.pair_mem input output).mp hpair)
  rw [hnone] at hlookup
  cases hlookup

/-- On a partially recorded squeeze chain, LookAhead keeps the recorded rates and draws
independent uniform rate blocks for the unrecorded suffix. -/
theorem lookAhead_evalDistEq_of_recorded_chain [SampleableType U]
    {log : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U)}
    {table : SpongeTable StmtIn U} (hrecords : SpongeTable.Records (occurrenceTable log) table)
    (hcf : table.CollisionFree) (input : CanonicalSpongeState U)
    (outputs : List (CanonicalSpongeState U)) (length : Nat) (hne : outputs ≠ [])
    (hchain : (input :: outputs).IsChain (fun a b => .forward a b ∈ table))
    (hlen : outputs.length ≤ Lookahead.numBlocks (U := U) length)
    (hstop : outputs.length < Lookahead.numBlocks (U := U) length →
      ∀ last, outputs.getLast? = some last → table.forwardLookup last = none) :
    simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
      (Lookahead.lookAhead
        (ListBacked.DefaultTraceDelta.ofQueryLog (forwardTable log).toQueryLog).p input length) =ᵈ
      (do
        let fresh ← $ᵗ (List.Vector (Vector U (SpongeSize.R U))
          (Lookahead.numBlocks (U := U) length - outputs.length))
        pure (ExperimentOutput.some (Vector.ofFn fun i : Fin length =>
          ((outputs.map CanonicalSpongeState.rateSegment ++ fresh.1).flatMap
            Vector.toList).getD i.val 0))) := by
  apply Lookahead.lookAhead_evalDistEq_of_chain _ input outputs length hne hlen
  · exact hchain.imp fun _ _ hfwd =>
      ⟨forwardTable_inlu hrecords hcf hfwd, hcf.forward_cap_ne hfwd⟩
  · intro hlt last hlast
    exact forwardTable_successorCandidates_eq_nil hrecords hcf last (hstop hlt last hlast)

/-- A missing memo entry is filled by the recorded rate prefix and a uniform suffix.
The returned word and the word inserted into the memo are the same sample. -/
theorem lookupOrLookAhead_evalDistEq_of_recorded_chain [SampleableType U]
    {δ : Nat} {protocol : ProtocolSpec}
    [DecidableEq (ChallengeNode plainRoles protocol)]
    (codec : Codec protocol U)
    {log : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U)}
    {table : SpongeTable StmtIn U} (hrecords : SpongeTable.Records (occurrenceTable log) table)
    (hcf : table.CollisionFree) (input : CanonicalSpongeState U)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (memo : Memo StmtIn U δ codec) (hcache : memo.dlookup key = none)
    (outputs : List (CanonicalSpongeState U)) (hne : outputs ≠ [])
    (hchain : (input :: outputs).IsChain (fun a b => .forward a b ∈ table))
    (hlen : outputs.length ≤ Lookahead.numBlocks (U := U) (codec.challengeSize key.2.2))
    (hstop : outputs.length < Lookahead.numBlocks (U := U) (codec.challengeSize key.2.2) →
      ∀ last, outputs.getLast? = some last → table.forwardLookup last = none) :
    simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
      (lookupOrLookAhead codec (forwardTable log) input key memo).run =ᵈ
      (do
        let fresh ← $ᵗ (List.Vector (Vector U (SpongeSize.R U))
          (Lookahead.numBlocks (U := U) (codec.challengeSize key.2.2) - outputs.length))
        let word := Vector.ofFn fun i : Fin (codec.challengeSize key.2.2) =>
          ((outputs.map CanonicalSpongeState.rateSegment ++ fresh.1).flatMap
            Vector.toList).getD i.val 0
        pure (some (word, (List.concat memo ⟨key, word⟩)))) := by
  have hlook := lookAhead_evalDistEq_of_recorded_chain hrecords hcf input outputs
    (codec.challengeSize key.2.2) hne hchain hlen hstop
  have h := hlook.bind_left fun result =>
    simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
      ((match result with
        | .err | .noResult => failure
        | .some word => pure (word, List.concat memo ⟨key, word⟩)) :
        OptionT (OracleComp (Unit →ₒ U))
          (Vector U (codec.challengeSize key.2.2) × Memo StmtIn U δ codec)).run
  convert h using 1
  · simp [lookupOrLookAhead, hcache, simulateQ_bind, List.concat_eq_append]
    congr 1
  · simp [simulateQ_pure]

variable {δ : Nat} {protocol : ProtocolSpec} [SampleableType U]
  [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles protocol)]

/-- LookAhead completes a recorded word with the same distribution as the history kernel.
The sampled word is retained in the trace memo; repeated occurrences therefore share it. -/
theorem lookupOrLookAhead_evalDistEq_history (codec : Codec protocol U)
    {log : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U)}
    {table : SpongeTable StmtIn U} (hr : SpongeTable.Records (occurrenceTable log) table)
    (hcf : table.CollisionFree) (history : D2SQuery.SqueezeHistory StmtIn U δ protocol)
    (hv : history.Valid codec table) (memo : Memo StmtIn U δ codec)
    (hcache : memo.dlookup history.key = none) :
    simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
      (lookupOrLookAhead codec (forwardTable log) history.start history.key memo).run =ᵈ
      (fun result => some (result.1, memo ++ [⟨history.key, result.1⟩])) <$>
        history.fill codec := by
  have hlength : history.outputs.length ≤
      Lookahead.numBlocks (U := U) (codec.challengeSize history.key.2.2) := by
    have h := hv.length
    omega
  have hremaining : Lookahead.numBlocks (U := U) (codec.challengeSize history.key.2.2) -
      history.outputs.length = history.remaining := by
    have h := hv.length
    omega
  have hstop : history.outputs.length <
      Lookahead.numBlocks (U := U) (codec.challengeSize history.key.2.2) →
      ∀ last, history.outputs.getLast? = some last → table.forwardLookup last = none := by
    intro hlt last hlast
    have hpos : 0 < history.remaining := by have h := hv.length; omega
    have hfrontier : history.frontier = last := by
      simp [D2SQuery.SqueezeHistory.frontier, List.getLastD_eq_getLast?, hlast]
    simpa only [hfrontier] using hv.fresh hpos
  have h := lookupOrLookAhead_evalDistEq_of_recorded_chain codec hr hcf history.start
    history.key memo hcache history.outputs hv.nonempty hv.chain hlength hstop
  refine h.trans ?_
  simp only [D2SQuery.SqueezeHistory.fill, ProverTransform.RateOnlyTail.complete,
    _root_.map_bind, LawfulApplicative.map_pure, bind_assoc, LawfulMonad.pure_bind]
  rw [hremaining]
  refine EvalDistEq.bind_congr ?_ fun fresh => ?_
  · let : MeasurableSpace (List.Vector (Vector U (SpongeSize.R U)) history.remaining) := ⊤
    exact EvalDistEq.of_evalDist_eq (SampleableType.evalDist_uniformSample_inst_irrel _ _)
  · simp only [List.concat_eq_append]
    exact EvalDistEq.rfl

section CacheView

variable (codec : Codec protocol U)

omit [SampleableType U] [∀ n, SampleableType (Vector U n)] in
section

/-- The decoded word cache represented by the trace translator's memo. This is a proof view
of the memo; it performs no additional oracle query or sampling. -/
def memoWordCache (memo : Memo StmtIn U δ codec) :
    (challengeWordSpec StmtIn U δ codec).QueryCache :=
  QueryCache.ofFn fun key => (memo.dlookup key).map fun word => (codec.decode key.2.2 word, word)

omit [SpongeSize U] [SpongeUnit U] in
/-- The empty trace memo represents the empty word cache. -/
theorem memoWordCache_nil : memoWordCache (StmtIn := StmtIn) (δ := δ) codec [] = ∅ := rfl

omit [SpongeSize U] [SpongeUnit U] in
/-- Appending the first word at a key has precisely the effect of caching that decoded word. -/
theorem memoWordCache_append (memo : Memo StmtIn U δ codec)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (word : Vector U (codec.challengeSize key.2.2)) (hkey : memo.dlookup key = none) :
    memoWordCache codec (memo ++ [⟨key, word⟩]) =
      (memoWordCache codec memo).cacheQuery key (codec.decode key.2.2 word, word) := by
  apply QueryCache.ext
  intro q
  by_cases hq : q = key
  · subst q
    have hc := QueryCache.cacheQuery_self (memoWordCache codec memo) key
      (show (challengeWordSpec StmtIn U δ codec).Range key from (codec.decode key.2.2 word, word))
    refine Eq.trans ?_ hc.symm
    simp [memoWordCache, List.dlookup_append, hkey]
    rfl
  · have hc := QueryCache.cacheQuery_of_ne (memoWordCache codec memo)
      (show (challengeWordSpec StmtIn U δ codec).Range key from
        (codec.decode key.2.2 word, word)) hq
    refine Eq.trans ?_ hc.symm
    have hn : List.dlookup q ([⟨key, word⟩] : Memo StmtIn U δ codec) = none :=
      List.dlookup_cons_ne [] (⟨key, word⟩ : (k : StmtIn × Vector U δ ×
        ChallengeNode plainRoles protocol) × Vector U (codec.challengeSize k.2.2)) hq
    simp [memoWordCache, List.dlookup_append, hn]

/-- Reading the trace from already completed words retains the same tags and repeated keys.
This deterministic view is used only to state the joint law of D2STrace and the source cache. -/
def traceFromCache (occurrences : SpongeTable StmtIn U)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U) →
      Option (TaggedLog Tag (ambient + targetSpec StmtIn U δ protocol))
  | [] => some []
  | (tag, entry) :: rest =>
    match entry with
    | ⟨.inl q, answer⟩ =>
      ((tag, ⟨.inl q, answer⟩) :: ·) <$> traceFromCache occurrences cache rest
    | ⟨.inr (.inr (.inl input)), _⟩ =>
      match backtrackSqueezeKey codec occurrences input with
      | .err => none
      | .noResult => traceFromCache occurrences cache rest
      | .some key =>
        if key.block ≠ 0 then traceFromCache occurrences cache rest else do
          let reply ← cache (key.stmt, key.salt, key.node)
          pure ((tag, ⟨.inr (key.stmt, key.salt, key.node), reply.1⟩) ::
            (← traceFromCache occurrences cache rest))
    | _ => traceFromCache occurrences cache rest


/-- The memo contains the words at every first-block boundary in the remaining tagged log. -/
def MemoCovers (occurrences : SpongeTable StmtIn U)
    (remaining : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U))
    (memo : Memo StmtIn U δ codec) : Prop :=
  ∀ entry ∈ remaining, match entry.2 with
    | ⟨.inr (.inr (.inl input)), _⟩ =>
      ∀ key, backtrackSqueezeKey codec occurrences input = .some key → key.block = 0 →
        ∃ word, memo.dlookup (key.stmt, key.salt, key.node) = some word
    | _ => True

/-- With every recovered word already memoized, the concrete trace scan makes no sampling
query and returns exactly the fixed-cache view, preserving tags and repeated entries. -/
theorem d2sTrace_go_of_memoCovers
    (occurrences table : SpongeTable StmtIn U)
    (remaining : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U))
    (memo : Memo StmtIn U δ codec) (hcover : MemoCovers codec occurrences remaining memo) :
    (d2sTrace.go codec occurrences table remaining memo).run =
      pure (traceFromCache codec occurrences (memoWordCache codec memo) remaining) := by
  induction remaining with
  | nil => rfl
  | cons entry rest ih =>
    have htail : MemoCovers codec occurrences rest memo :=
      fun e he => hcover e (List.mem_cons_of_mem _ he)
    have hrest := ih htail
    have hhead := hcover entry List.mem_cons_self
    rcases entry with ⟨tag, ⟨q | stmt | input | output, answer⟩⟩
    · simp [d2sTrace.go, traceFromCache, hrest]
    · exact hrest
    · cases hkey : backtrackSqueezeKey (δ := δ) codec occurrences input with
      | err => simp [d2sTrace.go, traceFromCache, hkey]
      | noResult => simpa [d2sTrace.go, traceFromCache, hkey] using hrest
      | some key =>
        by_cases hb : key.block = 0
        · obtain ⟨word, hw⟩ := hhead key hkey hb
          simp only [d2sTrace.go, hkey, hb, ne_eq, not_true_eq_false, ↓reduceIte,
            lookupOrLookAhead_of_cached codec table input
              (key.stmt, key.salt, key.node) memo word hw,
            LawfulMonad.bind_pure_comp, LawfulMonad.pure_bind, OptionT.run_map, hrest,
            memoWordCache, LawfulApplicative.map_pure, traceFromCache,
            QueryCache.ofFn_apply, hw, Option.pure_def, Option.bind_eq_bind, FreeM.pure_inj]
          exact Option.map_eq_bind
        · simpa [d2sTrace.go, traceFromCache, hkey, hb] using hrest
    · exact hrest

end
end CacheView

/-! ## Interpreting the concrete trace replay -/

namespace Replay

variable (codec : Codec protocol U)

omit [SampleableType U] [∀ n, SampleableType (Vector U n)] in
section

/-- A trace replay action either aborts or reads the word at a concrete recovered input and key. -/
def ActionSpec : OracleSpec
    (Unit ⊕ (CanonicalSpongeState U × StmtIn × Vector U δ × ChallengeNode plainRoles protocol))
  | .inl _ => PUnit
  | .inr request => Vector U (codec.challengeSize request.2.2.2)

/-- BackTrack chooses the replay action before the word memo is consulted. -/
def eventProgram (occurrences : SpongeTable StmtIn U)
    (entry : Tag × Sigma (ambient + duplexSpongeOracle StmtIn U)) :
    OracleComp (ActionSpec (StmtIn := StmtIn) (δ := δ) codec)
      (TaggedLog Tag (ambient + targetSpec StmtIn U δ protocol)) :=
  match entry with
  | (tag, ⟨.inl q, answer⟩) => pure [(tag, ⟨.inl q, answer⟩)]
  | (tag, ⟨.inr (.inr (.inl input)), _⟩) =>
    match backtrackSqueezeKey codec occurrences input with
    | .err => do
      let _ ← query (spec := ActionSpec (StmtIn := StmtIn) (δ := δ) codec) (.inl ())
      pure []
    | .noResult => pure []
    | .some key =>
      if key.block ≠ 0 then pure [] else do
        let word ← query (spec := ActionSpec (StmtIn := StmtIn) (δ := δ) codec)
          (.inr (input, key.stmt, key.salt, key.node))
        pure [(tag, ⟨.inr (key.stmt, key.salt, key.node), codec.decode key.node word⟩)]
  | _ => pure []

/-- Chronological replay, retaining aborts, ambient entries, tags and repeated word requests. -/
def program (occurrences : SpongeTable StmtIn U) :
    TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U) →
    OracleComp (ActionSpec (StmtIn := StmtIn) (δ := δ) codec)
      (TaggedLog Tag (ambient + targetSpec StmtIn U δ protocol))
  | [] => pure []
  | entry :: rest => do
    let head ← eventProgram codec occurrences entry
    let tail ← program occurrences rest
    pure (head ++ tail)

/-- Interpret the replay actions by the actual memoized LookAhead algorithm. -/
def memoImpl (table : SpongeTable StmtIn U) :
    QueryImpl (ActionSpec (StmtIn := StmtIn) (δ := δ) codec)
      (StateT (Memo StmtIn U δ codec) (OptionT (OracleComp (Unit →ₒ U)))) :=
  ⟨fun
    | .inl _ => failure
    | .inr request => StateT.mk fun memo =>
      lookupOrLookAhead codec table request.1 request.2 memo⟩

/-- The action interpreter is exactly D2STrace's chronological scan. This equality retains
semantic abort and uses the concrete memo lookup and LookAhead implementation. -/
theorem program_eq_d2sTrace_go
    (occurrences table : SpongeTable StmtIn U)
    (remaining : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U))
    (memo : Memo StmtIn U δ codec) :
    Prod.fst <$> (simulateQ (memoImpl codec table) (program codec occurrences remaining)).run memo =
      d2sTrace.go codec occurrences table remaining memo := by
  induction remaining generalizing memo with
  | nil => simp [program, d2sTrace.go]
  | cons entry rest ih =>
    rcases entry with ⟨tag, ⟨q | stmt | input | output, answer⟩⟩
    · simp only [program, eventProgram, simulateQ_bind, simulateQ_pure, StateT.run_bind,
        StateT.run_pure, LawfulMonad.pure_bind, d2sTrace.go, map_eq_pure_bind, bind_assoc]
      rw [← ih memo]
      simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind, List.singleton_append]
    · simp [program, eventProgram, d2sTrace.go, ih]
    · cases hk : backtrackSqueezeKey (δ := δ) codec occurrences input with
      | err => simp [program, eventProgram, hk, memoImpl, d2sTrace.go]
      | noResult => simp [program, eventProgram, hk, d2sTrace.go, ih]
      | some key =>
        by_cases hb : key.block = 0
        · simp only [program, eventProgram, hk, hb, ne_eq, not_true_eq_false, ite_false,
            simulateQ_bind, simulateQ_pure, simulateQ_HasQuery_query, StateT.run_bind,
            StateT.run_pure, memoImpl,
            map_eq_pure_bind, bind_assoc,
            LawfulMonad.pure_bind, d2sTrace.go]
          congr 1
          funext pair
          rw [← ih pair.2]
          simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind, List.singleton_append]
          rfl
        · simp [program, eventProgram, hk, hb, d2sTrace.go, ih]
    · simp [program, eventProgram, d2sTrace.go, ih]

end

/-- Interpret the private unit sampler inside one replay action. -/
def nativeMemoImpl (table : SpongeTable StmtIn U) :
    QueryImpl (ActionSpec (StmtIn := StmtIn) (δ := δ) codec)
      (StateT (Memo StmtIn U δ codec) (OptionT ProbComp)) :=
  ⟨fun q => StateT.mk fun memo => OptionT.mk
    (simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
      (((memoImpl codec table q).run memo).run))⟩

omit [∀ n, SampleableType (Vector U n)] in
/-- Private-coin interpretation commutes with the full stateful replay, including failure. -/
theorem native_memo_run (table : SpongeTable StmtIn U) {α : Type}
    (P : OracleComp (ActionSpec (StmtIn := StmtIn) (δ := δ) codec) α)
    (memo : Memo StmtIn U δ codec) :
    (((simulateQ (nativeMemoImpl codec table) P).run memo).run) =
      simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
        (((simulateQ (memoImpl codec table) P).run memo).run) := by
  induction P using OracleComp.inductionOn generalizing memo with
  | pure a => simp
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, OptionT.run_bind,
      Option.elimM, nativeMemoImpl, StateT.run_mk, OptionT.run_mk]
    refine bind_congr fun result => ?_
    cases result with
    | none => simp
    | some pair =>
      simp only [Option.elim_some]
      exact ih pair.1 pair.2

omit [∀ n, SampleableType (Vector U n)] in
/-- Running D2STrace is running the concrete replay interpreter and discarding its final memo.
The retained output still includes every emitted tag and repeated verifier-message query. -/
theorem d2sTrace_run_eq_replay
    (log : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U)) :
    simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp) (d2sTrace (δ := δ) codec log).run =
      Option.map Prod.fst <$>
        (((simulateQ (nativeMemoImpl codec (forwardTable log))
          (program codec (occurrenceTable log) log)).run []).run) := by
  rw [native_memo_run, ← simulateQ_map, ← OptionT.run_map,
    program_eq_d2sTrace_go]
  rfl

end Replay

end TraceTransform
end Interactive.DuplexSponge

/-! ## Completing recorded verifier-message histories -/

namespace Interactive.DuplexSponge.TraceTransform
open OracleComp OracleSpec Interaction PFunctor FreeM
open DuplexSpongeFS DSTraceStorage D2SQuery
variable {ι StmtIn U Tag : Type} {ambient : OracleSpec ι}
  [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  {δ : Nat} {protocol : ProtocolSpec}
  (codec : Codec protocol U) [DecidableEq (ChallengeNode plainRoles protocol)]

private theorem union_insert {κ : Type} {spec : OracleSpec κ} [DecidableEq κ]
    (first second : spec.QueryCache) (key : κ) (reply : spec.Range key)
    (hkey : first key = none) :
    (first.cacheQuery key reply).union second = first.union (second.cacheQuery key reply) := by
  ext q
  by_cases h : q = key
  · subst q
    simp [hkey]
  · simp [QueryCache.cacheQuery_of_ne _ _ h]

private theorem inserted_union_apply {κ : Type} {spec : OracleSpec κ} [DecidableEq κ]
    (cache other : spec.QueryCache) (key : κ) (reply : spec.Range key) :
    (cache.cacheQuery key reply).union other key = some reply := by
  rw [QueryCache.union_apply, QueryCache.cacheQuery_self]
  rfl

omit [SpongeSize U] [SpongeUnit U] in
/-- Moving a newly completed word into the memo preserves the combined word cache. -/
theorem memoWordCache_append_union (memo : Memo StmtIn U δ codec)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (word : Vector U (codec.challengeSize key.2.2)) (hkey : memo.dlookup key = none) :
    (memoWordCache codec (memo ++ [⟨key, word⟩])).union cache =
      (memoWordCache codec memo).union
        (cache.cacheQuery key (codec.decode key.2.2 word, word)) := by
  rw [memoWordCache_append codec memo key word hkey]
  apply union_insert
  change (memo.dlookup key).map _ = none
  rw [hkey]
  rfl

/-- Every first-block query either already has a memoized word or has its recorded history. -/
def HistoriesCover (occurrences : SpongeTable StmtIn U)
    (remaining : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U))
    (memo : Memo StmtIn U δ codec) (histories : List (SqueezeHistory StmtIn U δ protocol)) : Prop :=
  ∀ entry ∈ remaining, match entry.2 with
    | ⟨.inr (.inr (.inl input)), _⟩ =>
      ∀ key, backtrackSqueezeKey codec occurrences input = .some key → key.block = 0 →
        (∃ word, memo.dlookup (key.stmt, key.salt, key.node) = some word) ∨
        ∃ history ∈ histories, history.key = (key.stmt, key.salt, key.node) ∧ history.start = input
    | _ => True

/-- After reading a word, its memo entry replaces the corresponding completion history. -/
theorem HistoriesCover.memoize
    (occurrences : SpongeTable StmtIn U)
    (remaining : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U))
    (memo : Memo StmtIn U δ codec) (pre post : List (SqueezeHistory StmtIn U δ protocol))
    (history : SqueezeHistory StmtIn U δ protocol)
    (word : Vector U (codec.challengeSize history.key.2.2))
    (hcache : memo.dlookup history.key = none)
    (hcover : HistoriesCover codec occurrences remaining memo (pre ++ history :: post)) :
    HistoriesCover codec occurrences remaining (memo ++ [⟨history.key, word⟩]) (pre ++ post) := by
  intro entry he
  have h := hcover entry he
  rcases entry with ⟨tag, ⟨q | stmt | input | output, answer⟩⟩
  · trivial
  · trivial
  · intro key hk hb
    rcases h key hk hb with ⟨cached, hc⟩ | ⟨other, hm, heq, hstart⟩
    · exact Or.inl ⟨cached, by simp [List.dlookup_append, hc]⟩
    · by_cases hs : other = history
      · subst other
        left
        rw [← heq]
        exact ⟨word, by simp [List.dlookup_append, hcache]⟩
      · right
        exact ⟨other, by simpa [List.mem_append, List.mem_cons, hs] using hm, heq, hstart⟩
  · trivial

variable [SampleableType U]
  [∀ n, SampleableType (Vector U n)]

/-- The trace translator samples each recorded word only on its first occurrence. Its entire
output has the same law as completing all histories first and reading the fixed cache. -/
theorem d2sTrace_go_evalDistEq_fillHistories
    {log : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U)}
    {table : SpongeTable StmtIn U} (hr : SpongeTable.Records (occurrenceTable log) table)
    (hcf : table.CollisionFree)
    (remaining : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U))
    (memo : Memo StmtIn U δ codec) (histories : List (SqueezeHistory StmtIn U δ protocol))
    (hvalid : ∀ history ∈ histories, history.Valid codec table)
    (hkeys : (histories.map SqueezeHistory.key).Nodup)
    (hcover : HistoriesCover codec (occurrenceTable log) remaining memo histories) :
    simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
      (d2sTrace.go codec (occurrenceTable log) (forwardTable log) remaining memo).run =ᵈ
      (do
        let completed ← fillHistories codec histories
        pure (traceFromCache codec (occurrenceTable log)
          ((memoWordCache codec memo).union completed.1) remaining)) := by
  induction remaining generalizing memo histories with
  | nil =>
    simpa [d2sTrace.go, traceFromCache] using
      (EvalDistEq.bind_const (fillHistories codec histories) (pure (some []))).symm
  | cons entry rest ih =>
    have htail : HistoriesCover codec (occurrenceTable log) rest memo histories :=
      fun e he => hcover e (List.mem_cons_of_mem _ he)
    have hrest := ih memo histories hvalid hkeys htail
    have hhead := hcover entry List.mem_cons_self
    rcases entry with ⟨tag, ⟨q | stmt | input | output, answer⟩⟩
    · have h := hrest.map (Option.map ((tag, ⟨Sum.inl q, answer⟩) :: ·))
      simpa only [d2sTrace.go, LawfulMonad.bind_pure_comp, OptionT.run_map,
        simulateQ_map, traceFromCache, _root_.map_bind, LawfulApplicative.map_pure, Functor.map_map,
        Function.comp_def, Option.map_eq_map] using h
    · simpa [d2sTrace.go, traceFromCache] using hrest
    · cases hk : backtrackSqueezeKey (δ := δ) codec (occurrenceTable log) input with
      | err =>
        simpa [d2sTrace.go, traceFromCache, hk] using
          (EvalDistEq.bind_const (fillHistories codec histories) (pure none)).symm
      | noResult => simpa [d2sTrace.go, traceFromCache, hk] using hrest
      | some key =>
        by_cases hb : key.block = 0
        · cases hm : memo.dlookup (key.stmt, key.salt, key.node) with
          | some word =>
            have hc : memoWordCache codec memo (key.stmt, key.salt, key.node) =
                some (codec.decode key.node word, word) := by
              change (memo.dlookup (key.stmt, key.salt, key.node)).map _ = _
              rw [hm]
              rfl
            have hread (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
                ((memoWordCache codec memo).union cache) (key.stmt, key.salt, key.node) =
                  some (codec.decode key.node word, word) := by
              rw [QueryCache.union_apply, hc]
              rfl
            have h := hrest.map
              (Option.map ((tag, ⟨Sum.inr (key.stmt, key.salt, key.node),
                codec.decode key.node word⟩) :: ·))
            simp only [d2sTrace.go, traceFromCache, hk, hb, ne_eq, not_true_eq_false, ite_false,
              lookupOrLookAhead_of_cached codec (forwardTable log) input
                (key.stmt, key.salt, key.node) memo word hm, hread,
              OptionT.run_map, simulateQ_map, LawfulMonad.bind_pure_comp, LawfulMonad.pure_bind,
              Option.pure_def, Option.bind_eq_bind, Functor.map_map] at h ⊢
            convert h using 1
            congr 1
            funext completed
            cases traceFromCache codec (occurrenceTable log)
              ((memoWordCache codec memo).union completed.1) rest <;> rfl
          | none =>
            obtain ⟨history, hmem, hkey, hstart⟩ :=
              (hhead key hk hb).resolve_left (by simp [hm])
            rcases history with ⟨historyKey, start, outputs, remainingBlocks⟩
            dsimp only at hkey hstart
            subst historyKey
            subst start
            let history : SqueezeHistory StmtIn U δ protocol :=
              ⟨(key.stmt, key.salt, key.node), input, outputs, remainingBlocks⟩
            have hkey : history.key = (key.stmt, key.salt, key.node) := rfl
            have hstart : history.start = input := rfl
            obtain ⟨pre, post, rfl⟩ := List.mem_iff_append.mp hmem
            have hv := hvalid history (by simp [history])
            have hnot : history.key ∉ pre.map SqueezeHistory.key := by
              have hh := (List.nodup_append.mp (by simpa using hkeys)).2.2
              exact fun he => hh _ he _ List.mem_cons_self rfl
            have hm' : memo.dlookup history.key = none := by rw [hkey]; exact hm
            have hlook := lookupOrLookAhead_evalDistEq_history codec hr hcf history hv memo
              hm'
            have hselect := fillHistories_cache_select codec pre post history hnot
            have hfuture : ∀ word : Vector U (codec.challengeSize history.key.2.2),
                simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
                  (d2sTrace.go codec (occurrenceTable log) (forwardTable log) rest
                    (memo ++ [⟨history.key, word⟩])).run =ᵈ
                  (do
                    let completed ← fillHistories codec (pre ++ post)
                    pure (traceFromCache codec (occurrenceTable log)
                      ((memoWordCache codec (memo ++ [(⟨history.key, word⟩ :
                        (k : StmtIn × Vector U δ × ChallengeNode plainRoles protocol) ×
                          Vector U (codec.challengeSize k.2.2))])).union completed.1)
                      rest)) := by
              intro word
              apply ih _ _
              · intro h hh
                exact hvalid h (by simpa [List.mem_append, List.mem_cons] using
                  (List.mem_append.mp hh).elim Or.inl (fun hm => Or.inr (Or.inr hm)))
              · exact ((((List.Sublist.refl post).cons history).append_left pre).map
                  SqueezeHistory.key).nodup hkeys
              · exact HistoriesCover.memoize codec _ rest memo pre post history word
                  hm' htail
            -- The two kernels now expose the same first word before scanning the tail.
            have hlook' := hlook.bind_left fun result =>
              match result with
              | none => pure none
              | some pair => Option.map ((tag, ⟨Sum.inr history.key,
                  codec.decode history.key.2.2 pair.1⟩) :: ·) <$>
                  simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
                    (d2sTrace.go codec (occurrenceTable log) (forwardTable log) rest pair.2).run
            let afterRead (word : Vector U (codec.challengeSize history.key.2.2))
                (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :=
              Option.map ((tag, ⟨Sum.inr history.key, codec.decode history.key.2.2 word⟩) :: ·)
                (traceFromCache codec (occurrenceTable log)
                  ((memoWordCache codec (memo ++ [⟨history.key, word⟩])).union cache) rest)
            have hnext : (do
                let selected ← history.fill codec
                Option.map ((tag, ⟨Sum.inr history.key,
                    codec.decode history.key.2.2 selected.1⟩) :: ·) <$>
                  simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
                    (d2sTrace.go codec (occurrenceTable log) (forwardTable log) rest
                      (memo ++ [(⟨history.key, selected.1⟩ :
                        (q : StmtIn × Vector U δ × ChallengeNode plainRoles protocol) ×
                          Vector U (codec.challengeSize q.2.2))])).run) =ᵈ
                (do
                  let selected ← history.fill codec
                  let completed ← fillHistories codec (pre ++ post)
                  pure (afterRead selected.1 completed.1)) := by
              refine EvalDistEq.bind_right _ fun selected => ?_
              simpa only [afterRead, _root_.map_bind, LawfulApplicative.map_pure] using
                (hfuture selected.1).map
                  (Option.map ((tag, ⟨Sum.inr history.key,
                    codec.decode history.key.2.2 selected.1⟩) :: ·))
            have hleft := hlook'.trans (by
              simpa only [bind_map_left] using hnext)
            have hselect' := hselect.bind_left (fun cache =>
              (pure (traceFromCache codec (occurrenceTable log)
                ((memoWordCache codec memo).union cache)
                ((tag, ⟨.inr (.inr (.inl input)), answer⟩) :: rest)) : ProbComp _))
            simp only [bind_map_left, bind_assoc, LawfulMonad.pure_bind] at hselect'
            have hright : (do
                let selected ← history.fill codec
                let completed ← fillHistories codec (pre ++ post)
                pure (afterRead selected.1 completed.1)) =ᵈ
                (do
                  let completed ← fillHistories codec (pre ++ history :: post)
                  pure (traceFromCache codec (occurrenceTable log)
                    ((memoWordCache codec memo).union completed.1)
                    ((tag, ⟨.inr (.inr (.inl input)), answer⟩) :: rest))) := by
              convert hselect'.symm using 1
              congr 1
              funext selected
              congr 1
              funext completed
              rw [← memoWordCache_append_union codec memo completed.1 history.key selected.1 hm']
              have hc : ((memoWordCache codec (memo ++ [(⟨history.key, selected.1⟩ :
                        (q : StmtIn × Vector U δ × ChallengeNode plainRoles protocol) ×
                          Vector U (codec.challengeSize q.2.2))])).union
                  completed.1) history.key =
                    some (codec.decode history.key.2.2 selected.1, selected.1) := by
                rw [memoWordCache_append codec memo history.key selected.1 hm']
                exact inserted_union_apply (memoWordCache codec memo) completed.1 history.key
                  (show (challengeWordSpec StmtIn U δ codec).Range history.key from
                    (codec.decode history.key.2.2 selected.1, selected.1))
              simp only [afterRead, traceFromCache, hk, hb, ne_eq, not_true_eq_false, ite_false]
              dsimp only [history] at hc ⊢
              rw [hc]
              cases traceFromCache codec (occurrenceTable log)
                ((memoWordCache codec (memo ++ [(⟨history.key, selected.1⟩ :
                        (q : StmtIn × Vector U δ × ChallengeNode plainRoles protocol) ×
                          Vector U (codec.challengeSize q.2.2))])).union completed.1) rest <;> rfl
            have hresult := hleft.trans hright
            simp only [history] at hresult
            simp only [d2sTrace.go, hk, hb, ne_eq, not_true_eq_false, ite_false,
              OptionT.run_bind, simulateQ_bind, Option.elimM]
            convert hresult using 1
            congr 1
            funext first
            cases first with
            | none => simp
            | some pair =>
              simp only [Option.elim_some, simulateQ_bind, OptionT.run_pure, map_eq_pure_bind]
              congr 1
              funext last
              cases last <;> rfl
        · simpa [d2sTrace.go, traceFromCache, hk, hb] using hrest
    · simpa [d2sTrace.go, traceFromCache] using hrest

/-- Starting with an empty memo, D2STrace has the law of reading the cache obtained by
completing the recorded histories. Caller tags and repeated requests stay in the output. -/
theorem d2sTrace_evalDistEq_fillHistories
    (log : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U))
    {table : SpongeTable StmtIn U} (hr : SpongeTable.Records (occurrenceTable log) table)
    (hcf : table.CollisionFree)
    (histories : List (SqueezeHistory StmtIn U δ protocol))
    (hvalid : ∀ history ∈ histories, history.Valid codec table)
    (hkeys : (histories.map SqueezeHistory.key).Nodup)
    (hcover : HistoriesCover codec (occurrenceTable log) log [] histories) :
    simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
      (d2sTrace (δ := δ) codec log).run =ᵈ
      (do
        let completed ← fillHistories codec histories
        pure (traceFromCache codec (occurrenceTable log) completed.1 log)) := by
  have h := d2sTrace_go_evalDistEq_fillHistories codec hr hcf log [] histories
    hvalid hkeys hcover
  have hempty (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
      (∅ : (challengeWordSpec StmtIn U δ codec).QueryCache).union cache = cache := by
    apply QueryCache.ext
    intro q
    rfl
  simpa only [d2sTrace, memoWordCache_nil, hempty] using h

end Interactive.DuplexSponge.TraceTransform

namespace Interactive.DuplexSponge.TraceTransform
open OracleComp OracleSpec Interaction PFunctor FreeM D2SQuery

/-- The execution's key coverage invariant supplies exactly the histories needed by the
trace-completion law. The starting input follows from BackTrack correctness and the history's
recorded first boundary; it is not a new assumption on the adversary. -/
theorem HistoriesCover.of_historyKeysCover
    {ι StmtIn U Tag : Type} {ambient : OracleSpec ι}
    [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U] {δ : Nat}
    (schedule : StaticProtocol) (sc : StaticCodec U schedule)
    [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
    (haligned : sc.ChallengesAligned)
    (log : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U))
    {table : SpongeTable StmtIn U} (hr : SpongeTable.Records (occurrenceTable log) table)
    (hcf : table.CollisionFree)
    (histories : List (SqueezeHistory StmtIn U δ schedule.toProtocol))
    (hvalid : ∀ history ∈ histories, history.Valid (StaticCodec.toCodec schedule sc) table)
    (hcover : HistoryKeysCover (StaticCodec.toCodec schedule sc) histories (occurrenceTable log)) :
    HistoriesCover (StaticCodec.toCodec schedule sc) (occurrenceTable log) log [] histories := by
  intro entry he
  rcases entry with ⟨tag, ⟨q | stmt | input | output, answer⟩⟩
  · trivial
  · trivial
  · intro key hk hb
    have hedge : SpongeTableEntry.forward input answer ∈ occurrenceTable log := by
      apply List.mem_reverse.mpr
      exact List.mem_filterMap.mpr ⟨(tag, ⟨.inr (.inr (.inl input)), answer⟩), he, rfl⟩
    obtain ⟨history, hm, heq⟩ := List.mem_map.mp (hcover input answer hedge key hk hb)
    refine Or.inr ⟨history, hm, heq, ?_⟩
    have hfirst := (hvalid history hm).first
    have hinput := StaticCodec.honestSqueezeInput_of_backtrackSqueezeKey schedule sc haligned
      hr hcf input key hk
    rcases key with ⟨stmt, salt, node, block⟩
    dsimp only at hb
    subst block
    simp only [heq] at hfirst
    exact Option.some.inj (hfirst.symm.trans hinput)
  · trivial

end Interactive.DuplexSponge.TraceTransform
