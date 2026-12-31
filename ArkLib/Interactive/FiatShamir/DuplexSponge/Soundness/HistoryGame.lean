/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.CollisionHazard
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.HistoryExecution
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.LazyDomination

/-!
# The sampled sponge game with word histories

The sampled sponge game draws a uniform answer for a fresh query and reuses the answer for
a repeated query. It records the entire occurrence list and the rate blocks that have been
returned so far for each verifier message. These histories track pending blocks while keeping
the exposed state and answers distributed as in the fresh-block simulator.

## Main definitions

* `D2SQuery.sampledStep` draws a uniform fresh answer or reuses a cached answer.
* `D2SQuery.historyImpl` extends the sampled table with occurrence and word histories.
* `D2SQuery.HistoryState.Valid` relates the sampled table, occurrences and histories.

## Main results

* `D2SQuery.simulateQ_sampledImpl_evalDistEq` identifies the joint law of an adaptive program's
  output, ambient state and sampled table in the fresh-block simulator.
* `D2SQuery.simulateQ_historyImpl_evalDistEq` gives the same joint law for the history game.
* `D2SQuery.historyImpl_run_valid` shows that every run from an empty history state satisfies
  the sampled-table relation and that collision-free runs satisfy history validity and coverage.
-/

@[expose] public section

namespace Interactive.DuplexSponge.D2SQuery

open OracleComp OracleSpec Interaction PFunctor FreeM DuplexSpongeFS.ProverTransform

variable {StmtIn U : Type} [SpongeSize U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)]

/-- The sampled-answer table records one value for each fresh public query. A fresh forward
answer draws its rate and capacity independently. -/
def sampledStep (q : (duplexSpongeOracle StmtIn U).Domain) (table : SpongeTable StmtIn U) :
    ProbComp ((duplexSpongeOracle StmtIn U).Range q × SpongeTable StmtIn U) :=
  match q with
  | .inl stmt =>
    match table.hashLookup stmt with
    | some value => pure (value, table)
    | none =>
      (fun value => (value, .hash stmt value :: table)) <$> ($ᵗ (Vector U (SpongeSize.C U)))
  | .inr (.inl input) =>
    match table.forwardLookup input with
    | some output => pure (output, table)
    | none => do
      let rate ← $ᵗ (Vector U (SpongeSize.R U))
      let capacity ← $ᵗ (Vector U (SpongeSize.C U))
      let output := d2sSynthesisState rate capacity
      pure (output, .forward input output :: table)
  | .inr (.inr output) =>
    match table.inverseLookup output with
    | some input => pure (input, table)
    | none =>
      (fun input => (input, .inverse input output :: table)) <$> ($ᵗ (CanonicalSpongeState U))

/-- The sampled table and the returned query occurrence agree at every step. -/
theorem sampledStep_recorded (q : (duplexSpongeOracle StmtIn U).Domain)
    (table : SpongeTable StmtIn U)
    (z : (duplexSpongeOracle StmtIn U).Range q × SpongeTable StmtIn U)
    (hz : z ∈ support (sampledStep q table)) :
    table.Recorded (SpongeTableEntry.ofQuery q z.1) z.2 := by
  rcases q with stmt | input | output
  · cases h : table.hashLookup stmt with
    | none =>
      simp only [sampledStep, h, _root_.support_map, Set.mem_image] at hz
      obtain ⟨value, -, rfl⟩ := hz
      exact .hash_fresh h
    | some value =>
      simp only [sampledStep, h, mem_support_pure_iff] at hz
      subst z
      exact .hash_cached h
  · cases h : table.forwardLookup input with
    | none =>
      simp only [sampledStep, h, mem_support_bind_iff, mem_support_pure_iff] at hz
      obtain ⟨rate, -, capacity, -, rfl⟩ := hz
      exact .forward_fresh h
    | some output =>
      simp only [sampledStep, h, mem_support_pure_iff] at hz
      subst z
      exact .forward_cached h
  · cases h : table.inverseLookup output with
    | none =>
      simp only [sampledStep, h, _root_.support_map, Set.mem_image] at hz
      obtain ⟨input, -, rfl⟩ := hz
      exact .inverse_fresh h
    | some input =>
      simp only [sampledStep, h, mem_support_pure_iff] at hz
      subst z
      exact .inverse_cached h

omit [DecidableEq U] in
/-- The independent rate and capacity draws give a uniform full sponge state. -/
theorem uniform_synthesis_evalDistEq :
    (do
      let r ← $ᵗ (Vector U (SpongeSize.R U))
      let c ← $ᵗ (Vector U (SpongeSize.C U))
      pure (d2sSynthesisState r c)) =ᵈ ($ᵗ (CanonicalSpongeState U)) := by
  apply SampleableType.evalDistEq_uniformSample_pair_of_bijective
  constructor
  · intro x y h
    have hr := congrArg CanonicalSpongeState.rateSegment h
    have hc := congrArg CanonicalSpongeState.capacitySegment h
    exact Prod.ext
      (by simpa only [Function.uncurry, d2sSynthesisState_rateSegment] using hr)
      (by simpa only [Function.uncurry, d2sSynthesisState_capacitySegment] using hc)
  · intro v
    exact ⟨(v.rateSegment, v.capacitySegment), CanonicalSpongeState.rate_capacity_recompose v⟩

variable [SpongeUnit U] {δ : Nat} {protocol : ProtocolSpec}
  (codec : Codec protocol U)

/-- With fresh uniform blocks, the simulator's answer and final sampled table follow
`sampledStep`, regardless of which verifier-message keys it has programmed. -/
theorem sampledStep_simulatorWith (q : (duplexSpongeOracle StmtIn U).Domain)
    (state : SimulatorState StmtIn U δ protocol × Unit) :
    sampledStep q state.1.table =ᵈ
      (fun (z : (duplexSpongeOracle StmtIn U).Range q ×
          (SimulatorState StmtIn U δ protocol × Unit)) => (z.1, z.2.1.table)) <$>
        ((simulatorWith codec freshBlockSource) q).run state := by
  rw [run_simulatorWith, Functor.map_map]
  rcases q with stmt | input | output
  · simp only [simulatorImpl, QueryImpl.mk_apply]
    rw [run_simulatorHash freshBlockSource (fun _ => rfl)]
    cases h : state.1.table.hashLookup stmt <;> simp [sampledStep, h, Functor.map_map]
  · simp only [simulatorImpl, QueryImpl.mk_apply]
    rw [run_simulatorForward codec freshBlockSource (fun _ => rfl)]
    cases h : state.1.table.forwardLookup input with
    | some value => simp [sampledStep, h]
    | none =>
      cases hk : freshSqueezeKey codec state.1 input with
      | some key =>
        have hs : joinSpongeState (U := U) = d2sSynthesisState := rfl
        simp only [sampledStep, h, hs, freshBlockSource, QueryImpl.mk_apply,
          _root_.map_bind, LawfulApplicative.map_pure]
        change _ =ᵈ (do
          let a ← (StateT.lift ($ᵗ (Vector U (SpongeSize.R U))) :
            StateT Unit ProbComp (Vector U (SpongeSize.R U))).run state.2
          let c ← $ᵗ (Vector U (SpongeSize.C U))
          let v := d2sSynthesisState a.1 c
          pure (v, SpongeTableEntry.forward input v :: state.1.table))
        simp only [StateT.run_lift, bind_assoc, LawfulMonad.pure_bind]
        rfl
      | none =>
        simpa only [sampledStep, h, hk, Functor.map_map, _root_.map_bind,
          LawfulApplicative.map_pure] using (uniform_synthesis_evalDistEq (U := U)).map
            (fun v => (v, SpongeTableEntry.forward input v :: state.1.table))
  · simp only [simulatorImpl, QueryImpl.mk_apply]
    rw [run_simulatorInverse freshBlockSource (fun _ => rfl)]
    cases h : state.1.table.inverseLookup output <;> simp [sampledStep, h, Functor.map_map]

section WholeRun

variable {ι σ α : Type} {ambient : OracleSpec ι}

/-- The sampled-table handler, with no proof instrumentation in its state. -/
def sampledImpl : QueryImpl (duplexSpongeOracle StmtIn U)
    (StateT (SpongeTable StmtIn U) ProbComp) :=
  ⟨fun q => StateT.mk (sampledStep q)⟩

/-- The sampled-table projection is unchanged by adaptive continuations and stateful ambient
queries. Taking a logged program as input retains its complete query log in the result. -/
theorem simulateQ_sampledImpl_evalDistEq
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (start : σ × (SimulatorState StmtIn U δ protocol × Unit)) :
    (simulateQ (gameImpl ambientImpl sampledImpl) program).run (start.1, start.2.1.table) =ᵈ
      Prod.map id (fun s : σ × (SimulatorState StmtIn U δ protocol × Unit) =>
        (s.1, s.2.1.table)) <$>
        (simulateQ (gameImpl ambientImpl (simulatorWith codec freshBlockSource)) program).run
          start := by
  refine OracleComp.evalDistEq_simulateQ_run_map _ _
    (fun s : σ × (SimulatorState StmtIn U δ protocol × Unit) => (s.1, s.2.1.table))
    ?_ program start
  rintro (coin | ambientQuery | spongeQuery) s
  · simp [gameImpl, Prod.map, Functor.map_map]
  · simp [gameImpl, Prod.map]
  · simpa only [gameImpl, sampledImpl, QueryImpl.mk_apply, StateT.run_mk, Prod.map,
      id_eq, map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind] using
      (sampledStep_simulatorWith codec spongeQuery s.2).map
        (fun a => (a.1, (s.1, a.2)))

end WholeRun

section Histories

/-- The sampled table, full occurrence log and pending verifier-message histories of the proof
game. A history stores the permutation answers already sent and the number of blocks still
waiting. -/
structure HistoryState (StmtIn U : Type) [SpongeSize U] (δ : Nat) (protocol : ProtocolSpec) where
  table : SpongeTable StmtIn U := []
  occurrences : SpongeTable StmtIn U := []
  histories : List (SqueezeHistory StmtIn U δ protocol) := []

/-- Update the histories from the sampled answer, keeping repeated queries in the full log. -/
def historyStep (q : (duplexSpongeOracle StmtIn U).Domain)
    (state : HistoryState StmtIn U δ protocol) :
    ProbComp ((duplexSpongeOracle StmtIn U).Range q × HistoryState StmtIn U δ protocol) :=
  (fun (out : (duplexSpongeOracle StmtIn U).Range q × SpongeTable StmtIn U) =>
    let entry := SpongeTableEntry.ofQuery q out.1
    (out.1, ⟨out.2, entry :: state.occurrences,
      recordHistory codec state.occurrences state.table state.histories entry⟩)) <$>
    sampledStep q state.table

/-- The proof game answers queries by the sampled-table handler and records their histories. -/
def historyImpl : QueryImpl (duplexSpongeOracle StmtIn U)
    (StateT (HistoryState StmtIn U δ protocol) ProbComp) :=
  ⟨fun q => StateT.mk (historyStep codec q)⟩

/-- Each history step returns the next sampled table and the record of its occurrence. -/
theorem historyStep_recorded (q : (duplexSpongeOracle StmtIn U).Domain)
    (state : HistoryState StmtIn U δ protocol)
    (z : (duplexSpongeOracle StmtIn U).Range q × HistoryState StmtIn U δ protocol)
    (hz : z ∈ support (historyStep codec q state)) :
    state.table.Recorded (SpongeTableEntry.ofQuery q z.1) z.2.table ∧
      z.2.occurrences = SpongeTableEntry.ofQuery q z.1 :: state.occurrences ∧
      z.2.histories = recordHistory codec state.occurrences state.table state.histories
        (SpongeTableEntry.ofQuery q z.1) := by
  simp only [historyStep, _root_.support_map, Set.mem_image] at hz
  obtain ⟨out, h, rfl⟩ := hz
  exact ⟨sampledStep_recorded q state.table out h, rfl, rfl⟩

variable {ι σ α : Type} {ambient : OracleSpec ι}

/-- The history instrumentation preserves the adaptive output and final ambient/table state. -/
theorem simulateQ_historyImpl_evalDistEq
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (start : σ × HistoryState StmtIn U δ protocol) :
    (simulateQ (gameImpl ambientImpl sampledImpl) program).run (start.1, start.2.table) =ᵈ
      Prod.map id (fun s : σ × HistoryState StmtIn U δ protocol => (s.1, s.2.table)) <$>
        (simulateQ (gameImpl ambientImpl (historyImpl codec)) program).run start := by
  refine OracleComp.evalDistEq_simulateQ_run_map _ _
    (fun s : σ × HistoryState StmtIn U δ protocol => (s.1, s.2.table)) ?_ program start
  rintro (coin | ambientQuery | spongeQuery) s
  · simp [gameImpl, Prod.map, Functor.map_map]
  · simp [gameImpl, Prod.map]
  · simp [gameImpl, sampledImpl, historyImpl, historyStep, Prod.map]

end Histories

section ExecutionInvariant

variable {ι σ α : Type} {ambient : OracleSpec ι}
  (schedule : StaticProtocol) (sc : StaticCodec U schedule)


/-- The sampled table agrees with all recorded occurrences. When it is collision free, the
word histories follow its permutation chains, use distinct keys and frontiers, and cover
every first-block source query. -/
def HistoryState.Valid (state : HistoryState StmtIn U δ schedule.toProtocol) : Prop :=
  state.occurrences.Records state.table ∧
    (state.table.CollisionFree →
      HistoriesValid (StaticCodec.toCodec schedule sc) state.histories state.table ∧
        HistoryKeysCover (StaticCodec.toCodec schedule sc) state.histories state.occurrences)

omit [∀ n, SampleableType (Vector U n)] in
/-- Empty tables and histories satisfy the invariant. -/
theorem HistoryState.valid_empty :
    HistoryState.Valid schedule sc ({} : HistoryState StmtIn U δ schedule.toProtocol) :=
  ⟨.nil, fun _ => ⟨HistoriesValid.nil _ [], HistoryKeysCover.nil _⟩⟩

/-- The history game preserves the sampled-table relation and the collision-free invariant. -/
theorem historyImpl_preservesInv (haligned : sc.ChallengesAligned) :
    QueryImpl.PreservesInv (historyImpl (StaticCodec.toCodec schedule sc))
      (HistoryState.Valid (StmtIn := StmtIn) (δ := δ) schedule sc) := by
  intro q state hinv z hz
  obtain ⟨hrecord, hocc, hh⟩ :=
    historyStep_recorded (StaticCodec.toCodec schedule sc) q state z hz
  refine ⟨hocc ▸ hinv.1.cons hrecord, fun hcf => ?_⟩
  have hprior : state.table.CollisionFree := by
    obtain ⟨newer, hnewer⟩ := hrecord.extends
    rw [hnewer] at hcf
    exact hcf.of_append
  rw [hh, hocc]
  exact ⟨HistoriesValid.recorded_step schedule sc haligned (hinv.2 hprior).1 hinv.1 hrecord hcf,
    HistoryKeysCover.recordHistory schedule sc haligned
      (hinv.2 hprior).2 (hinv.2 hprior).1 hinv.1 hrecord hcf⟩

/-- Every adaptive run from the empty state satisfies the history invariant. -/
theorem historyImpl_run_valid (haligned : sc.ChallengesAligned)
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) (start : σ) :
    ∀ z ∈ support ((simulateQ (gameImpl ambientImpl (historyImpl (δ := δ)
        (StaticCodec.toCodec schedule sc))) program).run (start, {})),
      HistoryState.Valid schedule sc z.2.2 :=
  OracleComp.simulateQ_run_preservesInv _ _
    (gameImpl_preservesInv ambientImpl (historyImpl_preservesInv schedule sc haligned))
    program (start, {}) (HistoryState.valid_empty schedule sc)

end ExecutionInvariant

end Interactive.DuplexSponge.D2SQuery
