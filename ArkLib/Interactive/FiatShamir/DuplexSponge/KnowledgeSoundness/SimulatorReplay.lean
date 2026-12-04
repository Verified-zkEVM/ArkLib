/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.Extractor
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.CollisionHazard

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
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

/-! ## Folding a state update over a query log -/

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
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro z hz
    simp only [withQueryLog_pure, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    rfl
  | query_bind t k ih =>
    intro z hz
    rw [withQueryLog_bind, withQueryLog_query] at hz
    simp only [bind_assoc, simulateQ_bind, simulateQ_map, simulateQ_query,
      OracleQuery.cont_query, OracleQuery.input_query, LawfulFunctor.id_map, StateT.run_bind,
      StateT.run_map, mem_support_bind_iff, _root_.support_map, Set.mem_image] at hz
    obtain ⟨y, hy, w, hw, x, hx, rfl⟩ := hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    change List.foldl step (step (proj s) ⟨t, y.1⟩) x.1.2 = proj x.2
    rw [hstep t s y hy]
    exact ih y.1 y.2 x hx

/-! ## The simulator step -/

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] {δ : Nat} {protocol : Protocol}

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

end Interactive.DuplexSponge
