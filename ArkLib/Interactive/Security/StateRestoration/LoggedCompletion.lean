/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Security.StateRestoration.Plain
public import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial

/-!
# Completing from a state-restoration prover's log

The cached oracle retains each answer it records in the prover's log. If the log covers the
selected path, completing the path returns those answers and preserves the whole oracle state.
-/

@[expose] public section

namespace Interactive

open PFunctor FreeM OracleComp OracleSpec

variable {ι κ α : Type} {ambient : OracleSpec ι} {chal : OracleSpec κ}
  [DecidableEq κ] [∀ q, SampleableType (chal q)]

private theorem cache_log_step (world : StatefulOracle unifSpec ambient)
    (q : (unifSpec + (ambient + chal)).Domain)
    (state : world.State × chal.QueryCache)
    {z : (unifSpec + (ambient + chal)).Range q × (world.State × chal.QueryCache)}
    (hz : z ∈ support ((simulateQ (world.prod (.cached chal)).withImports.impl
      (liftM ((unifSpec + (ambient + chal)).query q))).run state)) :
    state.2 ≤ z.2.2 ∧
      ∀ e ∈ QueryLog.snd (QueryLog.snd
          ([⟨q, z.1⟩] : QueryLog (unifSpec + (ambient + chal)))),
        z.2.2 e.1 = some e.2 := by
  rcases q with q | q | q
  · have h := world.cache_eq_of_mem_support_run_nonKey
      (proverQuery_nonChallenge (.inl q)) state hz
    exact ⟨h.ge, by simp [QueryLog.snd]⟩
  · have h := world.cache_eq_of_mem_support_run_nonKey
      (proverQuery_nonChallenge (.inr q)) state hz
    exact ⟨h.ge, by simp [QueryLog.snd]⟩
  · rw [simulateQ_spec_query] at hz
    change z ∈ support ((fun x : chal q × chal.QueryCache => (x.1, state.1, x.2)) <$>
      (chal.randomOracle q).run state.2) at hz
    rw [_root_.support_map] at hz
    obtain ⟨response, hresponse, rfl⟩ := hz
    refine ⟨QueryImpl.withCaching_cache_le uniformSampleImpl q state.2 response hresponse, ?_⟩
    intro e he
    have heq : e = ⟨q, response.1⟩ := by simpa [QueryLog.snd] using he
    subst e
    exact QueryImpl.withCaching_run_caches uniformSampleImpl q state.2 response hresponse

private theorem cache_log_invariant (world : StatefulOracle unifSpec ambient)
    (program : OracleComp (unifSpec + (ambient + chal)) α)
    (state : world.State × chal.QueryCache)
    {z : (α × QueryLog (unifSpec + (ambient + chal))) × (world.State × chal.QueryCache)}
    (hz : z ∈ support ((simulateQ (world.prod (.cached chal)).withImports.impl
      program.withQueryLog).run state)) :
    state.2 ≤ z.2.2 ∧ ∀ e ∈ z.1.2.snd.snd, z.2.2 e.1 = some e.2 := by
  induction program using OracleComp.inductionOn generalizing state z with
  | pure value =>
    rw [withQueryLog_pure, simulateQ_pure] at hz
    erw [StateT.run_pure, mem_support_pure_iff] at hz
    subst z
    exact ⟨le_rfl, by simp [QueryLog.snd]⟩
  | query_bind q next ih =>
    rw [withQueryLog_bind] at hz
    erw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨step, hstep, hz⟩ := hz
    erw [simulateQ_map, StateT.run_map, _root_.support_map] at hz
    obtain ⟨tail, htail, rfl⟩ := hz
    have htail' := ih step.1.1 step.2 htail
    have recorded :
        step.1.2 = [⟨q, step.1.1⟩] ∧ (step.1.1, step.2) ∈ support
          ((simulateQ (world.prod (.cached chal)).withImports.impl
            (liftM ((unifSpec + (ambient + chal)).query q))).run state) := by
      rw [withQueryLog_query] at hstep
      erw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hstep
      obtain ⟨response, hresponse, hstep⟩ := hstep
      rw [simulateQ_pure] at hstep
      erw [StateT.run_pure, mem_support_pure_iff] at hstep
      subst step
      exact ⟨rfl, hresponse⟩
    have hstep' := cache_log_step world q state recorded.2
    refine ⟨hstep'.1.trans htail'.1, ?_⟩
    intro e he
    change e ∈ QueryLog.snd (QueryLog.snd (step.1.2 ++ tail.1.2)) at he
    rw [QueryLog.snd_append, QueryLog.snd_append, recorded.1, List.mem_append] at he
    exact he.elim (fun h => htail'.1 (hstep'.2 e h)) (htail'.2 e)

/-- Every challenge entry in the public log of a cached run agrees with the final cache. -/
theorem StatefulOracle.cache_eq_some_of_mem_challengeLog (world : StatefulOracle unifSpec ambient)
    (program : OracleComp (unifSpec + (ambient + chal)) α)
    (state : world.State × chal.QueryCache)
    {z : (α × QueryLog (unifSpec + (ambient + chal))) × (world.State × chal.QueryCache)}
    (hz : z ∈ support ((simulateQ (world.prod (.cached chal)).withImports.impl
      program.withQueryLog).run state))
    {e : (q : κ) × chal q} (he : e ∈ z.1.2.publicQueries.snd) :
    z.2.2 e.1 = some e.2 :=
  (cache_log_invariant world program state hz).2 e he

variable {StmtIn : Type} {protocol : ProtocolSpec} [DecidableEq StmtIn] [DecidableEq (ChallengeNode
    plainRoles protocol)]

/-- Read a view from the challenge entries of the public log. A missing entry makes the
read fail. Repeated entries use the first recorded answer. -/
def completeFromLog (stmt : StmtIn) (path : Path protocol)
    (log : QueryLog (ambient + keyedChallengeSpec StmtIn protocol)) :
    Option (TranscriptAt plainRoles protocol path) :=
  simulateQ (QueryCache.ofFn log.snd.lookup?).toPartialImpl (complete stmt path)

variable [∀ q, SampleableType (challengeSpec plainRoles protocol q)]

/-- When the public log covers the chosen path, completion returns the view read from the log.
It preserves both the world state and the entire challenge cache. -/
theorem complete_of_mem_support_logged_prover {Out : StmtIn → Path protocol → Type}
    (world : StatefulOracle unifSpec ambient) (prover : SRProver ambient StmtIn protocol Out)
    (state : world.State × (keyedChallengeSpec StmtIn protocol).QueryCache)
    {z : (((stmt : StmtIn) × (path : Path protocol) × Out stmt path) ×
      QueryLog (unifSpec + (ambient + keyedChallengeSpec StmtIn protocol))) ×
        (world.State × (keyedChallengeSpec StmtIn protocol).QueryCache)}
    (hz : z ∈ support ((simulateQ (world.prod (.cached _)).withImports.impl
      prover.withQueryLog).run state))
    {view : TranscriptAt plainRoles protocol z.1.1.2.1}
    (covered : completeFromLog z.1.1.1 z.1.1.2.1 z.1.2.publicQueries = some view) :
    (simulateQ (world.prod (.cached _)).withImports.impl
      (simulateQ QueryImpl.challengeWithCoins (complete z.1.1.1 z.1.1.2.1))).run z.2 =
      pure (view, z.2) := by
  let log : QueryLog (keyedChallengeSpec StmtIn protocol) := z.1.2.publicQueries.snd
  have extendsLog : (QueryCache.ofFn log.lookup? : (keyedChallengeSpec StmtIn protocol).QueryCache)
    ≤
      z.2.2 := by
    intro key answer h
    exact StatefulOracle.cache_eq_some_of_mem_challengeLog world prover state hz
      (log.mem_of_lookup?_eq_some key answer h)
  have replay := QueryCache.simulateQ_toPartialImpl_mono extendsLog
    (complete z.1.1.1 z.1.1.2.1) covered
  rw [StatefulOracle.runStage_complete world (.cached _),
    QueryImpl.run_simulateQ_withCaching_eq_pure_of_toPartialImpl uniformSampleImpl _ replay,
    LawfulApplicative.map_pure]

/-- Suppose the prover logged every challenge and answer in a view on its chosen path.
Completion returns this view and preserves the final state of the prover stage. -/
theorem complete_of_challengeEntries_mem_log {Out : StmtIn → Path protocol → Type}
    (world : StatefulOracle unifSpec ambient) (prover : SRProver ambient StmtIn protocol Out)
    (state : world.State × (keyedChallengeSpec StmtIn protocol).QueryCache)
    {z : (((stmt : StmtIn) × (path : Path protocol) × Out stmt path) ×
      QueryLog (unifSpec + (ambient + keyedChallengeSpec StmtIn protocol))) ×
        (world.State × (keyedChallengeSpec StmtIn protocol).QueryCache)}
    (hz : z ∈ support ((simulateQ (world.prod (.cached _)).withImports.impl
      prover.withQueryLog).run state))
    (view : TranscriptAt plainRoles protocol z.1.1.2.1)
    (covered : ∀ e ∈ view.1.challengeEntries,
      (⟨(z.1.1.1, e.1), e.2⟩ : (q : StmtIn × ChallengeNode plainRoles protocol)
        × keyedChallengeSpec StmtIn protocol q) ∈
        z.1.2.publicQueries.snd) :
    (simulateQ (world.prod (.cached _)).withImports.impl
      (simulateQ QueryImpl.challengeWithCoins (complete z.1.1.1 z.1.1.2.1))).run z.2 =
      pure (view, z.2) := by
  rcases z with ⟨⟨⟨stmt, path, out⟩, log⟩, finalState⟩
  obtain ⟨tr, hpath⟩ := view
  change tr.path = path at hpath
  subst path
  dsimp only at covered ⊢
  rw [StatefulOracle.runStage_complete world (.cached _),
    complete_cached stmt tr finalState.2
      (fun e he =>
        StatefulOracle.cache_eq_some_of_mem_challengeLog world prover state hz (covered e he))]
  exact LawfulApplicative.map_pure _ _

end Interactive
