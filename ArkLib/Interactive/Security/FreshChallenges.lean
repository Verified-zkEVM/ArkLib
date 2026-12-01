/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.Model
public import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

/-!
# Experiments with distinct challenge queries

A program can use a lazy challenge oracle as a source of fresh draws when every execution
branch queries each challenge key at most once. The world and its state may affect the
program's choice of queries, but the world handler has no access to the challenge cache.
-/

@[expose] public section

namespace Interactive

open OracleComp OracleSpec

variable {ι κ α β : Type} {spec : OracleSpec ι} {chal : OracleSpec κ}

/-- The query is in the private coin or world slot. -/
def IsNonChallengeQuery : unifSpec.Domain ⊕ (ι ⊕ κ) → Prop
  | .inl _ | .inr (.inl _) => True
  | .inr (.inr _) => False

/-- The program queries only available challenge keys and removes each key from the available
set after querying it. Private coin and world queries preserve the available set. -/
def FreshChallengeQueries (available : Set κ)
    (program : OracleComp (unifSpec + (spec + chal)) α) : Prop :=
  program.IsQueryBound available
    (fun q keys => match q with
      | .inl _ | .inr (.inl _) => True
      | .inr (.inr c) => c ∈ keys)
    (fun q keys => match q with
      | .inl _ | .inr (.inl _) => keys
      | .inr (.inr c) => keys \ {c})

namespace FreshChallengeQueries

variable {available : Set κ} {program : OracleComp (unifSpec + (spec + chal)) α}
  {k : α → OracleComp (unifSpec + (spec + chal)) β}

/-- A pure result uses no challenge keys. -/
theorem pure (available : Set κ) (x : α) :
    FreshChallengeQueries available (pure x : OracleComp (unifSpec + (spec + chal)) α) :=
  trivial

/-- A challenge query consumes its key before the continuation runs. -/
theorem challenge_bind {q : κ} {next : chal q → OracleComp (unifSpec + (spec + chal)) α}
    (hq : q ∈ available) (hk : ∀ x, FreshChallengeQueries (available \ {q}) (next x)) :
    FreshChallengeQueries available
      (liftM ((unifSpec + (spec + chal)).query (.inr (.inr q))) >>= next) :=
  ⟨hq, hk⟩

/-- A prefix using only coin and world queries leaves every challenge key available. -/
theorem bind_left (h : AllQueriesSatisfy program IsNonChallengeQuery)
    (hk : ∀ x, FreshChallengeQueries available (k x)) :
    FreshChallengeQueries available (program >>= k) := by
  induction program using OracleComp.inductionOn with
  | pure x => simpa only [LawfulMonad.pure_bind] using hk x
  | query_bind q next ih =>
    obtain ⟨hq, hn⟩ := (allQueriesSatisfy_query_bind_iff q next _).mp h
    rw [bind_assoc]
    rcases q with q | q | q
    · exact ⟨trivial, fun x => ih x (hn x)⟩
    · exact ⟨trivial, fun x => ih x (hn x)⟩
    · exact hq.elim

/-- A continuation that works with any set of available keys can follow a bounded program. -/
theorem bind (h : FreshChallengeQueries available program)
    (hk : ∀ x keys, FreshChallengeQueries keys (k x)) :
    FreshChallengeQueries available (program >>= k) := by
  induction program using OracleComp.inductionOn generalizing available with
  | pure x => simpa only [LawfulMonad.pure_bind] using hk x available
  | query_bind q next ih =>
    rw [bind_assoc]
    rcases q with q | q | q
    · exact ⟨trivial, fun x => ih x (h.2 x)⟩
    · exact ⟨trivial, fun x => ih x (h.2 x)⟩
    · exact challenge_bind h.1 fun x => ih x (h.2 x)

end FreshChallengeQueries

/-- A handler that issues only coin and world queries produces a simulation with the same
restriction. -/
theorem allQueriesSatisfy_simulateQ_nonChallenge {τ : Type} {source : OracleSpec τ}
    (impl : QueryImpl source (OracleComp (unifSpec + (spec + chal))))
    (program : OracleComp source α) (h : ∀ q, AllQueriesSatisfy (impl q) IsNonChallengeQuery) :
    AllQueriesSatisfy (simulateQ impl program) IsNonChallengeQuery :=
  (allQueriesSatisfy_of_forall (fun _ => True.intro) program).simulateQ fun q _ => h q

/-- A routed prover query addresses the private coin or world slot. -/
theorem proverQuery_nonChallenge (q : (unifSpec + spec).Domain) :
    AllQueriesSatisfy (QueryImpl.proverWithCoins (chal := chal) q) IsNonChallengeQuery := by
  rcases q with q | q
  · change AllQueriesSatisfy (liftM ((unifSpec + (spec + chal)).query (.inl q))) _
    exact (allQueriesSatisfy_query_iff _ _).2 trivial
  · change AllQueriesSatisfy (liftM ((unifSpec + (spec + chal)).query (.inr (.inl q)))) _
    exact (allQueriesSatisfy_query_iff _ _).2 trivial

/-- A routed verifier query addresses the world slot. -/
theorem verifierQuery_nonChallenge (q : spec.Domain) :
    AllQueriesSatisfy (QueryImpl.verifierWithCoins (chal := chal) q) IsNonChallengeQuery :=
  proverQuery_nonChallenge (.inr q)

/-- An oracle verifier routes its world queries and reads its other answers directly. -/
theorem oracleVerifierQuery_nonChallenge {τ : Type} {source : OracleSpec τ}
    (answer : QueryImpl source Id) (q : (spec + source).Domain) :
    AllQueriesSatisfy
      ((QueryImpl.addLift (QueryImpl.verifierWithCoins (chal := chal)) answer :
        QueryImpl (spec + source) (OracleComp (unifSpec + (spec + chal)))) q)
      IsNonChallengeQuery := by
  rcases q with q | q
  · exact verifierQuery_nonChallenge q
  · exact allQueriesSatisfy_pure _ _

/-- A stage restricted to coin and world queries preserves the challenge cache. -/
theorem StatefulOracle.cache_eq_of_mem_support_runStage_nonChallenge
    [DecidableEq κ] [∀ q, SampleableType (chal q)] (world : StatefulOracle spec)
    {program : OracleComp (unifSpec + (spec + chal)) α}
    (h : AllQueriesSatisfy program IsNonChallengeQuery)
    (state : world.State × chal.QueryCache) {result : α × (world.State × chal.QueryCache)}
    (hr : result ∈ support (((world.prod (.cached chal)).runStage program).run state)) :
    result.2.2 = state.2 := by
  refine h.holds_of_mem_support_run_simulateQ (fun st => st.2 = state.2) ?_ rfl hr
  intro q hq st hst x hx
  rcases q with q | q | q
  · change world.State × chal.QueryCache at st
    change unifSpec q × (world.State × chal.QueryCache) at x
    change x ∈ support
      ((liftM (liftM (unifSpec.query q) : ProbComp _) :
        StateT (world.State × chal.QueryCache) ProbComp _).run st) at hx
    rw [liftM_run_StateT, mem_support_bind_iff] at hx
    obtain ⟨answer, _, hx⟩ := hx
    simp only [support_pure, Set.mem_singleton_iff] at hx
    exact hx ▸ hst
  · change x ∈ support
      ((fun r : spec q × world.State => (r.1, r.2, st.2)) <$> (world.impl q).run st.1) at hx
    rw [_root_.support_map] at hx
    obtain ⟨response, _, rfl⟩ := hx
    exact hst
  · exact hq.elim

namespace StatefulOracle

variable [DecidableEq κ] [∀ q, SampleableType (chal.Range q)]

private theorem runStage_query_bind {τ : Type} {signature : OracleSpec τ}
    (oracle : StatefulOracle signature) (q : (unifSpec + signature).Domain)
    (k : (unifSpec + signature).Range q → OracleComp (unifSpec + signature) α)
    (state : oracle.State) :
    (oracle.runStage (liftM ((unifSpec + signature).query q) >>= k)).run' state =
      (((QueryImpl.id' unifSpec).liftTarget (StateT oracle.State ProbComp) + oracle.impl) q).run
        state >>= fun x => (oracle.runStage (k x.1)).run' x.2 := by
  simp only [runStage, StateT.run'_eq, run_simulateQ_query_bind, _root_.map_bind]

/-- Cached and fresh handlers return the same computation when the initial cache is empty on
all the keys available to the program. Each challenge consumes one available key, and neither
coins nor world queries can read or update the challenge cache. -/
theorem runStage_cached_eq_fresh (world : StatefulOracle spec)
    (program : OracleComp (unifSpec + (spec + chal)) α) {available : Set κ}
    (h : FreshChallengeQueries available program)
    (state : world.State) (cache : chal.QueryCache) (hc : ∀ q ∈ available, cache q = none) :
    ((world.prod (.cached chal)).runStage program).run' (state, cache) =
      ((world.prod (.fresh chal)).runStage program).run' (state, PUnit.unit) := by
  induction program using OracleComp.inductionOn generalizing available state cache with
  | pure x => rfl
  | query_bind q k ih =>
    erw [runStage_query_bind, runStage_query_bind]
    rcases q with q | q | q
    · change
        ((liftM (liftM (unifSpec.query q) : ProbComp _) :
          StateT (world.State × chal.QueryCache) ProbComp _).run (state, cache) >>=
            fun x => ((world.prod (.cached chal)).runStage (k x.1)).run' x.2) =
        ((liftM (liftM (unifSpec.query q) : ProbComp _) :
          StateT (world.State × PUnit) ProbComp _).run (state, PUnit.unit) >>=
            fun x => ((world.prod (.fresh chal)).runStage (k x.1)).run' x.2)
      simp only [liftM_run_StateT, bind_assoc, LawfulMonad.pure_bind]
      exact bind_congr fun x => ih x (h.2 x) state cache hc
    · change
        (((fun x : spec q × world.State => (x.1, x.2, cache)) <$> (world.impl q).run state) >>=
          fun x => ((world.prod (.cached chal)).runStage (k x.1)).run' x.2) =
        (((fun x : spec q × world.State => (x.1, x.2, PUnit.unit)) <$>
            (world.impl q).run state) >>= fun x =>
              ((world.prod (.fresh chal)).runStage (k x.1)).run' x.2)
      simp only [bind_map_left]
      exact bind_congr fun x => ih x.1 (h.2 x.1) x.2 cache hc
    · change
        (((fun x : chal q × chal.QueryCache => (x.1, state, x.2)) <$>
            (chal.randomOracle q).run cache) >>= fun x =>
              ((world.prod (.cached chal)).runStage (k x.1)).run' x.2) =
        (((fun x : chal q × PUnit => (x.1, state, x.2)) <$>
            (liftM ($ᵗ chal.Range q : ProbComp _) :
              StateT PUnit ProbComp _).run PUnit.unit) >>= fun x =>
                ((world.prod (.fresh chal)).runStage (k x.1)).run' x.2)
      simp only [randomOracle.run_eq, hc q h.1, liftM_run_StateT, bind_map_left,
        bind_assoc, LawfulMonad.pure_bind]
      exact bind_congr fun x =>
        ih x (h.2 x) state (cache.cacheQuery q x) fun q' hq' => by
          rw [QueryCache.cacheQuery_of_ne cache x (fun e => hq'.2 (Set.mem_singleton_iff.mpr e))]
          exact hc q' hq'.1

/-- A program that queries each challenge key at most once has the same experiment under
lazy caching and fresh uniform answers. The experiment initializes the cache to empty. -/
theorem experiment_cached_eq_fresh (world : StatefulOracle spec)
    (program : OracleComp (unifSpec + (spec + chal)) α)
    (h : FreshChallengeQueries Set.univ program) :
    experiment (world.prod (.cached chal)) program =
      experiment (world.prod (.fresh chal)) program := by
  simp only [experiment, runGame, prod, cached, fresh, ofStateless, bind_assoc,
    LawfulMonad.pure_bind]
  exact bind_congr fun state => runStage_cached_eq_fresh world program h state ∅
    (fun q _ => QueryCache.empty_apply q)

end StatefulOracle

end Interactive
