/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.CachedChallenges
public import ArkLib.Interactive.Security.ChallengeReplay

/-!
# Statement-keyed challenges

One challenge oracle serves every input statement. Its keys combine the input statement with
the challenge node, which identifies the position and the preceding prover messages.

`Legacy/SRKeys.lean` identifies these keys with those of the legacy single-salt game.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM OracleComp OracleSpec
open Interaction.TwoParty.Lens

/-- The challenge specification with one query per input statement and challenge node. -/
abbrev keyedChallengeSpec (StmtIn : Type) (s : Protocol) :
    OracleSpec (StmtIn × ChallengeNode plainSig s) :=
  fun key => challengeSpec plainSig s key.2

variable {ι α S : Type} {ambient : OracleSpec ι} {s : Protocol}

/-- Uniform sampling of the answer to a keyed query uses the sampler for its challenge node. -/
instance keyedChallengeSampleable [∀ q, SampleableType (challengeSpec plainSig s q)]
    (key : S × ChallengeNode plainSig s) : SampleableType (keyedChallengeSpec S s key) :=
  ‹∀ q, SampleableType (challengeSpec plainSig s q)› key.2

/-- Answer an unkeyed challenge query for `stmt` by querying the corresponding keyed challenge. -/
def keyByStatement (stmt : S) :
    QueryImpl (challengeSpec plainSig s) (OracleComp (keyedChallengeSpec S s)) :=
  ⟨fun q => liftM ((keyedChallengeSpec S s).query (stmt, q))⟩

/-- Add `stmt` to each challenge query in a run and pass through private coin and world queries. -/
def keyRunByStatement (stmt : S)
    (program : OracleComp (unifSpec + (ambient + challengeSpec plainSig s)) α) :
    OracleComp (unifSpec + (ambient + keyedChallengeSpec S s)) α :=
  simulateQ ((QueryImpl.addLift (QueryImpl.id' ambient) (keyByStatement stmt)).routeWithCoins)
    program

/-- Statement keying passes the verifier's world queries through unchanged. -/
theorem keyRunByStatement_verifierWithCoins {α : Type}
    (stmt : S) (program : OracleComp ambient α) :
    keyRunByStatement (s := s) stmt (simulateQ QueryImpl.verifierWithCoins program) =
      simulateQ QueryImpl.verifierWithCoins program := by
  unfold keyRunByStatement
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  let keyed : QueryImpl (ambient + challengeSpec plainSig s)
      (OracleComp (ambient + keyedChallengeSpec S s)) :=
    (QueryImpl.id' ambient).addLift (keyByStatement stmt)
  let routed := keyed.routeWithCoins
  exact simulateQ_spec_query routed (.inr (.inl q))

/-- Keying a sequence of computations keys each stage. -/
theorem keyRunByStatement_bind {α β : Type} (stmt : S)
    (p : OracleComp (unifSpec + (ambient + challengeSpec plainSig s)) α)
    (k : α → OracleComp (unifSpec + (ambient + challengeSpec plainSig s)) β) :
    keyRunByStatement stmt (p >>= k) =
      keyRunByStatement stmt p >>= fun a => keyRunByStatement stmt (k a) :=
  simulateQ_bind _ _ _

/-- Keying a pure computation leaves its result unchanged. -/
theorem keyRunByStatement_pure {α : Type} (stmt : S) (x : α) :
    keyRunByStatement (ambient := ambient) (s := s) stmt (pure x) = pure x :=
  simulateQ_pure _ _

/-- Keying a prover's interaction changes the sampler's queries to statement-keyed queries. -/
theorem keyRunByStatement_run {Out : Transcript plainSig s → Type}
    (stmt : S) (p : Prover plainSig (unifSpec + ambient) s Out) :
    keyRunByStatement stmt (Interaction.TwoParty.Lens.run s (p.simulate QueryImpl.proverWithCoins)
      (sampler plainSig s QueryImpl.challengeWithCoins)) =
    Interaction.TwoParty.Lens.run s (p.simulate QueryImpl.proverWithCoins)
      (sampler plainSig s fun q => QueryImpl.challengeWithCoins (stmt, q)) := by
  unfold keyRunByStatement
  rw [simulateQ_run_simulate_sampler]
  congr 1
  congr 1
  ext q
  rcases q with q | q
  · rfl
  · rfl

/-- With fresh challenges, adding a fixed statement to each key gives the same stateful
computation as running the original program. -/
theorem StatefulOracle.runStage_fresh_keyRunByStatement
    [∀ q, SampleableType (challengeSpec plainSig s q)]
    (world : StatefulOracle unifSpec ambient) (stmt : S)
    (program : OracleComp (unifSpec + (ambient + challengeSpec plainSig s)) α) :
    simulateQ (world.prod (.fresh _)).withImports.impl (keyRunByStatement stmt program) =
      simulateQ (world.prod (.fresh _)).withImports.impl program := by
  unfold keyRunByStatement
  rw [simulateQ_withImports_route]
  congr 1
  apply QueryImpl.ext
  intro q
  let keyed := world.prod (.fresh (keyedChallengeSpec S s))
  rcases q with q | q | q
  · rfl
  · change simulateQ keyed.impl
      (liftM ((ambient + keyedChallengeSpec S s).query (.inl q))) = keyed.impl (.inl q)
    exact simulateQ_spec_query _ _
  · change simulateQ keyed.impl
      (liftM ((ambient + keyedChallengeSpec S s).query (.inr (stmt, q)))) =
        keyed.impl (.inr (stmt, q))
    exact simulateQ_spec_query _ _

/-- Keying an interactive run by its statement preserves its law with fresh challenges. -/
theorem Verifier.experiment_fresh_keyRunByStatement
    [∀ q, SampleableType (challengeSpec plainSig s q)]
    {ν : Type} {verifierSpec : OracleSpec ν}
    {T : Path s → Type} {Out : Transcript plainSig s → Type}
    (V : Verifier verifierSpec s S T) (world : StatefulOracle unifSpec ambient) (stmt : S)
    (p : Prover plainSig (unifSpec + ambient) s Out)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    (world.prod (.fresh _)).experiment (keyRunByStatement stmt (V.runWithCoins stmt p embedding)) =
      (world.prod (.fresh _)).experiment (V.runWithCoins stmt p embedding) := by
  unfold StatefulOracle.experiment StatefulOracle.runGame
  rw [StatefulOracle.runStage_fresh_keyRunByStatement world]

/-- The part of the keyed challenge cache for a fixed input statement. -/
def statementCache (stmt : S) (cache : (keyedChallengeSpec S s).QueryCache) :
    (challengeSpec plainSig s).QueryCache :=
  QueryCache.ofFn fun q => cache (stmt, q)

private theorem statementCache_cacheQuery [DecidableEq S] [DecidableEq (ChallengeNode plainSig s)]
    (stmt : S) (cache : (keyedChallengeSpec S s).QueryCache) (q : ChallengeNode plainSig s)
    (x : challengeSpec plainSig s q) :
    statementCache stmt (cache.cacheQuery (stmt, q) x) =
      (statementCache stmt cache).cacheQuery q x := by
  apply QueryCache.ext
  intro other
  by_cases eq : other = q
  · subst other
    change (cache.cacheQuery (stmt, q) x) (stmt, q) = _
    simp only [QueryCache.cacheQuery_self]
  · change (cache.cacheQuery (stmt, q) x) (stmt, other) = _
    rw [QueryCache.cacheQuery_of_ne _ _ (fun h => eq (congrArg Prod.snd h)),
      QueryCache.cacheQuery_of_ne _ _ eq]
    rfl

section Cached

variable [DecidableEq S] [DecidableEq (ChallengeNode plainSig s)]
  [∀ q, SampleableType (challengeSpec plainSig s q)]

/-- At a fixed statement, the keyed cache has the same transitions as the unkeyed cache.
The projection keeps the world state and the entries for that statement. -/
theorem StatefulOracle.runStage_cached_keyRunByStatement
    (world : StatefulOracle unifSpec ambient) (stmt : S)
    (program : OracleComp (unifSpec + (ambient + challengeSpec plainSig s)) α)
    (state : world.State × (keyedChallengeSpec S s).QueryCache) :
    (fun result => (result.1, result.2.1, statementCache stmt result.2.2)) <$>
      (simulateQ (world.prod (.cached _)).withImports.impl
        (keyRunByStatement stmt program)).run state =
      (simulateQ (world.prod (.cached _)).withImports.impl program).run
        (state.1, statementCache stmt state.2) := by
  unfold keyRunByStatement
  rw [simulateQ_withImports_route]
  let proj (st : world.State × (keyedChallengeSpec S s).QueryCache) :=
    (st.1, statementCache stmt st.2)
  refine map_run_simulateQ_eq_of_query_map_eq _ _ proj ?_ program state
  rintro (q | q | q) ⟨st, cache⟩
  · change Prod.map id proj <$> ((liftM (liftM (unifSpec.query q) : ProbComp _) :
      StateT (world.State × (keyedChallengeSpec S s).QueryCache) ProbComp _).run (st, cache)) =
      (liftM (liftM (unifSpec.query q) : ProbComp _) :
        StateT (world.State × (challengeSpec plainSig s).QueryCache) ProbComp _).run
          (proj (st, cache))
    simp only [liftM_run_StateT, _root_.map_bind, LawfulApplicative.map_pure, Prod.map_apply, id_eq]
  · change Prod.map id proj <$>
      ((simulateQ (world.prod (.cached (keyedChallengeSpec S s))).impl
        (liftM ((ambient + keyedChallengeSpec S s).query (.inl q)))).run (st, cache)) = _
    rw [simulateQ_spec_query]
    change Prod.map id proj <$> ((fun r : ambient q × world.State => (r.1, r.2, cache)) <$>
      (world.impl q).run st) =
      (fun r : ambient q × world.State => (r.1, r.2, statementCache stmt cache)) <$>
        (world.impl q).run st
    rw [Functor.map_map]
    rfl
  · change Prod.map id proj <$>
      ((simulateQ (world.prod (.cached (keyedChallengeSpec S s))).impl
        (liftM ((ambient + keyedChallengeSpec S s).query (.inr (stmt, q))))).run (st, cache)) = _
    rw [simulateQ_spec_query]
    change Prod.map id proj <$>
      ((fun r => (r.1, st, r.2)) <$>
        ((keyedChallengeSpec S s).randomOracle (stmt, q)).run cache) =
      (fun r => (r.1, st, r.2)) <$>
        ((challengeSpec plainSig s).randomOracle q).run (statementCache stmt cache)
    rw [Functor.map_map, randomOracle.run_eq, randomOracle.run_eq]
    rw [show statementCache stmt cache q = cache (stmt, q) from rfl]
    split
    · simp only [LawfulApplicative.map_pure]
      rfl
    · simp only [_root_.map_bind, LawfulApplicative.map_pure]
      apply bind_congr
      intro x
      change pure (x, st, statementCache stmt (cache.cacheQuery (stmt, q) x)) =
        pure (x, st, (statementCache stmt cache).cacheQuery q x)
      rw [statementCache_cacheQuery]

/-- In the empty-cache experiment, keying an interactive run by its statement preserves its law. -/
theorem Verifier.experiment_cached_keyRunByStatement
    {ν : Type} {verifierSpec : OracleSpec ν}
    {T : Path s → Type} {Out : Transcript plainSig s → Type}
    (V : Verifier verifierSpec s S T) (world : StatefulOracle unifSpec ambient) (stmt : S)
    (p : Prover plainSig (unifSpec + ambient) s Out)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    (world.prod (.cached _)).experiment (keyRunByStatement stmt (V.runWithCoins stmt p embedding)) =
      (world.prod (.cached _)).experiment (V.runWithCoins stmt p embedding) := by
  simp only [StatefulOracle.experiment, StatefulOracle.runGame, StatefulOracle.prod,
    StatefulOracle.cached, StatefulOracle.ofHandler, bind_assoc, LawfulMonad.pure_bind]
  apply bind_congr
  intro st
  change (simulateQ (world.prod (.cached _)).withImports.impl
    (keyRunByStatement stmt (V.runWithCoins stmt p embedding))).run'
      (st, (∅ : (keyedChallengeSpec S s).QueryCache)) =
      (simulateQ (world.prod (.cached _)).withImports.impl (V.runWithCoins stmt p embedding)).run'
        (st, (∅ : (challengeSpec plainSig s).QueryCache))
  have eq := congrArg (fun run => Prod.fst <$> run)
    (StatefulOracle.runStage_cached_keyRunByStatement world stmt
      (V.runWithCoins stmt p embedding) (st, ∅))
  have empty : statementCache stmt (∅ : (keyedChallengeSpec S s).QueryCache) = ∅ := by
    apply QueryCache.ext
    intro q
    rfl
  erw [StateT.run'_eq, StateT.run'_eq]
  simp only [Functor.map_map, empty] at eq
  exact eq

/-- A run with the initially empty keyed cache has the law of an interactive run with fresh
challenges. The sampler visits each challenge node at most once. -/
theorem Verifier.experiment_cached_keyRunByStatement_eq_fresh
    {ν : Type} {verifierSpec : OracleSpec ν}
    {T : Path s → Type} {Out : Transcript plainSig s → Type}
    (V : Verifier verifierSpec s S T) (world : StatefulOracle unifSpec ambient) (stmt : S)
    (p : Prover plainSig (unifSpec + ambient) s Out)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    (world.prod (.cached _)).experiment (keyRunByStatement stmt (V.runWithCoins stmt p embedding)) =
      (world.prod (.fresh _)).experiment (V.runWithCoins stmt p embedding) := by
  rw [V.experiment_cached_keyRunByStatement world stmt p embedding]
  exact world.experiment_cached_eq_fresh _ (V.freshChallengeQueries_runWithCoins stmt p embedding)

/-- In every supported result of a keyed run, the final cache contains each transcript
challenge answer at the key formed by the input statement and the challenge node. -/
theorem cache_hits_of_mem_support_keyed_run (world : StatefulOracle unifSpec ambient)
    {Out : Transcript plainSig s → Type} (stmt : S)
    (p : Prover plainSig (unifSpec + ambient) s Out)
    (st : world.State × (keyedChallengeSpec S s).QueryCache)
    {z : ((tr : Transcript plainSig s) × Out tr × Unit) ×
      (world.State × (keyedChallengeSpec S s).QueryCache)}
    (hz : z ∈ support ((simulateQ (world.prod (.cached _)).withImports.impl
      (keyRunByStatement stmt (Interaction.TwoParty.Lens.run s
        (p.simulate QueryImpl.proverWithCoins)
        (sampler plainSig s QueryImpl.challengeWithCoins)))).run st)) :
    ∀ e ∈ z.1.1.challengeEntries, z.2.2 (stmt, e.1) = some e.2 := by
  let program := Interaction.TwoParty.Lens.run s (p.simulate QueryImpl.proverWithCoins)
    (sampler plainSig s QueryImpl.challengeWithCoins)
  have hproj : (z.1, z.2.1, statementCache stmt z.2.2) ∈
      support ((simulateQ (world.prod (.cached _)).withImports.impl program).run
        (st.1, statementCache stmt st.2)) := by
    rw [← StatefulOracle.runStage_cached_keyRunByStatement world stmt program st]
    erw [_root_.support_map]
    exact ⟨z, hz, rfl⟩
  have hcache := cache_eq_of_mem_support_cached_run world p
    (st.1, statementCache stmt st.2) hproj
  intro e he
  change statementCache stmt z.2.2 e.1 = some e.2
  exact (congrArg (fun c : (challengeSpec plainSig s).QueryCache => c e.1) hcache).trans
    (z.1.1.foldl_challengeEntries_lookup_eq_some _ he)

end Cached

end Interactive
