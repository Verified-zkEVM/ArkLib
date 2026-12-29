/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Security.CachedChallenges
public import ArkLib.Interactive.Security.StateRestoration.Completion

/-!
# Honest execution in the state-restoration game

A classical prover strategy plays the protocol on a fixed statement against fresh or cached
challenges. `keyRunByStatement` keys each of its challenge queries by that statement. With fresh
challenges, and with the initially empty cache, keying preserves the distribution of the run.

`SRProver.ofProverStrategy` runs the strategy against the keyed sampler and returns its path. The
game then reads the same challenges from the cache before the verifier decides.
`Verifier.experiment_srGame_ofProverStrategy` shows that the game gives the non-adaptive cached
experiment at the fixed input.

The Fiat–Shamir compiler uses these results for completeness. This file is not part of the proof
of the main theorem.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

/-! ### Keying a classical run by its statement -/

section Keyed

variable {ι α StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}

/-- Add `stmt` to each challenge query in a run and pass through private coin and world queries. -/
def keyRunByStatement (stmt : StmtIn)
    (program : OracleComp (unifSpec + (ambient + challengeSpec plainRoles protocol)) α) :
    OracleComp (unifSpec + (ambient + keyedChallengeSpec StmtIn protocol)) α :=
  simulateQ ((QueryImpl.addLift (QueryImpl.id' ambient) (keyByStatement stmt)).routeWithCoins)
    program

/-- Statement keying passes the verifier's world queries through unchanged. -/
theorem keyRunByStatement_verifierWithCoins {α : Type}
    (stmt : StmtIn) (program : OracleComp ambient α) :
    keyRunByStatement (protocol := protocol) stmt (simulateQ QueryImpl.verifierWithCoins program) =
      simulateQ QueryImpl.verifierWithCoins program := by
  unfold keyRunByStatement
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  let keyed : QueryImpl (ambient + challengeSpec plainRoles protocol)
      (OracleComp (ambient + keyedChallengeSpec StmtIn protocol)) :=
    (QueryImpl.id' ambient).addLift (keyByStatement stmt)
  let routed := keyed.routeWithCoins
  exact simulateQ_spec_query routed (.inr (.inl q))

/-- Keying a sequence of computations keys each stage. -/
theorem keyRunByStatement_bind {α β : Type} (stmt : StmtIn)
    (p : OracleComp (unifSpec + (ambient + challengeSpec plainRoles protocol)) α)
    (k : α → OracleComp (unifSpec + (ambient + challengeSpec plainRoles protocol)) β) :
    keyRunByStatement stmt (p >>= k) =
      keyRunByStatement stmt p >>= fun a => keyRunByStatement stmt (k a) :=
  simulateQ_bind _ _ _

/-- Keying a pure computation leaves its result unchanged. -/
theorem keyRunByStatement_pure {α : Type} (stmt : StmtIn) (x : α) :
    keyRunByStatement (ambient := ambient) (protocol := protocol) stmt (pure x) = pure x :=
  simulateQ_pure _ _

/-- Keying a prover's interaction changes the sampler's queries to statement-keyed queries. -/
theorem keyRunByStatement_run {ProverOut : Transcript protocol → Type}
    (stmt : StmtIn) (p : ProverStrategy (unifSpec + ambient) protocol ProverOut) :
    keyRunByStatement stmt (Interaction.TwoParty.Lens.run protocol
      (p.simulate QueryImpl.proverWithCoins)
      (sampler plainRoles protocol QueryImpl.challengeWithCoins)) =
    Interaction.TwoParty.Lens.run protocol (p.simulate QueryImpl.proverWithCoins)
      (sampler plainRoles protocol fun q => QueryImpl.challengeWithCoins (stmt, q)) := by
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
    [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
    (world : StatefulOracle unifSpec ambient) (stmt : StmtIn)
    (program : OracleComp (unifSpec + (ambient + challengeSpec plainRoles protocol)) α) :
    simulateQ (world.prod (.fresh _)).withImports.impl (keyRunByStatement stmt program) =
      simulateQ (world.prod (.fresh _)).withImports.impl program := by
  unfold keyRunByStatement
  rw [simulateQ_withImports_route]
  congr 1
  apply QueryImpl.ext
  intro q
  let keyed := world.prod (.fresh (keyedChallengeSpec StmtIn protocol))
  rcases q with q | q | q
  · rfl
  · change simulateQ keyed.impl
      (liftM ((ambient + keyedChallengeSpec StmtIn protocol).query (.inl q))) = keyed.impl (.inl q)
    exact simulateQ_spec_query _ _
  · change simulateQ keyed.impl
      (liftM ((ambient + keyedChallengeSpec StmtIn protocol).query (.inr (stmt, q)))) =
        keyed.impl (.inr (stmt, q))
    exact simulateQ_spec_query _ _

/-- Keying an interactive run by its statement preserves its distribution with fresh challenges. -/
theorem Verifier.experiment_fresh_keyRunByStatement
    [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
    {ν : Type} {verifierSpec : OracleSpec ν}
    {StmtOut : Type} {ProverOut : Transcript protocol → Type}
    (V : Verifier verifierSpec protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
      (stmt : StmtIn)
    (p : ProverStrategy (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    (world.prod (.fresh _)).experiment (keyRunByStatement stmt (V.runWithCoins stmt p embedding)) =
      (world.prod (.fresh _)).experiment (V.runWithCoins stmt p embedding) := by
  unfold StatefulOracle.experiment StatefulOracle.runGame
  rw [StatefulOracle.runStage_fresh_keyRunByStatement world]

/-- The part of the keyed challenge cache for a fixed input statement. -/
def statementCache (stmt : StmtIn) (cache : (keyedChallengeSpec StmtIn protocol).QueryCache) :
    (challengeSpec plainRoles protocol).QueryCache :=
  QueryCache.ofFn fun q => cache (stmt, q)

private theorem statementCache_cacheQuery [DecidableEq StmtIn] [DecidableEq (ChallengeNode
    plainRoles protocol)]
    (stmt : StmtIn) (cache : (keyedChallengeSpec StmtIn protocol).QueryCache) (q : ChallengeNode
      plainRoles protocol)
    (x : challengeSpec plainRoles protocol q) :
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

variable [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ q, SampleableType (challengeSpec plainRoles protocol q)]

/-- At a fixed statement, the keyed cache has the same transitions as the unkeyed cache.
The projection keeps the world state and the entries for that statement. -/
theorem StatefulOracle.runStage_cached_keyRunByStatement
    (world : StatefulOracle unifSpec ambient) (stmt : StmtIn)
    (program : OracleComp (unifSpec + (ambient + challengeSpec plainRoles protocol)) α)
    (state : world.State × (keyedChallengeSpec StmtIn protocol).QueryCache) :
    (fun result => (result.1, result.2.1, statementCache stmt result.2.2)) <$>
      (simulateQ (world.prod (.cached _)).withImports.impl
        (keyRunByStatement stmt program)).run state =
      (simulateQ (world.prod (.cached _)).withImports.impl program).run
        (state.1, statementCache stmt state.2) := by
  unfold keyRunByStatement
  rw [simulateQ_withImports_route]
  let proj (st : world.State × (keyedChallengeSpec StmtIn protocol).QueryCache) :=
    (st.1, statementCache stmt st.2)
  refine map_run_simulateQ_eq_of_query_map_eq _ _ proj ?_ program state
  rintro (q | q | q) ⟨st, cache⟩
  · change Prod.map id proj <$> ((liftM (liftM (unifSpec.query q) : ProbComp _) :
      StateT (world.State × (keyedChallengeSpec StmtIn protocol).QueryCache) ProbComp _).run (st,
        cache)) =
      (liftM (liftM (unifSpec.query q) : ProbComp _) :
        StateT (world.State × (challengeSpec plainRoles protocol).QueryCache) ProbComp _).run
          (proj (st, cache))
    simp only [liftM_run_StateT, _root_.map_bind, LawfulApplicative.map_pure, Prod.map_apply, id_eq]
  · change Prod.map id proj <$>
      ((simulateQ (world.prod (.cached (keyedChallengeSpec StmtIn protocol))).impl
        (liftM ((ambient + keyedChallengeSpec StmtIn protocol).query (.inl q)))).run (st, cache))
          = _
    rw [simulateQ_spec_query]
    change Prod.map id proj <$> ((fun r : ambient q × world.State => (r.1, r.2, cache)) <$>
      (world.impl q).run st) =
      (fun r : ambient q × world.State => (r.1, r.2, statementCache stmt cache)) <$>
        (world.impl q).run st
    rw [Functor.map_map]
    rfl
  · change Prod.map id proj <$>
      ((simulateQ (world.prod (.cached (keyedChallengeSpec StmtIn protocol))).impl
        (liftM ((ambient + keyedChallengeSpec StmtIn protocol).query (.inr (stmt, q))))).run (st,
          cache)) = _
    rw [simulateQ_spec_query]
    change Prod.map id proj <$>
      ((fun r => (r.1, st, r.2)) <$>
        ((keyedChallengeSpec StmtIn protocol).randomOracle (stmt, q)).run cache) =
      (fun r => (r.1, st, r.2)) <$>
        ((challengeSpec plainRoles protocol).randomOracle q).run (statementCache stmt cache)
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

/-- In the empty-cache experiment, keying an interactive run by its statement preserves its
distribution. -/
theorem Verifier.experiment_cached_keyRunByStatement
    {ν : Type} {verifierSpec : OracleSpec ν}
    {StmtOut : Type} {ProverOut : Transcript protocol → Type}
    (V : Verifier verifierSpec protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
      (stmt : StmtIn)
    (p : ProverStrategy (unifSpec + ambient) protocol ProverOut)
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
      (st, (∅ : (keyedChallengeSpec StmtIn protocol).QueryCache)) =
      (simulateQ (world.prod (.cached _)).withImports.impl (V.runWithCoins stmt p embedding)).run'
        (st, (∅ : (challengeSpec plainRoles protocol).QueryCache))
  have eq := congrArg (fun run => Prod.fst <$> run)
    (StatefulOracle.runStage_cached_keyRunByStatement world stmt
      (V.runWithCoins stmt p embedding) (st, ∅))
  have empty : statementCache stmt (∅ : (keyedChallengeSpec StmtIn protocol).QueryCache) = ∅ := by
    apply QueryCache.ext
    intro q
    rfl
  erw [StateT.run'_eq, StateT.run'_eq]
  simp only [Functor.map_map, empty] at eq
  exact eq

/-- A run with the initially empty keyed cache has the distribution of an interactive run with
fresh challenges. The sampler visits each challenge node at most once. -/
theorem Verifier.experiment_cached_keyRunByStatement_eq_fresh
    {ν : Type} {verifierSpec : OracleSpec ν}
    {StmtOut : Type} {ProverOut : Transcript protocol → Type}
    (V : Verifier verifierSpec protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
      (stmt : StmtIn)
    (p : ProverStrategy (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    (world.prod (.cached _)).experiment (keyRunByStatement stmt (V.runWithCoins stmt p embedding)) =
      (world.prod (.fresh _)).experiment (V.runWithCoins stmt p embedding) := by
  rw [V.experiment_cached_keyRunByStatement world stmt p embedding]
  exact world.experiment_cached_eq_fresh _ (V.freshChallengeQueries_runWithCoins stmt p embedding)

/-- In every supported result of a keyed run, the final cache contains each transcript
challenge answer at the key formed by the input statement and the challenge node. -/
theorem cache_hits_of_mem_support_keyed_run (world : StatefulOracle unifSpec ambient)
    {ProverOut : Transcript protocol → Type} (stmt : StmtIn)
    (p : ProverStrategy (unifSpec + ambient) protocol ProverOut)
    (st : world.State × (keyedChallengeSpec StmtIn protocol).QueryCache)
    {z : ((tr : Transcript protocol) × ProverOut tr × Unit) ×
      (world.State × (keyedChallengeSpec StmtIn protocol).QueryCache)}
    (hz : z ∈ support ((simulateQ (world.prod (.cached _)).withImports.impl
      (keyRunByStatement stmt (Interaction.TwoParty.Lens.run protocol
        (p.simulate QueryImpl.proverWithCoins)
        (sampler plainRoles protocol QueryImpl.challengeWithCoins)))).run st)) :
    ∀ e ∈ z.1.1.challengeEntries, z.2.2 (stmt, e.1) = some e.2 := by
  let program := Interaction.TwoParty.Lens.run protocol (p.simulate QueryImpl.proverWithCoins)
    (sampler plainRoles protocol QueryImpl.challengeWithCoins)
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
  exact (congrArg (fun c : (challengeSpec plainRoles protocol).QueryCache => c e.1) hcache).trans
    (z.1.1.foldl_challengeEntries_lookup_eq_some _ he)

end Cached

end Keyed

/-! ### Completion after a keyed run -/

section Complete

variable {StmtIn : Type} {protocol : ProtocolSpec} [DecidableEq StmtIn] [DecidableEq (ChallengeNode
    plainRoles protocol)]
  [∀ q, SampleableType (challengeSpec plainRoles protocol q)]

/-- At each support point of the keyed prover run, completion reuses the transcript's challenges
and preserves the world state and challenge cache. -/
theorem StatefulOracle.runStage_complete_of_mem_support_keyed_run
    {ι : Type} {ambient : OracleSpec ι} {ProverOut : Transcript protocol → Type}
    (world : StatefulOracle unifSpec ambient) (stmt : StmtIn)
    (p : ProverStrategy (unifSpec + ambient) protocol ProverOut)
    (state : world.State × (keyedChallengeSpec StmtIn protocol).QueryCache)
    {z : ((tr : Transcript protocol) × ProverOut tr × Unit) ×
      (world.State × (keyedChallengeSpec StmtIn protocol).QueryCache)}
    (hz : z ∈ support ((simulateQ (world.prod (.cached _)).withImports.impl
      (keyRunByStatement stmt (Interaction.TwoParty.Lens.run protocol
        (p.simulate QueryImpl.proverWithCoins)
        (sampler plainRoles protocol QueryImpl.challengeWithCoins)))).run state)) :
    (simulateQ (world.prod (.cached _)).withImports.impl
      (simulateQ QueryImpl.challengeWithCoins (complete stmt z.1.1.path))).run z.2 =
      pure ((⟨z.1.1, rfl⟩ : TranscriptAt plainRoles protocol z.1.1.path), z.2) := by
  have hit := cache_hits_of_mem_support_keyed_run world stmt p state hz
  erw [StatefulOracle.runStage_complete world (.cached _), complete_cached stmt z.1.1 z.2.2 hit,
    LawfulApplicative.map_pure]

/-- Completing the prover's path from the statement-keyed cache before deciding gives the same
`pack` result and final state as deciding from the prover's transcript. -/
theorem Verifier.runStage_complete_then_verify
    {ι κ α : Type} {ambient : OracleSpec ι} {verifierSpec : OracleSpec κ}
    {StmtOut : Type} {ProverOut : Transcript protocol → Type}
    (V : Verifier verifierSpec protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
      (stmt : StmtIn)
    (p : ProverStrategy (unifSpec + ambient) protocol ProverOut)
    (state : world.State × (keyedChallengeSpec StmtIn protocol).QueryCache)
    (pack : ∀ tr, ProverOut tr → TranscriptAt plainRoles protocol tr.path → Option StmtOut →
      α)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    (simulateQ (world.prod (.cached _)).withImports.impl (do
      let ⟨tr, out, _⟩ ← keyRunByStatement stmt (Interaction.TwoParty.Lens.run protocol
        (p.simulate QueryImpl.proverWithCoins)
        (sampler plainRoles protocol QueryImpl.challengeWithCoins))
      let view ← simulateQ QueryImpl.challengeWithCoins (complete stmt (Generic.Transcript.path tr))
      let verdict ← simulateQ QueryImpl.verifierWithCoins
        ((V.liftWorld embedding).verify stmt view.val).run
      pure (pack tr out view verdict))).run state =
    (simulateQ (world.prod (.cached _)).withImports.impl
      ((fun obs : Outcome plainRoles protocol ProverOut StmtOut =>
        pack obs.1 obs.2.1 ⟨obs.1, rfl⟩ obs.2.2) <$>
          keyRunByStatement stmt (V.runWithCoins stmt p embedding))).run state := by
  rw [Verifier.runWithCoins, keyRunByStatement_bind, _root_.map_bind]
  erw [simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
  apply bind_congr_of_forall_mem_support
  rintro ⟨⟨tr, out, ⟨⟩⟩, afterProver⟩ hz
  dsimp only
  erw [simulateQ_bind, StateT.run_bind,
    StatefulOracle.runStage_complete_of_mem_support_keyed_run world stmt p state hz,
    LawfulMonad.pure_bind]
  erw [keyRunByStatement_bind, keyRunByStatement_verifierWithCoins]
  simp only [keyRunByStatement_pure, _root_.map_bind, LawfulApplicative.map_pure]

end Complete

/-! ### Honest provers -/

variable {ι κ : Type} {ambient : OracleSpec ι} {verifierSpec : OracleSpec κ}
  {protocol' : ProtocolSpec} {StmtIn : Type} {StmtOut : Type} {Out : StmtIn → Path
    protocol' → Type}

/-- Use the messages and output of a prover strategy that plays the protocol on a fixed
statement. -/
def SRProver.ofProverStrategy (stmt : StmtIn)
    (p : ProverStrategy (unifSpec + ambient) protocol' (fun tr => Out stmt tr.path)) :
    SRProver ambient StmtIn protocol' Out :=
  (fun z => ⟨stmt, (Generic.Transcript.path z.1), z.2.1⟩) <$>
    keyRunByStatement stmt (Interaction.TwoParty.Lens.run protocol'
      (p.simulate QueryImpl.proverWithCoins)
      (sampler plainRoles protocol' QueryImpl.challengeWithCoins))

/-- Retain the transcript-indexed output of a prover strategy together with the transcript that
types it. -/
def SRProver.ofTranscriptProverStrategy {Payload : Transcript protocol' → Type} (stmt : StmtIn)
    (p : ProverStrategy (unifSpec + ambient) protocol' Payload) :
    SRProver ambient StmtIn protocol' (fun _ path => (view : TranscriptAt plainRoles protocol' path)
      × Payload view.val) :=
  SRProver.ofProverStrategy
    (Out := fun _ path => (view : TranscriptAt plainRoles protocol' path) × Payload view.val) stmt
    (Strategy.mapOutput (fun tr output => ⟨⟨tr, rfl⟩, output⟩) p)

/-- Keep the input statement, transcript, prover output and verdict of a state-restoration run. -/
def SROutcome.toOutcome (result : SROutcome ambient StmtIn protocol' Out StmtOut) :
    (stmt : StmtIn) × Outcome plainRoles protocol' (fun tr => Out stmt tr.path) StmtOut :=
  ⟨result.stmt, result.view.val,
    cast (congrArg (Out result.stmt) result.view.property.symm) result.proverOut,
    result.verdict⟩

private theorem simulateQ_withQueryLog_bind_fst {ι₀ ι₁ α β : Type}
    {spec₀ : OracleSpec ι₀} {spec₁ : OracleSpec ι₁}
    (impl : QueryImpl spec₀ (OracleComp spec₁)) (program : OracleComp spec₀ α)
    (k : α → OracleComp spec₁ β) :
    (simulateQ impl program.withQueryLog >>= fun z => k z.1) =
      simulateQ impl program >>= k := by
  have dropLog : Prod.fst <$> program.withQueryLog = program :=
    loggingOracle.fst_map_run_simulateQ program
  rw [← bind_map_left Prod.fst, ← simulateQ_map, dropLog]

private theorem map_srGame_ofProverStrategy (V : Verifier verifierSpec protocol' StmtIn StmtOut)
    (stmt : StmtIn)
    (p : ProverStrategy (unifSpec + ambient) protocol' (fun tr => Out stmt tr.path))
    (embedding : verifierSpec ⊂ₒ ambient) :
    SROutcome.toOutcome <$> srGame V (SRProver.ofProverStrategy stmt p) embedding = (do
      let ⟨tr, out, _⟩ ← keyRunByStatement stmt
        (Interaction.TwoParty.Lens.run protocol' (p.simulate QueryImpl.proverWithCoins)
          (sampler plainRoles protocol' QueryImpl.challengeWithCoins))
      let view ← simulateQ QueryImpl.challengeWithCoins (complete stmt (Generic.Transcript.path tr))
      let verdict ← simulateQ QueryImpl.verifierWithCoins
        ((V.liftWorld embedding).verify stmt view.val).run
      pure ⟨stmt, view.val, cast (congrArg (Out stmt) view.property.symm) out, verdict⟩) := by
  let finish (z : (stmt : StmtIn) × (path : Path protocol') × Out stmt path) :
      OracleComp (unifSpec + (ambient + keyedChallengeSpec StmtIn protocol'))
        ((stmt : StmtIn) × Outcome plainRoles protocol' (fun tr => Out stmt tr.path) StmtOut) := do
    let view ← simulateQ QueryImpl.challengeWithCoins (complete z.1 z.2.1)
    let decision := ((V.liftWorld embedding).verify z.1 view.val).run
    let ⟨verdict, _⟩ ← simulateQ QueryImpl.verifierWithCoins decision.withQueryLog
    pure ⟨z.1, view.val, cast (congrArg (Out z.1) view.property.symm) z.2.2, verdict⟩
  simp only [srGame, _root_.map_bind, LawfulApplicative.map_pure, SROutcome.toOutcome]
  change ((SRProver.ofProverStrategy stmt p).withQueryLog >>= fun z => finish z.1) = _
  have dropLog : ((SRProver.ofProverStrategy stmt p).withQueryLog >>= fun z => finish z.1) =
      SRProver.ofProverStrategy stmt p >>= finish :=
    loggingOracle.run_simulateQ_bind_fst (SRProver.ofProverStrategy stmt p) finish
  erw [dropLog, SRProver.ofProverStrategy, bind_map_left]
  apply bind_congr
  rintro ⟨tr, out, ⟨⟩⟩
  dsimp only
  apply bind_congr
  intro view
  let decision := ((V.liftWorld embedding).verify stmt view.val).run
  let pack (verdict : Option StmtOut) :
      (stmt : StmtIn) × Outcome plainRoles protocol' (fun tr => Out stmt tr.path) StmtOut :=
    ⟨stmt, view.val, cast (congrArg (Out stmt) view.property.symm) out, verdict⟩
  exact simulateQ_withQueryLog_bind_fst QueryImpl.verifierWithCoins decision
    (fun v => pure (pack v))

private theorem runWithCoins_mapOutput {A B : Transcript protocol' → Type}
    (V : Verifier verifierSpec protocol' StmtIn StmtOut) (stmt : StmtIn) (f : ∀ tr, A tr → B tr)
    (p : ProverStrategy (unifSpec + ambient) protocol' A) (embedding : verifierSpec ⊂ₒ ambient) :
    V.runWithCoins stmt (Strategy.mapOutput f p) embedding =
      (fun obs => ⟨obs.1, f obs.1 obs.2.1, obs.2.2⟩) <$>
        V.runWithCoins stmt p embedding := by
  rw [Verifier.runWithCoins, Verifier.runWithCoins, Generic.ProverStrategy.simulate_mapOutput,
    run_mapOutput_focal, bind_map_left, _root_.map_bind]
  apply bind_congr
  rintro ⟨tr, output, ⟨⟩⟩
  simp only [_root_.map_bind, LawfulApplicative.map_pure]

section Cached

variable [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol')]
  [∀ q, SampleableType (challengeSpec plainRoles protocol' q)]

/-- Completing the messages of an interactive prover gives the same outcome and final state
as its keyed cached run. The projection keeps the input and outcome and drops the two logs. -/
theorem Verifier.runStage_srGame_ofProverStrategy
    (V : Verifier verifierSpec protocol' StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient) (stmt : StmtIn)
    (p : ProverStrategy (unifSpec + ambient) protocol' (fun tr => Out stmt tr.path))
    (state : world.State × (keyedChallengeSpec StmtIn protocol').QueryCache)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    (simulateQ (world.prod (.cached _)).withImports.impl
      (SROutcome.toOutcome <$> srGame V (SRProver.ofProverStrategy stmt p) embedding)).run state =
      (simulateQ (world.prod (.cached _)).withImports.impl
        ((Sigma.mk stmt) <$> keyRunByStatement stmt (V.runWithCoins stmt p embedding))).run
        state := by
  rw [map_srGame_ofProverStrategy]
  exact V.runStage_complete_then_verify
    (α := (stmt' : StmtIn) × Outcome plainRoles protocol' (fun tr => Out stmt' tr.path) StmtOut)
      world stmt p state
    (fun _ out view verdict =>
      ⟨stmt, view.val, cast (congrArg (Out stmt) view.property.symm) out, verdict⟩) embedding

/-- Running state restoration on the messages of an interactive prover gives the same joint
distribution of statement and outcome as running that prover with cached challenges at the fixed
input. -/
theorem Verifier.experiment_srGame_ofProverStrategy
    (V : Verifier verifierSpec protocol' StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient) (stmt : StmtIn)
    (p : ProverStrategy (unifSpec + ambient) protocol' (fun tr => Out stmt tr.path))
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    SROutcome.toOutcome <$> (world.prod (.cached _)).experiment
      (srGame V (SRProver.ofProverStrategy stmt p) embedding) =
      (Sigma.mk stmt) <$>
        (world.prod (.cached _)).experiment (V.runWithCoins stmt p embedding) := by
  rw [← V.experiment_cached_keyRunByStatement world stmt p embedding,
    ← StatefulOracle.experiment_map, ← StatefulOracle.experiment_map]
  unfold StatefulOracle.experiment StatefulOracle.runGame
  apply bind_congr
  intro state
  simp only [StateT.run'_eq, V.runStage_srGame_ofProverStrategy world stmt p state embedding]

/-- For a prover with transcript-dependent output, the state-restoration experiment has the
distribution of the ordinary cached run with the fixed input and completed view attached to its
result. -/
theorem Verifier.experiment_srGame_ofTranscriptProverStrategy {Payload : Transcript protocol' →
    Type}
    (V : Verifier verifierSpec protocol' StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
      (stmt : StmtIn)
    (p : ProverStrategy (unifSpec + ambient) protocol' Payload)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    SROutcome.toOutcome <$> (world.prod (.cached _)).experiment
      (srGame V (SRProver.ofTranscriptProverStrategy stmt p) embedding) =
      (fun obs : Outcome plainRoles protocol' Payload StmtOut =>
        ⟨stmt, obs.1, ⟨⟨obs.1, rfl⟩, obs.2.1⟩, obs.2.2⟩) <$>
        (world.prod (.cached _)).experiment (V.runWithCoins stmt p embedding) := by
  unfold SRProver.ofTranscriptProverStrategy
  have agreement := V.experiment_srGame_ofProverStrategy
    (Out := fun _ path => (view : TranscriptAt plainRoles protocol' path) × Payload view.val) world
    stmt (Strategy.mapOutput (fun tr out => ⟨⟨tr, rfl⟩, out⟩) p) embedding
  erw [agreement, runWithCoins_mapOutput, StatefulOracle.experiment_map, Functor.map_map]

end Cached

end Interactive
