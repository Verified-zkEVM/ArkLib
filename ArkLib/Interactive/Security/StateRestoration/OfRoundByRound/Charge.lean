/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Security.Model
public import ArkLib.Interactive.Security.StateRestoration.OfRoundByRound.BadKey
public import ArkLib.Interactive.Security.StateRestoration.OfRoundByRound.Trace
public import ArkLib.ToVCVio.QueryBound
public import VCVio.OracleComp.QueryTracking.CostModel.Simulation
public import VCVio.OracleComp.QueryTracking.RandomOracle.ExpectedFreshQueryInfinite

/-!
# Step 3: the union bound over the charged keys

This is the third step of the proof of `Verifier.srSoundness_of_rbrSoundness`.

`StatefulOracle.prEvent_cached_le_of_bad_queries` bounds an event in a cached experiment by the
worst-case charge of its keyed queries. It applies when each run satisfying the event, against
any fixed answer table, puts a bad key in its final cache, and each key's charge bounds the
probability that it is bad under uniform resampling. Prover coins and world queries carry zero
charge. The lemma is generic over the keyed oracle.

`srGame_worstCaseCostBound` charges each keyed query of the game by its node error. The game then
costs at most the prover's query budget times the supremum of the node errors, plus the supremum
over completion paths of the sum of the node errors on the path. `srGame_prEvent_le_of_bad_entries`
combines the two with step 1 (`OfRoundByRound/Trace`). An event has probability at most that
bound if it implies a bad challenge entry for every outcome and every answer table that satisfy
the two conclusions of step 1.
-/

@[expose] public section

/-! ### Bad answers from a cached oracle -/

namespace Interactive.StatefulOracle

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

variable {ι D α : Type} {ambient : OracleSpec ι} {keyed : OracleSpec D}

/-- A keyed oracle that starts with an empty cache and uses `g` to answer cache misses. -/
def fixedTable (keyed : OracleSpec D) [DecidableEq D] (g : ∀ t, keyed t) :
    StatefulOracle unifSpec keyed where
  State := keyed.QueryCache
  init := pure ∅
  impl := ((QueryImpl.ofFn g).liftTarget ProbComp).withCaching

/-- Interpret world queries with the world's handler and state. Forward the original
coin and keyed queries while preserving the world state. -/
def inlineWorldImpl (world : StatefulOracle unifSpec ambient) :
    QueryImpl (unifSpec + (ambient + keyed))
      (StateT world.State (OracleComp (unifSpec + keyed))) where
  toFun
    | .inl n => liftM (liftM ((unifSpec + keyed).query (.inl n)) :
        OracleComp (unifSpec + keyed) _)
    | .inr (.inl q) => fun st => liftComp ((world.impl q).run st) (unifSpec + keyed)
    | .inr (.inr q) => liftM (liftM ((unifSpec + keyed).query (.inr q)) :
        OracleComp (unifSpec + keyed) _)

/-- Run world queries as private draws and thread the world state through the program. -/
def inlineWorld (world : StatefulOracle unifSpec ambient)
    (program : OracleComp (unifSpec + (ambient + keyed)) α) (st : world.State) :
    OracleComp (unifSpec + keyed) (α × world.State) :=
  (simulateQ (inlineWorldImpl world) program).run st

/-- If the original program makes at most `Q` counted queries and the count includes every
keyed query, the inlined program makes at most `Q` keyed queries. -/
theorem isQueryBoundP_inlineWorld (world : StatefulOracle unifSpec ambient)
    (program : OracleComp (unifSpec + (ambient + keyed)) α) (st : world.State)
    {counts : ℕ ⊕ (ι ⊕ D) → Prop} [DecidablePred counts]
    (hcounts : ∀ key, counts (.inr (.inr key))) {Q : ℕ}
    (hQ : IsQueryBoundP program counts Q) :
    IsQueryBoundP (inlineWorld world program st) (fun t => t.isRight = true) Q := by
  apply hQ.simulateQ_run_StateT_of_step (impl := inlineWorldImpl world) _ st
  rintro (n | w | key) state
  · change IsQueryBoundP
      ((fun u : Fin (n + 1) => (u, state)) <$> liftM ((unifSpec + keyed).query (.inl n)))
      _ _
    simp
  · change IsQueryBoundP (liftComp ((world.impl w).run state) (unifSpec + keyed)) _ _
    rw [liftComp_eq_liftM]
    exact (isQueryBoundP_liftM_isRight ((world.impl w).run state)).mono (Nat.zero_le _)
  · change IsQueryBoundP
      ((fun u : keyed key => (u, state)) <$> liftM ((unifSpec + keyed).query (.inr key)))
      _ _
    simp [hcounts key]

private theorem inlineWorld_bind (world : StatefulOracle unifSpec ambient)
    {β : Type} (program : OracleComp (unifSpec + (ambient + keyed)) α)
    (next : α → OracleComp (unifSpec + (ambient + keyed)) β) (st : world.State) :
    inlineWorld world (program >>= next) st =
      inlineWorld world program st >>= fun p => inlineWorld world (next p.1) p.2 := by
  simp only [inlineWorld, simulateQ_bind, StateT.run_bind]

private def keyedCost (error : D → ℝ≥0∞) : CostModel (unifSpec + keyed) ℝ≥0∞ :=
  ⟨Sum.elim (fun _ => 0) error⟩

private def worldKeyedCost (error : D → ℝ≥0∞) :
    CostModel (unifSpec + (ambient + keyed)) ℝ≥0∞ :=
  ⟨Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) error)⟩

private theorem cost_bound_liftCoins (program : ProbComp α) (error : D → ℝ≥0∞) :
    WorstCaseCostBound (liftComp program (unifSpec + keyed)) (keyedCost error) 0 := by
  induction program using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n next ih =>
    rw [liftComp_bind]
    change WorstCaseCostBound
      (liftM ((unifSpec + keyed).query (.inl n)) >>= fun u =>
        liftComp (next u) (unifSpec + keyed)) (keyedCost error) 0
    rw [worstCaseCostBound_query_bind_iff]
    intro u z hz
    exact (zero_add _).trans_le
      ((worstCaseCostBound_iff_support_bound _ _ _).mp (ih u) _ hz)

private theorem charge_inlineWorld_le (world : StatefulOracle unifSpec ambient)
    (program : OracleComp (unifSpec + (ambient + keyed)) α) (error : D → ℝ≥0∞)
    (st : world.State) (p : PFunctor.FreeM.Path (inlineWorld world program st)) :
    ∃ q : PFunctor.FreeM.Path program,
      PFunctor.FreeM.Path.charge (keyedCost (keyed := keyed) error).queryCost _ p ≤
        PFunctor.FreeM.Path.charge
          (worldKeyedCost (ambient := ambient) (keyed := keyed) error).queryCost _ q := by
  let c := (worldKeyedCost (ambient := ambient) (keyed := keyed) error).queryCost
  let d := (keyedCost (keyed := keyed) error).queryCost
  have hstep (t : (unifSpec + (ambient + keyed)).Domain) (state : world.State) :
      WorstCaseCostBound (((inlineWorldImpl world) t).run state) (keyedCost error) (c t) := by
    rcases t with n | w | t
    · change WorstCaseCostBound
        ((fun u : Fin (n + 1) => (u, state)) <$> liftM ((unifSpec + keyed).query (.inl n)))
        (keyedCost error) 0
      exact (worstCaseCostBound_map_iff _ _ _ _).mpr
        (worstCaseCostBound_query (.inl n) (keyedCost error))
    · exact cost_bound_liftCoins ((world.impl w).run state) error
    · change WorstCaseCostBound
        ((fun u : keyed t => (u, state)) <$> liftM ((unifSpec + keyed).query (.inr t)))
        (keyedCost error) (error t)
      exact (worstCaseCostBound_map_iff _ _ _ _).mpr
        (worstCaseCostBound_query (.inr t) (keyedCost error))
  obtain ⟨q, _, hq⟩ := PFunctor.FreeM.Path.exists_run_liftM_amortized
    ((inlineWorldImpl world).toHandler) (fun _ => (0 : ℝ≥0∞)) (c := c) (d := d)
    (fun t state path => by
      rw [add_zero, zero_add]
      exact hstep t state path)
    program st p
  rw [add_zero, zero_add] at hq
  exact ⟨q, hq⟩

/-- Running the inlined program against the keyed oracle gives the same run as running the
original program against the product oracle. The equality includes the result and both final
states. -/
theorem run_inlineWorld (world : StatefulOracle unifSpec ambient)
    (oracle : StatefulOracle unifSpec keyed)
    (program : OracleComp (unifSpec + (ambient + keyed)) α)
    (st : world.State) (cache : oracle.State) :
    (fun z : (α × world.State) × oracle.State => (z.1.1, z.1.2, z.2)) <$>
      (simulateQ oracle.withImports.impl (inlineWorld world program st)).run cache =
      (simulateQ (world.prod oracle).withImports.impl program).run (st, cache) := by
  induction program using OracleComp.inductionOn generalizing st cache with
  | pure a =>
    rw [inlineWorld, simulateQ_pure, StateT.run_pure]
    exact LawfulApplicative.map_pure _ _
  | query_bind t k ih =>
    rw [inlineWorld_bind]
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, _root_.map_bind]
    have next := fun u st' cache' => ih u st' cache'
    simp_rw [next]
    have first (t : (unifSpec + (ambient + keyed)).Domain) :
        (fun z : ((unifSpec + (ambient + keyed)) t × world.State) × oracle.State =>
          (z.1.1, z.1.2, z.2)) <$>
          (simulateQ oracle.withImports.impl
            (inlineWorld world (liftM ((unifSpec + (ambient + keyed)).query t)) st)).run cache =
          ((world.prod oracle).withImports.impl t).run (st, cache) := by
      simp only [inlineWorld, simulateQ_spec_query]
      rcases t with n | w | q
      · change _ = (fun x : Fin (n + 1) => (x, st, cache)) <$>
          (liftM (unifSpec.query n) : ProbComp _)
        simp [inlineWorldImpl, StateT.run_map, Functor.map_map]
      · change _ = (fun z => (z.1, z.2, cache)) <$> (world.impl w).run st
        let imports := (QueryImpl.id' unifSpec).liftTarget (StateT oracle.State ProbComp)
        change _ <$> (simulateQ (imports + oracle.impl)
          (liftComp ((world.impl w).run st) (unifSpec + keyed))).run cache = _
        simp only [imports, QueryImpl.simulateQ_add_liftComp_left, simulateQ_liftTarget,
          simulateQ_id', liftM_run_StateT, ← map_eq_pure_bind, Functor.map_map]
      · change _ = (fun z : keyed q × oracle.State => (z.1, st, z.2)) <$>
          (oracle.impl q).run cache
        simp [inlineWorldImpl, StateT.run_map, Functor.map_map]
    rw [← first t, bind_map_left]

private theorem map_loggedRun (oracle : StatefulOracle unifSpec keyed)
    (program : OracleComp (unifSpec + keyed) α) (cache : oracle.State) :
    (fun z : (α × QueryLog keyed) × oracle.State => (z.1.1, z.2)) <$>
      ((simulateQ (unifSpec.passthrough + oracle.impl.withLogging) program).run).run cache =
      (simulateQ oracle.withImports.impl program).run cache := by
  let impl := oracle.withImports.impl
  let trace (t : (unifSpec + keyed).Domain) (v : (unifSpec + keyed) t) : QueryLog keyed :=
    match t with
    | .inl _ => []
    | .inr q => [⟨q, v⟩]
  have h : unifSpec.passthrough + oracle.impl.withLogging = impl.withTraceAppend trace := by
    apply QueryImpl.ext
    rintro (n | q)
    · simp only [impl, QueryImpl.withTraceAppend_apply]
      simp [trace, QueryImpl.liftTarget_apply]
      rfl
    · change oracle.impl.withLogging q = impl.withTraceAppend trace (.inr q)
      rw [QueryImpl.withLogging_apply, QueryImpl.withTraceAppend_apply]
      rfl
  rw [h]
  have hmap := congrArg (fun x : StateT oracle.State ProbComp α => x.run cache)
    (impl.fst_map_run_withTraceAppend trace program)
  exact (StateT.run_map _ _ _).symm.trans hmap

variable [DecidableEq D]

private theorem fixedTable_cache_entry (g : ∀ t, keyed t)
    (program : OracleComp (unifSpec + keyed) α) (cache : keyed.QueryCache)
    (z : (α × QueryLog keyed) × keyed.QueryCache)
    (hz : z ∈ support (fixedTableLoggedRun program g cache)) :
    ∀ q, z.2 q ≠ none → cache q ≠ none ∨ q ∈ freshKeysOfLog z.1.2 := by
  induction program using OracleComp.inductionOn generalizing cache z with
  | pure a =>
    change z ∈ support (pure ((a, []), cache) : ProbComp _) at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact fun _ h => Or.inl h
  | query_bind t k ih =>
    rw [fixedTableLoggedRun_bind] at hz
    rcases t with n | t
    · rw [fixedTableLoggedRun_uniformQuery, bind_map_left] at hz
      obtain ⟨u, _, h⟩ := (mem_support_bind_iff _ _ _).mp hz
      exact ih u cache z (by simpa using h)
    · rw [fixedTableLoggedRun_hashQuery, bind_map_left] at hz
      obtain ⟨⟨u, cache'⟩, hu, h⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [support_map] at h
      obtain ⟨w, hw, rfl⟩ := h
      intro q hq
      refine (ih u cache' w hw q hq).elim (fun hc => ?_) (fun ht => Or.inr ?_)
      · cases hcache : cache' q with
        | none => exact False.elim (hc hcache)
        | some v =>
          obtain ho | rfl := (QueryImpl.withCaching_run_isSome_apply_iff _ hu q).mp
            (by simp [hcache])
          · exact Or.inl (by intro he; simp [he] at ho)
          · exact Or.inr (by simp)
      · change q ∈ freshKeysOfLog (⟨t, u⟩ :: w.1.2)
        rw [freshKeysOfLog_cons]
        exact Finset.mem_insert_of_mem ht

private theorem fixed_agrees (g : ∀ t, keyed t)
    (program : OracleComp (unifSpec + keyed) α) (cache : keyed.QueryCache)
    (hagree : cache.AgreesWithFn (QueryImpl.ofFn g))
    (z : α × keyed.QueryCache)
    (hz : z ∈ support ((simulateQ (fixedTable keyed g).withImports.impl program).run cache)) :
    z.2.AgreesWithFn (QueryImpl.ofFn g) := by
  induction program using OracleComp.inductionOn generalizing cache z with
  | pure a =>
    change z ∈ support (pure (a, cache) : ProbComp _) at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    exact hz.symm ▸ hagree
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query] at hz
    obtain ⟨⟨u, cache'⟩, hu, htail⟩ := (mem_support_bind_iff _ _ _).mp hz
    change keyed.QueryCache at cache'
    apply ih u cache' _ z htail
    rcases t with n | t
    · change (u, cache') ∈ support ((fun x : Fin (n + 1) => (x, cache)) <$>
        (liftM (unifSpec.query n) : ProbComp _)) at hu
      rw [support_map] at hu
      obtain ⟨v, _, heq⟩ := hu
      have hcache : cache = cache' := congrArg Prod.snd heq
      exact hcache ▸ hagree
    · change (u, cache') ∈ support
        ((((QueryImpl.ofFn g).liftTarget ProbComp).withCaching t).run cache) at hu
      cases hc : cache t with
      | none =>
        rw [QueryImpl.withCaching_run_none _ hc] at hu
        change (u, cache') ∈ support
          ((fun v => (v, cache.cacheQuery t v)) <$> (pure (g t) : ProbComp _)) at hu
        simp only [LawfulApplicative.map_pure, support_pure] at hu
        have hcache : cache' = cache.cacheQuery t (g t) := congrArg Prod.snd hu
        rw [hcache]
        exact (QueryCache.agreesWithFn_cacheQuery_iff _ _ _ _ hc).mpr ⟨hagree, rfl⟩
      | some v =>
        rw [QueryImpl.withCaching_run_some _ hc] at hu
        simp only [support_pure] at hu
        have hcache : cache' = cache := congrArg Prod.snd hu
        exact hcache.symm ▸ hagree

/-- Every entry produced by a fixed-table execution from the empty cache agrees with its table. -/
theorem fixedTable_agrees (world : StatefulOracle unifSpec ambient) (g : ∀ t, keyed t)
    (program : OracleComp (unifSpec + (ambient + keyed)) α) (st : world.State)
    (z : α × (world.State × keyed.QueryCache))
    (hz : z ∈ support ((simulateQ (world.prod (fixedTable keyed g)).withImports.impl program).run
      (st, (∅ : keyed.QueryCache)))) :
    z.2.2.AgreesWithFn (QueryImpl.ofFn g) := by
  erw [← run_inlineWorld world (fixedTable keyed g), support_map] at hz
  obtain ⟨⟨⟨a, ws⟩, cache⟩, hz, rfl⟩ := hz
  exact fixed_agrees g _ ∅ (by intro t v hv; simp at hv) ((a, ws), cache) hz

variable [∀ t, SampleableType (keyed t)]

private theorem charge_randomOracleLoggedRun_le
    (program : OracleComp (unifSpec + keyed) α) (error : D → ℝ≥0∞)
    (cache : keyed.QueryCache) (z : (α × QueryLog keyed) × keyed.QueryCache)
    (hz : z ∈ support (randomOracleLoggedRun program cache)) :
    ∃ p : PFunctor.FreeM.Path program,
      freshQueryCharge error z.1.2 ≤
        PFunctor.FreeM.Path.charge (keyedCost (keyed := keyed) error).queryCost _ p := by
  induction program using OracleComp.inductionOn generalizing cache z with
  | pure a =>
    change z ∈ support (pure ((a, []), cache) : ProbComp _) at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact ⟨⟨⟩, by simp [freshQueryCharge]⟩
  | query_bind t k ih =>
    rw [randomOracleLoggedRun_bind] at hz
    rcases t with n | t
    · rw [randomOracleLoggedRun_uniformQuery, bind_map_left] at hz
      obtain ⟨u, _, h⟩ := (mem_support_bind_iff _ _ _).mp hz
      obtain ⟨p, hp⟩ := ih u cache z (by simpa using h)
      exact ⟨⟨u, p⟩, hp.trans (zero_add _).ge⟩
    · rw [randomOracleLoggedRun_hashQuery, bind_map_left] at hz
      obtain ⟨⟨u, cache'⟩, _, h⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [support_map] at h
      obtain ⟨w, hw, rfl⟩ := h
      obtain ⟨p, hp⟩ := ih u cache' w hw
      refine ⟨⟨u, p⟩, ?_⟩
      change freshQueryCharge error (⟨t, u⟩ :: w.1.2) ≤ error t +
        PFunctor.FreeM.Path.charge (keyedCost (keyed := keyed) error).queryCost _ p
      rw [freshQueryCharge, freshKeysOfLog_cons]
      by_cases ht : t ∈ freshKeysOfLog w.1.2
      · rw [Finset.insert_eq_of_mem ht]
        exact hp.trans le_add_self
      · rw [Finset.sum_insert ht]
        exact add_le_add_right hp _

private theorem expectedFreshQueryCharge_le
    (program : OracleComp (unifSpec + keyed) α) (error : D → ℝ≥0∞)
    (B : ℝ≥0∞) (hbound : WorstCaseCostBound program (keyedCost error) B) :
    expectedFreshQueryCharge program error ≤ B := by
  let : MeasurableSpace ((α × QueryLog keyed) × keyed.QueryCache) := ⊤
  unfold expectedFreshQueryCharge
  rw [← lintegral_id_evalDist_map]
  exact lintegral_id_evalDist_map_le_of_le_of_mem_support _ fun z hz => by
    obtain ⟨p, hp⟩ := charge_randomOracleLoggedRun_le program error ∅ z hz
    exact hp.trans (hbound p)

/-- An event in a cached experiment has probability at most the worst-case charge `B`.
In each fixed-table execution of the event, the final cache must contain a bad key.
The charge of a key bounds the probability that it is bad under uniform resampling with all
other answers fixed. Coin and world queries carry zero charge. -/
theorem prEvent_cached_le_of_bad_queries (world : StatefulOracle unifSpec ambient)
    (program : OracleComp (unifSpec + (ambient + keyed)) α) (error : D → ℝ≥0∞)
    (B : ℝ≥0∞)
    (hbound : WorstCaseCostBound program
      ⟨Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) error)⟩ B)
    (event : α → Prop) (bad : D → (∀ q, keyed q) → Prop)
    (hbad : ∀ t g, Pr{let u ← $ᵗ (keyed t)}[bad t (Function.update g t u)] ≤ error t)
    (htrace : ∀ st g (z : α × world.State × keyed.QueryCache),
      z ∈ support ((simulateQ (world.prod (fixedTable keyed g)).withImports.impl program).run
        (st, (∅ : keyed.QueryCache))) → event z.1 → ∃ t, z.2.2 t ≠ none ∧ bad t g) :
    Pr{let z ← (world.prod (.cached keyed)).experiment program}[event z] ≤ B := by
  have eraseLog_eq_run (oracle : StatefulOracle unifSpec keyed) (st : world.State)
    (cache : oracle.State) :
      (fun z : ((α × world.State) × QueryLog keyed) × oracle.State =>
        (z.1.1.1, z.1.1.2, z.2)) <$>
        (((simulateQ (unifSpec.passthrough + oracle.impl.withLogging)
          (inlineWorld world program st)).run).run cache) =
        (simulateQ (world.prod oracle).withImports.impl program).run (st, cache) := by
    rw [← run_inlineWorld world oracle, ← map_loggedRun oracle, Functor.map_map]
  change Pr{let z ← ((world.init >>= fun st => pure (st, (∅ : keyed.QueryCache))) >>=
    fun init => (simulateQ (world.prod (.cached keyed)).withImports.impl program).run' init)}[
      event z] ≤ B
  simp only [bind_assoc, pure_bind]
  apply prEvent_bind_le_of_forall_le
  intro st
  have eraseLog_cached_eq_run := eraseLog_eq_run (.cached keyed) st (∅ : keyed.QueryCache)
  change _ <$> randomOracleLoggedRun (inlineWorld world program st) =
    (simulateQ (world.prod (.cached keyed)).withImports.impl program).run
      (st, (∅ : keyed.QueryCache)) at eraseLog_cached_eq_run
  erw [StateT.run'_eq, ← eraseLog_cached_eq_run, Functor.map_map, prEvent_map]
  refine (prEvent_randomOracle_le_expectedFreshQueryCharge (inlineWorld world program st)
    (event ∘ Prod.fst) bad error ?_ hbad).trans ?_
  · intro g z hz he
    have hfix := eraseLog_eq_run (fixedTable keyed g) st (∅ : keyed.QueryCache)
    change _ <$> fixedTableLoggedRun (inlineWorld world program st) g ∅ =
      (simulateQ (world.prod (fixedTable keyed g)).withImports.impl program).run
        (st, (∅ : keyed.QueryCache)) at hfix
    have hz' : (z.1.1.1, z.1.1.2, z.2) ∈ support
        ((simulateQ (world.prod (fixedTable keyed g)).withImports.impl program).run
          (st, (∅ : keyed.QueryCache))) := by
      erw [← hfix, support_map]
      exact Set.mem_image_of_mem _ hz
    obtain ⟨t, ht, hb⟩ := htrace st g (z.1.1.1, z.1.1.2, z.2) hz' he
    exact ⟨t, (fixedTable_cache_entry g _ ∅ z hz t ht).resolve_left (by simp), hb⟩
  · apply expectedFreshQueryCharge_le
    intro p
    obtain ⟨q, hq⟩ := charge_inlineWorld_le world program error st p
    exact hq.trans (hbound q)

end Interactive.StatefulOracle

namespace Interactive

/-! ### Charging the game -/

section Cost

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtOut : Type}
  {Out : StmtIn → Path protocol → Type}

/-- Charge each keyed query by its node error. The prover's coins and the world are free. -/
def srQueryWeight (ε : ChallengeNode plainRoles protocol → ℝ≥0∞) :
    ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → ℝ≥0∞ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun key => ε key.2))

private theorem completeWith_cost {κ : Type} {spec : OracleSpec κ}
    (cost : CostModel spec ℝ≥0∞) (protocol : ProtocolSpec) (path : Path protocol)
    (draw : (c : ChallengeNode plainRoles protocol) → OracleComp spec (challengeSpec plainRoles
      protocol c))
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞)
    (hdraw : ∀ c, WorstCaseCostBound (draw c) cost (ε c)) :
    WorstCaseCostBound (completeWith protocol path draw) cost
      (∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) := by
  induction protocol using FreeM.rec with
  | pure _ =>
    cases path
    rw [completeWith, challengeNodesOn, Finset.sum_empty]
    exact (worstCaseCostBound_pure _ _ _).mpr le_rfl
  | liftBind a rest ih =>
    obtain ⟨branch, path⟩ := path
    cases a with
    | message X =>
      rw [completeWith, worstCaseCostBound_map_iff, sum_challengeNodesOn_sender rfl]
      exact ih branch path _ _ (fun c => hdraw (ChallengeNode.child branch c))
    | challenge C =>
      cases branch
      rw [completeWith, sum_challengeNodesOn_receiver rfl]
      refine (hdraw ⟨.inl ⟨⟩, rfl⟩).bind fun c => ?_
      rw [worstCaseCostBound_map_iff]
      exact ih () path _ _ (fun c => hdraw ⟨.inr ⟨(), c.val⟩, c.property⟩)

private theorem complete_cost
    (stmt : StmtIn) (path : Path protocol) (ε : ChallengeNode plainRoles protocol → ℝ≥0∞) :
    WorstCaseCostBound (complete stmt path) ⟨fun key => ε key.2⟩
      (∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) :=
  completeWith_cost _ protocol path _ ε fun c =>
    worstCaseCostBound_query (spec := keyedChallengeSpec StmtIn protocol) (stmt, c) _

/-- The game's worst-case query cost is bounded by the prover's query budget times the
supremum of the node errors plus the supremum of their sums along completion paths.
Coin and world queries carry zero charge. -/
theorem srGame_worstCaseCostBound (V : Verifier ambient protocol StmtIn StmtOut) (adv : SRProver
    ambient StmtIn protocol Out)
    {counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop}
    [DecidablePred counts]
    (hcounts : ∀ key, counts (.inr (.inr key))) {Q : ℕ} (hadv : IsQueryBoundP adv counts Q)
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞) :
    WorstCaseCostBound (srGame V adv) ⟨srQueryWeight ε⟩
      (Q * (⨆ c, ε c) +
        ⨆ path, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) := by
  unfold srGame
  have hweight : ∀ q, srQueryWeight ε q ≤ if counts q then ⨆ c, ε c else 0 := by
    rintro (q | q | key)
    · exact zero_le
    · exact zero_le
    · simpa only [hcounts key, ite_true, srQueryWeight, Sum.elim_inr] using le_iSup ε key.2
  apply (((isQueryBoundP_withQueryLog_iff adv counts Q).mpr hadv).worstCaseCostBound hweight).bind
  rintro ⟨⟨stmt, path, out⟩, log⟩
  have hcomplete := (complete_cost stmt path ε).simulateQ
    (targetCost := ⟨srQueryWeight (ι := ι) ε⟩) QueryImpl.challengeWithCoins fun key =>
      worstCaseCostBound_query (spec := unifSpec + (ambient + keyedChallengeSpec StmtIn protocol))
        (.inr (.inr key)) _
  refine (hcomplete.bind (B := 0) fun view => ?_).mono (by
    rw [add_zero]
    exact le_iSup (fun path => ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) path)
  rw [← map_eq_pure_bind, worstCaseCostBound_map_iff]
  have hzero : ∀ {α : Type} (program : OracleComp ambient α),
      WorstCaseCostBound program ⟨fun _ => (0 : ℝ≥0∞)⟩ 0 := by
    intro α program path'
    exact (Path.charge_const_zero program path').le
  exact (hzero _).simulateQ QueryImpl.verifierWithCoins fun q =>
    worstCaseCostBound_query (spec := unifSpec + (ambient + keyedChallengeSpec StmtIn protocol))
      (.inr (.inl q)) _

end Cost

/-! ### The union bound for the game -/

section Game

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleSpec OracleComp MeasureTheory
open scoped ENNReal

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtOut : Type}
  {V : Verifier ambient protocol StmtIn StmtOut} {world : StatefulOracle unifSpec ambient}
  {inputLanguage : Set StmtIn}
  {outputLanguage : Set StmtOut}
  {Out WitOut : StmtIn → Path protocol → Type}
  {ε : ChallengeNode plainRoles protocol → ℝ≥0∞} {Q k : ℕ} {e : ℝ≥0∞}
  [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
  {counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop} [DecidablePred counts]

local notation "RunOutcome" => SROutcome ambient StmtIn protocol Out StmtOut
local notation "bound" => Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles protocol path,
    ε c

/-- An event in the state-restoration game has probability at most `Q` times the supremum
of the node errors plus the supremum of their sums along completion paths. The premise `htrace`
ranges over every outcome and every answer table that satisfy the two conclusions of
`srGame_cache_hits_and_verdict`: the table agrees with the completed transcript's challenges,
and each accepted output lies in the support of the verifier's decision from some world state.
For each such pair satisfying the event, the completed transcript must contain a bad challenge.
It asks for more than a bad challenge in each run reachable against a fixed table. The
corresponding node error bounds the bad-answer probability under uniform resampling. -/
theorem srGame_prEvent_le_of_bad_entries (adv : SRProver ambient StmtIn protocol Out)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hq : IsQueryBoundP adv counts Q)
    (event : RunOutcome → Prop) (bad : StmtIn × ChallengeNode plainRoles protocol → AnswerTable
      StmtIn protocol → Prop)
    (hbad : ∀ key table,
      Pr{let u ← $ᵗ keyedChallengeSpec StmtIn protocol key}[bad key (Function.update table key u)]
        ≤ ε key.2)
    (htrace : ∀ (obs : RunOutcome) (table : AnswerTable StmtIn protocol),
      (∀ entry ∈ obs.view.1.challengeEntries, table (obs.stmt, entry.1) = entry.2) →
      (∀ t, obs.verdict = some t → V.validAcceptance world.impl obs.stmt obs.view.1
        {out | out = t}) →
      event obs → ∃ entry ∈ obs.view.1.challengeEntries, bad (obs.stmt, entry.1) table) :
    Pr{let obs ← (world.prod (.cached _)).experiment (srGame V adv)}[event obs] ≤ bound := by
  let p : OracleComp (unifSpec + (ambient + keyedChallengeSpec StmtIn protocol)) RunOutcome :=
    srGame V adv
  let error : StmtIn × ChallengeNode plainRoles protocol → ℝ≥0∞ := fun key => ε key.2
  let costModel : CostModel (unifSpec + (ambient + keyedChallengeSpec StmtIn protocol)) ℝ≥0∞ :=
    ⟨srQueryWeight ε⟩
  have hcost : WorstCaseCostBound p costModel bound := srGame_worstCaseCostBound V adv hcounts hq ε
  refine StatefulOracle.prEvent_cached_le_of_bad_queries
    (keyed := keyedChallengeSpec StmtIn protocol) world p error bound hcost event bad hbad ?_
  intro st table z hz he
  have agrees := StatefulOracle.fixedTable_agrees (keyed := keyedChallengeSpec StmtIn protocol)
    world table p st z hz
  let so : QueryImpl (keyedChallengeSpec StmtIn protocol) ProbComp := (QueryImpl.ofFn
    table).liftTarget ProbComp
  obtain ⟨hits, accepts⟩ := srGame_cache_hits_and_verdict V world so adv (st, ∅) z hz
  obtain ⟨entry, hm, hb⟩ := htrace z.1 table (fun a ha => agrees (hits a ha)) accepts he
  exact ⟨_, by rw [hits entry hm]; exact Option.some_ne_none _, hb⟩

end Game

end Interactive
