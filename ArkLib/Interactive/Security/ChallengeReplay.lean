/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Security.FreshChallenges

/-!
# Replaying cached challenges

A transcript records one answer at each challenge node on its path. An interaction with a cached
challenge oracle stores those entries in its final cache. Replay queries the challenge nodes on
the supplied path in order. When the cache holds the transcript's answers, replay returns them
and preserves the cache.
-/

@[expose] public section

universe uA v

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}

/-- Embed a branch's challenge node into the whole protocol and retain its answer. -/
def ChallengeNode.liftEntry {a : P.A} {next : P.B a → FreeM P Unit} (b : P.B a)
    (e : (q : ChallengeNode roles (next b)) × challengeSpec roles (next b) q) :
    (q : ChallengeNode roles (.liftBind a next)) × challengeSpec roles (.liftBind a next) q :=
  ⟨ChallengeNode.child b e.1, e.2⟩

/-- The challenge nodes of a transcript in execution order, paired with their recorded answers. -/
def Generic.Transcript.challengeEntries : {protocol : FreeM P Unit} →
    Generic.Transcript roles protocol →
    List ((q : ChallengeNode roles protocol) × challengeSpec roles protocol q)
  | .pure _, _ => []
  | .liftBind a _next, ⟨x, tail⟩ =>
    let b := roles.toFunB a x
    let entries := (challengeEntries tail).map (ChallengeNode.liftEntry b)
    match h : owner roles a with
    | .receiver => ⟨⟨.inl ⟨⟩, h⟩, x⟩ :: entries
    | .sender => entries

/-- A transcript visits each challenge node at most once. -/
theorem Generic.Transcript.challengeEntries_nodup {protocol : FreeM P Unit}
    (tr : Generic.Transcript roles protocol) :
    (tr.challengeEntries.map Sigma.fst).Nodup := by
  induction protocol using FreeM.rec with
  | pure _ => exact List.nodup_nil
  | liftBind a next ih =>
    obtain ⟨x, tail⟩ := tr
    let b := roles.toFunB a x
    let entries := (Generic.Transcript.challengeEntries tail).map (ChallengeNode.liftEntry b)
    have tailDistinct : (entries.map Sigma.fst).Nodup := by
      dsimp only [entries]
      have mapped := List.Nodup.map (ChallengeNode.child (roles := roles) (next := next)
        b).injective
        (ih b tail)
      rw [List.map_map] at mapped ⊢
      exact mapped
    simp only [challengeEntries]
    split
    · rename_i root
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, tailDistinct⟩
      intro h
      obtain ⟨e, _, he⟩ := List.mem_map.mp (by simpa only [List.map_map] using h)
      exact ChallengeNode.child_ne_root b e.1 root he
    · exact tailDistinct

/-- Query the supplied handler at each challenge node on the given path.
Return the nodes paired with their answers in path order. -/
def replayChallenges {m : Type → Type v} [Monad m] :
    (protocol : FreeM P Unit) → Path protocol →
    ((q : ChallengeNode roles protocol) → m (challengeSpec roles protocol q)) →
    m (List ((q : ChallengeNode roles protocol) × challengeSpec roles protocol q))
  | .pure _, _, _ => pure []
  | .liftBind a next, ⟨b, path⟩, draw => do
    match h : owner roles a with
    | .receiver =>
      let x ← rootDraw roles a next draw h
      let tail ← replayChallenges (next b) path (childDraw roles a next draw b)
      pure (⟨⟨.inl ⟨⟩, h⟩, x⟩ :: tail.map (ChallengeNode.liftEntry b))
    | .sender =>
      List.map (ChallengeNode.liftEntry b) <$>
        replayChallenges (next b) path (childDraw roles a next draw b)

private theorem cache_foldl_of_notMem {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    (entries : List ((q : ι) × spec.Range q)) {q : ι} (h : q ∉ entries.map Sigma.fst)
    (cache : spec.QueryCache) :
    entries.foldl (fun c e => c.cacheQuery e.1 e.2) cache q = cache q := by
  induction entries generalizing cache with
  | nil => rfl
  | cons e entries ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, ih h.2, QueryCache.cacheQuery_of_ne _ _ h.1]

private theorem cache_foldl_of_mem {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    (entries : List ((q : ι) × spec.Range q)) (h : (entries.map Sigma.fst).Nodup)
    (cache : spec.QueryCache) {e : (q : ι) × spec.Range q} (he : e ∈ entries) :
    entries.foldl (fun c e => c.cacheQuery e.1 e.2) cache e.1 = some e.2 := by
  induction entries generalizing cache with
  | nil => cases he
  | cons entry entries ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · rw [List.foldl_cons, cache_foldl_of_notMem _ h.1, QueryCache.cacheQuery_self]
    · exact ih h.2 _ he

section CachedReplay

variable {protocol : FreeM P Unit} [DecidableEq (ChallengeNode roles protocol)]

/-- Writing the transcript's entries into a cache records each challenge at its node. -/
theorem Generic.Transcript.foldl_challengeEntries_lookup_eq_some
    (tr : Generic.Transcript roles protocol) (cache : (challengeSpec roles protocol).QueryCache)
    {e : (q : ChallengeNode roles protocol) × challengeSpec roles protocol q}
      (he : e ∈ tr.challengeEntries) :
    (tr.challengeEntries.foldl (fun c entry => c.cacheQuery entry.1 entry.2) cache) e.1 =
      some e.2 :=
  cache_foldl_of_mem _ tr.challengeEntries_nodup cache he

/-- Writing the transcript's entries into a cache preserves entries outside the transcript. -/
theorem Generic.Transcript.foldl_challengeEntries_lookup_eq_self
    (tr : Generic.Transcript roles protocol) (cache : (challengeSpec roles protocol).QueryCache)
    {q : ChallengeNode roles protocol} (h : q ∉ tr.challengeEntries.map Sigma.fst) :
    (tr.challengeEntries.foldl (fun c entry => c.cacheQuery entry.1 entry.2) cache) q = cache q :=
  cache_foldl_of_notMem _ h cache

end CachedReplay

private theorem replayChallenges_run_eq_pure {m : Type → Type v} [Monad m] [LawfulMonad m]
    {σ : Type} {protocol : FreeM P Unit} (tr : Generic.Transcript roles protocol) (state : σ)
    (draw : (q : ChallengeNode roles protocol) → StateT σ m (challengeSpec roles protocol q))
    (hit : ∀ e ∈ tr.challengeEntries, (draw e.1).run state = pure (e.2, state)) :
    (replayChallenges protocol tr.path draw).run state = pure (tr.challengeEntries, state) := by
  induction protocol using FreeM.rec with
  | pure _ => rfl
  | liftBind a next ih =>
    obtain ⟨x, tail⟩ := tr
    change (replayChallenges (.liftBind a next)
      ⟨roles.toFunB a x, Generic.Transcript.path tail⟩ draw).run state =
      pure (Generic.Transcript.challengeEntries (protocol := .liftBind a next) ⟨x, tail⟩, state)
    simp only [replayChallenges, Generic.Transcript.challengeEntries] at hit ⊢
    split
    · rename_i h
      split at hit
      · rw [StateT.run_bind, show (rootDraw roles a next draw h).run state = pure (x, state)
          from hit ⟨⟨.inl ⟨⟩, h⟩, x⟩ List.mem_cons_self]
        refine (LawfulMonad.pure_bind _ _).trans ?_
        rw [StateT.run_bind, ih _ tail (childDraw roles a next draw _) (fun e he =>
          hit (ChallengeNode.liftEntry _ e)
            (List.mem_cons_of_mem _ (List.mem_map_of_mem he)))]
        exact LawfulMonad.pure_bind _ _
      · rename_i hs
        cases h.symm.trans hs
    · rename_i h
      split at hit
      · rename_i hr
        cases h.symm.trans hr
      · rw [StateT.run_map, ih _ tail (childDraw roles a next draw _) (fun e he =>
          hit (ChallengeNode.liftEntry _ e) (List.mem_map_of_mem he))]
        simp only [LawfulApplicative.map_pure]

/-- Replaying a path from a cache containing the transcript's challenges returns precisely those
challenges and preserves the cache. -/
theorem replayChallenges_cached {protocol : FreeM P Unit} [DecidableEq (ChallengeNode roles
    protocol)]
    [∀ q, SampleableType (challengeSpec roles protocol q)]
    (tr : Generic.Transcript roles protocol) (cache : (challengeSpec roles protocol).QueryCache)
    (hit : ∀ e ∈ tr.challengeEntries, cache e.1 = some e.2) :
    (replayChallenges protocol tr.path (challengeSpec roles protocol).randomOracle).run cache =
      pure (tr.challengeEntries, cache) :=
  replayChallenges_run_eq_pure tr cache _ fun e he =>
    QueryImpl.withCaching_run_some uniformSampleImpl (hit e he)

/-- Replaying a path through keyed queries returns the transcript's challenges when the cached
answers at the chosen keys decode to the recorded values. Replay preserves the keyed cache. -/
theorem replayChallenges_keyed {protocol : FreeM P Unit} {κ : Type} [DecidableEq κ]
    {spec : OracleSpec κ} [∀ q, SampleableType (spec.Range q)]
    (tr : Generic.Transcript roles protocol) (cache : spec.QueryCache)
    (key : ChallengeNode roles protocol → κ)
    (decode : (q : ChallengeNode roles protocol) → spec.Range (key q) → challengeSpec roles
      protocol q)
    (hit : ∀ e ∈ tr.challengeEntries,
      ∃ x, cache (key e.1) = some x ∧ decode e.1 x = e.2) :
    (replayChallenges protocol tr.path (fun q => decode q <$> spec.randomOracle (key q))).run cache
      =
      pure (tr.challengeEntries, cache) := by
  apply replayChallenges_run_eq_pure
  intro e he
  obtain ⟨x, hx, hdecode⟩ := hit e he
  rw [StateT.run_map, QueryImpl.withCaching_run_some uniformSampleImpl hx]
  simp only [LawfulApplicative.map_pure, hdecode]

section CacheRun

variable {ι σ C : Type} {ambient : OracleSpec ι}

private theorem cast_map_choice_simulateQ {r r' : TwoParty.Role} {X : Type}
    {A B : X → Type} (h : r = r')
    (impl : QueryImpl ambient (StateT (σ × C) ProbComp))
    (p : OracleComp ambient (Choice .focal r X A)) (f : ∀ x, A x → B x) :
    cast (congrArg (fun role => StateT (σ × C) ProbComp (Choice .focal role X B)) h)
        (Choice.map .focal r f <$> simulateQ impl p) =
      Choice.map .focal r' f <$> simulateQ impl
        (cast (congrArg (fun role => OracleComp ambient (Choice .focal role X A)) h) p) := by
  cases h
  rfl

private theorem cache_eq_foldl_of_mem_support_run
    (impl : QueryImpl ambient (StateT (σ × C) ProbComp))
    (frame : ∀ {α} (p : OracleComp ambient α) (st : σ × C) (z : α × (σ × C)),
      z ∈ support ((simulateQ impl p).run st) → z.2.2 = st.2)
    (protocol : FreeM P Unit) {ProverOut : Generic.Transcript roles protocol → Type}
    (p : Generic.ProverStrategy roles ambient protocol ProverOut)
    (draw : (q : ChallengeNode roles protocol) →
      StateT (σ × C) ProbComp (challengeSpec roles protocol q))
    (write : (q : ChallengeNode roles protocol) → challengeSpec roles protocol q → C → C)
    (record : ∀ q st z, z ∈ support ((draw q).run st) → z.2.2 = write q z.1 st.2)
    (st : σ × C) (z : ((tr : Generic.Transcript roles protocol) × ProverOut tr × Unit) × (σ × C))
    (hz : z ∈ support ((Interaction.TwoParty.Lens.run protocol (p.simulate impl)
      (sampler roles protocol draw)).run st)) :
    z.2.2 = z.1.1.challengeEntries.foldl (fun c e => write e.1 e.2 c) st.2 := by
  induction protocol using FreeM.rec generalizing st with
  | pure value =>
    cases value
    change z.2.2 = st.2
    change z ∈ support ((Interaction.TwoParty.Lens.run (l := roles)
      (m := StateT (σ × C) ProbComp) (OutP := ProverOut) (OutC := fun _ => Unit) (.pure PUnit.unit)
      (simulateQ impl p) (pure ())).run st) at hz
    rw [run_pure] at hz
    simp only [LawfulMonad.pure_bind, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
      mem_support_pure_iff] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact frame p st w hw
  | liftBind a next ih =>
    have hz' : z ∈ support
        (((Interaction.TwoParty.Lens.run (.liftBind a next) (p.simulate impl)
          (sampler roles _ draw)) >>= pure).run st) := by
      rw [_root_.bind_pure]
      exact hz
    rcases h : owner roles a with _ | _
    · rw [run_sampler_sender h, Generic.ProverStrategy.simulate_node, cast_map_choice_simulateQ h,
        bind_map_left] at hz'
      simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
        mem_support_pure_iff] at hz'
      obtain ⟨⟨msg, st'⟩, hmsg, ⟨tail, st''⟩, htail, rfl⟩ := hz'
      let b := roles.toFunB a msg.1
      have child := ih b _ (childDraw roles a next draw b)
        (fun q => write (ChallengeNode.child b q))
        (fun q => record (ChallengeNode.child b q)) st' (tail, st'') htail
      rw [child, frame _ _ _ hmsg]
      simp only [Generic.Transcript.challengeEntries]
      split
      · rename_i hr
        cases h.symm.trans hr
      · rw [List.foldl_map]
        rfl
    · rw [run_sampler_receiver h, Generic.ProverStrategy.simulate_node, cast_map_choice_simulateQ h,
        bind_map_left] at hz'
      simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
        mem_support_pure_iff] at hz'
      obtain ⟨⟨reply, st'⟩, hreply, ⟨x, st''⟩, hx, ⟨tail, st'''⟩, htail, rfl⟩ := hz'
      let b := roles.toFunB a x
      have child := ih b _ (childDraw roles a next draw b)
        (fun q => write (ChallengeNode.child b q))
        (fun q => record (ChallengeNode.child b q)) st'' (tail, st''') htail
      rw [child]
      simp only [Generic.Transcript.challengeEntries]
      split
      · rw [List.foldl_cons, List.foldl_map, record ⟨.inl ⟨⟩, h⟩ _ _ hx,
          frame _ _ _ hreply]
        rfl
      · rename_i hs
        cases h.symm.trans hs

end CacheRun

section CachedInteraction

variable {ι κ : Type} {ambient : OracleSpec ι} {chal : OracleSpec κ}
  [DecidableEq κ] [∀ q, SampleableType (chal.Range q)]

/-- A computation routed through the prover's coin and world slots preserves the challenge cache. -/
theorem simulateQ_proverWithCoins_cache_eq
    (world : StatefulOracle unifSpec ambient) {α : Type}
    (program : OracleComp (unifSpec + ambient) α)
    (st : world.State × chal.QueryCache) {z : α × (world.State × chal.QueryCache)}
    (hz : z ∈ support ((simulateQ (world.prod (.cached chal)).withImports.impl
      (simulateQ QueryImpl.proverWithCoins program)).run st)) :
    z.2.2 = st.2 := by
  exact world.cache_eq_of_mem_support_run_nonKey
    (allQueriesSatisfy_simulateQ_nonChallenge _ program proverQuery_nonChallenge) st hz

end CachedInteraction

section CachedRun

variable {ι : Type} {ambient : OracleSpec ι} {protocol : FreeM P Unit}
  [DecidableEq (ChallengeNode roles protocol)] [∀ q, SampleableType (challengeSpec roles protocol
    q)]

/-- For every outcome in the support of a cached interaction, the final cache is the initial
cache updated with the transcript's challenge entries. Entries outside the transcript are
preserved. -/
theorem cache_eq_of_mem_support_cached_run (world : StatefulOracle unifSpec ambient)
    {ProverOut : Generic.Transcript roles protocol → Type}
    (p : Generic.ProverStrategy roles (unifSpec + ambient) protocol ProverOut)
    (st : world.State × (challengeSpec roles protocol).QueryCache)
    {z : ((tr : Generic.Transcript roles protocol) × ProverOut tr × Unit) ×
      (world.State × (challengeSpec roles protocol).QueryCache)}
    (hz : z ∈ support ((simulateQ (world.prod
      (.cached (challengeSpec roles protocol))).withImports.impl
      (Interaction.TwoParty.Lens.run protocol (p.simulate QueryImpl.proverWithCoins)
        (sampler roles protocol QueryImpl.challengeWithCoins))).run st)) :
    z.2.2 = z.1.1.challengeEntries.foldl (fun c e => c.cacheQuery e.1 e.2) st.2 := by
  rw [simulateQ_run_simulate_sampler] at hz
  let oracle := world.prod (.cached (challengeSpec roles protocol))
  let impl := oracle.withImports.impl
  change z ∈ support ((Interaction.TwoParty.Lens.run protocol
    (p.simulate ⟨fun q => simulateQ impl (QueryImpl.proverWithCoins q)⟩)
    (sampler roles protocol fun q => simulateQ impl (QueryImpl.challengeWithCoins q))).run st) at hz
  refine cache_eq_foldl_of_mem_support_run _ ?_ protocol p _ (fun q value c => c.cacheQuery q value)
    ?_ st z hz
  · intro α program state outcome ho
    apply simulateQ_proverWithCoins_cache_eq world program state
    rw [QueryImpl.simulateQ_simulateQ_eq_mk_of_apply (fun _ => rfl)]
    exact ho
  · intro q state outcome ho
    rw [show simulateQ impl (QueryImpl.challengeWithCoins q) = impl (.inr (.inr q)) from
      simulateQ_spec_query impl _] at ho
    change outcome ∈ support
      ((fun x : (challengeSpec roles protocol).Range q × (challengeSpec roles protocol).QueryCache
        =>
        (x.1, state.1, x.2)) <$> ((challengeSpec roles protocol).randomOracle q).run state.2) at ho
    rw [_root_.support_map] at ho
    obtain ⟨x, hx, rfl⟩ := ho
    exact QueryImpl.withCaching_run_eq_cacheQuery uniformSampleImpl hx

/-- For every outcome in the support of a cached interaction, replaying its path from the final
cache returns the transcript's challenge entries in order and preserves the cache. -/
theorem replayChallenges_of_mem_support_cached_run (world : StatefulOracle unifSpec ambient)
    {ProverOut : Generic.Transcript roles protocol → Type}
    (p : Generic.ProverStrategy roles (unifSpec + ambient) protocol ProverOut)
    (st : world.State × (challengeSpec roles protocol).QueryCache)
    {z : ((tr : Generic.Transcript roles protocol) × ProverOut tr × Unit) ×
      (world.State × (challengeSpec roles protocol).QueryCache)}
    (hz : z ∈ support ((simulateQ (world.prod
      (.cached (challengeSpec roles protocol))).withImports.impl
      (Interaction.TwoParty.Lens.run protocol (p.simulate QueryImpl.proverWithCoins)
        (sampler roles protocol QueryImpl.challengeWithCoins))).run st)) :
    (replayChallenges protocol z.1.1.path (challengeSpec roles protocol).randomOracle).run z.2.2 =
      pure (z.1.1.challengeEntries, z.2.2) := by
  apply replayChallenges_cached
  rw [cache_eq_of_mem_support_cached_run world p st hz]
  exact fun _ he => z.1.1.foldl_challengeEntries_lookup_eq_some st.2 he

end CachedRun

end Interactive
