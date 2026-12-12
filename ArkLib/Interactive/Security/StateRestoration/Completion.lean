/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Security.CachedChallenges
public import ArkLib.Interactive.Security.ChallengeReplay
public import ArkLib.Interactive.Security.StateRestoration.Game
public import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial

/-!
# Completion reads the cache

`Game` defines completion: `complete stmt path` queries the keyed oracle at each challenge node on
`path` and combines the answers with the prover messages. This file proves that completion reads
what the cache already holds.

* `completeWith_eq_some_iff` and `complete_cache_hits`: a supported completion stores each of its
  challenge answers in the final cache.
* `StatefulOracle.runStage_complete`: completion leaves the world state unchanged.
* `complete_cached`: if the cache holds a transcript's challenge answers, completion returns that
  transcript and leaves the cache unchanged.
* `completeFromLog` reads a view from the challenge entries of the prover's public log. If the log
  covers the selected path, completion returns that view and preserves the whole oracle state
  (`complete_of_mem_support_logged_prover`).

The Fiat–Shamir extractor and step 1 of the main proof (`OfRoundByRound/Trace`) use these lemmas.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

/-- Simulating completion interprets each challenge draw in the target monad. -/
theorem simulateQ_completeWith {ι : Type} {spec : OracleSpec ι}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl spec m) (protocol : ProtocolSpec) (path : Path protocol)
    (draw : (q : ChallengeNode plainRoles protocol) → OracleComp spec (challengeSpec plainRoles
      protocol q)) :
    simulateQ impl (completeWith protocol path draw) =
      completeWith protocol path (fun q => simulateQ impl (draw q)) := by
  induction protocol using FreeM.rec with
  | pure _ => cases path; rfl
  | liftBind a rest ih =>
    obtain ⟨branch, path⟩ := path
    cases a with
    | message X =>
      rw [completeWith, completeWith, simulateQ_map, ih]
      rfl
    | challenge C =>
      cases branch
      rw [completeWith, completeWith, simulateQ_bind]
      congr 1
      funext value
      rw [simulateQ_map, ih]
      rfl

private def viewEntries {protocol : ProtocolSpec} {path : Path protocol}
    (view : TranscriptAt plainRoles protocol path) :=
  Generic.Transcript.challengeEntries view.1

private theorem challengeEntries_completeWith {m : Type → Type} [Monad m] [LawfulMonad m]
    (protocol : ProtocolSpec) (path : Path protocol)
    (draw : (q : ChallengeNode plainRoles protocol) → m (challengeSpec plainRoles protocol q)) :
    viewEntries <$> completeWith protocol path draw =
      replayChallenges protocol path draw := by
  induction protocol using FreeM.rec with
  | pure u =>
    cases path
    let view : TranscriptAt plainRoles (.pure u) ⟨⟩ := ⟨⟨⟩, rfl⟩
    change viewEntries <$> pure view = pure []
    exact LawfulApplicative.map_pure _ _
  | liftBind a rest ih =>
    obtain ⟨branch, path⟩ := path
    cases a with
    | message X =>
      rw [completeWith, replayChallenges]
      change _ = List.map (ChallengeNode.liftEntry branch) <$>
        replayChallenges (rest branch) path (childDraw plainRoles (.message X) rest draw branch)
      rw [← ih, Functor.map_map, Functor.map_map]
      rfl
    | challenge C =>
      cases branch
      rw [completeWith, replayChallenges]
      change _ = (do
        let value ← rootDraw plainRoles (.challenge C) rest draw rfl
        let tail ← replayChallenges (rest ()) path
          (childDraw plainRoles (.challenge C) rest draw ())
        pure ((⟨⟨.inl ⟨⟩, rfl⟩, value⟩ :
          (q : ChallengeNode plainRoles (.liftBind (.challenge C) rest)) ×
            challengeSpec plainRoles (.liftBind (.challenge C) rest) q) ::
          tail.map (ChallengeNode.liftEntry (next := rest) ())))
      rw [_root_.map_bind]
      congr 1
      funext value
      rw [← ih, bind_map_left, Functor.map_map, map_eq_pure_bind]
      rfl

private theorem liftEntry_injective {a : PlainPos} {rest : PlainPoly.B a → ProtocolSpec}
    (b : PlainPoly.B a) :
    Function.Injective (ChallengeNode.liftEntry (next := rest) b (roles := plainRoles)) := by
  rintro ⟨q, v⟩ ⟨q', v'⟩ he
  obtain rfl := (ChallengeNode.child b).injective (congrArg Sigma.fst he)
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.mp he).2
  rfl

private theorem transcript_eq_of_path_eq_of_challengeEntries_eq {protocol : ProtocolSpec}
    {tr other : Transcript protocol} (hpath : tr.path = other.path)
    (h : tr.challengeEntries = other.challengeEntries) : tr = other := by
  induction protocol using FreeM.rec with
  | pure _ => cases tr; cases other; rfl
  | liftBind a rest ih =>
    obtain ⟨x, tr⟩ := tr
    obtain ⟨y, tr'⟩ := other
    cases a with
    | message X =>
      change Transcript (rest x) at tr
      change Transcript (rest y) at tr'
      change (⟨x, tr.path⟩ : Path (P := PlainPoly) (.liftBind (.message X) rest)) =
        ⟨y, tr'.path⟩ at hpath
      have hxy : x = y := congrArg Sigma.fst hpath
      subst y
      have htail := eq_of_heq (Sigma.mk.inj_iff.mp hpath).2
      change List.map (ChallengeNode.liftEntry (roles := plainRoles) (next := rest) x)
        tr.challengeEntries = List.map (ChallengeNode.liftEntry (roles := plainRoles)
          (next := rest) x)
          tr'.challengeEntries at h
      exact congrArg (Sigma.mk x) (ih x htail (List.map_injective_iff.mpr
        (liftEntry_injective (a := .message X) (rest := rest) x) h))
    | challenge C =>
      change Transcript (rest ()) at tr tr'
      change (⟨(), tr.path⟩ : Path (P := PlainPoly) (.liftBind (.challenge C) rest)) =
        ⟨(), tr'.path⟩ at hpath
      have htail := eq_of_heq (Sigma.mk.inj_iff.mp hpath).2
      change (⟨⟨.inl ⟨⟩, rfl⟩, x⟩ ::
        List.map (ChallengeNode.liftEntry (next := rest) ()) tr.challengeEntries) =
        (⟨⟨.inl ⟨⟩, rfl⟩, y⟩ ::
          List.map (ChallengeNode.liftEntry ()) tr'.challengeEntries) at h
      obtain ⟨hfirst, hrest⟩ := List.cons.inj h
      have hxy := eq_of_heq (Sigma.mk.inj_iff.mp hfirst).2
      subst y
      exact congrArg (Sigma.mk x) (ih () htail (List.map_injective_iff.mpr
        (liftEntry_injective (a := .challenge C) (rest := rest) ()) hrest))

private theorem completeWith_run_of_replay {protocol : ProtocolSpec} {σ : Type}
    (tr : Transcript protocol) (state : σ)
    (draw : (q : ChallengeNode plainRoles protocol) → StateT σ ProbComp (challengeSpec plainRoles
      protocol q))
    (h : (replayChallenges protocol tr.path draw).run state = pure (tr.challengeEntries, state)) :
    (completeWith protocol tr.path draw).run state =
      pure ((⟨tr, rfl⟩ : TranscriptAt plainRoles protocol tr.path), state) := by
  refine (map_inj_right
    (f := fun z : TranscriptAt plainRoles protocol tr.path × σ => (viewEntries z.1, z.2))
    ?_).mp ?_
  · intro ⟨view, st⟩ ⟨other, st'⟩ hz
    obtain ⟨hentries, hstate⟩ := Prod.mk.inj hz
    exact Prod.ext (Subtype.ext (transcript_eq_of_path_eq_of_challengeEntries_eq
      (view.2.trans other.2.symm) hentries)) hstate
  · rw [← StateT.run_map, challengeEntries_completeWith, h]
    exact (LawfulApplicative.map_pure _ _).symm

/-- Partial completion returns a given transcript exactly when each of its challenge entries has
a defined draw with the same value. -/
theorem completeWith_eq_some_iff (protocol : ProtocolSpec) (path : Path protocol)
    (draw : (q : ChallengeNode plainRoles protocol) → Option (challengeSpec plainRoles protocol q))
    (view : TranscriptAt plainRoles protocol path) :
    completeWith protocol path draw = some view ↔ ∀ e ∈ view.1.challengeEntries, draw e.1 = some
      e.2 := by
  constructor
  · intro h
    induction protocol using FreeM.rec with
    | pure _ => intro e he; cases he
    | liftBind a rest ih =>
      obtain ⟨branch, path⟩ := path
      cases a with
      | message X =>
        obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
        intro e he
        obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp he
        exact ih branch path _ tail ht entry hm
      | challenge C =>
        cases branch
        obtain ⟨x, hx, hm⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp hm
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact hx
        · obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp he
          exact ih () path _ tail ht entry hm
  · obtain ⟨tr, rfl⟩ := view
    intro hits
    induction protocol using FreeM.rec with
    | pure u => cases tr; rfl
    | liftBind a rest ih =>
      obtain ⟨x, tail⟩ := tr
      cases a with
      | message X =>
        change Transcript (rest x) at tail
        change TranscriptAt.prepend x <$> completeWith (m := Option) _ tail.path _ = _
        rw [ih _ _ tail (fun e he => hits _ (List.mem_map_of_mem he))]
        rfl
      | challenge C =>
        change Transcript (rest ()) at tail
        have root := hits _ (List.mem_cons_self ..)
        change (rootDraw plainRoles (.challenge C) rest draw rfl >>= _) = _
        rw [show rootDraw plainRoles (.challenge C) rest draw rfl = some x from root]
        change TranscriptAt.prepend x <$> completeWith (m := Option) _ tail.path _ = _
        rw [ih _ _ tail (fun e he => hits _ (List.mem_cons_of_mem _ (List.mem_map_of_mem he)))]
        rfl

/-- Every challenge answer in a supported completion result is stored in the final cache
under the key for `stmt` and that challenge node. -/
theorem complete_cache_hits {StmtIn : Type} {protocol : ProtocolSpec} [DecidableEq StmtIn]
    [DecidableEq (ChallengeNode plainRoles protocol)] (stmt : StmtIn) (path : Path protocol)
    (so : QueryImpl (keyedChallengeSpec StmtIn protocol) ProbComp)
    (cache : (keyedChallengeSpec StmtIn protocol).QueryCache) (z)
    (hz : z ∈ support ((simulateQ so.withCaching (complete stmt path)).run cache)) :
    ∀ e ∈ z.1.1.challengeEntries, z.2 (stmt, e.1) = some e.2 := by
  have hp := QueryImpl.simulateQ_toPartialImpl_snd_of_mem_support_run_simulateQ_withCaching
    so _ hz
  rw [complete, simulateQ_completeWith] at hp
  simpa only [keyByStatement, simulateQ_spec_query, QueryCache.toPartialImpl_apply] using
    (completeWith_eq_some_iff protocol path _ z.1).mp hp

/-- Completing a path against the world and challenge oracles gives the transcript and final
challenge state of a run against the challenge oracle alone. The world state stays fixed. -/
theorem StatefulOracle.runStage_complete {ι StmtIn : Type} {protocol : ProtocolSpec}
    {ambient : OracleSpec ι} (world : StatefulOracle unifSpec ambient)
    (challenges : StatefulOracle unifSpec (keyedChallengeSpec StmtIn protocol))
    (stmt : StmtIn) (path : Path protocol)
    (state : world.State × challenges.State) :
    (simulateQ (world.prod challenges).withImports.impl
      (simulateQ QueryImpl.challengeWithCoins (complete stmt path))).run state =
      (fun z => (z.1, state.1, z.2)) <$>
        (simulateQ challenges.impl (complete stmt path)).run state.2 := by
  let oracle := world.prod challenges
  let impl := oracle.withImports.impl
  change (simulateQ impl (simulateQ QueryImpl.challengeWithCoins (complete stmt path))).run
    state = _
  rw [QueryImpl.simulateQ_simulateQ_eq_mk_of_apply (fun q =>
    simulateQ_spec_query impl (.inr (.inr q)))]
  exact (map_run_simulateQ_eq_of_query_map_eq _ _ (Prod.mk state.1) (fun _ _ => rfl)
    (complete stmt path) state.2).symm

section Cache

variable {StmtIn : Type} {protocol : ProtocolSpec} [DecidableEq StmtIn] [DecidableEq (ChallengeNode
    plainRoles protocol)]
  [∀ q, SampleableType (challengeSpec plainRoles protocol q)]

/-- If the cache contains the transcript's challenge answers at the keys for `stmt`, completion
returns the transcript at its own path and leaves the cache unchanged. -/
theorem complete_cached (stmt : StmtIn) (tr : Transcript protocol)
    (cache : (keyedChallengeSpec StmtIn protocol).QueryCache)
    (hit : ∀ e ∈ tr.challengeEntries, cache (stmt, e.1) = some e.2) :
    (simulateQ (keyedChallengeSpec StmtIn protocol).randomOracle (complete stmt tr.path)).run cache
      =
      pure ((⟨tr, rfl⟩ : TranscriptAt plainRoles protocol tr.path), cache) := by
  rw [complete, simulateQ_completeWith]
  apply completeWith_run_of_replay
  simp only [keyByStatement, simulateQ_spec_query]
  simpa only [id_eq, LawfulFunctor.id_map] using
    replayChallenges_keyed (spec := keyedChallengeSpec StmtIn protocol) tr cache (fun q => (stmt,
      q))
      (fun _ => id) (fun e he => ⟨e.2, hit e he, rfl⟩)

end Cache

/-! ### Completing from the prover's log -/

section Log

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

end Log

end Interactive
