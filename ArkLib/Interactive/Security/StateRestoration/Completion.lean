/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Security.StateRestoration.Keyed
public import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial

/-!
# Completing a plain protocol path

A path fixes the prover messages and the positions of the challenges. Completion reads the
challenge at each of those positions and combines the answers with the messages.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

/-- Attach a move before a transcript of the selected subtree at a given path. -/
def TranscriptAt.prepend {a : PlainPos} {rest : PlainPoly.B a → ProtocolSpec}
    (move : Move plainRoles a) {path : Path (rest (plainRoles.toFunB a move))}
    (tail : TranscriptAt plainRoles (rest (plainRoles.toFunB a move)) path) :
    TranscriptAt plainRoles (.liftBind a rest) ⟨plainRoles.toFunB a move, path⟩ :=
  ⟨⟨move, tail.1⟩, congrArg (Sigma.mk (plainRoles.toFunB a move)) tail.2⟩

/-- Fill a path with challenges drawn by the given computation at each challenge node. -/
def completeWith {m : Type → Type} [Monad m] :
    (protocol : ProtocolSpec) → (path : Path protocol) →
    ((q : ChallengeNode plainRoles protocol) → m (challengeSpec plainRoles protocol q)) → m
      (TranscriptAt plainRoles protocol path)
  | .pure _, ⟨⟩, _ => pure ⟨⟨⟩, rfl⟩
  | .liftBind (.message X) rest, ⟨msg, path⟩, draw =>
    TranscriptAt.prepend (a := .message X) msg <$>
      completeWith (rest msg) path (childDraw plainRoles (.message X) rest draw msg)
  | .liftBind (.challenge C) rest, ⟨⟨⟩, path⟩, draw => do
    let value ← rootDraw plainRoles (.challenge C) rest draw rfl
    TranscriptAt.prepend (a := .challenge C) value <$>
      completeWith (rest ()) path (childDraw plainRoles (.challenge C) rest draw ())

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

/-- Fill a path with the challenge answers at its nodes for the statement `stmt`. -/
def complete {StmtIn : Type} {protocol : ProtocolSpec} (stmt : StmtIn) (path : Path protocol) :
    OracleComp (keyedChallengeSpec StmtIn protocol) (TranscriptAt plainRoles protocol path) :=
  completeWith protocol path (keyByStatement stmt)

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
        ((V.liftWorld embedding).verify stmt view.1).run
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

end Cache

end Interactive
