/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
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

/-- Attach a move before a view of the selected subtree. -/
def PlainView.prepend {a : PlainPos} {rest : PlainPoly.B a → Protocol}
    (move : Move plainSig a) {path : Path (rest (plainSig.toFunB a move))}
    (tail : PlainView (rest (plainSig.toFunB a move)) path) :
    PlainView (.liftBind a rest) ⟨plainSig.toFunB a move, path⟩ :=
  ⟨⟨move, tail.1⟩, congrArg (Sigma.mk (plainSig.toFunB a move)) tail.2⟩

/-- Fill a path with challenges drawn by the given computation at each challenge node. -/
def completeWith {m : Type → Type} [Monad m] :
    (s : Protocol) → (path : Path s) →
    ((q : ChallengeNode plainSig s) → m (challengeSpec plainSig s q)) → m (PlainView s path)
  | .pure _, ⟨⟩, _ => pure ⟨⟨⟩, rfl⟩
  | .liftBind (.message X) rest, ⟨msg, path⟩, draw =>
    PlainView.prepend (a := .message X) msg <$>
      completeWith (rest msg) path (childDraw plainSig (.message X) rest draw msg)
  | .liftBind (.challenge C) rest, ⟨⟨⟩, path⟩, draw => do
    let value ← rootDraw plainSig (.challenge C) rest draw rfl
    PlainView.prepend (a := .challenge C) value <$>
      completeWith (rest ()) path (childDraw plainSig (.challenge C) rest draw ())

private theorem simulateQ_completeWith {ι : Type} {spec : OracleSpec ι}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl spec m) (s : Protocol) (path : Path s)
    (draw : (q : ChallengeNode plainSig s) → OracleComp spec (challengeSpec plainSig s q)) :
    simulateQ impl (completeWith s path draw) =
      completeWith s path (fun q => simulateQ impl (draw q)) := by
  induction s using FreeM.rec with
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

private def viewEntries {s : Protocol} {path : Path s} (view : PlainView s path) :=
  Transcript.challengeEntries view.1

private theorem challengeEntries_completeWith {m : Type → Type} [Monad m] [LawfulMonad m]
    (s : Protocol) (path : Path s)
    (draw : (q : ChallengeNode plainSig s) → m (challengeSpec plainSig s q)) :
    viewEntries <$> completeWith s path draw =
      replayChallenges s path draw := by
  induction s using FreeM.rec with
  | pure u =>
    cases path
    let view : PlainView (.pure u) ⟨⟩ := ⟨⟨⟩, rfl⟩
    change viewEntries <$> pure view = pure []
    exact LawfulApplicative.map_pure _ _
  | liftBind a rest ih =>
    obtain ⟨branch, path⟩ := path
    cases a with
    | message X =>
      rw [completeWith, replayChallenges]
      change _ = List.map (ChallengeNode.liftEntry branch) <$>
        replayChallenges (rest branch) path (childDraw plainSig (.message X) rest draw branch)
      rw [← ih, Functor.map_map, Functor.map_map]
      rfl
    | challenge C =>
      cases branch
      rw [completeWith, replayChallenges]
      change _ = (do
        let value ← rootDraw plainSig (.challenge C) rest draw rfl
        let tail ← replayChallenges (rest ()) path
          (childDraw plainSig (.challenge C) rest draw ())
        pure ((⟨⟨.inl ⟨⟩, rfl⟩, value⟩ :
          (q : ChallengeNode plainSig (.liftBind (.challenge C) rest)) ×
            challengeSpec plainSig (.liftBind (.challenge C) rest) q) ::
          tail.map (ChallengeNode.liftEntry (next := rest) ())))
      rw [_root_.map_bind]
      congr 1
      funext value
      rw [← ih, bind_map_left, Functor.map_map, map_eq_pure_bind]
      rfl

private theorem liftEntry_injective {a : PlainPos} {rest : PlainPoly.B a → Protocol}
    (b : PlainPoly.B a) :
    Function.Injective (ChallengeNode.liftEntry (next := rest) b (l := plainSig)) := by
  rintro ⟨q, v⟩ ⟨q', v'⟩ he
  obtain rfl := (ChallengeNode.child b).injective (congrArg Sigma.fst he)
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.mp he).2
  rfl

private theorem transcript_eq_of_path_eq_of_challengeEntries_eq {s : Protocol}
    {tr other : Transcript plainSig s} (hpath : tr.path = other.path)
    (h : tr.challengeEntries = other.challengeEntries) : tr = other := by
  induction s using FreeM.rec with
  | pure _ => cases tr; cases other; rfl
  | liftBind a rest ih =>
    obtain ⟨x, tr⟩ := tr
    obtain ⟨y, tr'⟩ := other
    cases a with
    | message X =>
      change Transcript plainSig (rest x) at tr
      change Transcript plainSig (rest y) at tr'
      change (⟨x, tr.path⟩ : Path (P := PlainPoly) (.liftBind (.message X) rest)) =
        ⟨y, tr'.path⟩ at hpath
      have hxy : x = y := congrArg Sigma.fst hpath
      subst y
      have htail := eq_of_heq (Sigma.mk.inj_iff.mp hpath).2
      change List.map (ChallengeNode.liftEntry (l := plainSig) (next := rest) x)
        tr.challengeEntries = List.map (ChallengeNode.liftEntry (l := plainSig) (next := rest) x)
          tr'.challengeEntries at h
      exact congrArg (Sigma.mk x) (ih x htail (List.map_injective_iff.mpr
        (liftEntry_injective (a := .message X) (rest := rest) x) h))
    | challenge C =>
      change Transcript plainSig (rest ()) at tr tr'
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

private theorem completeWith_run_of_replay {s : Protocol} {σ : Type}
    (tr : Transcript plainSig s) (state : σ)
    (draw : (q : ChallengeNode plainSig s) → StateT σ ProbComp (challengeSpec plainSig s q))
    (h : (replayChallenges s tr.path draw).run state = pure (tr.challengeEntries, state)) :
    (completeWith s tr.path draw).run state = pure (toPlainView s tr, state) := by
  refine (map_inj_right (f := fun z : PlainView s tr.path × σ => (viewEntries z.1, z.2)) ?_).mp ?_
  · intro ⟨view, st⟩ ⟨other, st'⟩ hz
    obtain ⟨hentries, hstate⟩ := Prod.mk.inj hz
    exact Prod.ext (Subtype.ext (transcript_eq_of_path_eq_of_challengeEntries_eq
      (view.2.trans other.2.symm) hentries)) hstate
  · rw [← StateT.run_map, challengeEntries_completeWith, h]
    exact (LawfulApplicative.map_pure _ _).symm

/-- Fill a path with the challenge answers at its nodes for the statement `stmt`. -/
def complete {S : Type} {s : Protocol} (stmt : S) (path : Path s) :
    OracleComp (keyedChallengeSpec S s) (PlainView s path) :=
  completeWith s path (keyByStatement stmt)

private theorem completeWith_entries_of_some (s : Protocol) (path : Path s)
    (draw : (q : ChallengeNode plainSig s) → Option (challengeSpec plainSig s q))
    (view : PlainView s path) (h : completeWith s path draw = some view) :
    ∀ e ∈ view.1.challengeEntries, draw e.1 = some e.2 := by
  induction s using FreeM.rec with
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

/-- Completion records each challenge answer at its keyed position in the final cache. -/
theorem complete_cache_hits {S : Type} {s : Protocol} [DecidableEq S]
    [DecidableEq (ChallengeNode plainSig s)] (stmt : S) (path : Path s)
    (so : QueryImpl (keyedChallengeSpec S s) ProbComp)
    (cache : (keyedChallengeSpec S s).QueryCache) (z)
    (hz : z ∈ support ((simulateQ so.withCaching (complete stmt path)).run cache)) :
    ∀ e ∈ z.1.1.challengeEntries, z.2 (stmt, e.1) = some e.2 := by
  have hp := QueryImpl.simulateQ_toPartialImpl_snd_of_mem_support_run_simulateQ_withCaching
    so _ hz
  rw [complete, simulateQ_completeWith] at hp
  simpa only [keyByStatement, simulateQ_spec_query, QueryCache.toPartialImpl_apply] using
    completeWith_entries_of_some s path _ z.1 hp

/-- Completion uses only the challenge oracle and preserves the world state. -/
theorem StatefulOracle.runStage_completeWithOracle {ι S : Type} {s : Protocol}
    {ambient : OracleSpec ι} (world : StatefulOracle ambient)
    (challenges : StatefulOracle (keyedChallengeSpec S s))
    (stmt : S) (path : Path s)
    (state : world.State × challenges.State) :
    ((world.prod challenges).runStage
      (simulateQ QueryImpl.challengeWithCoins (complete stmt path))).run state =
      (fun z => (z.1, state.1, z.2)) <$>
        (simulateQ challenges.impl (complete stmt path)).run state.2 := by
  let oracle := world.prod challenges
  let impl := (QueryImpl.id' unifSpec).liftTarget (StateT oracle.State ProbComp) + oracle.impl
  change (simulateQ impl (simulateQ QueryImpl.challengeWithCoins (complete stmt path))).run
    state = _
  rw [QueryImpl.simulateQ_simulateQ_eq_mk_of_apply (fun q =>
    simulateQ_spec_query impl (.inr (.inr q)))]
  exact (map_run_simulateQ_eq_of_query_map_eq _ _ (Prod.mk state.1) (fun _ _ => rfl)
    (complete stmt path) state.2).symm

section Cache

variable {S : Type} {s : Protocol} [DecidableEq S] [DecidableEq (ChallengeNode plainSig s)]
  [∀ q, SampleableType (challengeSpec plainSig s q)]

/-- If the challenge cache already contains the transcript's answers, completion returns that
transcript and leaves every cache entry unchanged. -/
theorem complete_cached (stmt : S) (tr : Transcript plainSig s)
    (cache : (keyedChallengeSpec S s).QueryCache)
    (hit : ∀ e ∈ tr.challengeEntries, cache (stmt, e.1) = some e.2) :
    (simulateQ (keyedChallengeSpec S s).randomOracle (complete stmt tr.path)).run cache =
      pure (toPlainView s tr, cache) := by
  rw [complete, simulateQ_completeWith]
  apply completeWith_run_of_replay
  simp only [keyByStatement, simulateQ_spec_query]
  simpa only [id_eq, LawfulFunctor.id_map] using
    replayChallenges_keyed (spec := keyedChallengeSpec S s) tr cache (fun q => (stmt, q))
      (fun _ => id) (fun e he => ⟨e.2, hit e he, rfl⟩)

/-- Completion in the full experiment performs the same cache reads and preserves the world. -/
theorem StatefulOracle.runStage_complete {ι : Type} {ambient : OracleSpec ι}
    (world : StatefulOracle ambient) (stmt : S) (path : Path s)
    (state : world.State × (keyedChallengeSpec S s).QueryCache) :
    ((world.prod (.cached _)).runStage
      (simulateQ QueryImpl.challengeWithCoins (complete stmt path))).run state =
      (fun z => (z.1, state.1, z.2)) <$>
        (simulateQ (keyedChallengeSpec S s).randomOracle (complete stmt path)).run state.2 :=
  world.runStage_completeWithOracle (.cached _) stmt path state

end Cache

end Interactive
