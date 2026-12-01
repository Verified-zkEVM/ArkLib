/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Security.StateRestoration.Notions

/-!
# The completed transcript and verdict in a supported state-restoration run

Completion records its challenge answers in the final cache. Verification reads only the world,
so the verifier can produce the observed verdict from the world state left by the prover.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleSpec OracleComp

variable {ι κ S α : Type} {ambient : OracleSpec ι} {keyed : OracleSpec κ} {s : Protocol}
  {Out : S → Path s → Type} {T : Path s → Type}

private theorem runStage_verifier (world : StatefulOracle ambient)
    (challenges : StatefulOracle keyed) (program : OracleComp ambient α)
    (state : world.State × challenges.State) :
    ((world.prod challenges).runStage (simulateQ QueryImpl.verifierWithCoins program)).run state =
      (fun z => (z.1, z.2, state.2)) <$> (simulateQ world.impl program).run state.1 := by
  let oracle := world.prod challenges
  let impl := (QueryImpl.id' unifSpec).liftTarget (StateT oracle.State ProbComp) + oracle.impl
  change (simulateQ impl (simulateQ QueryImpl.verifierWithCoins program)).run state = _
  rw [QueryImpl.simulateQ_simulateQ_eq_mk_of_apply (fun q =>
    simulateQ_spec_query impl (.inr (.inl q)))]
  exact (map_run_simulateQ_eq_of_query_map_eq _ _ (fun w => (w, state.2))
    (fun _ _ => rfl) program state.1).symm

private theorem supported_verdict (V : Verifier ambient s S T) (world : StatefulOracle ambient)
    (stmt : S) (path : Path s) (view : PlainView s path) (state : world.State)
    (z : (Option (T path) × QueryLog ambient) × world.State)
    (hz : z ∈ support ((simulateQ world.impl (V.decide stmt path view).run.withQueryLog).run state))
    (t : T path) (ht : z.1.1 = some t) :
    V.validAcceptance world.impl stmt view.1 (· = cast (congrArg T view.2.symm) t) := by
  obtain ⟨tr, rfl⟩ := view
  apply (V.validAcceptance_iff_support ..).mpr
  refine ⟨state, t, z.2, ?_, rfl⟩
  have hm : (z.1.1, z.2) ∈ support
      ((simulateQ world.impl
        (Prod.fst <$> (V.decide stmt tr.path (toPlainView s tr)).run.withQueryLog)).run state) := by
    rw [simulateQ_map, StateT.run_map, _root_.support_map]
    exact ⟨z, hz, rfl⟩
  have erase (p : OracleComp ambient (Option (T tr.path))) : Prod.fst <$> p.withQueryLog = p :=
    loggingOracle.fst_map_run_simulateQ p
  rwa [erase, ht] at hm

private theorem runStage_bind {τ β γ : Type} {spec : OracleSpec τ}
    (oracle : StatefulOracle spec)
    (p : OracleComp (unifSpec + spec) β) (f : β → OracleComp (unifSpec + spec) γ)
    (st : oracle.State) :
    (oracle.runStage (p >>= f)).run st =
      (oracle.runStage p).run st >>= fun u => (oracle.runStage (f u.1)).run u.2 := by
  simp only [StatefulOracle.runStage, simulateQ_bind, StateT.run_bind]

/-- Each completed transcript entry is present in the final cache. Every observed accepting
verdict lies in the support of the verifier's decision from some world state. -/
theorem srGame_cache_hits_and_verdict [DecidableEq S] [DecidableEq (ChallengeNode plainSig s)]
    (V : Verifier ambient s S T) (world : StatefulOracle ambient)
    (so : QueryImpl (keyedChallengeSpec S s) ProbComp) (adv : SRProver ambient S s Out)
    (state : world.State × (keyedChallengeSpec S s).QueryCache)
    (z : SROutcome ambient S s Out T × world.State × (keyedChallengeSpec S s).QueryCache)
    (hz : z ∈ support (((world.prod (⟨(keyedChallengeSpec S s).QueryCache, pure ∅, so.withCaching⟩ :
      StatefulOracle (keyedChallengeSpec S s))).runStage
      (srGame V adv)).run state)) :
    (∀ e ∈ z.1.view.1.challengeEntries, z.2.2 (z.1.stmt, e.1) = some e.2) ∧
    ∀ t, z.1.verdict = some t → V.validAcceptance world.impl z.1.stmt z.1.view.1
      (· = cast (congrArg T z.1.view.2.symm) t) := by
  erw [srGame, Verifier.liftWorld_self, runStage_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨⟨⟨stmt, path, out⟩, log⟩, st⟩, _, hz⟩ := hz
  erw [runStage_bind, mem_support_bind_iff] at hz
  obtain ⟨completed, hc, hz⟩ := hz
  have frame := world.runStage_completeWithOracle
    (⟨(keyedChallengeSpec S s).QueryCache, pure ∅, so.withCaching⟩ :
      StatefulOracle (keyedChallengeSpec S s)) stmt path st
  erw [frame, _root_.support_map] at hc
  obtain ⟨⟨view, cache⟩, hcache, rfl⟩ := hc
  dsimp only at hz
  erw [runStage_bind, mem_support_bind_iff] at hz
  obtain ⟨verified, hv, hz⟩ := hz
  erw [runStage_verifier, _root_.support_map] at hv
  obtain ⟨⟨⟨verdict, verifyLog⟩, final⟩, hv, rfl⟩ := hv
  change z ∈ support (pure _) at hz
  obtain rfl := (mem_support_pure_iff _ _).mp hz
  exact ⟨complete_cache_hits stmt path so _ _ hcache, supported_verdict V world _ _ _ _ _ hv⟩

end Interactive
