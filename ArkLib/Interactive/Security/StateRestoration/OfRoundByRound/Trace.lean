/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Security.StateRestoration.Completion
public import ArkLib.Interactive.Security.Soundness

/-!
# Step 1: the cache and verdict of a supported run

This is the first step of the proof of `Verifier.srSoundness_of_rbrSoundness`.
`srGame_cache_hits_and_verdict` states two facts about a supported run of `srGame`. The final
cache holds every challenge answer of the completed transcript under its key for the chosen
statement. Each accepted output lies in the support of the verifier's decision on that transcript
from some world state. The proof uses the world state that the prover and completion leave behind:
verification reads only the world, and completion leaves the world state unchanged. The exported
statement keeps only the existence of a world state.

Step 3 (`OfRoundByRound/Charge`) uses both facts to reduce an event to a bad challenge entry in
every answer table that agrees with the completed transcript. Step 2 (`OfRoundByRound/BadKey`)
does not use this file.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleSpec OracleComp

variable {ι κ StmtIn α : Type} {ambient : OracleSpec ι} {keyed : OracleSpec κ}
    {protocol : ProtocolSpec}
  {Out : StmtIn → Path protocol → Type} {StmtOut : Type}

private theorem runStage_verifier (world : StatefulOracle unifSpec ambient)
    (challenges : StatefulOracle unifSpec keyed) (program : OracleComp ambient α)
    (state : world.State × challenges.State) :
    (simulateQ (world.prod challenges).withImports.impl
      (simulateQ QueryImpl.verifierWithCoins program)).run state =
      (fun z => (z.1, z.2, state.2)) <$> (simulateQ world.impl program).run state.1 := by
  let oracle := world.prod challenges
  let impl := oracle.withImports.impl
  change (simulateQ impl (simulateQ QueryImpl.verifierWithCoins program)).run state = _
  rw [QueryImpl.simulateQ_simulateQ_eq_mk_of_apply (fun q =>
    simulateQ_spec_query impl (.inr (.inl q)))]
  exact (map_run_simulateQ_eq_of_query_map_eq _ _ (fun w => (w, state.2))
    (fun _ _ => rfl) program state.1).symm

private theorem supported_verdict (V : Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (stmt : StmtIn) (path : Path protocol) (view : TranscriptAt plainRoles protocol path)
    (state : world.State) (z : (Option StmtOut × QueryLog ambient) × world.State)
    (hz : z ∈ support ((simulateQ world.impl (V.verify stmt view.val).run.withQueryLog).run state))
    (t : StmtOut) (ht : z.1.1 = some t) :
    V.validAcceptance world.impl stmt view.val
      {out | out = t} := by
  obtain ⟨tr, rfl⟩ := view
  apply (V.validAcceptance_iff_support ..).mpr
  refine ⟨state, t, z.2, ?_, rfl⟩
  have hm : (z.1.1, z.2) ∈ support
      ((simulateQ world.impl
        (Prod.fst <$> (V.verify stmt tr).run.withQueryLog)).run
          state) := by
    rw [simulateQ_map, StateT.run_map, _root_.support_map]
    exact ⟨z, hz, rfl⟩
  have erase (p : OracleComp ambient (Option StmtOut)) : Prod.fst <$> p.withQueryLog =
    p :=
    loggingOracle.fst_map_run_simulateQ p
  rwa [erase, ht] at hm

/-- In a supported state-restoration run, the final cache contains every challenge answer
in the completed transcript under its key for the chosen statement. Every accepting verdict
lies in the support of the verifier's decision on that transcript from some world state. -/
theorem srGame_cache_hits_and_verdict [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles
    protocol)]
    (V : Verifier ambient protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
    (so : QueryImpl (keyedChallengeSpec StmtIn protocol) ProbComp) (adv : SRProver ambient StmtIn
      protocol Out)
    (state : world.State × (keyedChallengeSpec StmtIn protocol).QueryCache)
    (z : SROutcome ambient StmtIn protocol Out StmtOut × world.State × (keyedChallengeSpec StmtIn
      protocol).QueryCache)
    (hz : z ∈ support ((simulateQ (world.prod
      (⟨(keyedChallengeSpec StmtIn protocol).QueryCache, pure ∅, so.withCaching⟩ :
        StatefulOracle unifSpec (keyedChallengeSpec StmtIn protocol))).withImports.impl
      (srGame V adv)).run state)) :
    (∀ e ∈ z.1.view.val.challengeEntries, z.2.2 (z.1.stmt, e.1) = some e.2) ∧
    ∀ t, z.1.verdict = some t → V.validAcceptance world.impl z.1.stmt z.1.view.val
      {out | out = t} := by
  erw [srGame, Verifier.liftWorld_self, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨⟨⟨stmt, path, out⟩, log⟩, st⟩, _, hz⟩ := hz
  erw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨completed, hc, hz⟩ := hz
  have frame := StatefulOracle.runStage_complete world
    (⟨(keyedChallengeSpec StmtIn protocol).QueryCache, pure ∅, so.withCaching⟩ :
      StatefulOracle unifSpec (keyedChallengeSpec StmtIn protocol)) stmt path st
  erw [frame, _root_.support_map] at hc
  obtain ⟨⟨view, cache⟩, hcache, rfl⟩ := hc
  dsimp only at hz
  erw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨verified, hv, hz⟩ := hz
  erw [runStage_verifier, _root_.support_map] at hv
  obtain ⟨⟨⟨verdict, verifyLog⟩, final⟩, hv, rfl⟩ := hv
  change z ∈ support (pure _) at hz
  obtain rfl := (mem_support_pure_iff _ _).mp hz
  exact ⟨complete_cache_hits stmt path so _ _ hcache, supported_verdict V world _ _ _ _ _ hv⟩

end Interactive
