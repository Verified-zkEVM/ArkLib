/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.ChallengeReplay

/-!
# Challenge caches of verifier runs

The verifier's decision preserves the cache built by the interaction. Hence the final cache
of the full run contains exactly the challenges recorded in the outcome's transcript.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle OracleSpec

variable {ι α : Type} {ambient : OracleSpec ι}

private theorem runStage_bind {τ β : Type} {spec : OracleSpec τ} (oracle : StatefulOracle spec)
    (program : OracleComp (unifSpec + spec) α) (k : α → OracleComp (unifSpec + spec) β)
    (state : oracle.State) :
    (oracle.runStage (program >>= k)).run state =
      (oracle.runStage program).run state >>= fun result =>
        (oracle.runStage (k result.1)).run result.2 := by
  simp only [StatefulOracle.runStage, simulateQ_bind, StateT.run_bind]

/-- The cache of a full run of the plain verifier from an empty cache contains precisely the
challenge entries of its outcome's transcript. -/
theorem Verifier.cache_eq_of_mem_support_runWithCoins {ν : Type}
    {verifierSpec : OracleSpec ν}
    {s : Protocol} {S : Type} {T : Path s → Type} {Out : Transcript plainSig s → Type}
    [DecidableEq (ChallengeNode plainSig s)] [∀ q, SampleableType (challengeSpec plainSig s q)]
    (V : Verifier verifierSpec s S T) (world : StatefulOracle ambient) (stmt : S)
    (p : Prover plainSig (unifSpec + ambient) s Out) (state : world.State)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    {z : Outcome plainSig s Out T × (world.State × (challengeSpec plainSig s).QueryCache)}
    (hz : z ∈ support (((world.prod (.cached _)).runStage
      (V.runWithCoins stmt p embedding)).run
        (state, (∅ : (challengeSpec plainSig s).QueryCache)))) :
    z.2.2 = z.1.1.challengeEntries.foldl (fun c e => c.cacheQuery e.1 e.2) ∅ := by
  unfold Verifier.runWithCoins at hz
  erw [runStage_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨⟨tr, out, ⟨⟩⟩, afterInteraction⟩, hinteraction, htail⟩ := hz
  erw [runStage_bind, mem_support_bind_iff] at htail
  obtain ⟨⟨verdict, finalState⟩, hdecision, hz⟩ := htail
  have hinteractionCache := cache_eq_of_mem_support_cached_run (l := plainSig) (s := s)
    world p (state, ∅) (z := (⟨tr, out, ()⟩, afterInteraction)) hinteraction
  simp only [StatefulOracle.runStage, simulateQ_pure, StateT.run_pure] at hz
  cases hz
  have hcache := world.cache_eq_of_mem_support_runStage_nonChallenge
    (allQueriesSatisfy_simulateQ_nonChallenge QueryImpl.verifierWithCoins
      ((V.liftWorld embedding).decide stmt (Transcript.path tr) (toPlainView s tr)).run
      (fun q => (allQueriesSatisfy_query_iff _ _).2 trivial)) afterInteraction hdecision
  exact hcache.trans hinteractionCache

/-- The cache of a full run of the oracle verifier from an empty cache contains precisely the
challenge entries of its outcome's transcript. -/
theorem OracleVerifier.cache_eq_of_mem_support_runWithCoins {ν : Type}
    {verifierSpec : OracleSpec ν}
    {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle} {outputs : Path s → OracleBundle}
    {Out : Transcript oracleSig s → Type}
    [DecidableEq (ChallengeNode oracleSig s)] [∀ q, SampleableType (challengeSpec oracleSig s q)]
    (V : OracleVerifier verifierSpec s S T inputs outputs) (world : StatefulOracle ambient)
    (stmt : S) (data : inputs.Data) (p : Prover oracleSig (unifSpec + ambient) s Out)
    (state : world.State)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    {z : Outcome oracleSig s Out (OracleVerifier.Output T outputs) ×
      (world.State × (challengeSpec oracleSig s).QueryCache)}
    (hz : z ∈ support (((world.prod (.cached _)).runStage
      (V.runWithCoins stmt data p embedding)).run
        (state, (∅ : (challengeSpec oracleSig s).QueryCache)))) :
    z.2.2 = z.1.1.challengeEntries.foldl (fun c e => c.cacheQuery e.1 e.2) ∅ := by
  rw [OracleVerifier.runWithCoins_eq V stmt data p embedding] at hz
  erw [runStage_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨⟨tr, out, ⟨⟩⟩, afterInteraction⟩, hinteraction, htail⟩ := hz
  erw [runStage_bind, mem_support_bind_iff] at htail
  obtain ⟨⟨verdict, finalState⟩, hdecision, hz⟩ := htail
  have hinteractionCache := cache_eq_of_mem_support_cached_run (l := oracleSig) (s := s)
    world p (state, ∅) (z := (⟨tr, out, ()⟩, afterInteraction)) hinteraction
  simp only [StatefulOracle.runStage, simulateQ_pure, StateT.run_pure] at hz
  cases hz
  let pathData : (pathBundle inputs s (Transcript.path tr)).Data := (data, oracleMessages s tr)
  let route : QueryImpl (ambient + (pathBundle inputs s (Transcript.path tr)).spec)
      (OracleComp (unifSpec + (ambient + challengeSpec oracleSig s))) :=
    QueryImpl.addLift (QueryImpl.verifierWithCoins (chal := challengeSpec oracleSig s))
      ((pathBundle inputs s (Transcript.path tr)).answer pathData)
  have hroute : ∀ q, AllQueriesSatisfy (route q) IsNonChallengeQuery := by
    rintro (q | q)
    · exact (allQueriesSatisfy_query_iff _ _).2 trivial
    · exact allQueriesSatisfy_pure _ _
  have hcache := world.cache_eq_of_mem_support_runStage_nonChallenge
    (allQueriesSatisfy_simulateQ_nonChallenge _ _ hroute) afterInteraction hdecision
  exact hcache.trans hinteractionCache

end Interactive
