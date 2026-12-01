/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.ChallengeReplay

/-!
# Challenge caches of verifier runs

The verifier's decision preserves the challenge cache built by the interaction. Starting with
an empty cache, the final cache contains precisely the entries in the outcome's transcript.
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

/-- The final cache of a plain verifier run is the initial cache with the transcript's
challenge entries recorded. Starting with the empty cache gives precisely those entries. -/
theorem Verifier.cache_eq_of_mem_support_runWithCoins {ν : Type}
    {verifierSpec : OracleSpec ν}
    {s : Protocol} {S : Type} {T : Path s → Type} {Out : Transcript plainSig s → Type}
    [DecidableEq (ChallengeNode plainSig s)] [∀ q, SampleableType (challengeSpec plainSig s q)]
    (V : Verifier verifierSpec s S T) (world : StatefulOracle ambient) (stmt : S)
    (p : Prover plainSig (unifSpec + ambient) s Out)
    (st : world.State × (challengeSpec plainSig s).QueryCache)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    {z : Outcome plainSig s Out T × (world.State × (challengeSpec plainSig s).QueryCache)}
    (hz : z ∈ support (((world.prod (.cached _)).runStage
      (V.runWithCoins stmt p embedding)).run st)) :
    z.2.2 = z.1.1.challengeEntries.foldl (fun c e => c.cacheQuery e.1 e.2) st.2 := by
  unfold Verifier.runWithCoins at hz
  erw [runStage_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨⟨tr, out, ⟨⟩⟩, afterInteraction⟩, hinteraction, htail⟩ := hz
  erw [runStage_bind, mem_support_bind_iff] at htail
  obtain ⟨⟨verdict, finalState⟩, hdecision, hz⟩ := htail
  have hinteractionCache := cache_eq_of_mem_support_cached_run (l := plainSig) (s := s)
    world p st (z := (⟨tr, out, ()⟩, afterInteraction)) hinteraction
  simp only [StatefulOracle.runStage, simulateQ_pure, StateT.run_pure] at hz
  cases hz
  have hcache := world.cache_eq_of_mem_support_runStage_nonChallenge
    (allQueriesSatisfy_simulateQ_nonChallenge QueryImpl.verifierWithCoins
      ((V.liftWorld embedding).decide stmt (Transcript.path tr) (toPlainView s tr)).run
      verifierQuery_nonChallenge) afterInteraction hdecision
  exact hcache.trans hinteractionCache

/-- The final cache of an oracle verifier run is the initial cache with the transcript's
challenge entries recorded. Starting with the empty cache gives precisely those entries. -/
theorem OracleVerifier.cache_eq_of_mem_support_runWithCoins {ν : Type}
    {verifierSpec : OracleSpec ν}
    {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle} {outputs : Path s → OracleBundle}
    {Out : Transcript oracleSig s → Type}
    [DecidableEq (ChallengeNode oracleSig s)] [∀ q, SampleableType (challengeSpec oracleSig s q)]
    (V : OracleVerifier verifierSpec s S T inputs outputs) (world : StatefulOracle ambient)
    (stmt : S) (data : inputs.Data) (p : Prover oracleSig (unifSpec + ambient) s Out)
    (st : world.State × (challengeSpec oracleSig s).QueryCache)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    {z : Outcome oracleSig s Out (OracleVerifier.Output T outputs) ×
      (world.State × (challengeSpec oracleSig s).QueryCache)}
    (hz : z ∈ support (((world.prod (.cached _)).runStage
      (V.runWithCoins stmt data p embedding)).run st)) :
    z.2.2 = z.1.1.challengeEntries.foldl (fun c e => c.cacheQuery e.1 e.2) st.2 := by
  rw [OracleVerifier.runWithCoins_eq V stmt data p embedding] at hz
  erw [runStage_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨⟨tr, out, ⟨⟩⟩, afterInteraction⟩, hinteraction, htail⟩ := hz
  erw [runStage_bind, mem_support_bind_iff] at htail
  obtain ⟨⟨verdict, finalState⟩, hdecision, hz⟩ := htail
  have hinteractionCache := cache_eq_of_mem_support_cached_run (l := oracleSig) (s := s)
    world p st (z := (⟨tr, out, ()⟩, afterInteraction)) hinteraction
  simp only [StatefulOracle.runStage, simulateQ_pure, StateT.run_pure] at hz
  cases hz
  let pathData : (pathBundle inputs s (Transcript.path tr)).Data := (data, oracleMessages s tr)
  have hcache := world.cache_eq_of_mem_support_runStage_nonChallenge
    (allQueriesSatisfy_simulateQ_nonChallenge _ _
      (oracleVerifierQuery_nonChallenge ((pathBundle inputs s (Transcript.path tr)).answer
        pathData))) afterInteraction hdecision
  exact hcache.trans hinteractionCache

/-- Replaying the transcript's path from the final cache of a plain verifier run returns its
recorded challenge entries and the same cache. -/
theorem Verifier.replayChallenges_of_mem_support_runWithCoins {ν : Type}
    {verifierSpec : OracleSpec ν}
    {s : Protocol} {S : Type} {T : Path s → Type} {Out : Transcript plainSig s → Type}
    [DecidableEq (ChallengeNode plainSig s)] [∀ q, SampleableType (challengeSpec plainSig s q)]
    (V : Verifier verifierSpec s S T) (world : StatefulOracle ambient) (stmt : S)
    (p : Prover plainSig (unifSpec + ambient) s Out)
    (st : world.State × (challengeSpec plainSig s).QueryCache)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    {z : Outcome plainSig s Out T × (world.State × (challengeSpec plainSig s).QueryCache)}
    (hz : z ∈ support (((world.prod (.cached _)).runStage
      (V.runWithCoins stmt p embedding)).run st)) :
    (replayChallenges s z.1.1.path (challengeSpec plainSig s).randomOracle).run z.2.2 =
      pure (z.1.1.challengeEntries, z.2.2) := by
  apply replayChallenges_cached
  rw [V.cache_eq_of_mem_support_runWithCoins world stmt p st embedding hz]
  exact fun _ he => z.1.1.foldl_challengeEntries_lookup_eq_some st.2 he

/-- Replaying the transcript's path from the final cache of an oracle verifier run returns its
recorded challenge entries and the same cache. -/
theorem OracleVerifier.replayChallenges_of_mem_support_runWithCoins {ν : Type}
    {verifierSpec : OracleSpec ν}
    {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle} {outputs : Path s → OracleBundle}
    {Out : Transcript oracleSig s → Type}
    [DecidableEq (ChallengeNode oracleSig s)] [∀ q, SampleableType (challengeSpec oracleSig s q)]
    (V : OracleVerifier verifierSpec s S T inputs outputs) (world : StatefulOracle ambient)
    (stmt : S) (data : inputs.Data) (p : Prover oracleSig (unifSpec + ambient) s Out)
    (st : world.State × (challengeSpec oracleSig s).QueryCache)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    {z : Outcome oracleSig s Out (OracleVerifier.Output T outputs) ×
      (world.State × (challengeSpec oracleSig s).QueryCache)}
    (hz : z ∈ support (((world.prod (.cached _)).runStage
      (V.runWithCoins stmt data p embedding)).run st)) :
    (replayChallenges s z.1.1.path (challengeSpec oracleSig s).randomOracle).run z.2.2 =
      pure (z.1.1.challengeEntries, z.2.2) := by
  apply replayChallenges_cached
  rw [V.cache_eq_of_mem_support_runWithCoins world stmt data p st embedding hz]
  exact fun _ he => z.1.1.foldl_challengeEntries_lookup_eq_some st.2 he

end Interactive
