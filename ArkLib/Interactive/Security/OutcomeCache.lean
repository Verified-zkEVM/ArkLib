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

variable {ι : Type} {ambient : OracleSpec ι}

/-- For every outcome in the support of a plain verifier run with cached challenges, the final
cache is the initial cache updated with the transcript's challenge entries. An initially empty
cache ends with exactly those entries. -/
theorem Verifier.cache_eq_of_mem_support_runWithCoins {ν : Type}
    {verifierSpec : OracleSpec ν}
    {protocol : Protocol} {StmtIn : Type} {StmtOut : Path protocol → Type} {ProverOut :
      Generic.Transcript
      plainRoles protocol → Type}
    [DecidableEq (ChallengeNode plainRoles protocol)] [∀ q, SampleableType (challengeSpec
      plainRoles protocol q)]
    (V : Verifier verifierSpec protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
      (stmt : StmtIn)
    (p : Generic.Prover plainRoles (unifSpec + ambient) protocol ProverOut)
    (st : world.State × (challengeSpec plainRoles protocol).QueryCache)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    {z : Outcome plainRoles protocol ProverOut StmtOut × (world.State × (challengeSpec plainRoles
      protocol).QueryCache)}
    (hz : z ∈ support ((simulateQ (world.prod (.cached _)).withImports.impl
      (V.runWithCoins stmt p embedding)).run st)) :
    z.2.2 = z.1.1.challengeEntries.foldl (fun c e => c.cacheQuery e.1 e.2) st.2 := by
  unfold Verifier.runWithCoins at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨⟨tr, out, ⟨⟩⟩, afterInteraction⟩, hinteraction, htail⟩ := hz
  obtain ⟨⟨verdict, finalState⟩, hdecision, hz⟩ := htail
  have hinteractionCache := cache_eq_of_mem_support_cached_run (roles := plainRoles)
    (protocol := protocol)
    world p st (z := (⟨tr, out, ()⟩, afterInteraction)) hinteraction
  simp only [simulateQ_pure, StateT.run_pure] at hz
  cases hz
  have hcache := world.cache_eq_of_mem_support_run_nonKey
    (allQueriesSatisfy_simulateQ_nonChallenge QueryImpl.verifierWithCoins
      ((V.liftWorld embedding).decide stmt (Generic.Transcript.path tr) (toPlainView protocol
        tr)).run
      verifierQuery_nonChallenge) afterInteraction hdecision
  exact hcache.trans hinteractionCache

/-- For every outcome in the support of an oracle verifier run with cached challenges, the final
cache is the initial cache updated with the transcript's challenge entries. An initially empty
cache ends with exactly those entries. -/
theorem OracleVerifier.cache_eq_of_mem_support_runWithCoins {ν : Type}
    {verifierSpec : OracleSpec ν}
    {protocol : OracleProtocol} {StmtIn : Type} {StmtOut : Path protocol → Type}
    {inputOracles : OracleBundle} {outputOracles : Path protocol → OracleBundle}
    {ProverOut : Generic.Transcript oracleRoles protocol → Type}
    [DecidableEq (ChallengeNode oracleRoles protocol)] [∀ q, SampleableType (challengeSpec
      oracleRoles protocol
      q)]
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
      (world : StatefulOracle unifSpec ambient)
    (stmt : StmtIn) (data : inputOracles.Data) (p : Generic.Prover oracleRoles (unifSpec + ambient)
      protocol ProverOut)
    (st : world.State × (challengeSpec oracleRoles protocol).QueryCache)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    {z : Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut outputOracles) ×
      (world.State × (challengeSpec oracleRoles protocol).QueryCache)}
    (hz : z ∈ support ((simulateQ (world.prod (.cached _)).withImports.impl
      (V.runWithCoins stmt data p embedding)).run st)) :
    z.2.2 = z.1.1.challengeEntries.foldl (fun c e => c.cacheQuery e.1 e.2) st.2 := by
  rw [OracleVerifier.runWithCoins_eq V stmt data p embedding] at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨⟨tr, out, ⟨⟩⟩, afterInteraction⟩, hinteraction, htail⟩ := hz
  obtain ⟨⟨verdict, finalState⟩, hdecision, hz⟩ := htail
  have hinteractionCache := cache_eq_of_mem_support_cached_run (roles := oracleRoles)
    (protocol := protocol)
    world p st (z := (⟨tr, out, ()⟩, afterInteraction)) hinteraction
  simp only [simulateQ_pure, StateT.run_pure] at hz
  cases hz
  let pathData : (pathBundle inputOracles protocol (Generic.Transcript.path tr)).Data := (data,
    oracleMessages protocol tr)
  have hcache := world.cache_eq_of_mem_support_run_nonKey
    (allQueriesSatisfy_simulateQ_nonChallenge _ _
      (oracleVerifierQuery_nonChallenge ((pathBundle inputOracles protocol (Generic.Transcript.path
        tr)).answer
        pathData))) afterInteraction hdecision
  exact hcache.trans hinteractionCache

/-- Replaying the transcript's path from the final cache of a plain verifier run returns its
recorded challenge entries and the same cache. -/
theorem Verifier.replayChallenges_of_mem_support_runWithCoins {ν : Type}
    {verifierSpec : OracleSpec ν}
    {protocol : Protocol} {StmtIn : Type} {StmtOut : Path protocol → Type} {ProverOut :
      Generic.Transcript
      plainRoles protocol → Type}
    [DecidableEq (ChallengeNode plainRoles protocol)] [∀ q, SampleableType (challengeSpec
      plainRoles protocol q)]
    (V : Verifier verifierSpec protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
      (stmt : StmtIn)
    (p : Generic.Prover plainRoles (unifSpec + ambient) protocol ProverOut)
    (st : world.State × (challengeSpec plainRoles protocol).QueryCache)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    {z : Outcome plainRoles protocol ProverOut StmtOut × (world.State × (challengeSpec plainRoles
      protocol).QueryCache)}
    (hz : z ∈ support ((simulateQ (world.prod (.cached _)).withImports.impl
      (V.runWithCoins stmt p embedding)).run st)) :
    (replayChallenges protocol z.1.1.path (challengeSpec plainRoles protocol).randomOracle).run
      z.2.2 =
      pure (z.1.1.challengeEntries, z.2.2) := by
  apply replayChallenges_cached
  rw [V.cache_eq_of_mem_support_runWithCoins world stmt p st embedding hz]
  exact fun _ he => z.1.1.foldl_challengeEntries_lookup_eq_some st.2 he

/-- Replaying the transcript's path from the final cache of an oracle verifier run returns its
recorded challenge entries and the same cache. -/
theorem OracleVerifier.replayChallenges_of_mem_support_runWithCoins {ν : Type}
    {verifierSpec : OracleSpec ν}
    {protocol : OracleProtocol} {StmtIn : Type} {StmtOut : Path protocol → Type}
    {inputOracles : OracleBundle} {outputOracles : Path protocol → OracleBundle}
    {ProverOut : Generic.Transcript oracleRoles protocol → Type}
    [DecidableEq (ChallengeNode oracleRoles protocol)] [∀ q, SampleableType (challengeSpec
      oracleRoles protocol
      q)]
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
      (world : StatefulOracle unifSpec ambient)
    (stmt : StmtIn) (data : inputOracles.Data) (p : Generic.Prover oracleRoles (unifSpec + ambient)
      protocol ProverOut)
    (st : world.State × (challengeSpec oracleRoles protocol).QueryCache)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    {z : Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut outputOracles) ×
      (world.State × (challengeSpec oracleRoles protocol).QueryCache)}
    (hz : z ∈ support ((simulateQ (world.prod (.cached _)).withImports.impl
      (V.runWithCoins stmt data p embedding)).run st)) :
    (replayChallenges protocol z.1.1.path (challengeSpec oracleRoles protocol).randomOracle).run
      z.2.2 =
      pure (z.1.1.challengeEntries, z.2.2) := by
  apply replayChallenges_cached
  rw [V.cache_eq_of_mem_support_runWithCoins world stmt data p st embedding hz]
  exact fun _ he => z.1.1.foldl_challengeEntries_lookup_eq_some st.2 he

end Interactive
