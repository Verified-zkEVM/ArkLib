/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.ChallengeRun

/-!
# Cached challenges in classical experiments

Each verifier makes its decision after the interaction. Its decision queries access only the
world and, for an oracle verifier, the data supplied along the transcript's path.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle OracleSpec MeasureTheory

open StatefulOracle (keySlot)

variable {ι : Type} {ambient : OracleSpec ι}

/-- The plain verifier's coin-aware run queries each challenge node at most once. -/
theorem Verifier.freshChallengeQueries_runWithCoins {ν : Type}
    {verifierSpec : OracleSpec ν}
    {protocol : Protocol} {StmtIn : Type} {StmtOut : Path protocol → Type} {ProverOut :
      Generic.Transcript
      plainRoles protocol → Type}
    (V : Verifier verifierSpec protocol StmtIn StmtOut) (stmt : StmtIn)
    (p : Generic.Prover plainRoles (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    FreshKeyQueries keySlot Set.univ (V.runWithCoins stmt p embedding) := by
  unfold Verifier.runWithCoins
  apply (freshChallengeQueries_run p).bind_right
  rintro ⟨tr, out, ⟨⟩⟩
  apply allQueriesSatisfy_bind
  · exact allQueriesSatisfy_simulateQ_nonChallenge _ _ verifierQuery_nonChallenge
  intro verdict
  exact allQueriesSatisfy_pure _ _

/-- The oracle verifier's coin-aware run queries each challenge node at most once. -/
theorem OracleVerifier.freshChallengeQueries_runWithCoins {ν : Type}
    {verifierSpec : OracleSpec ν}
    {protocol : OracleProtocol} {StmtIn : Type} {StmtOut : Path protocol → Type}
    {inputOracles : OracleBundle} {outputOracles : Path protocol → OracleBundle}
    {ProverOut : Generic.Transcript oracleRoles protocol → Type}
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
      (stmt : StmtIn) (data : inputOracles.Data)
    (p : Generic.Prover oracleRoles (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    FreshKeyQueries keySlot Set.univ (V.runWithCoins stmt data p embedding) := by
  rw [OracleVerifier.runWithCoins_eq V stmt data p embedding]
  apply (freshChallengeQueries_run p).bind_right
  rintro ⟨tr, out, ⟨⟩⟩
  apply allQueriesSatisfy_bind
  · exact allQueriesSatisfy_simulateQ_nonChallenge _ _
      (oracleVerifierQuery_nonChallenge _)
  intro verdict
  exact allQueriesSatisfy_pure _ _

/-- For a plain verifier's coin-aware run, an initially empty challenge cache gives the same
outcome distribution as fresh uniform draws in the same world. -/
theorem Verifier.evalDist_experiment_cached_eq_fresh {ν : Type}
    {verifierSpec : OracleSpec ν}
    {protocol : Protocol} {StmtIn : Type} {StmtOut : Path protocol → Type}
    {ProverOut : Generic.Transcript plainRoles protocol → Type}
    [DecidableEq (ChallengeNode plainRoles protocol)] [∀ c, SampleableType (challengeSpec
      plainRoles protocol c)]
    [MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut)]
    (V : Verifier verifierSpec protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
      (stmt : StmtIn)
    (p : Generic.Prover plainRoles (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    𝒟[(world.prod (.cached _)).experiment (V.runWithCoins stmt p embedding)] =
      𝒟[(world.prod (.fresh _)).experiment (V.runWithCoins stmt p embedding)] := by
  rw [StatefulOracle.experiment_cached_eq_fresh world _ (V.freshChallengeQueries_runWithCoins
    stmt p embedding)]

/-- A plain verifier has the same classical model with an initially empty challenge cache
as with fresh uniform challenge draws in the same world. -/
theorem Verifier.classicalModel_cached_eq_fresh {ν : Type}
    {verifierSpec : OracleSpec ν}
    {protocol : Protocol} {StmtIn : Type} {StmtOut : Path protocol → Type}
    {ProverOut : Generic.Transcript plainRoles protocol → Type}
    [DecidableEq (ChallengeNode plainRoles protocol)] [∀ c, SampleableType (challengeSpec
      plainRoles protocol c)]
    [MeasurableSpace StmtIn] [MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut)]
    (V : Verifier verifierSpec protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (inj : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    V.classicalModel (ProverOut := ProverOut) (world.prod (.cached _)) embedding lawful inj =
      V.classicalModel (world.prod (.fresh _)) embedding lawful inj := by
  unfold Verifier.classicalModel
  congr 1
  funext stmt adv
  exact V.evalDist_experiment_cached_eq_fresh world stmt adv embedding

/-- For an oracle verifier's coin-aware run, an initially empty challenge cache gives the same
outcome distribution as fresh uniform draws in the same world. -/
theorem OracleVerifier.evalDist_experiment_cached_eq_fresh {ν : Type}
    {verifierSpec : OracleSpec ν}
    {protocol : OracleProtocol} {StmtIn : Type} {StmtOut : Path protocol → Type}
    {inputOracles : OracleBundle} {outputOracles : Path protocol → OracleBundle}
    {ProverOut : Generic.Transcript oracleRoles protocol → Type}
    [DecidableEq (ChallengeNode oracleRoles protocol)] [∀ c, SampleableType (challengeSpec
      oracleRoles protocol
      c)]
    [MeasurableSpace (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
      outputOracles))]
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
      (world : StatefulOracle unifSpec ambient)
    (stmt : StmtIn) (data : inputOracles.Data)
    (p : Generic.Prover oracleRoles (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    𝒟[(world.prod (.cached _)).experiment (V.runWithCoins stmt data p embedding)] =
      𝒟[(world.prod (.fresh _)).experiment (V.runWithCoins stmt data p embedding)] := by
  rw [StatefulOracle.experiment_cached_eq_fresh world _ (V.freshChallengeQueries_runWithCoins
    stmt data p embedding)]

/-- An oracle verifier has the same classical model with an initially empty challenge cache
as with fresh uniform challenge draws in the same world. -/
theorem OracleVerifier.classicalModel_cached_eq_fresh {ν : Type}
    {verifierSpec : OracleSpec ν}
    {protocol : OracleProtocol} {StmtIn : Type} {StmtOut : Path protocol → Type}
    {inputOracles : OracleBundle} {outputOracles : Path protocol → OracleBundle}
    {ProverOut : Generic.Transcript oracleRoles protocol → Type}
    [DecidableEq (ChallengeNode oracleRoles protocol)] [∀ c, SampleableType (challengeSpec
      oracleRoles protocol
      c)]
    [MeasurableSpace (StmtIn × inputOracles.Data)]
    [MeasurableSpace (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
      outputOracles))]
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
      (world : StatefulOracle unifSpec ambient)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (inj : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    V.classicalModel (ProverOut := ProverOut) (world.prod (.cached _)) embedding lawful inj =
      V.classicalModel (world.prod (.fresh _)) embedding lawful inj := by
  unfold OracleVerifier.classicalModel
  congr 1
  funext stmt adv
  exact V.evalDist_experiment_cached_eq_fresh world stmt.1 stmt.2 adv embedding

end Interactive
