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
    {s : Protocol} {S : Type} {T : Path s → Type} {Out : Transcript plainRoles s → Type}
    (V : Verifier verifierSpec s S T) (stmt : S)
    (p : Prover plainRoles (unifSpec + ambient) s Out)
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
    {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle} {outputs : Path s → OracleBundle}
    {Out : Transcript oracleRoles s → Type}
    (V : OracleVerifier verifierSpec s S T inputs outputs) (stmt : S) (data : inputs.Data)
    (p : Prover oracleRoles (unifSpec + ambient) s Out)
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
outcome law as fresh uniform draws in the same world. -/
theorem Verifier.evalDist_experiment_cached_eq_fresh {ν : Type}
    {verifierSpec : OracleSpec ν}
    {s : Protocol} {S : Type} {T : Path s → Type}
    {Out : Transcript plainRoles s → Type}
    [DecidableEq (ChallengeNode plainRoles s)] [∀ c, SampleableType (challengeSpec plainRoles s c)]
    [MeasurableSpace (Outcome plainRoles s Out T)]
    (V : Verifier verifierSpec s S T) (world : StatefulOracle unifSpec ambient) (stmt : S)
    (p : Prover plainRoles (unifSpec + ambient) s Out)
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
    {s : Protocol} {S : Type} {T : Path s → Type}
    {Out : Transcript plainRoles s → Type}
    [DecidableEq (ChallengeNode plainRoles s)] [∀ c, SampleableType (challengeSpec plainRoles s c)]
    [MeasurableSpace S] [MeasurableSpace (Outcome plainRoles s Out T)]
    (V : Verifier verifierSpec s S T) (world : StatefulOracle unifSpec ambient)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (inj : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    V.classicalModel (Out := Out) (world.prod (.cached _)) embedding lawful inj =
      V.classicalModel (world.prod (.fresh _)) embedding lawful inj := by
  unfold Verifier.classicalModel
  congr 1
  funext stmt adv
  exact V.evalDist_experiment_cached_eq_fresh world stmt adv embedding

/-- For an oracle verifier's coin-aware run, an initially empty challenge cache gives the same
outcome law as fresh uniform draws in the same world. -/
theorem OracleVerifier.evalDist_experiment_cached_eq_fresh {ν : Type}
    {verifierSpec : OracleSpec ν}
    {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle} {outputs : Path s → OracleBundle}
    {Out : Transcript oracleRoles s → Type}
    [DecidableEq (ChallengeNode oracleRoles s)] [∀ c, SampleableType (challengeSpec oracleRoles s
      c)]
    [MeasurableSpace (Outcome oracleRoles s Out (OracleVerifier.Output T outputs))]
    (V : OracleVerifier verifierSpec s S T inputs outputs) (world : StatefulOracle unifSpec ambient)
    (stmt : S) (data : inputs.Data)
    (p : Prover oracleRoles (unifSpec + ambient) s Out)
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
    {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle} {outputs : Path s → OracleBundle}
    {Out : Transcript oracleRoles s → Type}
    [DecidableEq (ChallengeNode oracleRoles s)] [∀ c, SampleableType (challengeSpec oracleRoles s
      c)]
    [MeasurableSpace (S × inputs.Data)]
    [MeasurableSpace (Outcome oracleRoles s Out (OracleVerifier.Output T outputs))]
    (V : OracleVerifier verifierSpec s S T inputs outputs) (world : StatefulOracle unifSpec ambient)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (inj : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    V.classicalModel (Out := Out) (world.prod (.cached _)) embedding lawful inj =
      V.classicalModel (world.prod (.fresh _)) embedding lawful inj := by
  unfold OracleVerifier.classicalModel
  congr 1
  funext stmt adv
  exact V.evalDist_experiment_cached_eq_fresh world stmt.1 stmt.2 adv embedding

end Interactive
