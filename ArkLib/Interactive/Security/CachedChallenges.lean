/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Security.ChallengeRun

/-!
# Cached challenges in non-adaptive experiments

A plain verifier makes its decision after the interaction, and its decision queries access only
the world. With a challenge cache that starts empty, the coin-aware run therefore has the same
outcome distribution as with fresh challenge draws.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec MeasureTheory

open StatefulOracle (keySlot)

variable {ι : Type} {ambient : OracleSpec ι}

/-- The plain verifier's coin-aware run queries each challenge node at most once. -/
theorem Verifier.freshChallengeQueries_runWithCoins {ν : Type}
    {verifierSpec : OracleSpec ν}
    {protocol : ProtocolSpec} {StmtIn : Type} {StmtOut : Type} {ProverOut : Transcript
      protocol → Type}
    (V : Verifier verifierSpec protocol StmtIn StmtOut) (stmt : StmtIn)
    (p : ProverStrategy (unifSpec + ambient) protocol ProverOut)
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

/-- For a plain verifier's coin-aware run, an initially empty challenge cache gives the same
outcome distribution as fresh uniform draws in the same world. -/
theorem Verifier.evalDist_experiment_cached_eq_fresh {ν : Type}
    {verifierSpec : OracleSpec ν}
    {protocol : ProtocolSpec} {StmtIn : Type} {StmtOut : Type}
    {ProverOut : Transcript protocol → Type}
    [DecidableEq (ChallengeNode plainRoles protocol)] [∀ c, SampleableType (challengeSpec
      plainRoles protocol c)]
    [MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut)]
    (V : Verifier verifierSpec protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
      (stmt : StmtIn)
    (p : ProverStrategy (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    𝒟[(world.prod (.cached _)).experiment (V.runWithCoins stmt p embedding)] =
      𝒟[(world.prod (.fresh _)).experiment (V.runWithCoins stmt p embedding)] := by
  rw [StatefulOracle.experiment_cached_eq_fresh world _ (V.freshChallengeQueries_runWithCoins
    stmt p embedding)]

/-- A plain verifier has the same non-adaptive model with an initially empty challenge cache
as with fresh uniform challenge draws in the same world. -/
theorem Verifier.nonAdaptiveModel_cached_eq_fresh {ν : Type}
    {verifierSpec : OracleSpec ν}
    {protocol : ProtocolSpec} {StmtIn : Type} {StmtOut : Type}
    {ProverOut : Transcript protocol → Type}
    [DecidableEq (ChallengeNode plainRoles protocol)] [∀ c, SampleableType (challengeSpec
      plainRoles protocol c)]
    (V : Verifier verifierSpec protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (inj : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    V.nonAdaptiveModel (ProverOut := ProverOut) (world.prod (.cached _)) embedding lawful inj =
      V.nonAdaptiveModel (world.prod (.fresh _)) embedding lawful inj := by
  unfold Verifier.nonAdaptiveModel
  congr 1
  funext stmt adv
  let : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut) := ⊤
  exact V.evalDist_experiment_cached_eq_fresh world stmt adv embedding

end Interactive
