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

variable {ι : Type} {ambient : OracleSpec ι}

/-- The plain verifier's coin-aware run queries each challenge node at most once. -/
theorem Verifier.freshChallengeQueries_runWithCoins {ν : Type}
    {verifierSpec : OracleSpec ν}
    {s : Protocol} {S : Type} {T : Path s → Type} {Out : Transcript plainSig s → Type}
    (V : Verifier verifierSpec s S T) (stmt : S)
    (p : Prover plainSig (unifSpec + ambient) s Out)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    FreshChallengeQueries Set.univ (V.runWithCoins stmt p embedding) := by
  unfold Verifier.runWithCoins
  apply (freshChallengeQueries_run p).bind
  rintro ⟨tr, out, ⟨⟩⟩ allowed
  apply FreshChallengeQueries.bind_left
  · apply allQueriesSatisfy_simulateQ_nonChallenge
    intro q
    exact (allQueriesSatisfy_query_iff _ _).2 trivial
  intro verdict
  exact FreshChallengeQueries.pure allowed _

/-- The oracle verifier's coin-aware run queries each challenge node at most once. -/
theorem OracleVerifier.freshChallengeQueries_runWithCoins {ν : Type}
    {verifierSpec : OracleSpec ν}
    {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle} {outputs : Path s → OracleBundle}
    {Out : Transcript oracleSig s → Type}
    (V : OracleVerifier verifierSpec s S T inputs outputs) (stmt : S) (data : inputs.Data)
    (p : Prover oracleSig (unifSpec + ambient) s Out)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    FreshChallengeQueries Set.univ (V.runWithCoins stmt data p embedding) := by
  rw [OracleVerifier.runWithCoins_eq V stmt data p embedding]
  apply (freshChallengeQueries_run p).bind
  rintro ⟨tr, out, ⟨⟩⟩ allowed
  apply FreshChallengeQueries.bind_left
  · apply allQueriesSatisfy_simulateQ_nonChallenge
    rintro (q | q)
    · exact (allQueriesSatisfy_query_iff _ _).2 trivial
    · exact allQueriesSatisfy_pure _ _
  intro verdict
  exact FreshChallengeQueries.pure allowed _

/-- Caching the challenges preserves the outcome law of every run. -/
theorem Verifier.evalDist_experiment_cached_eq_fresh {ν : Type}
    {verifierSpec : OracleSpec ν}
    {s : Protocol} {S : Type} {T : Path s → Type}
    {Out : Transcript plainSig s → Type}
    [DecidableEq (ChallengeNode plainSig s)] [∀ c, SampleableType (challengeSpec plainSig s c)]
    [MeasurableSpace (Outcome plainSig s Out T)]
    (V : Verifier verifierSpec s S T) (world : StatefulOracle ambient) (stmt : S)
    (p : Prover plainSig (unifSpec + ambient) s Out)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    𝒟[experiment (world.prod (.cached _)) (V.runWithCoins stmt p embedding)] =
      𝒟[experiment (world.prod (.fresh _)) (V.runWithCoins stmt p embedding)] := by
  rw [StatefulOracle.experiment_cached_eq_fresh world _ (V.freshChallengeQueries_runWithCoins
    stmt p embedding)]

/-- The classical model assigns the same joint law to every adversary with cached or fresh draws. -/
theorem Verifier.classicalModel_cached_eq_fresh {ν : Type}
    {verifierSpec : OracleSpec ν}
    {s : Protocol} {S : Type} {T : Path s → Type}
    {Out : Transcript plainSig s → Type}
    [DecidableEq (ChallengeNode plainSig s)] [∀ c, SampleableType (challengeSpec plainSig s c)]
    [MeasurableSpace S] [MeasurableSpace (Outcome plainSig s Out T)]
    (V : Verifier verifierSpec s S T) (world : StatefulOracle ambient)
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

/-- Caching the challenges preserves the outcome law of every run. -/
theorem OracleVerifier.evalDist_experiment_cached_eq_fresh {ν : Type}
    {verifierSpec : OracleSpec ν}
    {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle} {outputs : Path s → OracleBundle}
    {Out : Transcript oracleSig s → Type}
    [DecidableEq (ChallengeNode oracleSig s)] [∀ c, SampleableType (challengeSpec oracleSig s c)]
    [MeasurableSpace (Outcome oracleSig s Out (OracleVerifier.Output T outputs))]
    (V : OracleVerifier verifierSpec s S T inputs outputs) (world : StatefulOracle ambient)
    (stmt : S) (data : inputs.Data)
    (p : Prover oracleSig (unifSpec + ambient) s Out)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    𝒟[experiment (world.prod (.cached _)) (V.runWithCoins stmt data p embedding)] =
      𝒟[experiment (world.prod (.fresh _)) (V.runWithCoins stmt data p embedding)] := by
  rw [StatefulOracle.experiment_cached_eq_fresh world _ (V.freshChallengeQueries_runWithCoins
    stmt data p embedding)]

/-- The classical model assigns the same joint law to every adversary with cached or fresh draws. -/
theorem OracleVerifier.classicalModel_cached_eq_fresh {ν : Type}
    {verifierSpec : OracleSpec ν}
    {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle} {outputs : Path s → OracleBundle}
    {Out : Transcript oracleSig s → Type}
    [DecidableEq (ChallengeNode oracleSig s)] [∀ c, SampleableType (challengeSpec oracleSig s c)]
    [MeasurableSpace (S × inputs.Data)]
    [MeasurableSpace (Outcome oracleSig s Out (OracleVerifier.Output T outputs))]
    (V : OracleVerifier verifierSpec s S T inputs outputs) (world : StatefulOracle ambient)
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
