/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.LoggedExecution
public import ArkLib.Interactive.Oracle.QueriesByMove

/-!
# Lemmas of the queries by move

The run's oracle slots are private coins, world queries and challenges, in that order. The
verifier accesses the world through its oracle embedding. `runWithQueriesByMove` records
the partial transcript, querier and public queries for each participant action, including at the
leaf. The decision's queries form a separate log. Forgetting the entries and the queries to the
challenge oracles (`QueriesByMove.toLog`) gives `runWithLog`, with its separate
prover and decision logs. Forgetting all logs gives `runWithCoins`. The same holds for the
ambient queries by move and for a run with a separate prover setup entry. The lemmas also hold when
a handler answers the queries in any lawful monad.

## Main definitions

* `OracleVerifier.runWithProverSetup`: run a prover setup and log it as an entry of its own,
  then run `runWithQueriesByMove` with the prover it returns.
* `OracleVerifier.QueriesByMove.toAmbient`: keep only the ambient queries of the decision.

## Main statements

* `OracleVerifier.toLog_runWithQueriesByMove`: forgetting the entries gives `runWithLog`.
* `OracleVerifier.map_fst_runWithQueriesByMove`: forgetting all queries gives `runWithCoins`.
* `OracleVerifier.toLog_runWithAmbientQueriesByMove`,
  `OracleVerifier.map_fst_runWithAmbientQueriesByMove`: the same for the ambient queries by move,
  with `runWithAmbientLog`.
* `OracleVerifier.toLog_runWithProverSetup`, `OracleVerifier.map_fst_runWithProverSetup`: the
  same for a run with a prover setup.
* `OracleVerifier.simulateQ_toLog_runWithQueriesByMove`,
  `OracleVerifier.simulateQ_toLog_runWithAmbientQueriesByMove`: the lemmas still hold when the
  queries are answered in any lawful monad.

## Implementation notes

Both runners use `OracleVerifier.executeWith`. The lemmas compare their traces after concatenating
the move logs and keeping the world entries.
-/

@[expose] public section

universe u

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle OracleSpec

namespace OracleVerifier

section Execution

variable {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
  {StmtOut : Path protocol → Type} {inputOracles : OracleBundle} {outputOracles : Path protocol →
    OracleBundle}
  {ProverOut : Generic.Transcript oracleRoles protocol → Type}

/-- Run the prover setup `setup`, which computes a prover, and log its queries as an entry of its
own at the empty partial transcript. Then run `runWithQueriesByMove` with that prover. -/
def runWithProverSetup (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles
    outputOracles) (stmt : StmtIn)
    (data : inputOracles.Data)
    (setup : OracleComp (unifSpec + ambient) (Generic.Prover oracleRoles (unifSpec + ambient)
      protocol ProverOut)) :
    OracleComp (unifSpec + (ambient + challengeSpec oracleRoles protocol)) (QueriesByMove V
      ProverOut) := do
  let (prover, queries) ← OracleComp.withWorldQueryLog
    (simulateQ QueryImpl.proverWithCoins setup)
  let result ← V.runWithQueriesByMove stmt data prover
  pure (result.withProverSetup queries)

/-- Keep only the ambient queries of the decision. The outcome and the entries of the moves stay
the same. -/
def QueriesByMove.toAmbient {V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles
    outputOracles}
    (r : QueriesByMove V ProverOut) : AmbientQueriesByMove V ProverOut :=
  ⟨r.outcome, r.moves, r.decisionQueries.fst⟩

/-- Keeping only the ambient queries of the decision turns `runWithQueriesByMove` into
`runWithAmbientQueriesByMove`. In particular, both have the same entries for the moves. -/
theorem toAmbient_runWithQueriesByMove (V : OracleVerifier ambient protocol StmtIn StmtOut
    inputOracles outputOracles)
    (stmt : StmtIn) (data : inputOracles.Data) (prover : Generic.Prover oracleRoles (unifSpec +
      ambient)
      protocol ProverOut) :
    QueriesByMove.toAmbient <$> V.runWithQueriesByMove stmt data prover =
      V.runWithAmbientQueriesByMove stmt data prover := by
  simp only [runWithQueriesByMove, runWithAmbientQueriesByMove, executeWith, Functor.map_map,
    _root_.map_bind, bind_map_left]
  refine bind_congr fun r => ?_
  rw [← map_run_withLogging_addLift_fst, bind_map_left]
  simp [QueriesByMove.toAmbient]

end Execution

section Logged

variable {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
  {StmtOut : Path protocol → Type} {inputOracles : OracleBundle} {outputOracles : Path protocol →
    OracleBundle}
  {ProverOut : Generic.Transcript oracleRoles protocol → Type}

/-- Forgetting the entries of `runWithQueriesByMove` gives `runWithLog`. -/
theorem toLog_runWithQueriesByMove (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles
    outputOracles)
    (stmt : StmtIn) (data : inputOracles.Data) (prover : Generic.Prover oracleRoles (unifSpec +
      ambient)
      protocol ProverOut) :
    QueriesByMove.toLog <$> V.runWithQueriesByMove stmt data prover =
      V.runWithLog stmt data prover :=
  (V.runWithQueriesByMove_toLog stmt data prover).trans (by
    rw [V.runWithLog_eq]
    simp only [OracleComp.withWorldQueryLog, bind_map_left])

/-- Forgetting all the queries of `runWithQueriesByMove` gives `runWithCoins`. -/
theorem map_fst_runWithQueriesByMove (V : OracleVerifier ambient protocol StmtIn StmtOut
    inputOracles outputOracles)
    (stmt : StmtIn) (data : inputOracles.Data) (prover : Generic.Prover oracleRoles (unifSpec +
      ambient)
      protocol ProverOut) :
    QueriesByMove.outcome <$> V.runWithQueriesByMove stmt data prover =
      V.runWithCoins stmt data prover := by
  have h := congrArg (Functor.map Sigma.fst) (V.toLog_runWithQueriesByMove stmt data prover)
  simpa only [Functor.map_map, QueriesByMove.toLog, map_fst_runWithLog] using h

/-- Forgetting the entries of `runWithQueriesByMove` and keeping only the ambient queries of the
decision gives `runWithAmbientLog`. -/
theorem toAmbientLog_runWithQueriesByMove (V : OracleVerifier ambient protocol StmtIn StmtOut
    inputOracles outputOracles)
    (stmt : StmtIn) (data : inputOracles.Data) (prover : Generic.Prover oracleRoles (unifSpec +
      ambient)
      protocol ProverOut) :
    (fun r : QueriesByMove V ProverOut =>
      (r.outcome, (concatQueries r.moves).fst, r.decisionQueries.fst)) <$>
        V.runWithQueriesByMove stmt data prover = V.runWithAmbientLog stmt data prover := by
  rw [← V.map_runWithLog_eq_runWithAmbientLog stmt data prover,
    ← V.toLog_runWithQueriesByMove stmt data prover, Functor.map_map]
  rfl

/-- Forgetting the entries of `runWithProverSetup` gives the setup with its queries logged,
followed by `runWithLog`, with the setup queries in front of the prover log. -/
theorem toLog_runWithProverSetup (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles
    outputOracles) (stmt : StmtIn)
    (data : inputOracles.Data)
    (setup : OracleComp (unifSpec + ambient) (Generic.Prover oracleRoles (unifSpec + ambient)
      protocol ProverOut)) :
    QueriesByMove.toLog <$> V.runWithProverSetup stmt data setup = (do
      let (prover, queries) ← OracleComp.withWorldQueryLog
        (simulateQ QueryImpl.proverWithCoins setup)
      (fun z => (⟨z.1, queries ++ z.2.1, z.2.2⟩ :
        (obs : Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
          outputOracles)) × QueryLog ambient ×
          QueryLog (ambient + (pathBundle inputOracles protocol (Generic.Transcript.path
            obs.1)).spec)))
        <$> V.runWithLog stmt data prover) := by
  simp only [runWithProverSetup, _root_.map_bind, LawfulApplicative.map_pure]
  refine bind_congr fun r => ?_
  rw [← V.toLog_runWithQueriesByMove stmt data r.1, Functor.map_map, map_eq_bind_pure_comp]
  refine bind_congr fun result => ?_
  exact congrArg pure (result.toLog_withProverSetup r.2)

/-- Forgetting the logs of `runWithProverSetup` gives the setup followed by `runWithCoins`
with the prover it computes. -/
theorem map_fst_runWithProverSetup (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles
    outputOracles) (stmt : StmtIn)
    (data : inputOracles.Data)
    (setup : OracleComp (unifSpec + ambient) (Generic.Prover oracleRoles (unifSpec + ambient)
      protocol ProverOut)) :
    QueriesByMove.outcome <$> V.runWithProverSetup stmt data setup = (do
      let prover ← simulateQ QueryImpl.proverWithCoins setup
      V.runWithCoins stmt data prover) := by
  let program := simulateQ (QueryImpl.proverWithCoins (chal := challengeSpec oracleRoles protocol))
    setup
  trans program.withWorldQueryLog >>= fun r => V.runWithCoins stmt data r.1
  · simp only [runWithProverSetup, _root_.map_bind, LawfulApplicative.map_pure]
    refine bind_congr fun r => ?_
    simpa only [map_eq_bind_pure_comp, QueriesByMove.withProverSetup, Function.comp_def] using
      V.map_fst_runWithQueriesByMove stmt data r.1
  · have step := bind_map_left Prod.fst program.withWorldQueryLog (V.runWithCoins stmt data ·)
    rw [OracleComp.fst_map_withWorldQueryLog] at step
    exact step.symm

/-- `toLog_runWithQueriesByMove` with the queries answered by `handler` in any lawful monad, for
example a stateful runtime. -/
theorem simulateQ_toLog_runWithQueriesByMove {m : Type → Type u} [Monad m] [LawfulMonad m]
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (handler : QueryImpl (unifSpec + (ambient + challengeSpec oracleRoles protocol)) m)
      (stmt : StmtIn)
    (data : inputOracles.Data) (prover : Generic.Prover oracleRoles (unifSpec + ambient)
      protocol ProverOut) :
    QueriesByMove.toLog <$> simulateQ handler (V.runWithQueriesByMove stmt data prover) =
      simulateQ handler (V.runWithLog stmt data prover) := by
  rw [← simulateQ_map, toLog_runWithQueriesByMove]

end Logged

section AmbientQueriesByMove

variable {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
  {StmtOut : Path protocol → Type} {inputOracles : OracleBundle} {outputOracles : Path protocol →
    OracleBundle}
  {ProverOut : Generic.Transcript oracleRoles protocol → Type}

/-- Forgetting the entries of `runWithAmbientQueriesByMove` gives `runWithAmbientLog`. -/
theorem toLog_runWithAmbientQueriesByMove (V : OracleVerifier ambient protocol StmtIn StmtOut
    inputOracles outputOracles)
    (stmt : StmtIn) (data : inputOracles.Data) (prover : Generic.Prover oracleRoles (unifSpec +
      ambient)
      protocol ProverOut) :
    AmbientQueriesByMove.toLog <$> V.runWithAmbientQueriesByMove stmt data prover =
      V.runWithAmbientLog stmt data prover :=
  (V.runWithAmbientQueriesByMove_toLog stmt data prover).trans (by
    rw [V.runWithAmbientLog_eq]
    simp only [OracleComp.withWorldQueryLog, bind_map_left])

/-- Forgetting all the queries of `runWithAmbientQueriesByMove` gives `runWithCoins`. -/
theorem map_fst_runWithAmbientQueriesByMove (V : OracleVerifier ambient protocol StmtIn StmtOut
    inputOracles outputOracles)
    (stmt : StmtIn) (data : inputOracles.Data) (prover : Generic.Prover oracleRoles (unifSpec +
      ambient)
      protocol ProverOut) :
    AmbientQueriesByMove.outcome <$> V.runWithAmbientQueriesByMove stmt data prover =
      V.runWithCoins stmt data prover := by
  have h := congrArg (Functor.map Prod.fst) (V.toLog_runWithAmbientQueriesByMove stmt data prover)
  simpa only [Functor.map_map, AmbientQueriesByMove.toLog, map_fst_runWithAmbientLog] using h

/-- `toLog_runWithAmbientQueriesByMove` with the queries answered by `handler` in any lawful
monad. -/
theorem simulateQ_toLog_runWithAmbientQueriesByMove {m : Type → Type u} [Monad m] [LawfulMonad m]
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (handler : QueryImpl (unifSpec + (ambient + challengeSpec oracleRoles protocol)) m)
      (stmt : StmtIn)
    (data : inputOracles.Data) (prover : Generic.Prover oracleRoles (unifSpec + ambient)
      protocol ProverOut) :
    AmbientQueriesByMove.toLog <$>
        simulateQ handler (V.runWithAmbientQueriesByMove stmt data prover) =
      simulateQ handler (V.runWithAmbientLog stmt data prover) := by
  rw [← simulateQ_map, toLog_runWithAmbientQueriesByMove]

end AmbientQueriesByMove

end OracleVerifier

end Interactive
