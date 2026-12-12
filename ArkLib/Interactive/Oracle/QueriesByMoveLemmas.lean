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

The run's oracle slots are the prover's private coins and the challenges, in that order.
`runWithQueriesByMove` records the partial transcript, querier and challenge draws for each
participant action, including at the leaf. The decision's queries form a separate log. Forgetting
the entries (`QueriesByMove.toLog`) gives `runWithLog`. Forgetting all logs gives `run`. The same
holds for a run with a separate prover setup entry. The lemmas also hold when a handler answers
the queries in any lawful monad.

## Main definitions

* `OracleVerifier.runWithProverSetup`: run a prover setup and log it as an entry of its own,
  then run `runWithQueriesByMove` with the prover it returns.

## Main statements

* `OracleVerifier.toLog_runWithQueriesByMove`: forgetting the entries gives `runWithLog`.
* `OracleVerifier.map_fst_runWithQueriesByMove`: forgetting all queries gives `run`.
* `OracleVerifier.toLog_runWithProverSetup`, `OracleVerifier.map_fst_runWithProverSetup`: the
  same for a run with a prover setup.
* `OracleVerifier.simulateQ_toLog_runWithQueriesByMove`: the first lemma still holds when the
  queries are answered in any lawful monad.

## Implementation notes

Both runners use `OracleVerifier.executeWith`. The lemmas compare their traces after forgetting
the move logs.
-/

@[expose] public section

universe u

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

namespace OracleVerifier

variable {StmtIn : Type} {protocol : OracleProtocolSpec}
  {StmtOut : Type} {inputOracles : OracleBundle} {outputOracles : OracleBundle}
  {ProverOut : OracleTranscript protocol → Type}

local notation "Full" => unifSpec + challengeSpec oracleRoles protocol

/-- Run the prover setup `setup`, which computes a prover from private coins, and log it as an
entry of its own at the empty partial transcript. Then run `runWithQueriesByMove` with that
prover. -/
def runWithProverSetup (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn) (data : inputOracles.Data)
    (setup : ProbComp (OracleProverStrategy unifSpec protocol ProverOut)) :
    OracleComp Full (QueriesByMove V ProverOut) := do
  let prover ← simulateQ (QueryImpl.ofLift unifSpec (OracleComp Full)) setup
  let result ← V.runWithQueriesByMove stmt data prover
  pure result.withProverSetup

/-- Forgetting the entries of `runWithQueriesByMove` gives `runWithLog`. -/
theorem toLog_runWithQueriesByMove
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn) (data : inputOracles.Data)
    (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    QueriesByMove.toLog <$> V.runWithQueriesByMove stmt data prover =
      V.runWithLog stmt data prover := by
  have hfst : ∀ (p : Focal oracleRoles (OracleComp Full) protocol ProverOut)
      (c : Counterpart oracleRoles (OracleComp Full) protocol (fun _ => PUnit)),
      Prod.fst <$> runLoggingMoves protocol p c = TwoParty.Lens.run protocol p c := by
    intro p c
    have h := congrArg (Functor.map Prod.fst) (runLoggingMoves_log protocol p c)
    simp only [Functor.map_map] at h
    exact h.trans (loggingOracle.fst_map_run_simulateQ _)
  rw [runWithLog_eq, ← hfst, bind_map_left]
  simp only [runWithQueriesByMove, executeWith, Functor.map_map, _root_.map_bind, bind_map_left]
  exact bind_congr fun a => rfl

/-- Forgetting all the queries of `runWithQueriesByMove` gives `run`. -/
theorem map_fst_runWithQueriesByMove
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn) (data : inputOracles.Data)
    (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    QueriesByMove.outcome <$> V.runWithQueriesByMove stmt data prover =
      V.run stmt data prover := by
  have h := congrArg (Functor.map Sigma.fst) (V.toLog_runWithQueriesByMove stmt data prover)
  simpa only [Functor.map_map, QueriesByMove.toLog, map_fst_runWithLog] using h

/-- Forgetting the entries of `runWithProverSetup` gives the setup followed by `runWithLog`. -/
theorem toLog_runWithProverSetup
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles) (stmt : StmtIn)
    (data : inputOracles.Data)
    (setup : ProbComp (OracleProverStrategy unifSpec protocol ProverOut)) :
    QueriesByMove.toLog <$> V.runWithProverSetup stmt data setup = (do
      let prover ← simulateQ (QueryImpl.ofLift unifSpec (OracleComp Full)) setup
      V.runWithLog stmt data prover) := by
  simp only [runWithProverSetup, _root_.map_bind, LawfulApplicative.map_pure]
  refine bind_congr fun prover => ?_
  rw [← V.toLog_runWithQueriesByMove stmt data prover, map_eq_bind_pure_comp]
  rfl

/-- Forgetting the logs of `runWithProverSetup` gives the setup followed by `run` with the
prover it computes. -/
theorem map_fst_runWithProverSetup
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles) (stmt : StmtIn)
    (data : inputOracles.Data)
    (setup : ProbComp (OracleProverStrategy unifSpec protocol ProverOut)) :
    QueriesByMove.outcome <$> V.runWithProverSetup stmt data setup = (do
      let prover ← simulateQ (QueryImpl.ofLift unifSpec (OracleComp Full)) setup
      V.run stmt data prover) := by
  simp only [runWithProverSetup, _root_.map_bind, LawfulApplicative.map_pure]
  refine bind_congr fun prover => ?_
  rw [← V.map_fst_runWithQueriesByMove stmt data prover, map_eq_bind_pure_comp]
  rfl

/-- `toLog_runWithQueriesByMove` with the queries answered by `handler` in any lawful monad, for
example a stateful runtime. -/
theorem simulateQ_toLog_runWithQueriesByMove {m : Type → Type u} [Monad m] [LawfulMonad m]
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (handler : QueryImpl Full m) (stmt : StmtIn) (data : inputOracles.Data)
    (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    QueriesByMove.toLog <$> simulateQ handler (V.runWithQueriesByMove stmt data prover) =
      simulateQ handler (V.runWithLog stmt data prover) := by
  rw [← simulateQ_map, toLog_runWithQueriesByMove]

end OracleVerifier

end Interactive
