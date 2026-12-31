/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.Extractor
public import VCVio.OracleComp.StatefulOracle.Basic

/-!
# Logged runs of oracle verifiers

The run's oracle slots are the prover's private coins and the challenges, in that order.

`OracleVerifier.runWithLog` records every query of the decision to the input oracles and the
oracle messages, in order and with repeats. Forgetting the log gives `OracleVerifier.run`
(`map_fst_runWithLog`).

This file shows that the log still changes nothing once the queries of the run are answered.
When a handler answers a query by a program, VCVio's `OracleComp.withQueryLog_simulateQ` logs
the queries of that program, in order.

## Main definitions

* `OracleVerifier.runtimeRunWithLog`: runs `V.runWithLog stmt data prover` in a persistent
  `StatefulOracle` and returns the logged output, the final runtime state, and
  `trace.publicQueries`, excluding private coin queries and answers from the surface trace.

## Main statements

* `OracleVerifier.simulateQ_runWithLog_erase`: when the queries are answered in any lawful
  monad, forgetting the log of the logged run gives `run` with its queries answered.
* `OracleVerifier.runtimeRunWithLog_eq_runState`: `runtimeRunWithLog` equals initializing the
  runtime, running `V.runWithLog` with query logging, and projecting the surface trace to its
  public queries.
* `OracleVerifier.runtimeRunWithLog_eraseTrace`: forgetting the public surface trace of
  `runtimeRunWithLog` gives the stateful run of `V.runWithLog`.
* `OracleVerifier.runtimeRunWithLog_erase`: forgetting the decision log and the public surface
  trace of `runtimeRunWithLog` gives the ordinary stateful run.
* `OracleVerifier.runtime_runWithLog_erase`: the same erasure law for the underlying raw call
  `runtime.run (V.runWithLog stmt data prover)`, whose surface trace includes private coin draws.
-/

@[expose] public section

universe v

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

namespace OracleVerifier

variable {StmtIn : Type} {protocol : OracleProtocolSpec}
  {StmtOut : Type} {inputOracles : OracleBundle}
  {outputOracles : OracleBundle}
  {ProverOut : OracleTranscript protocol → Type}

/-- Answering the queries of the logged run in any lawful monad and then forgetting the log gives
`run` with its queries answered by the same handler. -/
theorem simulateQ_runWithLog_erase {m : Type → Type v} [Monad m] [LawfulMonad m]
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (handler : QueryImpl (unifSpec + challengeSpec oracleRoles protocol) m) (stmt : StmtIn)
    (data : inputOracles.Data) (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    Sigma.fst <$> simulateQ handler (V.runWithLog stmt data prover) =
      simulateQ handler (V.run stmt data prover) := by
  rw [← simulateQ_map, map_fst_runWithLog]

/-- Running the logged run in a persistent runtime and forgetting the log and the trace gives
the ordinary stateful run: the runtime's setup, then the run with the runtime's handler. This
combines VCVio's `StatefulOracle.runFrom_eraseTrace` with `map_fst_runWithLog`.

This lemma covers the underlying raw execution `runtime.run`, whose surface trace includes
private coin queries and answers. For a coin-free surface trace of a persistent logged run, use
`OracleVerifier.runtimeRunWithLog`. -/
theorem runtime_runWithLog_erase {κ : Type} {Import : OracleSpec.{0, 0} κ}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (runtime : StatefulOracle Import (unifSpec + challengeSpec oracleRoles protocol))
    (stmt : StmtIn) (data : inputOracles.Data)
    (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    (fun result => (result.output.1, result.state)) <$>
        runtime.run (V.runWithLog stmt data prover) =
      runtime.init >>= fun state =>
        runtime.impl.runState state (V.run stmt data prover) := by
  rw [StatefulOracle.run_eq, _root_.map_bind]
  refine bind_congr fun state => ?_
  have erased := runtime.runFrom_eraseTrace state (V.runWithLog stmt data prover)
  have paired := congrArg (fun program =>
    (fun result => (result.1.1, result.2)) <$> program) erased
  have logged := congrArg (runtime.impl.runState state) (V.map_fst_runWithLog stmt data prover)
  calc
    _ = (fun result => (result.1.1, result.2)) <$>
        runtime.impl.runState state (V.runWithLog stmt data prover) := by
      simpa only [Functor.map_map] using paired
    _ = _ := by
      simpa [QueryImpl.Stateful.runState, monad_norm] using logged

/-- Run `V.runWithLog` in a persistent runtime and return the logged output, the final runtime
state, and the public surface trace (`trace.publicQueries`). Private coin queries and answers are
excluded from the returned trace. -/
def runtimeRunWithLog {κ : Type} {Import : OracleSpec.{0, 0} κ}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (runtime : StatefulOracle Import (unifSpec + challengeSpec oracleRoles protocol))
    (stmt : StmtIn) (data : inputOracles.Data)
    (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    OracleComp Import
      (((obs : Outcome oracleRoles protocol ProverOut
          (OracleVerifier.Output StmtOut outputOracles))
        × QueryLog (pathBundle inputOracles protocol (toView protocol obs.1).path).spec) ×
        runtime.State ×
        QueryLog (challengeSpec oracleRoles protocol)) :=
  (fun result => (result.output, result.state, result.trace.publicQueries)) <$>
    runtime.run (V.runWithLog stmt data prover)

/-- `runtimeRunWithLog` initializes the runtime, runs `V.runWithLog` with query logging, and
projects the surface trace to its public queries. -/
theorem runtimeRunWithLog_eq_runState {κ : Type} {Import : OracleSpec.{0, 0} κ}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (runtime : StatefulOracle Import (unifSpec + challengeSpec oracleRoles protocol))
    (stmt : StmtIn) (data : inputOracles.Data)
    (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    V.runtimeRunWithLog runtime stmt data prover =
      runtime.init >>= fun state =>
        (fun p => (p.1.1, p.2, p.1.2.publicQueries)) <$>
          runtime.impl.runState state (V.runWithLog stmt data prover).withQueryLog := by
  rw [runtimeRunWithLog, StatefulOracle.run_eq, _root_.map_bind]
  refine bind_congr fun state => ?_
  have observed := congrArg
    (fun program => (fun z => (z.1, z.2.1, z.2.2.publicQueries)) <$> program)
    (runtime.runFrom_observe state (V.runWithLog stmt data prover))
  simpa only [Functor.map_map] using observed

/-- Forgetting the public surface trace of `runtimeRunWithLog` gives the stateful run of
`V.runWithLog` with its decision log intact. -/
theorem runtimeRunWithLog_eraseTrace {κ : Type} {Import : OracleSpec.{0, 0} κ}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (runtime : StatefulOracle Import (unifSpec + challengeSpec oracleRoles protocol))
    (stmt : StmtIn) (data : inputOracles.Data)
    (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    (fun result => (result.1, result.2.1)) <$>
        V.runtimeRunWithLog runtime stmt data prover =
      runtime.init >>= fun state =>
        runtime.impl.runState state (V.runWithLog stmt data prover) := by
  rw [runtimeRunWithLog, Functor.map_map, StatefulOracle.run_eq, _root_.map_bind]
  exact bind_congr fun state => runtime.runFrom_eraseTrace state (V.runWithLog stmt data prover)

/-- Forgetting the decision log and the public surface trace of `runtimeRunWithLog` gives the
ordinary stateful run: the runtime's setup, then `run` with the runtime's handler. -/
theorem runtimeRunWithLog_erase {κ : Type} {Import : OracleSpec.{0, 0} κ}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (runtime : StatefulOracle Import (unifSpec + challengeSpec oracleRoles protocol))
    (stmt : StmtIn) (data : inputOracles.Data)
    (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    (fun result => (result.1.1, result.2.1)) <$>
        V.runtimeRunWithLog runtime stmt data prover =
      runtime.init >>= fun state =>
        runtime.impl.runState state (V.run stmt data prover) := by
  simpa only [runtimeRunWithLog, Functor.map_map] using
    V.runtime_runWithLog_erase runtime stmt data prover

end OracleVerifier
end Interactive
