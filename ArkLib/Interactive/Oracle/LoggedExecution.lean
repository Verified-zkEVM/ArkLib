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

The run's oracle slots are private coins, world queries and challenges, in that order. The
verifier accesses the world through its oracle embedding.

`OracleVerifier.runWithLog` records the prover's world queries and every decision query in order.
The decision log holds world, input oracle and message oracle queries, with repeats.
Forgetting both logs gives
`OracleVerifier.runWithCoins` (`map_fst_runWithLog`).

This file shows that the logs still change nothing once the queries of the run are answered.
When a handler answers a query by a program, VCVio's `OracleComp.withQueryLog_simulateQ` logs
the queries of that program, in order.

`decideCatching` runs only the decision, in a monad with labelled failures. It keeps the log of
the queries answered before a failure. Rejection and failure therefore stay distinct.

## Main definitions

* `OracleVerifier.decideCatching`: the decision, run in a monad with labelled failures, together
  with the log of the queries answered before a failure.

## Main statements

* `OracleVerifier.simulateQ_runWithLog_erase`: when the queries are answered in any lawful
  monad, forgetting the logs of the logged run gives `runWithCoins` with its queries answered.
* `OracleVerifier.runtime_runWithLog_erase`: a persistent `StatefulOracle` runs the logged run
  directly as `runtime.run (V.runWithLog stmt data prover)`, and forgetting the logs and the
  trace gives the ordinary stateful run.
-/

@[expose] public section

universe v

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle OracleSpec

namespace OracleVerifier

section Logged
variable {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
  {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
  {outputOracles : Path protocol → OracleBundle}
  {ProverOut : Transcript oracleRoles protocol → Type}

/-- Answering the queries of the logged run in any lawful monad and then forgetting both logs gives
`runWithCoins` with its queries answered by the same handler. -/
theorem simulateQ_runWithLog_erase {m : Type → Type v} [Monad m] [LawfulMonad m]
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (handler : QueryImpl (unifSpec + (ambient + challengeSpec oracleRoles protocol)) m)
      (stmt : StmtIn)
    (data : inputOracles.Data) (prover : Prover oracleRoles (unifSpec + ambient)
      protocol ProverOut) :
    Sigma.fst <$> simulateQ handler (V.runWithLog stmt data prover) =
      simulateQ handler (V.runWithCoins stmt data prover) := by
  rw [← simulateQ_map, map_fst_runWithLog]

/-- Running the logged run in a persistent runtime and forgetting the logs and the trace gives
the ordinary stateful run: the runtime's setup, then the run with the runtime's handler. This
combines VCVio's `StatefulOracle.runFrom_eraseTrace` with `map_fst_runWithLog`. -/
theorem runtime_runWithLog_erase {κ : Type} {Import : OracleSpec.{0, 0} κ}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (runtime : StatefulOracle Import (unifSpec + (ambient + challengeSpec oracleRoles protocol)))
      (stmt : StmtIn)
    (data : inputOracles.Data) (prover : Prover oracleRoles (unifSpec + ambient)
      protocol ProverOut) :
    (fun result => (result.output.1, result.state)) <$>
        runtime.run (V.runWithLog stmt data prover) =
      runtime.init >>= fun state =>
        runtime.impl.runState state (V.runWithCoins stmt data prover) := by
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

end Logged

variable {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
  {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
  {outputOracles : Path protocol → OracleBundle}

/-- Run the verifier's decision in a monad with labelled failures, and log every query that got
an answer before a failure. The failing query has no answer and adds no log entry. The state
transformer sits below the exception transformer. Rejection and failure therefore stay distinct,
and both keep the completed query log. Each answer is prepended to the log, and the log is
reversed once at the end. The log is therefore in query order, at linear cost.

`decideCatching` takes a path, a view and bundle data as arguments and does not run the
interaction. No law relates it to `runWithLog`. The laws `simulateQ_runWithLog_erase` and
`runtime_runWithLog_erase` cover the ordinary logged run only. -/
def decideCatching {ε : Type} {m : Type → Type v} [Monad m]
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (handler : QueryImpl ambient (ExceptT ε m)) (stmt : StmtIn) (path : Path protocol)
    (view : View protocol path) (data : (pathBundle inputOracles protocol path).Data) :
    m (Except ε (Option (StmtOut path)) × QueryLog (ambient + (pathBundle inputOracles protocol
      path).spec)) :=
  let spec := ambient + (pathBundle inputOracles protocol path).spec
  let answer : QueryImpl spec (ExceptT ε m) :=
    QueryImpl.addLift handler ((pathBundle inputOracles protocol path).answer data)
  let logged : QueryImpl spec (ExceptT ε (StateT (QueryLog spec) m)) := ⟨fun q =>
    ExceptT.mk do
      let result ← liftM (answer q).run
      match result with
      | .error e => pure (.error e)
      | .ok a =>
        modify (⟨q, a⟩ :: ·)
        pure (.ok a)⟩
  (fun r => (r.1, r.2.reverse)) <$> ((simulateQ logged (V.decide stmt path view).run).run).run []

end OracleVerifier
end Interactive
