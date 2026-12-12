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

## Main statements

* `OracleVerifier.simulateQ_runWithLog_erase`: when the queries are answered in any lawful
  monad, forgetting the log of the logged run gives `run` with its queries answered.
* `OracleVerifier.runtime_runWithLog_erase`: a persistent `StatefulOracle` runs the logged run
  directly as `runtime.run (V.runWithLog stmt data prover)`, and forgetting the log and the
  trace gives the ordinary stateful run.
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
combines VCVio's `StatefulOracle.runFrom_eraseTrace` with `map_fst_runWithLog`. -/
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

end OracleVerifier
end Interactive
