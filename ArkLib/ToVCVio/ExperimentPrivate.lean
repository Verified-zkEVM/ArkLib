/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import VCVio.OracleComp.StatefulOracle.Stages
public import VCVio.OracleComp.SimSemantics.StateT.StateSeparating

/-!
# Private continuations of stateful experiments

## Main statements

* `StatefulOracle.experiment_bind_private` separates a final computation that uses only
  private coins from the oracle experiment that precedes it.

## Implementation notes

The imported computations cannot access the final oracle state. We keep their full
output, including any value passed on from the first stage.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

open OracleComp OracleSpec

variable {ι κ α β : Type} {I : OracleSpec ι} {spec : OracleSpec κ}

/-- When the last computation only uses imports, it can run outside the experiment. -/
theorem StatefulOracle.experiment_bind_private (w : StatefulOracle I spec)
    (program : OracleComp (I + spec) α) (f : α → OracleComp I β) :
    w.experiment (program >>= fun a => liftComp (f a) (I + spec)) =
      (w.experiment program >>= f) := by
  rw [StatefulOracle.experiment_bind, StatefulOracle.experiment_eq_map_experimentWithState,
    bind_map_left]
  refine bind_congr fun z => ?_
  rw [QueryImpl.Stateful.run, StateT.run'_eq,
    QueryImpl.Stateful.simulateQ_liftComp_run_of_query _ (fun _ _ => rfl), Functor.map_map]
  exact id_map _
