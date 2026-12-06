/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import Lean.Elab.Tactic.Basic
import ArkLib.Interactive.Security.Model

/-! Test-only tactics shared by the interaction-core tests. -/

open Lean Elab Tactic Meta in
/-- Close an equality goal `lhs = rhs` with `Eq.refl lhs`, leaving the definitional check to the
kernel. The elaborator's definitional unfolding does not cache terms with free variables. For
that reason `rfl` on a run with a symbolic secret or hidden bit exceeds the heartbeat budget. The
kernel checks the same proof term directly and rejects it when the sides differ. -/
elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  let goalType ← instantiateMVars (← goal.getType)
  let some (_, lhs, _) := goalType.consumeMData.eq?
    | throwError "kernel_rfl: the goal is not an equality"
  goal.assign (← mkEqRefl lhs)

universe u

namespace Interactive.TestFixtures

/-- Add deterministic coin answers to a handler for a fixture that makes no private draws. -/
def withFixtureCoins {ι : Type} {spec : OracleSpec ι} {m : Type → Type u} [Monad m]
    (handler : QueryImpl spec m) : QueryImpl (unifSpec + spec) m :=
  (⟨fun n => pure ⟨0, Nat.zero_lt_succ n⟩⟩ : QueryImpl unifSpec m) + handler

/-- Give a prover an unused coin slot while keeping its original world queries. -/
def liftFixtureProver {ι : Type} {spec : OracleSpec ι} {P : PFunctor.{u, 0}}
    {roles : PFunctor.Lens P rolePoly0} {protocol : PFunctor.FreeM P Unit}
    {ProverOut : Generic.Transcript roles protocol → Type} (p : Generic.ProverStrategy roles spec
      protocol ProverOut) :
    Generic.ProverStrategy roles (unifSpec + spec) protocol ProverOut :=
  p.simulate (QueryImpl.ofLift spec (OracleComp (unifSpec + spec)))

end Interactive.TestFixtures
