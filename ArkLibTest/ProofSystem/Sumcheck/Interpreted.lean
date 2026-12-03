/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.InterpretedExecution

/-! # Executable interpreted messages and effect-preserving transport -/

namespace Sumcheck.InterpretedTest
open PFunctor FreeM Interactive Interaction Interaction.TwoParty.Lens Interactive.Oracle OracleComp
  OracleSpec Interpreted

/-- A coefficient-pair message evaluated directly over the natural numbers. -/
def evaluate (msg : ℕ × ℕ) (r : ℕ) : ℕ := msg.1 * r + msg.2

/-- The verifier queries the message at both declared domain points, then at the challenge. -/
def checks : RoundChecks ℕ (fun _ => ℕ) := fun _ target r => OptionT.mk do
  let a ← liftM ((ℕ →ₒ ℕ).query 0)
  let b ← liftM ((ℕ →ₒ ℕ).query 1)
  if a + b = target then
    let value ← liftM ((ℕ →ₒ ℕ).query r)
    return some value
  else return none

/-- A concrete interaction-layer prover with an explicit pure challenge-response move and
private output. -/
def prover : Focal oracleRoles Id (Interpreted.protocol ℕ (ℕ × ℕ) evaluate 1) (fun _ => ℕ) :=
  show Id ((_msg : ℕ × ℕ) × Id (ℕ →
    Focal oracleRoles Id (Interpreted.protocol ℕ (ℕ × ℕ) evaluate 0) (fun _ => ℕ))) from
    pure ⟨(3, 1), pure fun r => pure (r + 50)⟩

/-- The actual deterministic interaction-layer run uses challenge `2` and retains original
data `11`. -/
def runExample : ℕ × Option (ℕ × ℕ) :=
  execute (pure 2 : Id ℕ) checks id 1 5 11 prover

/-- The executable run accepts evaluation `7` and keeps its private output and original data. -/
example : runExample = (52, some (7, 11)) := rfl

#eval runExample

/-- Interpreting coefficient pairs as evaluation functions preserves the actual
interaction-layer run. -/
example :
    execute (pure 2 : Id ℕ) checks id 1 5 11
      (transportProver (evaluateN := fun (f : ℕ → ℕ) r => f r) evaluate 1 prover) =
      execute (pure 2 : Id ℕ) checks id 1 5 11 prover :=
  execute_transport (pure 2 : Id ℕ) checks id evaluate (fun _ _ => rfl) 1 5 11 prover

/-- The constant-output transport is the dependent transport with identity output maps. -/
example :
    transportProver (evaluateN := fun (f : ℕ → ℕ) r => f r) evaluate 1 prover =
      transportFocal evaluate 1 (fun _ => id) prover :=
  rfl

run_cmd
  for decl in [``Sumcheck.Interpreted.run_transport,
      ``Sumcheck.Interpreted.run_transportFocal,
      ``Sumcheck.Interpreted.simulate_transportFocal,
      ``Sumcheck.Interpreted.transportFocal_foldRounds,
      ``Sumcheck.Interpreted.transportProver_transportFocal,
      ``Sumcheck.Interpreted.transportDraw_draw,
      ``Sumcheck.Interpreted.execute_eq_verifier,
      ``Sumcheck.Interpreted.execute_transport,
      ``Sumcheck.Interpreted.verifier_run] do
    for ax in ← Lean.collectAxioms decl do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "unexpected axiom {ax} in {decl}"

end Sumcheck.InterpretedTest
