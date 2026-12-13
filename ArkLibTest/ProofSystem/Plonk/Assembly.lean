/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Plonk.Assembly.Data
import Mathlib.Algebra.Field.ZMod

/-!
# The executable wire table of a PLONK circuit over `ZMod 17`

These checks run the executable adapters of `ArkLib.ProofSystem.Plonk.Assembly.Data` on a circuit
with one public input and one addition gate `x₀ + x₀ = x₁`, with `x₀ = 1` and `x₁ = 2`. The
prepared system has two rows on `H = {1, -1}`, where `ω = 16 = -1`.

* `Plonk.Assembly.honestWires` interpolates the wire columns of the full assignment. Its values at
  the rows are the wire values of the prepared circuit.
* `Plonk.Assembly.circuitExtractor` decodes the private assignment `x₁ = 2` from those values.

The tests of the PLONK block, `ArkLibTest.ProofSystem.Plonk.Protocol`, run the same circuit
through the prover, the verifier and the extractors.
-/

namespace ArkLibTest.PlonkAssembly

open Plonk

private abbrev F := ZMod 17

instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private theorem primitive : IsPrimitiveRoot (16 : F) 2 := by
  apply (IsPrimitiveRoot.iff (by decide)).mpr
  constructor
  · decide
  · intro l hl hlt
    have h : l = 1 := by omega
    subst l
    decide

private def domain : EvaluationDomain F 2 := EvaluationDomain.primitiveRoot 16 primitive

private def circuit : ConstraintSystem F 2 1 := ![Gate.add 0 0 1]

private def publicInput : Fin 1 → F := fun _ => 1

private def witness : Fin (2 - 1) → F := fun _ => 2

private theorem satisfied : relation circuit 1 (by decide) publicInput witness := by
  intro i
  fin_cases i
  change (1 : F) * 1 + 1 * 1 + (-1) * 2 + 0 * (1 * 1) + 0 = 0
  decide

private def wires := Assembly.honestWires domain circuit
  (show 1 ≤ 2 by decide) publicInput witness

private def runtimeChecks : IO Unit := do
  let prepared := (circuit.prepare (show 1 ≤ 2 by decide) publicInput).occurrences
    (fullAssignment (show 1 ≤ 2 by decide) publicInput witness)
  unless (∀ p : Fin (3 * 2), Assembly.occurrences domain wires p = prepared p) do
    throw (IO.userError "Honest wire table differs from the prepared wire values at the rows")
  let decoded := Assembly.circuitExtractor domain circuit (show 1 ≤ 2 by decide)
    publicInput wires
  unless decoded 0 = 2 do
    throw (IO.userError "Honest wire table did not decode to the circuit witness")
  IO.println "Plonk wire table interpolation and decoding runtime checks passed."

/-- info: Plonk wire table interpolation and decoding runtime checks passed. -/
#guard_msgs in
#eval runtimeChecks

end ArkLibTest.PlonkAssembly
