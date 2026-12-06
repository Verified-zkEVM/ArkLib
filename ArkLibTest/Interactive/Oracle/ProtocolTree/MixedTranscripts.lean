/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Oracle.Verifier

/-! Paths and full transcripts on a mixed message and oracle protocol. A public bit selects a
`Bool` oracle message or a `Fin 3` oracle message. Oracle messages stay in the full transcript and
project to the same path. The verifier view erases them. -/

open PFunctor PFunctor.FreeM Interactive Interaction

namespace Interactive.MixedTranscriptsTests

section UniverseCanary

-- MixedExample 1, restated: oracle positions are `OraclePos`.
/-- Oracle positions, in `Type 1`. -/
abbrev UniversePosition := OraclePos

-- MixedExample 2, restated: oracle trees are `OracleProtocol`.
/-- Oracle protocols, in `Type 1`. -/
abbrev UniverseTypeTree := OracleProtocol

-- MixedExample 3, restated: structural branch paths are paths `Path protocol`.
/-- Branch paths of an oracle protocol. -/
abbrev UniverseBranchPath (protocol' : OracleProtocol) := Path protocol'

-- MixedExample 4, restated: execution paths are full transcripts
-- `Generic.Transcript oracleRoles protocol`.
/-- Full transcripts of an oracle protocol. -/
abbrev UniverseExecutionPath (protocol : OracleProtocol) := Generic.Transcript oracleRoles protocol

end UniverseCanary

-- MixedExample fixture: the old layer's public node is re-authored as a prover message.
/-- A public bit selects a `Bool` oracle message or a `Fin 3` oracle message. -/
def mixedTree : OracleProtocol :=
  .liftBind (.message Bool) fun
    | false => .liftBind (.oracle Bool OracleInterface.instDefault) (fun _ => .pure ⟨⟩)
    | true => .liftBind (.oracle (Fin 3) OracleInterface.instDefault) (fun _ => .pure ⟨⟩)

/-- The `false` branch with oracle message `false`. -/
def falsePayload : Generic.Transcript oracleRoles mixedTree := ⟨false, false, ⟨⟩⟩

/-- The `false` branch with oracle message `true`. -/
def truePayload : Generic.Transcript oracleRoles mixedTree := ⟨false, true, ⟨⟩⟩

/-- The `true` branch with oracle message `2 : Fin 3`. -/
def finPayload : Generic.Transcript oracleRoles mixedTree := ⟨true, (2 : Fin 3), ⟨⟩⟩

-- MixedExample 5, restated: the execution path is the full transcript.
/-- Distinct oracle messages stay distinct in the full transcript. -/
example : falsePayload ≠ truePayload := by
  intro h
  cases h

-- MixedExample 6, restated: `toBranchPath` is `projectPathAlong oracleRoles`.
/-- Oracle messages on the same public branch have the same path. -/
example : falsePayload.path =
    truePayload.path := rfl

-- MixedExample 7, restated as the concrete path.
/-- The `false` path records the bit and a unit marker for the oracle message. -/
example : falsePayload.path = ⟨false, ⟨⟩, ⟨⟩⟩ := rfl

-- MixedExample 8, restated as row 7.
/-- The `true` path records the bit but not the `Fin 3` oracle message. -/
example : finPayload.path = ⟨true, ⟨⟩, ⟨⟩⟩ := rfl

-- MixedExample 9, restated: tree conversion is removed. The full transcript keeps the oracle
-- message `2 : Fin 3`, which `oracleMessages` returns. The verifier view erases it.
/-- The full transcript keeps the `Fin 3` oracle message. -/
example : (oracleMessages mixedTree finPayload).1 = (2 : Fin 3) := rfl

/-- The verifier view of the `true` branch erases the oracle message. Any two oracle messages
therefore have the same view. -/
example (x y : Fin 3) :
    (toView mixedTree ⟨true, x, ⟨⟩⟩).val = (toView mixedTree ⟨true, y, ⟨⟩⟩).val := rfl

example : (toView mixedTree finPayload).val = ⟨true, ⟨⟩, ⟨⟩⟩ := rfl

/-- The runtime transcript contains the public branch and the complete `Fin 3` oracle message. -/
theorem finPayload_runtime : finPayload = ⟨true, (2 : Fin 3), ⟨⟩⟩ := rfl

end Interactive.MixedTranscriptsTests
