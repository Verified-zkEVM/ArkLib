/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/

import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Fri.Batch

/-!
# Batched FRI execution tests

The tests distinguish the two within-oracle challenge windows, three oracle weights,
and two nonzero lifts. The values in the mixed batch are small integers so that the
separate contributions and the expected sum can be calculated directly.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

namespace ArkLibTest.Binius64.AdditiveFri.Batch

open Binius.Binius64.AdditiveFri.Batch

private def config (arities : List Nat) : Config :=
  ⟨2, 1, #[⟨2, 0, 1⟩, ⟨0, 2, 0⟩, ⟨1, 0, 2⟩], arities, 2⟩

private def batchChallenges : Array Int := #[2, 3, 2, 3, 4, 5]

private def inputs : Array (Array Int) :=
  #[#[1, 2, 3, 4], Array.ofFn fun (i : Fin 32) => 10 * (i.val / 4 : Nat) + (i.val % 4 : Nat) + 1,
    Array.ofFn fun (i : Fin 16) => 100 * (i.val / 4 : Nat) + (i.val % 4 : Nat) + 1]

private def constantInputs : Array (Array Int) :=
  #[Array.replicate 4 1, Array.replicate 32 2, Array.replicate 16 3]

private def twiddle (_ _ : Nat) : Int := 0

private def challenges : Array Int := batchChallenges ++ #[2, 3]

private def readInput (oracle index : Nat) : OptionT (StateM (Array (Nat × Nat))) Int :=
  OptionT.mk do
    modify (·.push (oracle, index))
    return inputs[oracle]?.bind (·[index]?)

run_cmd do
  unless firstWord (config []) inputs batchChallenges ==
      some #[-69, -109, -449, -489, -825, -865, -1205, -1245] do
    throwError "The batch fold did not select the expected challenge windows or lift indices."
  let (claims, reads) := ((firstClaimsM (config []) readInput batchChallenges #[5, 0]).run).run #[]
  unless claims == some #[(5, -865), (0, -69)] do
    throwError "The queried batch values differ from the full first word."
  unless reads ==
      #[(0, 2), (0, 3), (0, 0), (0, 1),
        (1, 20), (1, 21), (1, 22), (1, 23), (1, 0), (1, 1), (1, 2), (1, 3),
        (2, 8), (2, 9), (2, 10), (2, 11), (2, 0), (2, 1), (2, 2), (2, 3)] do
    throwError "The first queries did not read the expected lanes in oracle order."
  unless (firstWord (config []) (inputs.set! 0 #[1]) batchChallenges).isNone do
    throwError "The batch accepted an input with the wrong length."
  unless (firstWord (config []) inputs (batchChallenges.extract 1 6)).isNone do
    throwError "The batch accepted too few challenges."
  let empty : Config := { config [] with oracles := #[] }
  unless (firstWord (F := Int) empty #[] #[]).isNone do
    throwError "The first fold accepted an empty batch."
  let altered : Config := { config [] with oracles := (config []).oracles.set! 0 ⟨3, 0, 1⟩ }
  unless (firstWord altered inputs batchChallenges).isNone do
    throwError "The batch accepted a lift past the common dimension."

run_cmd do
  let schedule := config [1]
  let some folded := prove schedule twiddle constantInputs challenges |
    throwError "The honest prover failed to produce folded words."
  unless folded == #[Array.replicate 8 (-15), Array.replicate 4 15] do
    throwError "The prover produced unexpected folded words."
  unless verify schedule twiddle constantInputs challenges folded #[0, 7] == some (-30) do
    throwError "The batch verifier rejected the honest trace."
  let oversize := folded.set! 0 (Array.replicate 9 (-15))
  unless (verify schedule twiddle constantInputs challenges oversize #[0, 7]).isNone do
    throwError "The batch verifier accepted an oversized intermediate oracle."
  let altered := folded.set! 1 #[0, 15, 15, 15]
  unless (verify schedule twiddle constantInputs challenges altered #[0, 7]).isNone do
    throwError "The batch verifier accepted a changed terminal value."

end ArkLibTest.Binius64.AdditiveFri.Batch
