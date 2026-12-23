/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/

import ArkLib.ProofSystem.Binius.Binius64.Encoding.WitnessRecovery

/-!
# Packed witness recovery controls

The first lane is affine and the second is constant. The reconstructed coefficient order
distinguishes the lane bit from the coefficient bit.
-/

namespace Binius.Binius64.Tests

open Encoding

private def recoveryConfig : AdditiveFri.Config := ⟨1, 1, 1, [], 1⟩

private def symbol (n : Nat) : Ghash :=
  BF128Ghash.ofBitVec (BitVec.ofNat 128 n)

private def codeword : ColumnWord recoveryConfig := fun i lane =>
  if lane = 0 then symbol 3 + gaoMateerPoint recoveryConfig.logLength i.val * symbol 5
  else symbol 4

private def recoveredCoefficients : List Nat :=
  let witness := recoverPackedWitness recoveryConfig codeword
  (List.finRange (2 ^ recoveryConfig.challengeCount)).map fun i =>
    (BF128Ghash.equivBitVec (witness (finFunctionFinEquiv.symm i))).toNat

/-- info: [3, 4, 5, 0] -/
#guard_msgs in
#eval recoveredCoefficients

end Binius.Binius64.Tests
