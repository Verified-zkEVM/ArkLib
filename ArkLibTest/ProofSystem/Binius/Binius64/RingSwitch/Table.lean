/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/

import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Table

/-!
# Binius64 prefix ring-switching tests

The fixture has a three-entry packed witness, one zero padding entry, and one surplus
coordinate. Its final evaluation is away from the Boolean cube.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

namespace ArkLibTest.Binius64.RingSwitch

open Binius.Binius64.RingSwitch
open RingSwitching.Packing.TensorPrefix.Computable (Cube)

private def ghash (n : ℕ) : F := BF128Ghash.ofBitVec (BitVec.ofNat 128 n)

private def packed (y : Cube 2) : F :=
  #[ghash 3, ghash (2 ^ 127 + 7), ghash 15, ghash 0][(finFunctionFinEquiv y).val]!

private def z : Fin 2 → F := ![ghash 2, ghash 4]
private def surplus : Fin 1 → F := fun _ => ghash 3
private def challenge : Fin 7 → F := fun i => if i = 0 then ghash 2 else ghash 0
private def zLow : Fin 7 → F := fun i => if i = 0 then ghash 3 else ghash 0
private def columns := honestColumns 3 z surplus packed

run_cmd do
  let result := (packWitness 2 #[1, 2, 3]).map (·.map BF128Ghash.ConcreteBF128Ghash.toBitVec)
  unless result == some #[0x20000000000000001#128, 3#128, 0#128, 0#128] do
    throwError "Unexpected word order or padding in the packed witness."
  unless (packWitness 0 #[1, 2, 3]).isNone do
    throwError "The witness packer accepted words exceeding the field table size."
  unless columns 127 == ghash 0x14 do
    throwError "Unexpected ring-switching column for the highest polynomial coordinate."
  unless headVerify zLow (ghash 0x12) columns challenge == some (ghash 6) do
    throwError "Ring switching did not produce the expected product-sumcheck target."
  unless (headVerify zLow (ghash 0x13) columns challenge).isNone do
    throwError "Ring switching accepted an inconsistent source evaluation claim."
  unless multiplierTable 3 z surplus challenge (finFunctionFinEquiv.symm (3 : Fin 4)) == ghash 0 do
    throwError "The multiplier is nonzero outside the prefix."
  unless evaluateMultiplier 3 z surplus challenge ![ghash 5, ghash 6] == ghash 0x38 do
    throwError "The multiplier did not match the expected off-cube evaluation."

end ArkLibTest.Binius64.RingSwitch
