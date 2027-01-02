/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/

import ArkLib.ProofSystem.Binius.Binius64.Domain

/-!
# Binius64 domain coordinates

The fixture uses the field's polynomial coordinates, not serialized bytes.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

open Binius.Binius64
open Lean Elab Command

run_cmd do
  unless gaoMateerSeed.toBitVec == 0x02000000000000000000000000000000#128 do
    throwError "Unexpected Gao–Mateer seed coordinates."
  unless (gaoMateerBasis 0).toBitVec == 1#128 &&
      (gaoMateerBasis 1).toBitVec == 0x295ac0b1f4731af9676aac9fa4b20b09#128 &&
      (gaoMateerBasis 2).toBitVec == 0x8b49849339334e30987a355cbf0c842b#128 do
    throwError "Unexpected ordered Gao–Mateer basis prefix."

-- A mask of 5 selects positions 0 and 2, with offset one for the twiddle.
run_cmd do
  unless (gaoMateerPoint 3 5).toBitVec == 0x8b49849339334e30987a355cbf0c842a#128 do
    throwError "Unexpected Gao–Mateer domain index order."
  unless (gaoMateerTwiddle 3 5).toBitVec == 0xdb4a932e2cae3d8baca8c2a7190f676b#128 &&
      (gaoMateerTwiddle 0 0).toBitVec == 0#128 do
    throwError "Unexpected Gao–Mateer twiddle index order."

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for n in #[``gaoMateerBasis_zero, ``linearIndependent_gaoMateerBasis] do
    let axioms ← collectAxioms n
    unless axioms.all allowed.contains do
      throwError "{n} depends on unexpected axioms: {axioms}"
