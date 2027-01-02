/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/

import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.RoundPreparation

/-!
# Commitment round preparation

The first round shares a rounded block's slack with a smaller oracle. The second
round keeps its lone buffer's slack, writes a high pad, and reverses the result.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

namespace Binius.Binius64.LiftedMultiOpening.RoundPreparationTest

open Lean Elab Command
open RoundPreparation

private def config : AdditiveFri.Batch.Config := ⟨3, 1, #[⟨0, 0, 0⟩, ⟨0, 1, 0⟩], [], 2⟩

private def blinder : Array Int := #[30, 31, 32, 33, 34, 35, 36, 37]

private def rounds : Array (RoundInput Int) :=
  #[⟨0, 3, false, #[], none⟩, ⟨1, 3, true, #[99, 100], some blinder⟩]

private def oracles : Array (OracleInput Int) :=
  #[⟨0, 5, false, 0, #[1, 2, 3, 4, 5, 50, 60, 70]⟩, ⟨0, 2, false, 3, #[6, 7]⟩,
    ⟨1, 5, true, 0, #[11, 12, 13, 14, 15, 16, 17, 18]⟩]

private def relations : Array (RelationInput Int) :=
  #[⟨11, #[⟨0, 0, #[1, 2, 0, 0, 0, 0, 0, 0]⟩, ⟨0, 3, #[3, 4]⟩,
      ⟨1, 0, #[5, 6, 0, 0, 0, 0, 0, 0]⟩]⟩,
    ⟨13, #[⟨0, 3, #[7, 8]⟩, ⟨1, 0, #[9, 0, 0, 0, 0, 0, 0, 0]⟩]⟩]

run_cmd do
  match prepare config rounds oracles relations 3 with
  | .error error => throwError "Preparing valid commitment rounds failed: {repr error}"
  | .ok (claim, prepared) =>
    unless claim == 50 && prepared.size == 2 do
      throwError "The relation claims were not batched in queue order."
    unless (prepared[0]?.map (·.message)) == some #[1, 2, 3, 4, 5, 0, 6, 7] do
      throwError "The shared round did not use only the constituents' logical lengths."
    unless (prepared[1]?.map (·.message)) == some #[100, 99, 16, 15, 14, 13, 12, 11] do
      throwError "The lone round did not keep its slack or reverse after writing the pad."
    unless (prepared[1]?.bind (·.mask)) == some blinder do
      throwError "The supplied blinder was not preserved in commitment order."
    unless (prepared[0]?.map (·.transparent)) == some #[1, 2, 0, 0, 0, 0, 24, 28] &&
        (prepared[1]?.map (·.transparent)) == some #[0, 0, 0, 0, 0, 0, 6, 32] do
      throwError "The block multipliers were not batched in commitment order."

run_cmd do
  let overlapping := oracles.setIfInBounds 1 ⟨0, 2, false, 2, #[6, 7]⟩
  match prepareWitness config rounds overlapping with
  | .error (.overlappingContent 0 1) => pure ()
  | _ => throwError "An overlapping constituent was not rejected."
  let reachesPad := oracles.setIfInBounds 2 ⟨1, 7, true, 0, #[11, 12, 13, 14, 15, 16, 17, 18]⟩
  match prepareWitness config rounds reachesPad with
  | .error (.oracleExtent 2) => pure ()
  | _ => throwError "An oracle reaching into the pad was not rejected."
  let nonzeroTail := #[⟨0, #[⟨0, 0, #[0, 0, 0, 0, 0, 1, 0, 0]⟩]⟩]
  match prepare config rounds oracles nonzeroTail 3 with
  | .error (.nonzeroTransparentTail 0 0) => pure ()
  | _ => throwError "A multiplier with nonzero entries past its logical length was not rejected."

run_cmd do
  let config : AdditiveFri.Batch.Config := ⟨0, 1, #[⟨0, 0, 0⟩], [], 2⟩
  let rounds : Array (RoundInput Int) := #[⟨0, 0, false, #[], none⟩]
  let oracles := #[⟨0, 0, false, 0, #[7]⟩]
  match prepareWitness config rounds oracles with
  | .ok witness =>
    unless witness.messages == #[#[7]] do
      throwError "The round's empty-content oracle did not retain its rounded slot."
  | .error error => throwError "Preparing an empty-content oracle failed: {repr error}"

end Binius.Binius64.LiftedMultiOpening.RoundPreparationTest
