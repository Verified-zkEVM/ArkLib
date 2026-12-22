/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/

import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.Lift

/-!
# Runtime checks for lifted Binius64 oracle words

The two cases cover a nontrivial Reed–Solomon lift and a smaller later-lane window.
-/

namespace Binius.Binius64.Batched.LiftTest

open Lean Elab Command
open Encoding
open AdditiveFri.Batch (Config OracleLayout)

private def checkLift (layout : OracleLayout) : Bool :=
  let config : Config := ⟨4, 1, #[layout, ⟨0, 0, 2⟩], [], 2⟩
  let localWidth := config.logDimension - layout.logLift
  let message := Array.ofFn (n := 2 ^ (localWidth + layout.logLaterBatchSize)) fun j =>
    BF128Ghash.ofBitVec (BitVec.ofNat 128 (j.val * (j.val + 3) + 5))
  match encodeInterleaved config.logDimension config.logInvRate config.maxLater
      (liftedMessageBuffer config layout message),
      encodeInterleaved localWidth config.logInvRate layout.logLaterBatchSize message with
  | some large, some small =>
    let laneCount := 2 ^ config.maxLater
    (List.range large.size).all fun i =>
      let pos := i / laneCount
      let lane := i % laneCount
      large[i]? == small[(pos / 2 ^ layout.logLift) * 2 ^ layout.logLaterBatchSize +
        lane / 2 ^ (config.maxLater - layout.logLaterBatchSize)]?
  | _, _ => false

run_cmd do
  unless checkLift ⟨2, 0, 0⟩ do
    throwError "A lifted one-lane codeword did not repeat its symbols in the shared layout."
  unless checkLift ⟨0, 0, 1⟩ do
    throwError "A local lane did not repeat over the ignored shared lane coordinates."

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``eval_strideCoefficients, ``getD_encodeLane_stride,
      ``encodeInterleaved_liftedMessageBuffer] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "{name} depends on unexpected axioms: {axioms}"

end Binius.Binius64.Batched.LiftTest
