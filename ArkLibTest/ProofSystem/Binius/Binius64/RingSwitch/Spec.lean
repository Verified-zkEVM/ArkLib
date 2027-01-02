/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Spec

/-!
# Computable single-oracle opening checks

The packed table has three used cells and one padding cell. The all-zero source point
selects bit zero of its first cell. The FRI schedule has one lane challenge and one
Reed–Solomon challenge, with no intermediate Reed–Solomon oracle.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

namespace Binius.Binius64.Tests

private def config : AdditiveFri.Config := ⟨1, 1, 1, [], 2⟩

private def statement : RingSwitch.Statement 2 1 :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, 3, 1⟩

private def packed : Array Ghash :=
  #[1, BF128Ghash.ofBitVec (BitVec.ofNat 128 2), BF128Ghash.ofBitVec (BitVec.ofNat 128 4), 0]

private def fieldChallenges : Array Ghash := #[0, 0]

private def queries : Array Nat := #[0, 3]

private def runOpening (claim : RingSwitch.Statement 2 1)
    (change : RingSwitch.Messages → RingSwitch.Messages) : Option Ghash := do
  let (oracle, messages) ← RingSwitch.prove statement config packed (fun _ => 0) fieldChallenges
  RingSwitch.verify claim config oracle (fun _ => 0) fieldChallenges (change messages) queries

run_cmd do
  unless runOpening statement id == some 1 do
    throwError "The honest opening did not return the expected packed evaluation."
  unless (runOpening { statement with value := 0 } id).isNone do
    throwError "The opening accepted a changed input claim."
  let changed (messages : RingSwitch.Messages) :=
    let rounds := messages.opening.rounds.set! 1 ⟨0, 0⟩
    { messages with opening := { messages.opening with rounds } }
  unless (runOpening statement changed).isNone do
    throwError "The opening accepted changed sumcheck coefficients."

end Binius.Binius64.Tests
