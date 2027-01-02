/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/

import ArkLib.ProofSystem.Binius.Binius64.Opening.Spec

/-!
# Product-sumcheck verifier order

The opening rejects a malformed sumcheck transcript before querying FRI, and checks the
terminal product against the value returned by FRI.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

namespace Binius.Binius64.OpeningTests

private def verify (rounds : Array (CompressedSumcheck.RoundMessage Int)) (multiplier : Int) :
    Option Int × Nat :=
  let verifyFri (_ : Unit) : OptionT (StateM Nat) Int := OptionT.mk do
    modify (· + 1)
    return some 3
  (Opening.verifyWithFri 6 (fun _ => multiplier) rounds #[0] verifyFri).run.run 0

run_cmd do
  unless verify #[] 2 == (none, 0) do
    throwError "The verifier ran FRI after rejecting the sumcheck message count."
  unless verify #[⟨6, 0⟩] 2 == (some 3, 1) do
    throwError "The verifier did not return the FRI evaluation."
  unless verify #[⟨6, 0⟩] 1 == (none, 1) do
    throwError "The verifier did not reject a mismatched terminal product."

end Binius.Binius64.OpeningTests
