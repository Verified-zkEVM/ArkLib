/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Prover

/-! Acceptance examples for the readable protocol constructors and prover equations. -/

open Interactive

namespace Interactive.Tests.Readable

/-- The prover sends a number, then the verifier replies with a bit. -/
def round : Protocol := .message ℕ fun _ => .challenge Bool .done

/-- The constructors are the library's protocol tree. -/
example : round = .liftBind (.message ℕ) (fun _ => .liftBind (.challenge Bool) fun _ => .pure ()) :=
  rfl

/-- A transcript of `round` is a number and a bit. -/
example : Transcript plainSig round = ((_ : ℕ) × (_ : Bool) × Unit) := rfl

/-- A prover for `round` that sends `3` and outputs the challenge it received, typed with the
library's `Prover`. The numeral needs its type: Lean sees the message type as PolyFun's
`Move plainSig (.message ℕ)`, which instance search does not unfold to `ℕ`. -/
def sendThree : Prover plainSig []ₒ round (fun _ => Bool) :=
  pure ⟨(3 : ℕ), pure fun b => pure b⟩

/-- The same prover typed with the definition from scratch. Here the message type is `ℕ`
itself, so the numeral elaborates as written. -/
def sendThree' : Readable.Prover []ₒ round (fun _ => Bool) :=
  pure ⟨3, pure fun b => pure b⟩

/-- The two provers are the same term. -/
example : (sendThree' : Prover plainSig []ₒ round (fun _ => Bool)) = sendThree := rfl

/-- `Readable.prover_eq` transports a readable prover to the library's type. -/
example : cast (Readable.prover_eq []ₒ round (fun _ => Bool)) sendThree' = sendThree := rfl

/-- Matching on the readable constructors. -/
def firstMove : Protocol → String
  | .done => "done"
  | .message _ _ => "message"
  | .liftBind (.challenge _) _ => "challenge"

example : firstMove round = "message" := rfl

end Interactive.Tests.Readable
