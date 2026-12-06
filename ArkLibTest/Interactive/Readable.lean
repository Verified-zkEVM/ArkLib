/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Reduction
import ArkLib.Interactive.Oracle.Reduction

/-! Acceptance examples for the readable definitions: protocols, provers, verifiers and
reductions, plain and oracle. -/

open Interactive

namespace Interactive.Tests.Readable

/-- The prover sends a number, then the verifier replies with a bit. -/
def round : Protocol := .message ℕ fun _ => .challenge Bool .done

/-- The constructors are the library's protocol tree. -/
example : round = .liftBind (.message ℕ) (fun _ => .liftBind (.challenge Bool) fun _ => .pure ()) :=
  rfl

/-- A transcript of `round` is a number and a bit. -/
example : Generic.Transcript plainRoles round = ((_ : ℕ) × (_ : Bool) × Unit) := rfl

/-- The readable transcript is the same type, built from scratch. -/
example : Readable.Transcript round = ((_ : ℕ) × (_ : Bool) × Unit) := rfl

/-- In a readable transcript the challenge bit has type `Bool` itself. -/
example (tr : Readable.Transcript round) : Bool := tr.2.1

/-- Converting a readable transcript to the library form keeps its moves. -/
example : (Readable.Transcript.toTranscript (protocol := round) ⟨3, true, ()⟩) = ⟨(3 : ℕ), true,
    ()⟩ :=
  rfl

/-- A prover for `round` that sends `3` and outputs the challenge it received, typed with the
library's `Prover`. The numeral needs its type: Lean sees the message type as PolyFun's
`Move plainRoles (.message ℕ)`, which instance search does not unfold to `ℕ`. -/
def sendThree : Generic.Prover plainRoles []ₒ round (fun _ => Bool) :=
  pure ⟨(3 : ℕ), pure fun b => pure b⟩

/-- The same prover typed with the definition from scratch. Here the message type is `ℕ`
itself, so the numeral elaborates as written. -/
def sendThree' : Readable.Prover []ₒ round (fun _ => Bool) :=
  pure ⟨3, pure fun b => pure b⟩

/-- The two provers are the same term. -/
example : (sendThree' : Generic.Prover plainRoles []ₒ round (fun _ => Bool)) = sendThree := rfl

/-- `Readable.prover_eq` transports a readable prover to the library's type. -/
example : cast (Readable.prover_eq []ₒ round (fun _ => Bool)) sendThree' = sendThree := rfl

/-- Matching on the readable constructors. -/
def firstMove : Protocol → String
  | .done => "done"
  | .message _ _ => "message"
  | .liftBind (.challenge _) _ => "challenge"

example : firstMove round = "message" := rfl

/-! ### Verifiers and reductions -/

/-- A verifier for `round` that accepts exactly when the challenge bit is `true`, stated on the
readable transcript. The bit has type `Bool`, so it can be the condition of an `if` directly. -/
def acceptOnTrue : Readable.Verifier []ₒ round Unit (fun _ => Unit) where
  decide _ tr := if tr.2.1 then pure () else failure

/-- In the library form, the verifier makes the same decision on the view of a transcript. -/
example (tr : Readable.Transcript round) :
    acceptOnTrue.toVerifier.decide () tr.path (toPlainView round tr.toTranscript) =
      acceptOnTrue.decide () tr := by
  simp

/-- A proof for `round`: the readable prover and verifier, with outputs `Unit`. -/
def roundProof :
    Readable.Reduction []ₒ round Unit (fun _ => Unit) (fun _ => Unit) (fun _ => Unit) where
  prover _ _ := pure ⟨3, pure fun _ => pure ()⟩
  verifier := acceptOnTrue

/-- The library form of the readable proof is a `Proof`. -/
def roundProof' : Proof []ₒ round Unit (fun _ => Unit) := roundProof.toReduction

/-- Converting to the library form and back returns the same proof. -/
example : Readable.Reduction.equiv.symm roundProof' = roundProof :=
  Readable.Reduction.equiv.left_inv roundProof

/-! ### Oracle protocols -/

/-- The prover sends a function `ℕ → ℕ` as an oracle message, then the verifier sends a bit. -/
def oracleRound : OracleProtocol :=
  .oracle (ℕ → ℕ) OracleInterface.instFunction (.challenge Bool .done)

/-- The full transcript records the function and the bit. -/
example : Generic.Transcript oracleRoles oracleRound = ((_ : ℕ → ℕ) × (_ : Bool) × Unit) := rfl

/-- The verifier's view records only a marker for the oracle message. -/
example : Generic.Transcript viewRoles oracleRound = ((_ : Unit) × (_ : Bool) × Unit) := rfl

/-- The readable full transcript records the function and the bit. -/
example : Readable.OracleTranscript oracleRound = ((_ : ℕ → ℕ) × (_ : Bool) × Unit) := rfl

/-- The readable view leaves the oracle message out. -/
example : Readable.ViewTranscript oracleRound = ((_ : Bool) × Unit) := rfl

/-- An oracle prover that sends the doubling function, typed with the definition from scratch.
-/
def sendDouble : Readable.OracleProver []ₒ oracleRound (fun _ => Unit) :=
  pure ⟨fun n => 2 * n, pure fun _ => pure ()⟩

/-- `Readable.oracleProver_eq` transports it to the library's `OracleProver`. -/
def sendDouble' : OracleProver []ₒ oracleRound (fun _ => Unit) :=
  cast (Readable.oracleProver_eq []ₒ oracleRound (fun _ => Unit)) sendDouble

example : (sendDouble : OracleProver []ₒ oracleRound (fun _ => Unit)) = sendDouble' := rfl

/-- An oracle verifier for `oracleRound` that accepts exactly when the challenge bit is `true`,
stated on the readable view. It has no input oracles and no output oracles. -/
def acceptOnTrueOracle :
    Readable.OracleVerifier []ₒ oracleRound Unit (fun _ => Unit) OracleBundle.empty
      (fun _ => OracleBundle.empty) where
  decide _ v := if v.1 then pure () else failure
  outputMap _ _ := { f := fun _ => (), impl := ⟨fun q => q.elim⟩, law := fun _ q => q.elim }

/-- An oracle proof for `oracleRound`: the readable oracle prover and oracle verifier. -/
def oracleRoundProof :
    Readable.OracleReduction []ₒ oracleRound Unit OracleBundle.empty (fun _ => Unit) (fun _ => Unit)
      (fun _ => OracleBundle.empty) (fun _ => Unit) where
  prover _ _ _ := cast (Readable.oracleProver_eq (unifSpec + []ₒ) oracleRound _).symm
    (sendDouble'.simulate (QueryImpl.ofLift []ₒ (OracleComp (unifSpec + []ₒ))))
  verifier := acceptOnTrueOracle

/-- The library form of the readable oracle proof is an `OracleProof`. -/
def oracleRoundProof' : OracleProof []ₒ oracleRound Unit OracleBundle.empty (fun _ => Unit) :=
  oracleRoundProof.toOracleReduction

end Interactive.Tests.Readable
