/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.Protocol
public import ArkLib.Interactive.Prover

/-!
# Oracle provers

An oracle prover plays the prover's side of an oracle protocol, as the prover `P` of an IOP. It
computes its public messages and its oracle messages in the same way: the verifier can only query
an oracle message, but the prover computes its whole value. The type unfolds by the first move,
and each case is a `rfl` theorem below.

* `OracleProver.done_eq`: at `done`, the prover computes its output.
* `OracleProver.message_eq`: at `message X rest`, it computes a message `x : X` together with
  its prover for `rest x`.
* `OracleProver.oracle_eq`: at `oracle X I rest`, it computes the oracle message `x : X`
  together with its prover for `rest`.
* `OracleProver.challenge_eq`: at `challenge C rest`, it computes how it answers every
  challenge.

`OracleProver` is `Generic.Prover oracleRoles`: the prover of `ArkLib.Interactive.Prover` at the oracle
role assignment. `Readable.OracleProver` writes the same type by recursion on the protocol, and
`Readable.oracleProver_eq` proves that the two types are equal.

## Main definitions

* `OracleProver ambient protocol ProverOut`: a prover for the oracle protocol `protocol` with
  output `ProverOut`.
* `Readable.OracleProver`: the same type, written by recursion on the protocol.

## Main statements

* `OracleProver.done_eq`, `OracleProver.message_eq`, `OracleProver.oracle_eq`,
  `OracleProver.challenge_eq`: the prover type at each kind of move.
* `Readable.oracleProver_eq`: the readable prover type is the library's.
-/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

/-- A prover for the oracle protocol `protocol`. Every step is an oracle computation in `ambient`,
and after the full transcript `tr` the prover outputs a value of type `ProverOut tr`. This is
`Prover` at the oracle role assignment `oracleRoles`. `Readable.oracleProver_eq` proves it equal to
`Readable.OracleProver`, which is written by recursion on the protocol. -/
abbrev OracleProver {ι : Type} (ambient : OracleSpec ι) (protocol : OracleProtocol)
    (ProverOut : Generic.Transcript oracleRoles protocol → Type) : Type :=
  Generic.Prover oracleRoles ambient protocol ProverOut

namespace OracleProver

variable {ι : Type} {ambient : OracleSpec ι}

/-- At the end of an oracle protocol, the prover computes its output. -/
theorem done_eq (ProverOut : Generic.Transcript oracleRoles OracleProtocol.done → Type) :
    OracleProver ambient OracleProtocol.done ProverOut = OracleComp ambient (ProverOut ⟨⟩) := rfl

/-- At a public message, the prover computes the message `x` together with its prover for the
rest of the protocol after `x`. -/
theorem message_eq (X : Type) (rest : X → OracleProtocol)
    (ProverOut : Generic.Transcript oracleRoles (OracleProtocol.message X rest) → Type) :
    OracleProver ambient (OracleProtocol.message X rest) ProverOut =
      OracleComp ambient ((x : X) × OracleProver ambient (rest x) (fun tr => ProverOut ⟨x, tr⟩)) :=
  rfl

/-- At an oracle message, the prover computes the message `x` together with its prover for the
rest of the protocol. -/
theorem oracle_eq (X : Type) (I : OracleInterface X) (rest : OracleProtocol)
    (ProverOut : Generic.Transcript oracleRoles (OracleProtocol.oracle X I rest) → Type) :
    OracleProver ambient (OracleProtocol.oracle X I rest) ProverOut =
      OracleComp ambient ((x : X) × OracleProver ambient rest (fun tr => ProverOut ⟨x, tr⟩)) :=
  rfl

/-- At a challenge, the prover computes its prover for the rest of the protocol after each
challenge `c`. -/
theorem challenge_eq (C : Type) (rest : OracleProtocol)
    (ProverOut : Generic.Transcript oracleRoles (OracleProtocol.challenge C rest) → Type) :
    OracleProver ambient (OracleProtocol.challenge C rest) ProverOut =
      OracleComp ambient ((c : C) → OracleProver ambient rest (fun tr => ProverOut ⟨c, tr⟩)) :=
  rfl

end OracleProver

namespace Readable

/-- The prover of an oracle protocol, by recursion on the protocol. After the readable full
transcript `tr` (`Readable.OracleTranscript`) the prover outputs a value of type `ProverOut tr`.
`oracleProver_eq` proves that it is the library's `Interactive.OracleProver`.

* At `done` the prover computes its output.
* At `message X rest` it computes a message `x : X` and its prover for `rest x`.
* At `oracle X I rest` it computes the oracle message `x : X` and its prover for `rest`.
* At `challenge C rest` it computes, for every challenge `c : C`, its prover for `rest`.

The oracle and challenge cases are written with PolyFun's constructors, since
`OracleProtocol.oracle` and `OracleProtocol.challenge` are not `match` patterns. -/
def OracleProver {ι : Type} (ambient : OracleSpec ι) :
    (protocol : OracleProtocol) → (OracleTranscript protocol → Type) → Type
  | OracleProtocol.done, ProverOut => OracleComp ambient (ProverOut ⟨⟩)
  | OracleProtocol.message X rest, ProverOut =>
    OracleComp ambient ((x : X) × OracleProver ambient (rest x) (fun tr => ProverOut ⟨x, tr⟩))
  | .liftBind (.oracle X _) rest, ProverOut =>
    OracleComp ambient ((x : X) × OracleProver ambient (rest ()) (fun tr => ProverOut ⟨x, tr⟩))
  | .liftBind (.challenge C) rest, ProverOut =>
    OracleComp ambient ((c : C) → OracleProver ambient (rest ()) (fun tr => ProverOut ⟨c, tr⟩))

/-- The readable oracle prover `Readable.OracleProver` is the library's
`Interactive.OracleProver`. The library indexes the output by its own transcripts, which
`OracleTranscript.ofTranscript` converts. -/
theorem oracleProver_eq {ι : Type} (ambient : OracleSpec ι) :
    (protocol : OracleProtocol) → (ProverOut : OracleTranscript protocol → Type) →
      OracleProver ambient protocol ProverOut =
        Interactive.OracleProver ambient protocol (fun tr => ProverOut
          (OracleTranscript.ofTranscript tr))
  | OracleProtocol.done, _ => rfl
  | OracleProtocol.message X rest, ProverOut =>
    congrArg (fun F : X → Type => OracleComp ambient ((x : X) × F x))
      (funext fun x => oracleProver_eq ambient (rest x) (fun tr => ProverOut ⟨x, tr⟩))
  | .liftBind (.oracle X _) rest, ProverOut =>
    congrArg (fun F : X → Type => OracleComp ambient ((x : X) × F x))
      (funext fun x => oracleProver_eq ambient (rest ()) (fun tr => ProverOut ⟨x, tr⟩))
  | .liftBind (.challenge C) rest, ProverOut =>
    congrArg (fun F : C → Type => OracleComp ambient ((c : C) → F c))
      (funext fun c => oracleProver_eq ambient (rest ()) (fun tr => ProverOut ⟨c, tr⟩))

end Readable

end Interactive
