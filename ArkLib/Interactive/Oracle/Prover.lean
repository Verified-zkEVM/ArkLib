/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.ProtocolSpec
public import ArkLib.Interactive.Prover

/-!
# Oracle provers

An oracle prover plays the prover's side of an oracle protocol, as the prover `P` of an IOP. It
computes its public messages and its oracle messages in the same way: the verifier can only query
an oracle message, but the prover computes its whole value. The type unfolds by the first move,
and each case is a `rfl` theorem below.

* `OracleProverStrategy.done_eq`: at `done`, the prover computes its output.
* `OracleProverStrategy.message_eq`: at `message X rest`, it computes a message `x : X` together
  with its prover for `rest x`.
* `OracleProverStrategy.oracle_eq`: at `oracle X I rest`, it computes the oracle message `x : X`
  together with its prover for `rest`.
* `OracleProverStrategy.challenge_eq`: at `challenge C rest`, it computes how it answers every
  challenge.

`OracleProverStrategy` is `Generic.ProverStrategy oracleRoles`: the prover of
`ArkLib.Interactive.Prover` at the oracle role assignment. `Readable.OracleProver` writes the same
type by recursion on the protocol, and `Readable.oracleProver_eq` proves that the two types are
equal.

## Main definitions

* `OracleProverStrategy spec protocol ProverOut`: a prover for the oracle protocol `protocol`
  with output `ProverOut`, whose steps query the prover's own oracles `spec`.
* `Readable.OracleProver`: the same type, written by recursion on the protocol.

## Main statements

* `OracleProverStrategy.done_eq`, `OracleProverStrategy.message_eq`,
  `OracleProverStrategy.oracle_eq`, `OracleProverStrategy.challenge_eq`: the prover type at each
  kind of move.
* `Readable.oracleProver_eq`: the readable prover type is the library's.
-/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

/-- A prover for the oracle protocol `protocol`. Every step is an oracle computation in `spec`,
the prover's own oracles (for an honest prover or a classical adversary, its private coins
`unifSpec`). The verifier never queries `spec`. After the full transcript `tr` the prover
outputs a value of type `ProverOut tr`. This is
`Generic.ProverStrategy` at the oracle role assignment `oracleRoles`. `Readable.oracleProver_eq`
proves it equal to `Readable.OracleProver`, which is written by recursion on the protocol. -/
abbrev OracleProverStrategy {ι : Type} (spec : OracleSpec ι) (protocol : OracleProtocolSpec)
    (ProverOut : OracleTranscript protocol → Type) : Type :=
  Generic.ProverStrategy oracleRoles spec protocol ProverOut

namespace OracleProverStrategy

variable {ι : Type} {spec : OracleSpec ι}

/-- At the end of an oracle protocol, the prover computes its output. -/
theorem done_eq (ProverOut : OracleTranscript OracleProtocolSpec.done → Type) :
    OracleProverStrategy spec OracleProtocolSpec.done ProverOut =
      OracleComp spec (ProverOut ⟨⟩) := rfl

/-- At a public message, the prover computes the message `x` together with its prover for the
rest of the protocol after `x`. -/
theorem message_eq (X : Type) (rest : X → OracleProtocolSpec)
    (ProverOut : OracleTranscript (OracleProtocolSpec.message X rest) → Type) :
    OracleProverStrategy spec (OracleProtocolSpec.message X rest) ProverOut =
      OracleComp spec ((x : X) × OracleProverStrategy spec (rest x)
        (fun tr => ProverOut ⟨x, tr⟩)) :=
  rfl

/-- At an oracle message, the prover computes the message `x` together with its prover for the
rest of the protocol. -/
theorem oracle_eq (X : Type) (I : OracleInterface X) (rest : OracleProtocolSpec)
    (ProverOut : OracleTranscript (OracleProtocolSpec.oracle X I rest) → Type) :
    OracleProverStrategy spec (OracleProtocolSpec.oracle X I rest) ProverOut =
      OracleComp spec ((x : X) × OracleProverStrategy spec rest
        (fun tr => ProverOut ⟨x, tr⟩)) :=
  rfl

/-- At a challenge, the prover computes its prover for the rest of the protocol after each
challenge `c`. -/
theorem challenge_eq (C : Type) (rest : OracleProtocolSpec)
    (ProverOut : OracleTranscript (OracleProtocolSpec.challenge C rest) → Type) :
    OracleProverStrategy spec (OracleProtocolSpec.challenge C rest) ProverOut =
      OracleComp spec ((c : C) → OracleProverStrategy spec rest
        (fun tr => ProverOut ⟨c, tr⟩)) :=
  rfl

end OracleProverStrategy

namespace Readable

/-- The prover of an oracle protocol, by recursion on the protocol. After the readable full
transcript `tr` (`Readable.OracleTranscript`) the prover outputs a value of type `ProverOut tr`.
`oracleProver_eq` proves that it is the library's `OracleProverStrategy`.

* At `done` the prover computes its output.
* At `message X rest` it computes a message `x : X` and its prover for `rest x`.
* At `oracle X I rest` it computes the oracle message `x : X` and its prover for `rest`.
* At `challenge C rest` it computes, for every challenge `c : C`, its prover for `rest`.

The oracle and challenge cases are written with PolyFun's constructors, since
`OracleProtocolSpec.oracle` and `OracleProtocolSpec.challenge` are not `match` patterns. -/
def OracleProver {ι : Type} (spec : OracleSpec ι) :
    (protocol : OracleProtocolSpec) → (OracleTranscript protocol → Type) → Type
  | OracleProtocolSpec.done, ProverOut => OracleComp spec (ProverOut ⟨⟩)
  | OracleProtocolSpec.message X rest, ProverOut =>
    OracleComp spec ((x : X) × OracleProver spec (rest x) (fun tr => ProverOut ⟨x, tr⟩))
  | .liftBind (.oracle X _) rest, ProverOut =>
    OracleComp spec ((x : X) × OracleProver spec (rest ()) (fun tr => ProverOut ⟨x, tr⟩))
  | .liftBind (.challenge C) rest, ProverOut =>
    OracleComp spec ((c : C) → OracleProver spec (rest ()) (fun tr => ProverOut ⟨c, tr⟩))

/-- The readable oracle prover `Readable.OracleProver` is the library's
`OracleProverStrategy`. The library indexes the output by its own transcripts, which
`OracleTranscript.ofTranscript` converts. -/
theorem oracleProver_eq {ι : Type} (spec : OracleSpec ι) :
    (protocol : OracleProtocolSpec) → (ProverOut : OracleTranscript protocol → Type) →
      OracleProver spec protocol ProverOut =
        OracleProverStrategy spec protocol (fun tr => ProverOut
          (OracleTranscript.ofTranscript tr))
  | OracleProtocolSpec.done, _ => rfl
  | OracleProtocolSpec.message X rest, ProverOut =>
    congrArg (fun F : X → Type => OracleComp spec ((x : X) × F x))
      (funext fun x => oracleProver_eq spec (rest x) (fun tr => ProverOut ⟨x, tr⟩))
  | .liftBind (.oracle X _) rest, ProverOut =>
    congrArg (fun F : X → Type => OracleComp spec ((x : X) × F x))
      (funext fun x => oracleProver_eq spec (rest ()) (fun tr => ProverOut ⟨x, tr⟩))
  | .liftBind (.challenge C) rest, ProverOut =>
    congrArg (fun F : C → Type => OracleComp spec ((c : C) → F c))
      (funext fun c => oracleProver_eq spec (rest ()) (fun tr => ProverOut ⟨c, tr⟩))

end Readable

end Interactive
