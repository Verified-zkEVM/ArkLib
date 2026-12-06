/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Protocol
public import VCVio.OracleComp.OracleComp

/-!
# Verifiers

In the papers a public-coin verifier `V(x)` sends uniform challenges and, at the end, accepts or
rejects as a function of `x` and the transcript. A reduction verifier outputs a new statement
instead of accepting. ArkLib keeps only the final step in the verifier.

A verifier of a plain protocol makes one decision, after the interaction has ended. It reads the
input statement and the full transcript, may query the oracles of `ambient`, and then either rejects
or outputs a statement. The challenges during the run come from a separate sampler
(`ArkLib.Interactive.Sampler`), which draws them and does nothing else.

## Main definitions

* `Verifier ambient protocol StmtIn StmtOut`: a verifier of the plain protocol `protocol` with
  output statement type `StmtOut`.
* `Verifier.onAccept`: run a verifier on an optional statement, rejecting `none`.
* `Readable.Verifier`: the same verifier, stated on the readable transcript (`Readable.Transcript`).
* `Readable.Verifier.equiv`: the two forms are equivalent.

## Implementation notes

The library's `Verifier` decides on the shape path and the transcript along it (`PlainView`) rather
than on the transcript alone. The oracle verifier needs that form, since its view leaves out the
oracle messages, and plain and oracle verifiers then compose the same way.
-/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

/-- A verifier of the plain protocol `protocol`. It makes one decision, after the interaction: on
the input statement and the transcript, it may query `ambient`, and it rejects or outputs a
statement of type `StmtOut`.

`Readable.Verifier` gives the same decision on the full transcript, and `Readable.Verifier.equiv`
identifies the two forms. -/
structure Verifier {ι : Type} (ambient : OracleSpec.{0, 0} ι)
    (protocol : Protocol) (StmtIn : Type) (StmtOut : Type) where
  /-- The decision on the input statement, the shape path and the transcript along it. -/
  decide : StmtIn → (path : Path protocol) → PlainView protocol path → OptionT (OracleComp ambient)
    StmtOut

/-- Decide with a verifier on an accepted statement, and reject a rejected one. In a run, the
interaction still takes place after a rejected statement and the decision then rejects
(`Verifier.onAccept_run_none`). -/
def Verifier.onAccept {ι : Type} {ambient : OracleSpec.{0, 0} ι}
    {protocol : Protocol} {T U : Type} (V : Verifier ambient protocol T U) :
    Verifier ambient protocol (Option T) U where
  decide mid path v := match mid with
    | none => failure
    | some t => V.decide t path v

namespace Readable

/-- The verifier of a plain protocol, as a decision on the readable transcript.
`Readable.Verifier.equiv` identifies it with the library's `Interactive.Verifier`.

After the interaction, the verifier reads the input statement `stmt` and the readable transcript
`tr` (`Readable.Transcript`). It may query the oracles of `ambient`, and it either rejects
(`failure`) or outputs a statement of type `StmtOut`. -/
structure Verifier {ι : Type} (ambient : OracleSpec.{0, 0} ι)
    (protocol : Protocol) (StmtIn : Type) (StmtOut : Type) where
  /-- The decision on the input statement and the full transcript. -/
  decide : StmtIn → Transcript protocol → OptionT (OracleComp ambient) StmtOut

namespace Verifier

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {protocol : Protocol} {StmtIn : Type}
  {StmtOut : Type}

/-- The library form of a readable verifier: it decides on the readable form of the transcript
inside the view. -/
def toVerifier (V : Verifier ambient protocol StmtIn StmtOut) :
    Interactive.Verifier ambient protocol StmtIn StmtOut where
  decide stmt _ v := V.decide stmt (Transcript.ofTranscript v.val)

/-- The readable form of a library verifier: it decides on the view of the library form of the
transcript. -/
def ofVerifier (V : Interactive.Verifier ambient protocol StmtIn StmtOut) :
    Verifier ambient protocol StmtIn StmtOut where
  decide stmt tr := V.decide stmt tr.path (toPlainView protocol tr.toTranscript)

/-- On a transcript, the library form makes the readable decision. -/
@[simp]
theorem toVerifier_decide (V : Verifier ambient protocol StmtIn StmtOut) (stmt : StmtIn)
    (tr : Transcript protocol) :
    V.toVerifier.decide stmt tr.path (toPlainView protocol tr.toTranscript) = V.decide stmt tr :=
  congrArg (V.decide stmt) (Transcript.ofTranscript_toTranscript tr)

/-- The readable verifiers are the library's verifiers. -/
def equiv : Verifier ambient protocol StmtIn StmtOut ≃ Interactive.Verifier ambient protocol StmtIn
    StmtOut where
  toFun := toVerifier
  invFun := ofVerifier
  left_inv V := by
    cases V with
    | mk decide =>
      simp only [ofVerifier, Verifier.mk.injEq]
      funext stmt tr
      exact toVerifier_decide ⟨decide⟩ stmt tr
  right_inv V := by
    cases V with
    | mk decide =>
      simp only [toVerifier, ofVerifier, Interactive.Verifier.mk.injEq]
      funext stmt path v
      obtain ⟨tr, rfl⟩ := v
      exact eq_of_heq (congr_arg_heq (fun t => decide stmt t.path (toPlainView protocol t))
        (Transcript.toTranscript_ofTranscript tr))

end Verifier

end Readable

end Interactive
