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
input statement and the full transcript, may query the oracles of `ambient`, and then either
rejects or outputs a statement. The challenges during the run come from a separate sampler
(`ArkLib.Interactive.Sampler`), which draws them and does nothing else.

`Readable.Verifier` states the decision on the readable transcript (`Readable.Transcript`). The
library's `Verifier` splits the transcript into its shape path and the moves along that path, the
form that PolyFun's composition and the oracle verifier share. `Readable.Verifier.equiv`
identifies the two.
-/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

/-- A plain verifier's only operation is its final decision.

The output statement type `StmtOut p` may depend on the public shape path `p` of the run. A
verifier with one output type `T` uses the constant family `fun _ => T`.

`Readable.Verifier` gives the same decision on the full transcript, and
`Readable.Verifier.equiv` identifies the two forms.
-/
structure Verifier {ι : Type} (ambient : OracleSpec.{0, 0} ι)
    (s : Protocol) (StmtIn : Type) (StmtOut : Path s → Type) where
  /-- Decide from the public transcript after every interaction slot has run. -/
  decide : StmtIn → (p : Path s) → PlainView s p → OptionT (OracleComp ambient) (StmtOut p)

/-- Decide with a verifier on an accepted statement, and reject a rejected one. In a run, the
interaction still takes place after a rejected statement and the decision then rejects
(`Verifier.onAccept_run_none`). -/
def Verifier.onAccept {ι : Type} {ambient : OracleSpec.{0, 0} ι}
    {s : Protocol} {T : Type} {U : Path s → Type} (V : Verifier ambient s T U) :
    Verifier ambient s (Option T) U where
  decide mid p v := match mid with
    | none => failure
    | some t => V.decide t p v

namespace Readable

/-- The verifier of a plain protocol, stated directly. This is the definition to read first.

After the interaction, the verifier reads the input statement `stmt` and the readable transcript
`tr` (`Readable.Transcript`). It may query the oracles of `ambient`, and it either rejects
(`failure`) or outputs a statement of type `StmtOut tr.path`. The output type may depend on the
prover's messages, which form the shape path `tr.path`, but not on the challenges. -/
structure Verifier {ι : Type} (ambient : OracleSpec.{0, 0} ι)
    (s : Protocol) (StmtIn : Type) (StmtOut : Path s → Type) where
  /-- The decision on the input statement and the full transcript. -/
  decide : StmtIn → (tr : Transcript s) → OptionT (OracleComp ambient) (StmtOut tr.path)

namespace Verifier

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {s : Protocol} {StmtIn : Type}
  {StmtOut : Path s → Type}

/-- The library form of a readable verifier: it decides on the readable form of the transcript
inside the view. The cast moves the output type along `Transcript.path_ofTranscript`. -/
def toVerifier (V : Verifier ambient s StmtIn StmtOut) :
    Interactive.Verifier ambient s StmtIn StmtOut where
  decide stmt _ v :=
    cast (congrArg (fun p => OptionT (OracleComp ambient) (StmtOut p))
        ((Transcript.path_ofTranscript v.val).trans v.property))
      (V.decide stmt (Transcript.ofTranscript v.val))

/-- The readable form of a library verifier: it decides on the view of the library form of the
transcript. -/
def ofVerifier (V : Interactive.Verifier ambient s StmtIn StmtOut) :
    Verifier ambient s StmtIn StmtOut where
  decide stmt tr := V.decide stmt tr.path (toPlainView s tr.toTranscript)

/-- On a transcript, the library form makes the readable decision. -/
@[simp]
theorem toVerifier_decide (V : Verifier ambient s StmtIn StmtOut) (stmt : StmtIn)
    (tr : Transcript s) :
    V.toVerifier.decide stmt tr.path (toPlainView s tr.toTranscript) = V.decide stmt tr :=
  eq_of_heq ((cast_heq _ _).trans
    (congr_arg_heq (V.decide stmt) (Transcript.ofTranscript_toTranscript tr)))

/-- The readable verifiers are the library's verifiers. -/
def equiv : Verifier ambient s StmtIn StmtOut ≃ Interactive.Verifier ambient s StmtIn StmtOut where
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
      funext stmt p v
      obtain ⟨tr, rfl⟩ := v
      exact eq_of_heq ((cast_heq _ _).trans
        (congr_arg_heq (fun t => decide stmt t.path (toPlainView s t))
          (Transcript.toTranscript_ofTranscript tr)))

end Verifier

end Readable

end Interactive
