/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.ProtocolSpec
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
-/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

/-- A verifier of the plain protocol `protocol`. It makes one decision, after the interaction: on
the input statement and the transcript, it may query `ambient`, and it rejects or outputs a
statement of type `StmtOut`. -/
structure Verifier {ι : Type} (ambient : OracleSpec.{0, 0} ι)
    (protocol : ProtocolSpec) (StmtIn : Type) (StmtOut : Type) where
  /-- The decision on the input statement and the transcript. -/
  verify : StmtIn → Transcript protocol → OptionT (OracleComp ambient) StmtOut

/-- Decide with a verifier on an accepted statement, and reject a rejected one. In a run, the
interaction still takes place after a rejected statement and the decision then rejects
(`Verifier.onAccept_run_none`). -/
def Verifier.onAccept {ι : Type} {ambient : OracleSpec.{0, 0} ι}
    {protocol : ProtocolSpec} {T U : Type} (V : Verifier ambient protocol T U) :
    Verifier ambient protocol (Option T) U where
  verify mid tr := match mid with
    | none => failure
    | some t => V.verify t tr

end Interactive
