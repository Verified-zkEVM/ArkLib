/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.Prover
public import ArkLib.Interactive.Oracle.Verifier

/-!
# Oracle reductions

An oracle reduction of an oracle protocol pairs an honest oracle prover with an oracle verifier.
The prover receives the input statement, the data of the input oracles and a witness. The
verifier receives the input statement and never reads oracle data: its decision may query
`ambient`, the input oracles and the oracle messages of the run, and its output oracles are
implemented from the input oracles and the oracle messages alone. `OracleReduction.run` runs the
two against each other on the same input oracle data.

An oracle proof is an oracle reduction whose verifier only accepts or rejects, has no output
oracles, and whose prover outputs nothing (`OracleProof`).

`Readable.OracleReduction` pairs the readable oracle prover and oracle verifier, and
`Readable.OracleReduction.equiv` identifies it with the library's `OracleReduction`.
-/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle

/-- An honest oracle reduction. The prover reads the input statement, the data of the input
oracles and the witness. The verifier queries the input oracles and the oracle messages of the
run, and outputs a statement and output oracles indexed by the shape path.

`Readable.OracleReduction` gives the same pair with the readable prover and verifier, and
`Readable.OracleReduction.equiv` identifies the two forms. -/
structure OracleReduction {ι : Type} (ambient : OracleSpec ι) (s : OracleProtocol)
    (StmtIn : Type) (inputs : OracleBundle) (WitIn : Type)
    (StmtOut : Path s → Type) (outputs : Path s → OracleBundle)
    (Out : Transcript oracleSig s → Type) where
  /-- The honest prover on an input statement, the input oracle data and a witness. -/
  prover : StmtIn → inputs.Data → WitIn → OracleProver ambient s Out
  /-- The oracle verifier. -/
  verifier : OracleVerifier ambient s StmtIn StmtOut inputs outputs

/-- An oracle proof: an oracle reduction whose verifier only accepts or rejects, has no output
oracles, and whose prover outputs nothing. -/
abbrev OracleProof {ι : Type} (ambient : OracleSpec ι) (s : OracleProtocol)
    (StmtIn : Type) (inputs : OracleBundle) (WitIn : Type) :=
  OracleReduction ambient s StmtIn inputs WitIn (fun _ => Unit) (fun _ => OracleBundle.empty)
    (fun _ => Unit)

/-- Run the honest prover against the oracle verifier on the input statement, the input oracle
data and the witness. The result keeps a rejection as `none`. -/
def OracleReduction.run {ι : Type} {ambient : OracleSpec ι} {s : OracleProtocol}
    {StmtIn : Type} {inputs : OracleBundle} {WitIn : Type}
    {StmtOut : Path s → Type} {outputs : Path s → OracleBundle}
    {Out : Transcript oracleSig s → Type}
    (R : OracleReduction ambient s StmtIn inputs WitIn StmtOut outputs Out)
    (stmt : StmtIn) (data : inputs.Data) (wit : WitIn) :
    OracleComp (ambient + challengeSpec oracleSig s)
      (Outcome oracleSig s Out (OracleVerifier.Output StmtOut outputs)) :=
  R.verifier.run stmt data (R.prover stmt data wit)

namespace Readable

/-- An oracle reduction, built from the readable oracle prover and oracle verifier. This is the
definition to read first.

On an input statement, the input oracle data and a witness, `prover` plays the protocol and
outputs `Out tr` after the readable full transcript `tr`. `verifier` decides at the end of the
run. Its decision may query `ambient`, the input oracles and the oracle messages, and its output
oracles are implemented from the input oracles and the oracle messages. -/
structure OracleReduction {ι : Type} (ambient : OracleSpec ι) (s : OracleProtocol)
    (StmtIn : Type) (inputs : OracleBundle) (WitIn : Type)
    (StmtOut : Path s → Type) (outputs : Path s → OracleBundle)
    (Out : OracleTranscript s → Type) where
  /-- The honest prover on an input statement, the input oracle data and a witness. -/
  prover : StmtIn → inputs.Data → WitIn → OracleProver ambient s Out
  /-- The oracle verifier. -/
  verifier : OracleVerifier ambient s StmtIn StmtOut inputs outputs

namespace OracleReduction

variable {ι : Type} {ambient : OracleSpec ι} {s : OracleProtocol} {StmtIn : Type}
  {inputs : OracleBundle} {WitIn : Type} {StmtOut : Path s → Type}
  {outputs : Path s → OracleBundle} {Out : OracleTranscript s → Type}

/-- The library form of a readable oracle reduction. Its prover output is indexed by the
library's full transcripts through `OracleTranscript.ofTranscript`. -/
def toOracleReduction (R : OracleReduction ambient s StmtIn inputs WitIn StmtOut outputs Out) :
    Interactive.OracleReduction ambient s StmtIn inputs WitIn StmtOut outputs
      (fun tr => Out (OracleTranscript.ofTranscript tr)) where
  prover stmt data wit := cast (oracleProver_eq ambient s Out) (R.prover stmt data wit)
  verifier := R.verifier.toOracleVerifier

/-- The readable form of a library oracle reduction. -/
def ofOracleReduction
    (R : Interactive.OracleReduction ambient s StmtIn inputs WitIn StmtOut outputs
      (fun tr => Out (OracleTranscript.ofTranscript tr))) :
    OracleReduction ambient s StmtIn inputs WitIn StmtOut outputs Out where
  prover stmt data wit := cast (oracleProver_eq ambient s Out).symm (R.prover stmt data wit)
  verifier := OracleVerifier.ofOracleVerifier R.verifier

/-- The readable oracle reductions are the library's oracle reductions. -/
def equiv : OracleReduction ambient s StmtIn inputs WitIn StmtOut outputs Out ≃
    Interactive.OracleReduction ambient s StmtIn inputs WitIn StmtOut outputs
      (fun tr => Out (OracleTranscript.ofTranscript tr)) where
  toFun := toOracleReduction
  invFun := ofOracleReduction
  left_inv R := by
    cases R
    simp only [toOracleReduction, ofOracleReduction, cast_cast, cast_eq,
      OracleReduction.mk.injEq, true_and]
    exact OracleVerifier.equiv.left_inv _
  right_inv R := by
    cases R
    simp only [toOracleReduction, ofOracleReduction, cast_cast, cast_eq,
      Interactive.OracleReduction.mk.injEq, true_and]
    exact OracleVerifier.equiv.right_inv _

end OracleReduction

end Readable

end Interactive
