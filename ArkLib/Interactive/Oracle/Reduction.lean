/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.Prover
public import ArkLib.Interactive.Security.Model

/-!
# Oracle reductions

An interactive oracle reduction maps an input statement with input oracles to an output
statement with output oracles. In ArkLib it pairs an honest oracle prover with an oracle verifier
of one oracle protocol. The prover receives the input statement, the data of the input oracles
and a witness, and outputs an output claim (a statement with output oracle data) and a witness.
The verifier receives the input statement and never reads oracle data: its decision may query
`ambient`, the input oracles and the oracle messages of the run, and its output oracles are
implemented from the input oracles and the oracle messages alone.
`OracleReduction.runOutcome` runs the two against each other on the same input oracle data and
keeps a rejection as `none`. `OracleReduction.run` returns only accepted runs, as an `OptionT`
computation. The names match `Reduction.runOutcome` and `Reduction.run`
(`ArkLib.Interactive.Execution`).

An oracle proof, the reduction form of an IOP, is an oracle reduction whose verifier only accepts
or rejects, has no output oracles, and whose prover outputs nothing (`OracleProof`).

## Implementation notes

`OracleProof` specifies the prover and verifier of an IOP. The soundness game determines
which provers it quantifies over. A query-bounded game gives an argument guarantee at the
specified budget.

## Main definitions

* `OracleProver`: an honest oracle prover, an oracle prover strategy for each input statement,
  input oracle data and witness.
* `OracleReduction`: an honest oracle prover paired with an oracle verifier.
* `OracleProof`: an oracle reduction that only accepts or rejects.
* `OracleReduction.runOutcome`, `OracleReduction.run`: the run of the honest prover against the
  verifier, with rejection kept as `none` or as failure of `OptionT`.
* `Readable.OracleReduction`: the pair of the readable oracle prover and the oracle verifier.
* `Readable.OracleReduction.equiv`: the readable and the library forms are equivalent.
-/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle

/-- An honest oracle prover of the oracle protocol `protocol`. On an input statement, the data of
the input oracles and a witness, it plays the protocol with private coins and access to the
ambient oracle, and outputs an output claim (a statement with the data of the output oracles)
and a witness. -/
abbrev OracleProver {ι : Type} (ambient : OracleSpec ι) (protocol : OracleProtocol)
    (StmtIn : Type) (inputOracles : OracleBundle) (WitIn StmtOut : Type)
    (outputOracles : OracleBundle) (WitOut : Type) :=
  StmtIn → inputOracles.Data → WitIn →
    OracleProverStrategy (unifSpec + ambient) protocol
      (fun _ => OracleVerifier.Output StmtOut outputOracles × WitOut)

/-- An honest oracle reduction. The prover reads the input statement, the data of the input
oracles and the witness, and outputs an output claim and a witness. The verifier queries the input
oracles and the oracle messages of the run, and outputs a statement and output oracles.

`Readable.OracleReduction` gives the same pair with the readable prover, and
`Readable.OracleReduction.equiv` identifies the two forms. -/
structure OracleReduction {ι : Type} (ambient : OracleSpec ι) (protocol : OracleProtocol)
    (StmtIn : Type) (inputOracles : OracleBundle) (WitIn : Type)
    (StmtOut : Type) (outputOracles : OracleBundle) (WitOut : Type) where
  /-- The honest prover reads the input oracle data and has private coins. -/
  prover : OracleProver ambient protocol StmtIn inputOracles WitIn StmtOut outputOracles WitOut
  /-- The oracle verifier. -/
  verifier : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles

/-- An oracle proof: an oracle reduction whose verifier only accepts or rejects, has no output
oracles, and whose prover outputs nothing. -/
abbrev OracleProof {ι : Type} (ambient : OracleSpec ι) (protocol : OracleProtocol)
    (StmtIn : Type) (inputOracles : OracleBundle) (WitIn : Type) :=
  OracleReduction ambient protocol StmtIn inputOracles WitIn Unit OracleBundle.empty Unit

/-- Run the honest prover against the oracle verifier on the input statement, the input oracle
data and the witness. The result keeps a rejection as `none`. This is the oracle form of
`Reduction.runOutcome`. -/
def OracleReduction.runOutcome {ι : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
    {StmtIn : Type} {inputOracles : OracleBundle} {WitIn : Type}
    {StmtOut : Type} {outputOracles : OracleBundle} {WitOut : Type}
    (R : OracleReduction ambient protocol StmtIn inputOracles WitIn StmtOut outputOracles WitOut)
    (stmt : StmtIn) (data : inputOracles.Data) (wit : WitIn) :
    OracleComp (unifSpec + (ambient + challengeSpec oracleRoles protocol))
      (Outcome oracleRoles protocol (fun _ => OracleVerifier.Output StmtOut outputOracles × WitOut)
        (OracleVerifier.Output StmtOut outputOracles)) :=
  R.verifier.runWithCoins stmt data (R.prover stmt data wit)

/-- `OracleReduction.runOutcome` with rejection as failure of `OptionT`: an accepted run returns
the transcript, the prover's output, the output statement and the output oracle data. This is
the oracle form of `Reduction.run`. -/
def OracleReduction.run {ι : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
    {StmtIn : Type} {inputOracles : OracleBundle} {WitIn : Type}
    {StmtOut : Type} {outputOracles : OracleBundle} {WitOut : Type}
    (R : OracleReduction ambient protocol StmtIn inputOracles WitIn StmtOut outputOracles WitOut)
    (stmt : StmtIn) (data : inputOracles.Data) (wit : WitIn) :
    OptionT (OracleComp (unifSpec + (ambient + challengeSpec oracleRoles protocol)))
      (OracleTranscript protocol × (OracleVerifier.Output StmtOut outputOracles × WitOut) ×
        OracleVerifier.Output StmtOut outputOracles) :=
  OptionT.mk do
    let ⟨tr, out, verdict⟩ ← R.runOutcome stmt data wit
    pure (verdict.map fun t => (tr, out, t))

namespace Readable

/-- An oracle reduction, built from the readable oracle prover and the oracle verifier.
`OracleReduction.equiv` identifies it with the library's `Interactive.OracleReduction`.

On an input statement, the input oracle data and a witness, `prover` plays the protocol and outputs
an output claim and a witness. `verifier` decides at the end of the run. Its decision may query
`ambient`, the input oracles and the oracle messages, and its output oracles are implemented from
the input oracles and the oracle messages. -/
structure OracleReduction {ι : Type} (ambient : OracleSpec ι) (protocol : OracleProtocol)
    (StmtIn : Type) (inputOracles : OracleBundle) (WitIn : Type)
    (StmtOut : Type) (outputOracles : OracleBundle) (WitOut : Type) where
  /-- The honest prover reads the input oracle data and has private coins. -/
  prover : StmtIn → inputOracles.Data → WitIn →
    OracleProver (unifSpec + ambient) protocol
      (fun _ => OracleVerifier.Output StmtOut outputOracles × WitOut)
  /-- The oracle verifier. -/
  verifier : Interactive.OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles

namespace OracleReduction

variable {ι : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol} {StmtIn : Type}
  {inputOracles : OracleBundle} {WitIn : Type} {StmtOut : Type}
  {outputOracles : OracleBundle} {WitOut : Type}

/-- The library form of a readable oracle reduction. -/
def toOracleReduction (R : OracleReduction ambient protocol StmtIn inputOracles WitIn StmtOut
    outputOracles WitOut) :
    Interactive.OracleReduction ambient protocol StmtIn inputOracles WitIn StmtOut outputOracles
      WitOut where
  prover stmt data wit :=
    cast (oracleProver_eq (unifSpec + ambient) protocol
      fun _ => OracleVerifier.Output StmtOut outputOracles × WitOut) (R.prover stmt data wit)
  verifier := R.verifier

/-- The readable form of a library oracle reduction. -/
def ofOracleReduction
    (R : Interactive.OracleReduction ambient protocol StmtIn inputOracles WitIn StmtOut
      outputOracles WitOut) :
    OracleReduction ambient protocol StmtIn inputOracles WitIn StmtOut outputOracles WitOut where
  prover stmt data wit :=
    cast (oracleProver_eq (unifSpec + ambient) protocol
      fun _ => OracleVerifier.Output StmtOut outputOracles × WitOut).symm (R.prover stmt data wit)
  verifier := R.verifier

/-- The readable oracle reductions are the library's oracle reductions. -/
def equiv : OracleReduction ambient protocol StmtIn inputOracles WitIn StmtOut outputOracles
    WitOut ≃
    Interactive.OracleReduction ambient protocol StmtIn inputOracles WitIn StmtOut outputOracles
      WitOut where
  toFun := toOracleReduction
  invFun := ofOracleReduction
  left_inv R := by
    cases R
    simp only [toOracleReduction, ofOracleReduction, cast_cast, cast_eq]
  right_inv R := by
    cases R
    simp only [toOracleReduction, ofOracleReduction, cast_cast, cast_eq]

end OracleReduction

end Readable

end Interactive
