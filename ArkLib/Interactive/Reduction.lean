/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Prover
public import ArkLib.Interactive.Sampler
public import ArkLib.Interactive.Verifier

/-!
# Reductions

A reduction is the pair `(P, V)` of the papers: an honest prover and a verifier for the same
protocol. On an input statement and a witness, the prover plays the protocol and outputs a
statement and a witness. At the end of the run the verifier rejects or outputs a statement. An
interactive proof is the special case whose verifier only accepts or rejects.

The prover's output statement and the verifier's output statement are kept apart. Completeness
(`ArkLib.Interactive.Security.Completeness`) asks that they agree.

## Implementation notes

The type `Proof` specifies the prover and verifier. A soundness guarantee for this pair
depends on the adversary class. A game restricted to provers within a query budget gives
an argument guarantee at that budget.

The input witness and the prover's output have plain types. A protocol whose witness type would
depend on the statement, or whose output would depend on the transcript, tags the value with the
information it needs, for example as a sigma type.

## Main definitions

* `Prover ambient protocol StmtIn WitIn StmtOut WitOut`: an honest prover, a prover strategy for
  each input statement and witness, which outputs a statement and a witness.
* `Reduction ambient protocol StmtIn WitIn StmtOut WitOut`: a reduction of the plain protocol
  `protocol`.
* `Proof`: a reduction whose verifier only accepts or rejects and whose prover outputs nothing.
* `Readable.Reduction`: the same pair, built from the readable prover.
* `Readable.Reduction.equiv`: the two forms are equivalent.
-/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

/-- An honest prover of the plain protocol `protocol`. On an input statement and a witness it plays
the protocol with private coins and access to the ambient oracle, and outputs a statement and a
witness. -/
abbrev Prover {ι : Type} (ambient : OracleSpec ι) (protocol : ProtocolSpec)
    (StmtIn WitIn StmtOut WitOut : Type) :=
  StmtIn → WitIn → ProverStrategy (unifSpec + ambient) protocol (fun _ => StmtOut × WitOut)

/-- A reduction of the plain protocol `protocol`: an honest prover and a verifier. On an input
statement and a witness, the prover plays the protocol and outputs a statement of type `StmtOut`
and a witness of type `WitOut`. The verifier rejects or outputs a statement of type `StmtOut`. The
prover's output statement and the verifier's are separate: completeness asks them to agree.

`Readable.Reduction` gives the same pair with the readable prover, and `Readable.Reduction.equiv`
identifies the two forms. -/
structure Reduction {ι : Type} (ambient : OracleSpec ι) (protocol : ProtocolSpec)
    (StmtIn WitIn StmtOut WitOut : Type) where
  /-- The honest prover has private coins and access to the ambient oracle. -/
  prover : Prover ambient protocol StmtIn WitIn StmtOut WitOut
  /-- The verifier. -/
  verifier : Verifier ambient protocol StmtIn StmtOut

/-- A proof: a reduction whose verifier only accepts or rejects and whose prover outputs nothing.
-/
abbrev Proof {ι : Type} (ambient : OracleSpec ι) (protocol : ProtocolSpec) (StmtIn WitIn : Type) :=
  Reduction ambient protocol StmtIn WitIn Unit Unit

namespace Readable

/-- A reduction of a plain protocol, built from the readable prover.
`Readable.Reduction.equiv` identifies it with the library's `Interactive.Reduction`.

On an input statement and a witness, `prover` plays the protocol and outputs a statement and a
witness. `verifier` decides on the transcript at the end of the run. -/
structure Reduction {ι : Type} (ambient : OracleSpec ι) (protocol : ProtocolSpec)
    (StmtIn WitIn StmtOut WitOut : Type) where
  /-- The honest prover has private coins and access to the ambient oracle. -/
  prover : StmtIn → WitIn → Prover (unifSpec + ambient) protocol (fun _ => StmtOut × WitOut)
  /-- The verifier. -/
  verifier : Interactive.Verifier ambient protocol StmtIn StmtOut

namespace Reduction

variable {ι : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
  {StmtIn WitIn StmtOut WitOut : Type}

/-- The library form of a readable reduction. -/
def toReduction (R : Reduction ambient protocol StmtIn WitIn StmtOut WitOut) :
    Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut where
  prover stmt wit :=
    cast (prover_eq (unifSpec + ambient) protocol fun _ => StmtOut × WitOut) (R.prover stmt wit)
  verifier := R.verifier

/-- The readable form of a library reduction. -/
def ofReduction (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut) :
    Reduction ambient protocol StmtIn WitIn StmtOut WitOut where
  prover stmt wit :=
    cast (prover_eq (unifSpec + ambient) protocol fun _ => StmtOut × WitOut).symm
      (R.prover stmt wit)
  verifier := R.verifier

/-- The readable reductions are the library's reductions. -/
def equiv : Reduction ambient protocol StmtIn WitIn StmtOut WitOut ≃
    Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut where
  toFun := toReduction
  invFun := ofReduction
  left_inv R := by
    cases R
    simp only [toReduction, ofReduction, cast_cast, cast_eq]
  right_inv R := by
    cases R
    simp only [toReduction, ofReduction, cast_cast, cast_eq]

end Reduction

end Readable

end Interactive
