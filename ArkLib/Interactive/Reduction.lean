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
protocol. On an input statement and a witness, the prover plays the protocol, and at its end the
verifier rejects or outputs a new statement. An interactive proof is the special case whose verifier
only accepts or rejects.

The prover's output `ProverOut tr` and the verifier's output statement are kept apart. The
reduction chooses the type `ProverOut tr`, which usually holds the prover's own output statement
and witness. Completeness (`ArkLib.Interactive.Security.Completeness`) reads these from it and asks
that the prover's statement equal the verifier's.

## Implementation notes

The type `Proof` specifies the prover and verifier. A soundness guarantee for this pair
depends on the adversary class. A game restricted to provers within a query budget gives
an argument guarantee at that budget.

## Main definitions

* `Reduction ambient protocol StmtIn WitIn StmtOut ProverOut`: a reduction of the plain protocol
  `protocol`.
* `Proof`: a reduction whose verifier only accepts or rejects and whose prover outputs nothing.
* `Readable.Reduction`: the same pair, built from the readable prover and verifier.
* `Readable.Reduction.equiv`: the two forms are equivalent.
-/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

/-- A reduction of the plain protocol `protocol`: an honest prover and a verifier. On an input
statement `stmt` and a witness of type `WitIn stmt`, the prover plays the protocol and outputs
`ProverOut tr` after the transcript `tr`. The verifier rejects or outputs a statement of type
`StmtOut path` at the shape path `path`. The prover's output and the verifier's output statement
are separate: completeness asks them to agree.

`Readable.Reduction` gives the same pair with the readable prover and verifier, and
`Readable.Reduction.equiv` identifies the two forms. -/
structure Reduction {ι : Type} (ambient : OracleSpec ι) (protocol : Protocol)
    (StmtIn : Type) (WitIn : StmtIn → Type) (StmtOut : Path protocol → Type)
    (ProverOut : Generic.Transcript plainRoles protocol → Type) where
  /-- The honest prover has private coins and access to the ambient oracle. -/
  prover : (stmt : StmtIn) → WitIn stmt → Generic.Prover plainRoles (unifSpec + ambient) protocol
      ProverOut
  /-- The verifier. -/
  verifier : Verifier ambient protocol StmtIn StmtOut

/-- A proof: a reduction whose verifier only accepts or rejects and whose prover outputs nothing.
-/
abbrev Proof {ι : Type} (ambient : OracleSpec ι) (protocol : Protocol) (StmtIn : Type)
    (WitIn : StmtIn → Type) :=
  Reduction ambient protocol StmtIn WitIn (fun _ => Unit) (fun _ => Unit)

namespace Readable

/-- A reduction of a plain protocol, built from the readable prover and verifier.
`Readable.Reduction.equiv` identifies it with the library's `Interactive.Reduction`.

On an input statement and a witness, `prover` plays the protocol and outputs `ProverOut tr` after
the readable transcript `tr`. `verifier` decides at the end of the run. -/
structure Reduction {ι : Type} (ambient : OracleSpec ι) (protocol : Protocol)
    (StmtIn : Type) (WitIn : StmtIn → Type) (StmtOut : Path protocol → Type)
    (ProverOut : Transcript protocol → Type) where
  /-- The honest prover has private coins and access to the ambient oracle. -/
  prover : (stmt : StmtIn) → WitIn stmt → Prover (unifSpec + ambient) protocol ProverOut
  /-- The verifier. -/
  verifier : Verifier ambient protocol StmtIn StmtOut

namespace Reduction

variable {ι : Type} {ambient : OracleSpec ι} {protocol : Protocol} {StmtIn : Type} {WitIn : StmtIn
    → Type}
  {StmtOut : Path protocol → Type} {ProverOut : Transcript protocol → Type}

/-- The library form of a readable reduction. Its prover output is indexed by the library's
transcripts through `Transcript.ofTranscript`. -/
def toReduction (R : Reduction ambient protocol StmtIn WitIn StmtOut ProverOut) :
    Interactive.Reduction ambient protocol StmtIn WitIn StmtOut
      (fun tr => ProverOut (Transcript.ofTranscript tr)) where
  prover stmt wit := cast (prover_eq (unifSpec + ambient) protocol ProverOut) (R.prover stmt wit)
  verifier := R.verifier.toVerifier

/-- The readable form of a library reduction. -/
def ofReduction (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut
    (fun tr => ProverOut (Transcript.ofTranscript tr))) :
    Reduction ambient protocol StmtIn WitIn StmtOut ProverOut where
  prover stmt wit := cast (prover_eq (unifSpec + ambient) protocol ProverOut).symm (R.prover stmt
    wit)
  verifier := Verifier.ofVerifier R.verifier

/-- The readable reductions are the library's reductions. -/
def equiv : Reduction ambient protocol StmtIn WitIn StmtOut ProverOut ≃
    Interactive.Reduction ambient protocol StmtIn WitIn StmtOut
      (fun tr => ProverOut (Transcript.ofTranscript tr)) where
  toFun := toReduction
  invFun := ofReduction
  left_inv R := by
    cases R
    simp only [toReduction, ofReduction, cast_cast, cast_eq, Reduction.mk.injEq, true_and]
    exact Verifier.equiv.left_inv _
  right_inv R := by
    cases R
    simp only [toReduction, ofReduction, cast_cast, cast_eq, Interactive.Reduction.mk.injEq,
      true_and]
    exact Verifier.equiv.right_inv _

end Reduction

end Readable

end Interactive
