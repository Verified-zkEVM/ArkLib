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

The prover's output `Out tr` and the verifier's output statement are kept apart. The reduction
chooses the type `Out tr`, which usually holds the prover's own output statement and witness.
Completeness (`ArkLib.Interactive.Security.Completeness`) reads these from it and asks that the
prover's statement equal the verifier's.

## Implementation notes

The type `Proof` specifies the prover and verifier. Each soundness notion specifies its
adversary class. The same pair gives a proof when sound against all classical provers and
an argument when sound against provers with a query budget. Fiat–Shamir turns a public-coin
proof into a non-interactive argument under the corresponding security hypotheses.

## Main definitions

* `Reduction ambient s StmtIn WitIn StmtOut Out`: a reduction of the plain protocol `s`.
* `Proof`: a reduction whose verifier only accepts or rejects and whose prover outputs nothing.
* `Readable.Reduction`: the same pair, built from the readable prover and verifier.
* `Readable.Reduction.equiv`: the two forms are equivalent.
-/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

/-- A reduction of the plain protocol `s`: an honest prover and a verifier. On an input statement
`stmt` and a witness of type `WitIn stmt`, the prover plays the protocol and outputs `Out tr` after
the transcript `tr`. The verifier rejects or outputs a statement of type `StmtOut p` at the shape
path `p`. The prover's output and the verifier's output statement are separate: completeness asks
them to agree.

`Readable.Reduction` gives the same pair with the readable prover and verifier, and
`Readable.Reduction.equiv` identifies the two forms. -/
structure Reduction {ι : Type} (ambient : OracleSpec ι) (s : Protocol)
    (StmtIn : Type) (WitIn : StmtIn → Type) (StmtOut : Path s → Type)
    (Out : Transcript plainSig s → Type) where
  /-- The honest prover has private coins and access to the ambient oracle. -/
  prover : (stmt : StmtIn) → WitIn stmt → Prover plainSig (unifSpec + ambient) s Out
  /-- The verifier. -/
  verifier : Verifier ambient s StmtIn StmtOut

/-- A proof: a reduction whose verifier only accepts or rejects and whose prover outputs nothing.
-/
abbrev Proof {ι : Type} (ambient : OracleSpec ι) (s : Protocol) (StmtIn : Type)
    (WitIn : StmtIn → Type) :=
  Reduction ambient s StmtIn WitIn (fun _ => Unit) (fun _ => Unit)

namespace Readable

/-- A reduction of a plain protocol, built from the readable prover and verifier.
`Readable.Reduction.equiv` identifies it with the library's `Interactive.Reduction`.

On an input statement and a witness, `prover` plays the protocol and outputs `Out tr` after the
readable transcript `tr`. `verifier` decides at the end of the run. -/
structure Reduction {ι : Type} (ambient : OracleSpec ι) (s : Protocol)
    (StmtIn : Type) (WitIn : StmtIn → Type) (StmtOut : Path s → Type)
    (Out : Transcript s → Type) where
  /-- The honest prover has private coins and access to the ambient oracle. -/
  prover : (stmt : StmtIn) → WitIn stmt → Prover (unifSpec + ambient) s Out
  /-- The verifier. -/
  verifier : Verifier ambient s StmtIn StmtOut

namespace Reduction

variable {ι : Type} {ambient : OracleSpec ι} {s : Protocol} {StmtIn : Type} {WitIn : StmtIn → Type}
  {StmtOut : Path s → Type} {Out : Transcript s → Type}

/-- The library form of a readable reduction. Its prover output is indexed by the library's
transcripts through `Transcript.ofTranscript`. -/
def toReduction (R : Reduction ambient s StmtIn WitIn StmtOut Out) :
    Interactive.Reduction ambient s StmtIn WitIn StmtOut
      (fun tr => Out (Transcript.ofTranscript tr)) where
  prover stmt wit := cast (prover_eq (unifSpec + ambient) s Out) (R.prover stmt wit)
  verifier := R.verifier.toVerifier

/-- The readable form of a library reduction. -/
def ofReduction (R : Interactive.Reduction ambient s StmtIn WitIn StmtOut
    (fun tr => Out (Transcript.ofTranscript tr))) :
    Reduction ambient s StmtIn WitIn StmtOut Out where
  prover stmt wit := cast (prover_eq (unifSpec + ambient) s Out).symm (R.prover stmt wit)
  verifier := Verifier.ofVerifier R.verifier

/-- The readable reductions are the library's reductions. -/
def equiv : Reduction ambient s StmtIn WitIn StmtOut Out ≃
    Interactive.Reduction ambient s StmtIn WitIn StmtOut
      (fun tr => Out (Transcript.ofTranscript tr)) where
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
