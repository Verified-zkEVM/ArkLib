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
protocol. On an input statement and an input witness, the prover plays the protocol. At the end
the prover outputs an output statement and an output witness, and the verifier rejects or outputs
an output statement of its own. Completeness (`ArkLib.Interactive.Security.Completeness`) asks
that the two output statements agree and that the prover's output witness is valid for them. An
interactive proof is the special case whose output statement and witness are trivial.

The output statement type and the output witness type may depend on the public messages of the
run (`PublicMessages`), since those decide which branch of the protocol the run takes. They do
not depend on the challenges.

## Implementation notes

The type `Proof` specifies the prover and verifier. A soundness guarantee for this pair
depends on the adversary class. A game restricted to provers within a query budget gives
an argument guarantee at that budget.

## Main definitions

* `Reduction ambient protocol StmtIn WitIn StmtOut WitOut`: a reduction of the plain protocol
  `protocol`.
* `Proof`: a reduction whose verifier only accepts or rejects and whose prover outputs nothing.
* `Readable.Reduction`: the same pair, built from the readable prover and verifier.
* `Readable.Reduction.equiv`: the two forms are equivalent.
-/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

/-- A reduction of the plain protocol `protocol`: an honest prover and a verifier.

* The prover receives an input statement `stmt : StmtIn` and an input witness `wit : WitIn`,
  and plays the protocol. After a run with transcript `tr` it outputs an output statement of type
  `StmtOut tr.publicMessages` and an output witness of type `WitOut tr.publicMessages`.
* The verifier receives the input statement and the transcript. It rejects, or outputs an output
  statement of type `StmtOut tr.publicMessages`.

The two output statements are computed separately. Completeness asks them to agree.

`Readable.Reduction` gives the same pair with the readable prover and verifier, and
`Readable.Reduction.equiv` identifies the two forms. -/
structure Reduction {ι : Type} (ambient : OracleSpec ι) (protocol : Protocol)
    (StmtIn WitIn : Type) (StmtOut WitOut : PublicMessages protocol → Type) where
  /-- The honest prover has private coins and access to the ambient oracle. -/
  prover : StmtIn → WitIn → Prover (unifSpec + ambient) protocol
    (fun msgs => StmtOut msgs × WitOut msgs)
  /-- The verifier. -/
  verifier : Verifier ambient protocol StmtIn StmtOut

/-- A proof: a reduction whose verifier only accepts or rejects and whose prover outputs nothing.
-/
abbrev Proof {ι : Type} (ambient : OracleSpec ι) (protocol : Protocol) (StmtIn WitIn : Type) :=
  Reduction ambient protocol StmtIn WitIn (fun _ => Unit) (fun _ => Unit)

namespace Readable

/-- A readable prover whose output type depends only on the public messages is the plain prover
`Interactive.Prover` with the same output type. -/
theorem prover_eq_publicMessages {ι : Type} (ambient : OracleSpec ι) (protocol : Protocol)
    (Out : PublicMessages protocol → Type) :
    Prover ambient protocol (fun tr => Out tr.publicMessages) =
      Interactive.Prover ambient protocol Out :=
  (prover_eq ambient protocol _).trans
    (congrArg _ (funext fun tr => congrArg Out (Transcript.path_ofTranscript tr)))

/-- A reduction of a plain protocol, built from the readable prover and verifier.
`Readable.Reduction.equiv` identifies it with the library's `Interactive.Reduction`. -/
structure Reduction {ι : Type} (ambient : OracleSpec ι) (protocol : Protocol)
    (StmtIn WitIn : Type) (StmtOut WitOut : PublicMessages protocol → Type) where
  /-- The honest prover has private coins and access to the ambient oracle. -/
  prover : StmtIn → WitIn → Prover (unifSpec + ambient) protocol
    (fun tr => StmtOut tr.publicMessages × WitOut tr.publicMessages)
  /-- The verifier. -/
  verifier : Verifier ambient protocol StmtIn StmtOut

namespace Reduction

variable {ι : Type} {ambient : OracleSpec ι} {protocol : Protocol} {StmtIn WitIn : Type}
  {StmtOut WitOut : PublicMessages protocol → Type}

/-- The library form of a readable reduction. -/
def toReduction (R : Reduction ambient protocol StmtIn WitIn StmtOut WitOut) :
    Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut where
  prover stmt wit := cast (prover_eq_publicMessages (unifSpec + ambient) protocol
    (fun msgs => StmtOut msgs × WitOut msgs)) (R.prover stmt wit)
  verifier := R.verifier.toVerifier

/-- The readable form of a library reduction. -/
def ofReduction (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut) :
    Reduction ambient protocol StmtIn WitIn StmtOut WitOut where
  prover stmt wit := cast (prover_eq_publicMessages (unifSpec + ambient) protocol
    (fun msgs => StmtOut msgs × WitOut msgs)).symm (R.prover stmt wit)
  verifier := Verifier.ofVerifier R.verifier

/-- The readable reductions are the library's reductions. -/
def equiv : Reduction ambient protocol StmtIn WitIn StmtOut WitOut ≃
    Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut where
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
