/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Execution

/-!
# Functional commitments on the interaction layer

A functional commitment (FC) commits to data `d : Data` and later opens the commitment to the
answer `I.answer d q` of a query `q`, where `I : OracleInterface Data` fixes the queries and their
answers. The syntax follows Kate, Zaverucha and Goldberg [KZG10] for polynomial commitments and
Chiesa, Guan, Knabenhans and Yu [CGKY25] for general functional commitments.

## Syntax

A scheme `FC : FunctionalCommitment ambient Data I` has
* a setup algorithm returning public parameters `pp : FC.PP`;
* a non-interactive commit algorithm returning a commitment `cm : FC.Cm` and the committer's
  auxiliary state `aux : FC.Aux`;
* for each query `q`, an opening protocol spec `FC.openProtocolSpec q` on the interaction layer,
  with an honest prover `FC.prover q` and a verifier `FC.verifier q`. The verifier's statement is
  `(pp, cm, r)` for the claimed answer `r`.

Setup, commit and the honest prover run in `OracleComp (unifSpec + ambient)`: `unifSpec` gives
them private coins and `ambient` is an oracle shared by every party, such as a random oracle.
The verifier can query only `ambient` and cannot call the private-coin oracle. The security
games take a challenge sampler as a parameter. The interactive functional commitments of
[CGKY25] §3.3.2 draw uniform challenges, which `FunctionalCommitment.ChallengeSampler.uniform`
samples using `Interactive.challengeQueryImpl`. Neither [KZG10] nor [CGKY25] Definition 3.17
has opening challenges. Group models restrict the adversary class of a security game.

`Verifier.liftAmbient` runs a verifier over `ambient` inside `unifSpec + ambient`.

The security games are in `ArkLib.Commitments.FunctionalCommitment.Security`, and the
one-message constructor is in `ArkLib.Commitments.FunctionalCommitment.OneMessage`.

Schemes, provers, verifiers and games are executable programs. The winning events, advantages
and security predicates are mathematical statements about their runs. Each security predicate
quantifies over a given class of choosers or adversaries at fixed parameters with one error.
`ArkLib.Commitments.FunctionalCommitment.Security` compares correctness with [KZG10] and binding
with [CGKY25]. The paper pages `docs/kb/papers/KZG10.md` and `docs/kb/papers/CGKY25.md` record
the comparison for each definition.

## References

* [Kate, A., Zaverucha, G. M., and Goldberg, I.,
  *Constant-Size Commitments to Polynomials and Their Applications*][KZG10]
* [Chiesa, A., Guan, Z., Knabenhans, C., and Yu, Z.,
  *On the Fiat–Shamir Security of Succinct Arguments from Functional Commitments*][CGKY25]
-/

@[expose] public section

open OracleComp OracleSpec Interactive Interaction

/-- A functional commitment for data `Data` with query interface `I`, over the shared oracle
`ambient`.

* `setup` samples the public parameters.
* `commit pp d` returns a commitment and the committer's auxiliary state. Commit is a
  non-interactive algorithm.
* `openProtocolSpec q` is the protocol spec of the opening protocol for the query `q`.
* `prover q pp cm r d aux` is the honest opening prover for the claim that `cm` opens to `r`
  at `q`. It has private coins.
* `verifier q` decides on the statement `(pp, cm, r)` and the transcript, and queries only
  `ambient`. -/
structure FunctionalCommitment {ι : Type} (ambient : OracleSpec.{0, 0} ι)
    (Data : Type) (I : OracleInterface Data) where
  /-- Public parameters. -/
  PP : Type
  /-- Commitments. -/
  Cm : Type
  /-- The committer's auxiliary state, kept for openings. -/
  Aux : Type
  /-- Setup samples the public parameters. -/
  setup : OracleComp (unifSpec + ambient) PP
  /-- Commit to data, returning the commitment and the auxiliary state. -/
  commit : PP → Data → OracleComp (unifSpec + ambient) (Cm × Aux)
  /-- The protocol spec of the opening protocol for each query. -/
  openProtocolSpec : I.Query → ProtocolSpec
  /-- The honest opening prover for the claim `(pp, cm, r)` at `q`, given the data and the
  auxiliary state. -/
  prover : (q : I.Query) → PP → Cm → I.spec q → Data → Aux →
    ProverStrategy (unifSpec + ambient) (openProtocolSpec q) (fun _ => PUnit)
  /-- The opening verifier for the claim `(pp, cm, r)` at `q`. It accepts with output
  `PUnit.unit` or rejects. -/
  verifier : (q : I.Query) → Verifier ambient (openProtocolSpec q) (PP × Cm × I.spec q) PUnit

namespace Interactive

/-- Run a verifier over `ambient` inside `unifSpec + ambient`. The lifted verifier calls only
the shared oracle. -/
def Verifier.liftAmbient {ι : Type} {ambient : OracleSpec.{0, 0} ι} {s : ProtocolSpec}
    {S T : Type} (V : Verifier ambient s S T) : Verifier (unifSpec + ambient) s S T :=
  V.liftWorld (ambient := unifSpec + ambient) inferInstance

/-- The lifted decision on a transcript is the lifted computation of the original decision. -/
theorem Verifier.run_verify_liftAmbient {ι : Type} {ambient : OracleSpec.{0, 0} ι}
    {s : ProtocolSpec} {S T : Type} (V : Verifier ambient s S T) (stmt : S) (tr : Transcript s) :
    (V.liftAmbient.verify stmt tr).run = liftComp (V.verify stmt tr).run (unifSpec + ambient) :=
  rfl

end Interactive
