/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.Model
public import ArkLib.Interactive.Reduction
public import ArkLib.Interactive.Oracle.Reduction

/-!
# Completeness

Completeness is a property of a reduction, that is, of the honest prover and the verifier
together. This file states it in three layers: `completeness` over any adversary model, and
`Reduction.completeness` and `OracleReduction.completeness` for a concrete reduction in the
classical model.

## The definition in the papers

Fix an input relation `R_in`, an output relation `R_out` and an error `ε`. A reduction `(P, V)`
is complete with error `ε` if for every pair `(x, w) ∈ R_in`,

```text
Pr[ V accepts with output statement x',
    P outputs the same statement x' and a witness w',
    (x', w') ∈ R_out ]  ≥  1 - ε,
```

where the probability is over the challenges, the random oracle and the prover's coins. A proof
is the case where `V` only accepts or rejects and `R_out` is trivial. Perfect completeness is
`ε = 0`. The legacy layer states the same thing as `Reduction.completeness` in
`ArkLib/OracleReduction/Security/Basic.lean`.

## From the paper to the Lean definition

Each part of the paper definition becomes one argument.

* **The relations.** `R_in` is `input : StatementProblem S`, a `Problem` whose claims are input
  statements of type `S`. `input.rel () x w` says that `(x, w) ∈ R_in`, and `input.Witness () x`
  is the type of witnesses for `x`, which may depend on `x`. The `()` is the public context,
  which input relations do not use. `R_out` is `output : PathProblem s T`. Its claim type
  `T p` may depend on the shape path `p` of the run, that is, on the prover messages that decide
  the shape of the rest of the protocol.
* **One run of the protocol.** `Verifier.run` lets a prover play the protocol, draws each
  challenge, and calls the verifier's decision at the end. The result is an `Outcome`: the full
  transcript, the prover's output, and the verdict `Option T`, where `none` is rejection.
* **The probability.** The run is a program that still makes queries to two oracles: the
  ambient oracle `ambient` (for example a random oracle) and the challenge oracle.
  `experiment` answers ambient queries with `impl`, starting from the state drawn by `init`, and
  challenges with `challenges`.
  `𝒟[...]` turns the resulting `ProbComp` into a measure on outcomes. A run that fails, for
  example because `impl` fails, contributes no mass. It therefore counts against completeness,
  the same way a rejection does.
* **The event.** `OutputJudgement.honest` is the event inside `Pr[...]`: the verdict is
  `some x'`, the prover's output statement equals `x'`, and the prover's output witness is
  related to `x'` by `output`. `readStatement` and `readWitness` say where the output statement
  and witness sit in the prover's output `Out tr`.
* **"For every `(x, w) ∈ R_in`".** This is `∀ stmt wit, input.rel () stmt wit → ...`.
* **"`≥ 1 - ε`".** The error `ε` has type `ℝ≥0∞`, the nonnegative reals with `∞`. Subtraction
  there stops at `0`, so for `ε ≥ 1` the bound holds for every reduction.

## Why an adversary model

Soundness and knowledge soundness quantify over a class of provers, and completeness uses one
honest prover. All three share `AdversaryModel` (`Security/Model.lean`): a type `Adv x` of
provers on input `x`, and the outcome measure of each. `completeness` takes a model `M` and a
function `honest` that builds the honest prover from `(x, w)`. The classical model
`Verifier.classicalModel` contains every prover and measures its run through `experiment`.
`Reduction.completeness` plugs in that model and the reduction's own prover `R.prover`.

## The extra arguments

* `witness` converts an input witness, whose type `input.Witness () x` may depend on `x`, to the
  prover's witness type `W`, which does not.
* In `OracleReduction.completeness` the input statement is a pair of a statement and the input
  oracle data. The honest prover reads both. The verifier reads the oracle data only through
  queries, which `OracleVerifier.run` answers.
* `completeness` also requires the event `{obs | J.honest obs}` to be measurable, so that its
  probability is defined. The reduction forms give outcomes the σ-algebra `⊤`, in which every set
  is measurable.
-/
@[expose] public section

universe uA w

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle MeasureTheory
open scoped ENNReal

/-- Completeness over an adversary model `M`: on every input `stmt` with a witness `wit` in the
input relation, the honest adversary `honest stmt wit` produces an outcome in the event
`J.honest` with probability at least `1 - ε`.

* `M.outcome stmt adv` is the distribution of outcomes when the adversary `adv` runs on `stmt`.
* `J` reads the verdict, the prover's output statement and the output witness from an outcome.
  `J.honest obs` holds when the verifier accepts, the two output statements agree, and the
  output pair is in the relation `output`.
* The first conjunct makes that event measurable, so that its probability is defined. -/
def completeness {S Obs Ctx : Type} {T : ClaimFamily Ctx} [MeasurableSpace Obs]
    (M : AdversaryModel S Obs) (input : StatementProblem S) (output : Problem T)
    (J : OutputJudgement Obs output)
    (honest : ∀ stmt, input.Witness () stmt → M.Adv stmt) (ε : ℝ≥0∞) : Prop :=
  MeasurableSet {obs | J.honest obs} ∧
  ∀ stmt wit, input.rel () stmt wit →
    1 - ε ≤ M.outcome stmt (honest stmt wit) {obs | J.honest obs}

/-- Completeness of a reduction `R` in the classical model, with error `ε`.

Take an input statement `stmt` and a witness `w` with `input.rel () stmt w`, and run the honest
prover `R.prover stmt (witness stmt w)` against `R.verifier`. With probability at least `1 - ε`,
the verifier accepts with some output statement `x'`, the prover outputs the same `x'`, and the
prover's output witness is related to `x'` by `output`.

* `init` and `impl` give the ambient oracle, for example a lazily sampled random oracle: `init`
  draws the starting state and `impl` answers each query and updates the state.
* `challenges` draws the challenges, usually uniformly (`challengeQueryImpl`).
* `readStatement tr out` is the prover's output statement after the transcript `tr`, read from its
  output `out`. `readWitness` reads the prover's output witness for an accepted statement.
* `witness` converts an input witness to the prover's witness type `W`.

The output statement type `T p` depends on the shape path `p` of the run. -/
abbrev Reduction.completeness {ι σ : Type} {S : Type} {W : Type} {ambient : OracleSpec ι}
    {s : Protocol} {T : Path s → Type} {Out : Transcript plainSig s → Type}
    (R : Reduction ambient s S W T Out) (init : ProbComp σ)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (challenges : QueryImpl (challengeSpec plainSig s) ProbComp)
    (input : StatementProblem S) (output : PathProblem s T)
    (readStatement : ∀ tr, Out tr → T tr.path)
    (readWitness : ∀ obs : Outcome plainSig s Out T, ∀ t,
      obs.2.2 = some t → output.Witness (Transcript.path obs.1) t)
    (witness : ∀ stmt, input.Witness () stmt → W) (ε : ℝ≥0∞) : Prop :=
  letI : MeasurableSpace (Outcome plainSig s Out T) := ⊤
  Interactive.completeness (R.verifier.classicalModel init impl challenges) input output
    (OutputJudgement.ofOutcome output readStatement readWitness)
    (fun stmt w => R.prover stmt (witness stmt w)) ε

/-- Completeness of an oracle reduction `R` in the classical model, with error `ε`. It is
`Reduction.completeness` with two changes.

* An input statement is a pair `(x, d)` of a statement `x : S` and input oracle data
  `d : inputs.Data`. The honest prover receives both, and the verifier queries `d` through
  `inputs`. The input relation `input` judges the pair.
* An output claim is an `OracleVerifier.Output T outputs p`: the output statement together with
  the output oracle data. The output relation `output` judges that claim. -/
abbrev OracleReduction.completeness {ι σ : Type} {S : Type} {W : Type} {ambient : OracleSpec ι}
    {s : OracleProtocol} {T : Path s → Type} {inputs : OracleBundle}
    {outputs : Path s → OracleBundle} {Out : Transcript oracleSig s → Type}
    (R : OracleReduction ambient s S inputs W T outputs Out) (init : ProbComp σ)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (challenges : QueryImpl (challengeSpec oracleSig s) ProbComp)
    (input : StatementProblem (S × inputs.Data))
    (output : PathProblem s (OracleVerifier.Output T outputs))
    (readStatement : ∀ tr, Out tr → OracleVerifier.Output T outputs tr.path)
    (readWitness : ∀ obs : Outcome oracleSig s Out (OracleVerifier.Output T outputs), ∀ t,
      obs.2.2 = some t → output.Witness (Transcript.path obs.1) t)
    (witness : ∀ stmt, input.Witness () stmt → W) (ε : ℝ≥0∞) : Prop :=
  letI : MeasurableSpace (Outcome oracleSig s Out (OracleVerifier.Output T outputs)) := ⊤
  Interactive.completeness (R.verifier.classicalModel init impl challenges) input output
    (OutputJudgement.ofOutcome output readStatement readWitness)
    (fun stmt w => R.prover stmt.1 stmt.2 (witness stmt w)) ε

end Interactive
