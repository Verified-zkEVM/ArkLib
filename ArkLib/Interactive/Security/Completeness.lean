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
together. [ChiesaYogev2024] (Definitions 13.1.1 and 23.1.1) asks a proof for a relation `R` for
perfect completeness: for every `(x, w) ∈ R`, the verifier accepts with probability `1`. The Lean
definition generalizes this to reductions and allows an error. A reduction `(P, V)` is complete
for `R_in`, `R_out` with error `ε` if for every `(x, w) ∈ R_in`,

```text
Pr[ V accepts with output statement x',
    P outputs the same x' and a witness w',
    (x', w') ∈ R_out ]  ≥  1 - ε.
```

For a proof with `ε = 0` this is the book's definition. The legacy layer states the reduction
form as `Reduction.completeness` in `ArkLib/OracleReduction/Security/Basic.lean`.

## From the paper to the Lean definition

* **Relations.** `R_in` is `input : PromiseRelation S`, and `input.rel x w` says `(x, w) ∈ R_in`.
  `R_out` is `output : PromiseRelation.Family (Path s) T`, one promise relation for each shape
  path `p` of the run, because the output statement type `T p` may depend on `p`.
* **One run.** `Verifier.run` plays the prover against the verifier and returns an `Outcome`:
  the transcript, the prover's output and the verdict, where `none` is rejection.
* **The probability.** `experiment` answers the run's ambient queries with `init` and `impl` and
  its challenges with `challenges`, and `𝒟[...]` is the resulting distribution. The papers'
  uniform challenges are the handler `challengeQueryImpl`. A failed run
  has no mass, so it counts against completeness like a rejection.
* **The event.** `OutputJudgement.honest`: the verdict is `some x'`, the prover's output
  statement is `x'`, and the prover's output witness is related to `x'` by `output`.
* **The bound.** `1 - ε ≤ Pr[event]` with `ε : ℝ≥0∞`, where subtraction stops at `0`.

`completeness` states this over any `AdversaryModel` (`Security/Model.lean`), the interface that
soundness shares, with `honest` choosing the honest prover from `(x, w)`.
`Reduction.completeness` and `OracleReduction.completeness` plug in the classical model and the
reduction's own prover. `completeness_mono` and its two specializations relax the error.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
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
* The first conjunct asks the event to be measurable. This is an extra regularity condition.
  Without it the probability is still defined, as the outer measure of the event. A lower bound
  on an outer measure is weaker, though, than a lower bound on a probability. -/
def completeness {S Obs Ctx : Type} {T : Ctx → Type} [MeasurableSpace Obs]
    (M : AdversaryModel S Obs) (input : PromiseRelation S) (output : PromiseRelation.Family Ctx T)
    (J : OutputJudgement Obs output)
    (honest : ∀ stmt, input.Witness stmt → M.Adv stmt) (ε : ℝ≥0∞) : Prop :=
  MeasurableSet {obs | J.honest obs} ∧
  ∀ stmt wit, input.rel stmt wit →
    1 - ε ≤ M.outcome stmt (honest stmt wit) {obs | J.honest obs}

/-- Completeness with error `ε` implies completeness with any larger error. -/
theorem completeness_mono {S Obs Ctx : Type} {T : Ctx → Type} [MeasurableSpace Obs]
    {M : AdversaryModel S Obs} {input : PromiseRelation S} {output : PromiseRelation.Family Ctx T}
    {J : OutputJudgement Obs output} {honest : ∀ stmt, input.Witness stmt → M.Adv stmt}
    {ε ε' : ℝ≥0∞} (h : completeness M input output J honest ε) (hε : ε ≤ ε') :
    completeness M input output J honest ε' :=
  ⟨h.1, fun stmt wit hrel => (tsub_le_tsub_left hε 1).trans (h.2 stmt wit hrel)⟩

/-- Completeness of a reduction `R` in the classical model, with error `ε`.

Take an input statement `stmt` and a witness `w` with `input.rel stmt w`, and run the honest
prover `R.prover stmt (witness stmt w)` against `R.verifier`. With probability at least `1 - ε`,
the verifier accepts with some output statement `x'`, the prover outputs the same `x'`, and the
prover's output witness is related to `x'` by `output`.

* `init` and `impl` give the ambient oracle, for example a lazily sampled random oracle: `init`
  draws the starting state and `impl` answers each query and updates the state.
* `challenges` draws the challenges, usually uniformly (`challengeQueryImpl`).
* `readStatement tr out` is the prover's output statement after the transcript `tr`, read from its
  output `out`. `readWitness` reads the prover's output witness for an accepted statement.
* `witness` converts an input witness for `stmt` to the prover's witness type `W stmt`. When the
  prover takes the relation's witness family, `W := input.Witness`, it is `fun _ w => w`.

The output statement type `T p` depends on the shape path `p` of the run. -/
abbrev Reduction.completeness {ι σ : Type} {S : Type} {W : S → Type} {ambient : OracleSpec ι}
    {s : Protocol} {T : Path s → Type} {Out : Transcript plainSig s → Type}
    (R : Reduction ambient s S W T Out) (init : ProbComp σ)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (challenges : QueryImpl (challengeSpec plainSig s) ProbComp)
    (input : PromiseRelation S) (output : PromiseRelation.Family (Path s) T)
    (readStatement : ∀ tr, Out tr → T tr.path)
    (readWitness : ∀ obs : Outcome plainSig s Out T, ∀ t,
      obs.2.2 = some t → (output (Transcript.path obs.1)).Witness t)
    (witness : ∀ stmt, input.Witness stmt → W stmt) (ε : ℝ≥0∞) : Prop :=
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
abbrev OracleReduction.completeness {ι σ : Type} {S : Type} {ambient : OracleSpec ι}
    {s : OracleProtocol} {T : Path s → Type} {inputs : OracleBundle} {W : S × inputs.Data → Type}
    {outputs : Path s → OracleBundle} {Out : Transcript oracleSig s → Type}
    (R : OracleReduction ambient s S inputs W T outputs Out) (init : ProbComp σ)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (challenges : QueryImpl (challengeSpec oracleSig s) ProbComp)
    (input : PromiseRelation (S × inputs.Data))
    (output : PromiseRelation.Family (Path s) (OracleVerifier.Output T outputs))
    (readStatement : ∀ tr, Out tr → OracleVerifier.Output T outputs tr.path)
    (readWitness : ∀ obs : Outcome oracleSig s Out (OracleVerifier.Output T outputs), ∀ t,
      obs.2.2 = some t → (output (Transcript.path obs.1)).Witness t)
    (witness : ∀ stmt, input.Witness stmt → W stmt) (ε : ℝ≥0∞) : Prop :=
  letI : MeasurableSpace (Outcome oracleSig s Out (OracleVerifier.Output T outputs)) := ⊤
  Interactive.completeness (R.verifier.classicalModel init impl challenges) input output
    (OutputJudgement.ofOutcome output readStatement readWitness)
    (fun stmt w => R.prover stmt.1 stmt.2 (witness stmt w)) ε

/-- `Reduction.completeness` with error `ε` implies it with any larger error. -/
theorem Reduction.completeness_mono {ι σ : Type} {S : Type} {W : S → Type} {ambient : OracleSpec ι}
    {s : Protocol} {T : Path s → Type} {Out : Transcript plainSig s → Type}
    {R : Reduction ambient s S W T Out} {init : ProbComp σ}
    {impl : QueryImpl ambient (StateT σ ProbComp)}
    {challenges : QueryImpl (challengeSpec plainSig s) ProbComp}
    {input : PromiseRelation S} {output : PromiseRelation.Family (Path s) T}
    {readStatement : ∀ tr, Out tr → T tr.path}
    {readWitness : ∀ obs : Outcome plainSig s Out T, ∀ t,
      obs.2.2 = some t → (output (Transcript.path obs.1)).Witness t}
    {witness : ∀ stmt, input.Witness stmt → W stmt} {ε ε' : ℝ≥0∞}
    (h : R.completeness init impl challenges input output readStatement readWitness witness ε)
    (hε : ε ≤ ε') :
    R.completeness init impl challenges input output readStatement readWitness witness ε' :=
  ⟨h.1, fun stmt wit hrel => (tsub_le_tsub_left hε 1).trans (h.2 stmt wit hrel)⟩

/-- `OracleReduction.completeness` with error `ε` implies it with any larger error. -/
theorem OracleReduction.completeness_mono {ι σ : Type} {S : Type} {ambient : OracleSpec ι}
    {s : OracleProtocol} {T : Path s → Type} {inputs : OracleBundle} {W : S × inputs.Data → Type}
    {outputs : Path s → OracleBundle} {Out : Transcript oracleSig s → Type}
    {R : OracleReduction ambient s S inputs W T outputs Out} {init : ProbComp σ}
    {impl : QueryImpl ambient (StateT σ ProbComp)}
    {challenges : QueryImpl (challengeSpec oracleSig s) ProbComp}
    {input : PromiseRelation (S × inputs.Data)}
    {output : PromiseRelation.Family (Path s) (OracleVerifier.Output T outputs)}
    {readStatement : ∀ tr, Out tr → OracleVerifier.Output T outputs tr.path}
    {readWitness : ∀ obs : Outcome oracleSig s Out (OracleVerifier.Output T outputs), ∀ t,
      obs.2.2 = some t → (output (Transcript.path obs.1)).Witness t}
    {witness : ∀ stmt, input.Witness stmt → W stmt} {ε ε' : ℝ≥0∞}
    (h : R.completeness init impl challenges input output readStatement readWitness witness ε)
    (hε : ε ≤ ε') :
    R.completeness init impl challenges input output readStatement readWitness witness ε' :=
  ⟨h.1, fun stmt wit hrel => (tsub_le_tsub_left hε 1).trans (h.2 stmt wit hrel)⟩

end Interactive
