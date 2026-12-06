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

For a proof with `ε = 0` this is the book's definition. The legacy layer also defines
`Reduction.completeness` for reductions.

## From the paper to the Lean definition

* **Relations.** `R_in` is `inputRelation : Relation StmtIn`, and `inputRelation.rel x w`
  says `(x, w) ∈ R_in`. `R_out` is
  `outputRelation : Relation.Family (Path protocol) StmtOut`, one relation for each
  shape path `path` of the run, because the output statement type `StmtOut path` may depend on
  `path`.
* **One run.** `Reduction.runOutcome` gives the honest prover private coins and returns an
  `Outcome` with the transcript, the prover's output and the verdict. The verdict `none` records
  rejection.
* **The probability.** The oracle answers ambient and challenge queries in the same state.
  For independent uniform challenges, use `world.prod (.fresh _)`. The distribution of the run
  is `𝒟[oracle.experiment program]`. A failed run contributes no mass to the completeness event.
* **The event.** `OutputJudgement.honest`: the verdict is `some x'`, the prover's output
  statement is `x'`, and the prover's output witness is related to `x'` by `outputRelation`.
* **The bound.** `1 - ε ≤ Pr[event]` with `ε : ℝ≥0∞`, where subtraction stops at `0`.

`completeness` takes the distribution of the honest run's outcome for each input statement and
witness. `Reduction.completeness` and `OracleReduction.completeness` obtain that distribution by
running the reduction's honest prover in the classical experiment. `completeness_mono` and its two
specializations relax the error.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

@[expose] public section

universe uA w

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle MeasureTheory
open scoped ENNReal

/-- Completeness bounds the success probability of the honest run below by `1 - ε`. For every pair
`(stmt, wit)` in the input relation, `honestOutcome stmt wit` gives the distribution of the run's
outcome.

The judgement `J` reads the verifier's verdict, the prover's output statement and the prover's
output witness. The event `J.honest` requires acceptance, agreement between the two output
statements, and membership in the output relation. The outcome space is discrete, so this event
has a probability for every judgement. A model whose measurable space reveals only part of the
outcome maps its distribution to that part first, which is then the discrete outcome space.

Each honest outcome distribution has total mass at most one, as the output distribution of a
computation does. The missing mass is the probability that the run fails, which counts against
completeness. -/
def completeness {StmtIn Outcome Context : Type} {StmtOut : Context → Type}
    [MeasurableSpace Outcome] [DiscreteMeasurableSpace Outcome]
    (inputRelation : Relation StmtIn) (outputRelation : Relation.Family Context
      StmtOut)
    (J : OutputJudgement Outcome outputRelation)
    (honestOutcome : ∀ stmt, inputRelation.Witness stmt → Measure Outcome)
    [∀ stmt wit, IsSubprobabilityMeasure (honestOutcome stmt wit)]
    (ε : ℝ≥0∞) : Prop :=
  ∀ stmt wit, inputRelation.rel stmt wit → 1 - ε ≤ honestOutcome stmt wit {obs | J.honest obs}

/-- Completeness for the same honest outcome distributions also holds with any larger error. -/
theorem completeness_mono {StmtIn Outcome Context : Type} {StmtOut : Context → Type}
    [MeasurableSpace Outcome] [DiscreteMeasurableSpace Outcome]
    {inputRelation : Relation StmtIn} {outputRelation : Relation.Family Context
      StmtOut}
    {J : OutputJudgement Outcome outputRelation}
    {honestOutcome : ∀ stmt, inputRelation.Witness stmt → Measure Outcome}
    [∀ stmt wit, IsSubprobabilityMeasure (honestOutcome stmt wit)]
    {ε ε' : ℝ≥0∞} (h : completeness inputRelation outputRelation J honestOutcome ε) (hε : ε ≤ ε') :
    completeness inputRelation outputRelation J honestOutcome ε' :=
  fun stmt wit hrel => (tsub_le_tsub_left hε 1).trans (h stmt wit hrel)

/-- Completeness bounds the mass of unsuccessful outcomes by the completeness error. -/
theorem completeness_failure_le {StmtIn Outcome Context : Type} {StmtOut : Context → Type}
    [MeasurableSpace Outcome] [DiscreteMeasurableSpace Outcome]
    {inputRelation : Relation StmtIn} {outputRelation : Relation.Family Context StmtOut}
    {J : OutputJudgement Outcome outputRelation}
    {honestOutcome : ∀ stmt, inputRelation.Witness stmt → Measure Outcome}
    [∀ stmt wit, IsSubprobabilityMeasure (honestOutcome stmt wit)]
    {ε : ℝ≥0∞} (h : completeness inputRelation outputRelation J honestOutcome ε)
    {stmt : StmtIn} {wit : inputRelation.Witness stmt} (hrel : inputRelation.rel stmt wit) :
    honestOutcome stmt wit {obs | ¬ J.honest obs} ≤ ε := by
  let success : Set Outcome := {obs | J.honest obs}
  have huniv := measure_univ_le (honestOutcome stmt wit)
  have hmass : honestOutcome stmt wit success + honestOutcome stmt wit successᶜ ≤ 1 := by
    rw [measure_add_measure_compl (MeasurableSet.of_discrete (s := success))]
    exact huniv
  by_cases hε : ε ≤ 1
  · apply (ENNReal.add_le_add_iff_left (by simp : 1 - ε ≠ ⊤)).mp
    calc
      1 - ε + honestOutcome stmt wit successᶜ ≤ 1 :=
        (add_le_add_left (h stmt wit hrel) _).trans hmass
      _ = 1 - ε + ε := (tsub_add_cancel_of_le hε).symm
  · exact (measure_mono (Set.subset_univ _)).trans (huniv.trans (le_of_not_ge hε))

/-- Completeness of a reduction `R` in the classical model, with error `ε`.

Take an input statement `stmt` and a witness `w` with `inputRelation.rel stmt w`, and run the
honest prover `R.prover stmt (witness stmt w)` against `R.verifier`. With probability at least
`1 - ε`, the verifier accepts with some output statement `x'`, the prover outputs the same `x'`,
and the prover's output witness is related to `x'` by `outputRelation`.

* `oracle` specifies the initial state and answers both ambient and challenge queries.
  Answering a private coin query uses a uniform draw and leaves the oracle state unchanged.
* `readStatement tr out` reads an optional claim from the prover's output `out` after transcript
  `tr`. `readWitness` decodes an optional witness for the accepted statement.
* `witness` converts an input witness for `stmt` to the prover's witness type `WitIn stmt`. When
  the prover takes the relation's witness family, `WitIn := inputRelation.Witness`, it is
  `fun _ w => w`.

The output statement type `StmtOut path` depends on the shape path `path` of the run. -/
abbrev Reduction.completeness {ι : Type} {StmtIn : Type} {WitIn : StmtIn → Type} {ambient :
    OracleSpec ι}
    {protocol : Protocol} {StmtOut : Path protocol → Type} {ProverOut : Generic.Transcript
      plainRoles
      protocol → Type}
    (R : Reduction ambient protocol StmtIn WitIn StmtOut ProverOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputRelation : Relation StmtIn) (outputRelation : Relation.Family
      (Path protocol) StmtOut)
    (readStatement : ∀ tr, ProverOut tr → Option (StmtOut tr.path))
    (readWitness : ∀ obs : Outcome plainRoles protocol ProverOut StmtOut, ∀ t,
      obs.2.2 = some t → Option ((outputRelation (Generic.Transcript.path obs.1)).Witness t))
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt) (ε : ℝ≥0∞) : Prop :=
  letI : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut) := ⊤
  Interactive.completeness inputRelation outputRelation
    (OutputJudgement.ofOutcome outputRelation readStatement readWitness)
    (fun stmt w => 𝒟[oracle.experiment
      (R.runOutcome stmt (witness stmt w))]) ε

/-- Completeness of an oracle reduction `R` in the classical model, with error `ε`. It is
`Reduction.completeness` with two changes.

* An input statement is a pair `(x, d)` of a statement `x : StmtIn` and input oracle data
  `d : inputOracles.Data`. The honest prover receives both, and the verifier queries `d` through
  `inputOracles`. The input relation `inputRelation` judges the pair.
* An output claim is an `OracleVerifier.Output StmtOut outputOracles path`: the output statement
  together with the output oracle data. The output relation `outputRelation` judges that claim. -/
abbrev OracleReduction.completeness {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol : OracleProtocol} {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
      {WitIn : StmtIn × inputOracles.Data → Type}
    {outputOracles : Path protocol → OracleBundle} {ProverOut : Generic.Transcript oracleRoles
      protocol →
      Type}
    (R : OracleReduction ambient protocol StmtIn inputOracles WitIn StmtOut outputOracles ProverOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (inputRelation : Relation (StmtIn × inputOracles.Data))
    (outputRelation : Relation.Family (Path protocol) (OracleVerifier.Output StmtOut
      outputOracles))
    (readStatement : ∀ tr, ProverOut tr → Option (OracleVerifier.Output StmtOut outputOracles
      tr.path))
    (readWitness : ∀ obs : Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
      outputOracles), ∀ t,
      obs.2.2 = some t → Option ((outputRelation (Generic.Transcript.path obs.1)).Witness t))
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt) (ε : ℝ≥0∞) : Prop :=
  letI : MeasurableSpace (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
    outputOracles)) := ⊤
  Interactive.completeness inputRelation outputRelation
    (OutputJudgement.ofOutcome outputRelation readStatement readWitness)
    (fun stmt w => 𝒟[oracle.experiment
      (R.runOutcome stmt.1 stmt.2 (witness stmt w))]) ε

/-- `Reduction.completeness` with error `ε` implies it with any larger error. -/
theorem Reduction.completeness_mono {ι : Type} {StmtIn : Type} {WitIn : StmtIn → Type} {ambient :
    OracleSpec ι}
    {protocol : Protocol} {StmtOut : Path protocol → Type} {ProverOut : Generic.Transcript
      plainRoles
      protocol → Type}
    {R : Reduction ambient protocol StmtIn WitIn StmtOut ProverOut}
    {oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol)}
    {inputRelation : Relation StmtIn} {outputRelation : Relation.Family
      (Path protocol) StmtOut}
    {readStatement : ∀ tr, ProverOut tr → Option (StmtOut tr.path)}
    {readWitness : ∀ obs : Outcome plainRoles protocol ProverOut StmtOut, ∀ t,
      obs.2.2 = some t → Option ((outputRelation (Generic.Transcript.path obs.1)).Witness t)}
    {witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt} {ε ε' : ℝ≥0∞}
    (h : R.completeness oracle inputRelation outputRelation readStatement readWitness witness ε)
    (hε : ε ≤ ε') :
    R.completeness oracle inputRelation outputRelation readStatement readWitness witness ε' :=
  fun stmt wit hrel => (tsub_le_tsub_left hε 1).trans (h stmt wit hrel)

/-- `OracleReduction.completeness` with error `ε` implies it with any larger error. -/
theorem OracleReduction.completeness_mono {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol : OracleProtocol} {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
      {WitIn : StmtIn × inputOracles.Data → Type}
    {outputOracles : Path protocol → OracleBundle} {ProverOut : Generic.Transcript oracleRoles
      protocol →
      Type}
    {R : OracleReduction ambient protocol StmtIn inputOracles WitIn StmtOut outputOracles ProverOut}
    {oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol)}
    {inputRelation : Relation (StmtIn × inputOracles.Data)}
    {outputRelation : Relation.Family (Path protocol) (OracleVerifier.Output StmtOut
      outputOracles)}
    {readStatement : ∀ tr, ProverOut tr → Option (OracleVerifier.Output StmtOut outputOracles
      tr.path)}
    {readWitness : ∀ obs : Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
      outputOracles), ∀ t,
      obs.2.2 = some t → Option ((outputRelation (Generic.Transcript.path obs.1)).Witness t)}
    {witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt} {ε ε' : ℝ≥0∞}
    (h : R.completeness oracle inputRelation outputRelation readStatement readWitness witness ε)
    (hε : ε ≤ ε') :
    R.completeness oracle inputRelation outputRelation readStatement readWitness witness ε' :=
  fun stmt wit hrel => (tsub_le_tsub_left hε 1).trans (h stmt wit hrel)

end Interactive
