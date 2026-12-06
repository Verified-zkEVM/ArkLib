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

* **Relations.** `R_in` is `inputRelation : StmtIn → WitIn → Prop`, and `inputRelation x w`
  says `(x, w) ∈ R_in`. `R_out` is `outputRelation : StmtOut → WitOut → Prop`. The generic
  `completeness` takes `Relation`s, and `Relation.ofRel` gives the relation with the plain witness
  type.
* **One run.** `Reduction.runOutcome` gives the honest prover private coins and returns an
  `Outcome` with the transcript, the prover's output and the verdict. The verdict `none` records
  rejection.
* **The probability.** The oracle answers ambient and challenge queries in the same state.
  For independent uniform challenges, use `world.prod (.fresh _)`. The distribution of the run
  is `𝒟[oracle.experiment program]`. A failed run contributes no mass to the completeness event.
* **The event.** `OutputJudgement.honest` for `OutputJudgement.ofProverOutput`: the verdict is
  `some x'`, the prover outputs `(x', w')`, and `outputRelation x' w'` holds.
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
def completeness {StmtIn Outcome StmtOut : Type}
    [MeasurableSpace Outcome] [DiscreteMeasurableSpace Outcome]
    (inputRelation : Relation StmtIn) (outputRelation : Relation StmtOut)
    (J : OutputJudgement Outcome outputRelation)
    (honestOutcome : ∀ stmt, inputRelation.Witness stmt → Measure Outcome)
    [∀ stmt wit, IsSubprobabilityMeasure (honestOutcome stmt wit)]
    (ε : ℝ≥0∞) : Prop :=
  ∀ stmt wit, inputRelation.rel stmt wit → 1 - ε ≤ honestOutcome stmt wit {obs | J.honest obs}

/-- Completeness for the same honest outcome distributions also holds with any larger error. -/
theorem completeness_mono {StmtIn Outcome StmtOut : Type}
    [MeasurableSpace Outcome] [DiscreteMeasurableSpace Outcome]
    {inputRelation : Relation StmtIn} {outputRelation : Relation StmtOut}
    {J : OutputJudgement Outcome outputRelation}
    {honestOutcome : ∀ stmt, inputRelation.Witness stmt → Measure Outcome}
    [∀ stmt wit, IsSubprobabilityMeasure (honestOutcome stmt wit)]
    {ε ε' : ℝ≥0∞} (h : completeness inputRelation outputRelation J honestOutcome ε) (hε : ε ≤ ε') :
    completeness inputRelation outputRelation J honestOutcome ε' :=
  fun stmt wit hrel => (tsub_le_tsub_left hε 1).trans (h stmt wit hrel)

/-- Completeness bounds the mass of unsuccessful outcomes by the completeness error. -/
theorem completeness_failure_le {StmtIn Outcome StmtOut : Type}
    [MeasurableSpace Outcome] [DiscreteMeasurableSpace Outcome]
    {inputRelation : Relation StmtIn} {outputRelation : Relation StmtOut}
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

/-- The judgement of a run whose prover outputs a statement and a witness: the verdict, the
prover's output statement, and its output witness, judged by `outputRelation`.

This and `Relation.ofRel` are the adapter between relations with a plain witness type and the
judgements of `Interactive.completeness`, which take a `Relation`. -/
abbrev OutputJudgement.ofProverOutput {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly} {protocol : FreeM P PUnit} {StmtOut WitOut : Type}
    (outputRelation : StmtOut → WitOut → Prop) :
    OutputJudgement (Outcome roles protocol (fun _ => StmtOut × WitOut) StmtOut)
      (Relation.ofRel outputRelation) :=
  OutputJudgement.ofOutcome (Relation.ofRel outputRelation) (fun _ out => some out.1)
    (fun obs _ _ => some obs.2.1.2)

/-- An outcome is honest for `OutputJudgement.ofProverOutput` when the verifier accepts with some
`stmtOut`, the prover outputs `stmtOut` as well, and the prover's output witness is related to
`stmtOut`. -/
theorem OutputJudgement.ofProverOutput_honest_iff {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly} {protocol : FreeM P PUnit} {StmtOut WitOut : Type}
    {outputRelation : StmtOut → WitOut → Prop}
    {obs : Outcome roles protocol (fun _ => StmtOut × WitOut) StmtOut} :
    (OutputJudgement.ofProverOutput outputRelation).honest obs ↔
      ∃ stmtOut, obs.2.2 = some stmtOut ∧ obs.2.1.1 = stmtOut ∧
        outputRelation stmtOut obs.2.1.2 := by
  constructor
  · rintro ⟨stmtOut, hverdict, hstmt, wit, hwit, hrel⟩
    cases hwit
    exact ⟨stmtOut, hverdict, Option.some.inj hstmt, hrel⟩
  · rintro ⟨stmtOut, hverdict, hstmt, hrel⟩
    exact ⟨stmtOut, hverdict, congrArg some hstmt, obs.2.1.2, rfl, hrel⟩

/-- Completeness of a reduction `R` in the classical model, with error `ε`.

Take an input statement `stmt` and a witness `wit` with `inputRelation stmt wit`, and run the
honest prover `R.prover stmt wit` against `R.verifier`. With probability at least `1 - ε`, the
verifier accepts with some output statement `stmtOut`, the prover outputs `(stmtOut', witOut)`
with `stmtOut' = stmtOut`, and `outputRelation stmtOut witOut` holds.

`oracle` specifies the initial state and answers both ambient and challenge queries. Answering a
private coin query uses a uniform draw and leaves the oracle state unchanged. -/
abbrev Reduction.completeness {ι : Type} {ambient : OracleSpec ι} {protocol : Protocol}
    {StmtIn WitIn StmtOut WitOut : Type}
    (R : Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputRelation : StmtIn → WitIn → Prop) (outputRelation : StmtOut → WitOut → Prop)
    (ε : ℝ≥0∞) : Prop :=
  letI : MeasurableSpace (Outcome plainRoles protocol (fun _ => StmtOut × WitOut) StmtOut) := ⊤
  Interactive.completeness (Relation.ofRel inputRelation) (Relation.ofRel outputRelation)
    (OutputJudgement.ofProverOutput outputRelation)
    (fun stmt wit => 𝒟[oracle.experiment (R.runOutcome stmt wit)]) ε

/-- Completeness of an oracle reduction `R` in the classical model, with error `ε`. It is
`Reduction.completeness` with two changes.

* An input statement is a pair `(x, d)` of a statement `x : StmtIn` and input oracle data
  `d : inputOracles.Data`. The honest prover receives both, and the verifier queries `d` through
  `inputOracles`. The input relation `inputRelation` judges the pair with the witness.
* An output claim is an `OracleVerifier.Output StmtOut outputOracles`: the output statement
  together with the output oracle data. The output relation `outputRelation` judges that claim
  with the prover's output witness. -/
abbrev OracleReduction.completeness {ι : Type} {ambient : OracleSpec ι}
    {protocol : OracleProtocol} {StmtIn : Type} {inputOracles : OracleBundle} {WitIn : Type}
    {StmtOut : Type} {outputOracles : OracleBundle} {WitOut : Type}
    (R : OracleReduction ambient protocol StmtIn inputOracles WitIn StmtOut outputOracles WitOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (inputRelation : StmtIn × inputOracles.Data → WitIn → Prop)
    (outputRelation : OracleVerifier.Output StmtOut outputOracles → WitOut → Prop)
    (ε : ℝ≥0∞) : Prop :=
  letI : MeasurableSpace (Outcome oracleRoles protocol
    (fun _ => OracleVerifier.Output StmtOut outputOracles × WitOut)
    (OracleVerifier.Output StmtOut outputOracles)) := ⊤
  Interactive.completeness (Relation.ofRel inputRelation) (Relation.ofRel outputRelation)
    (OutputJudgement.ofProverOutput outputRelation)
    (fun stmt wit => 𝒟[oracle.experiment (R.runOutcome stmt.1 stmt.2 wit)]) ε

/-- `Reduction.completeness` with error `ε` implies it with any larger error. -/
theorem Reduction.completeness_mono {ι : Type} {ambient : OracleSpec ι} {protocol : Protocol}
    {StmtIn WitIn StmtOut WitOut : Type}
    {R : Reduction ambient protocol StmtIn WitIn StmtOut WitOut}
    {oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol)}
    {inputRelation : StmtIn → WitIn → Prop} {outputRelation : StmtOut → WitOut → Prop}
    {ε ε' : ℝ≥0∞} (h : R.completeness oracle inputRelation outputRelation ε) (hε : ε ≤ ε') :
    R.completeness oracle inputRelation outputRelation ε' :=
  fun stmt wit hrel => (tsub_le_tsub_left hε 1).trans (h stmt wit hrel)

/-- `OracleReduction.completeness` with error `ε` implies it with any larger error. -/
theorem OracleReduction.completeness_mono {ι : Type} {ambient : OracleSpec ι}
    {protocol : OracleProtocol} {StmtIn : Type} {inputOracles : OracleBundle} {WitIn : Type}
    {StmtOut : Type} {outputOracles : OracleBundle} {WitOut : Type}
    {R : OracleReduction ambient protocol StmtIn inputOracles WitIn StmtOut outputOracles WitOut}
    {oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol)}
    {inputRelation : StmtIn × inputOracles.Data → WitIn → Prop}
    {outputRelation : OracleVerifier.Output StmtOut outputOracles → WitOut → Prop}
    {ε ε' : ℝ≥0∞} (h : R.completeness oracle inputRelation outputRelation ε) (hε : ε ≤ ε') :
    R.completeness oracle inputRelation outputRelation ε' :=
  fun stmt wit hrel => (tsub_le_tsub_left hε 1).trans (h stmt wit hrel)

end Interactive
