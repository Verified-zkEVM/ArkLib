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

* **Relations.** `R_in` is `inputRelation : Set (StmtIn × WitIn)` and `R_out` is
  `outputRelation : Set (StmtOut × WitOut)`.
* **One run.** `Reduction.runOutcome` gives the honest prover private coins and returns an
  `Outcome` with the transcript, the prover's output and the verdict. The verdict `none` records
  rejection.
* **The probability.** `R.completeness world` draws fresh uniform challenges.
  `R.completenessUsing world draw` runs the experiment with `world.prod (.ofStateless draw)`.
  Use `R.completenessWithOracle oracle` when ambient and challenge queries share state.
  Oracle reductions take no ambient oracle, so the draw or challenge oracle follows the
  reduction directly. A failed run contributes no mass to the completeness event.
* **The event.** `OutputJudgement.honest` for `OutputJudgement.ofPair`: the verdict is
  `some x'`, the prover outputs `(x', w')`, and `(x', w') ∈ outputRelation`.
* **The bound.** `1 - ε ≤ Pr[event]` with `ε : ℝ≥0∞`, where subtraction stops at `0`.

`completeness` takes the distribution of the honest run's outcome for each input statement and
witness. `Reduction.completeness` and `OracleReduction.completeness` obtain that distribution by
running the reduction's honest prover in the non-adaptive experiment. `completeness_mono` and its
two specializations relax the error.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

@[expose] public section

universe uA w

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp MeasureTheory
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
def completeness {StmtIn WitIn Outcome StmtOut WitOut : Type}
    [MeasurableSpace Outcome] [DiscreteMeasurableSpace Outcome]
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × WitOut))
    (J : OutputJudgement Outcome StmtOut WitOut)
    (honestOutcome : StmtIn → WitIn → Measure Outcome)
    [∀ stmt wit, IsSubprobabilityMeasure (honestOutcome stmt wit)]
    (ε : ℝ≥0∞) : Prop :=
  ∀ stmt wit, (stmt, wit) ∈ inputRelation →
    1 - ε ≤ honestOutcome stmt wit {obs | J.honest outputRelation obs}

/-- Completeness for the same honest outcome distributions also holds with any larger error. -/
theorem completeness_mono {StmtIn WitIn Outcome StmtOut WitOut : Type}
    [MeasurableSpace Outcome] [DiscreteMeasurableSpace Outcome]
    {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × WitOut)}
    {J : OutputJudgement Outcome StmtOut WitOut}
    {honestOutcome : StmtIn → WitIn → Measure Outcome}
    [∀ stmt wit, IsSubprobabilityMeasure (honestOutcome stmt wit)]
    {ε ε' : ℝ≥0∞} (h : completeness inputRelation outputRelation J honestOutcome ε) (hε : ε ≤ ε') :
    completeness inputRelation outputRelation J honestOutcome ε' :=
  fun stmt wit hrel => (tsub_le_tsub_left hε 1).trans (h stmt wit hrel)

/-- Completeness bounds the mass of unsuccessful outcomes by the completeness error. -/
theorem completeness_failure_le {StmtIn WitIn Outcome StmtOut WitOut : Type}
    [MeasurableSpace Outcome] [DiscreteMeasurableSpace Outcome]
    {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × WitOut)}
    {J : OutputJudgement Outcome StmtOut WitOut}
    {honestOutcome : StmtIn → WitIn → Measure Outcome}
    [∀ stmt wit, IsSubprobabilityMeasure (honestOutcome stmt wit)]
    {ε : ℝ≥0∞} (h : completeness inputRelation outputRelation J honestOutcome ε)
    {stmt : StmtIn} {wit : WitIn} (hrel : (stmt, wit) ∈ inputRelation) :
    honestOutcome stmt wit {obs | ¬ J.honest outputRelation obs} ≤ ε := by
  let success : Set Outcome := {obs | J.honest outputRelation obs}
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
prover's output statement, and its output witness. -/
abbrev OutputJudgement.ofPair {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly} {protocol : FreeM P PUnit} {StmtOut WitOut : Type} :
    OutputJudgement (Outcome roles protocol (fun _ => StmtOut × WitOut) StmtOut) StmtOut WitOut :=
  OutputJudgement.ofOutcome (fun _ out => some out.1) (fun obs _ _ => some obs.2.1.2)

/-- An outcome is honest for `OutputJudgement.ofPair` and `R` when the verifier accepts with some
`stmtOut`, the prover outputs `stmtOut` as well, and the prover's output witness is related to
`stmtOut` by `R`. -/
theorem OutputJudgement.ofPair_honest_iff {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly} {protocol : FreeM P PUnit} {StmtOut WitOut : Type}
    {R : Set (StmtOut × WitOut)}
    {obs : Outcome roles protocol (fun _ => StmtOut × WitOut) StmtOut} :
    OutputJudgement.ofPair.honest R obs ↔
      ∃ stmtOut, obs.2.2 = some stmtOut ∧ obs.2.1.1 = stmtOut ∧ (stmtOut, obs.2.1.2) ∈ R := by
  constructor
  · rintro ⟨stmtOut, hverdict, hstmt, wit, hwit, hrel⟩
    cases hwit
    exact ⟨stmtOut, hverdict, Option.some.inj hstmt, hrel⟩
  · rintro ⟨stmtOut, hverdict, hstmt, hrel⟩
    exact ⟨stmtOut, hverdict, congrArg some hstmt, obs.2.1.2, rfl, hrel⟩

/-- Completeness of a reduction `R` in the non-adaptive model, with error `ε`.

Take an input statement `stmt` and a witness `wit` with `(stmt, wit) ∈ inputRelation`, and run the
honest prover `R.prover stmt wit` against `R.verifier`. With probability at least `1 - ε`, the
verifier accepts with some output statement `stmtOut`, the prover outputs `(stmtOut', witOut)`
with `stmtOut' = stmtOut`, and `(stmtOut, witOut) ∈ outputRelation`.

`oracle` specifies the initial state and answers both ambient and challenge queries. Answering a
private coin query uses a uniform draw and leaves the oracle state unchanged. -/
abbrev Reduction.completenessWithOracle {ι : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec}
    {StmtIn WitIn StmtOut WitOut : Type}
    (R : Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × WitOut))
    (ε : ℝ≥0∞) : Prop :=
  letI : MeasurableSpace (Outcome plainRoles protocol (fun _ => StmtOut × WitOut) StmtOut) := ⊤
  Interactive.completeness inputRelation outputRelation OutputJudgement.ofPair
    (fun stmt wit => 𝒟[oracle.experiment (R.runOutcome stmt wit)]) ε

/-- Completeness with challenge draw `draw`. -/
abbrev Reduction.completenessUsing {ι : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
    {StmtIn WitIn StmtOut WitOut : Type}
    (R : Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (world : StatefulOracle unifSpec ambient)
    (draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp)
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × WitOut))
    (ε : ℝ≥0∞) : Prop :=
  R.completenessWithOracle (world.prod (.ofStateless draw))
    inputRelation outputRelation ε

/-- Completeness with fresh uniform challenges. -/
abbrev Reduction.completeness {ι : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
    {StmtIn WitIn StmtOut WitOut : Type}
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    (R : Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (world : StatefulOracle unifSpec ambient)
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × WitOut))
    (ε : ℝ≥0∞) : Prop :=
  R.completenessUsing world (challengeQueryImpl plainRoles protocol)
    inputRelation outputRelation ε

/-- Completeness of an oracle reduction `R` in the non-adaptive model, with error `ε`. It is
`Reduction.completenessWithOracle` with two changes.

* An input statement is a pair `(x, d)` of a statement `x : StmtIn` and input oracle data
  `d : inputOracles.Data`. The honest prover receives both, and the verifier queries `d` through
  `inputOracles`. The input relation `inputRelation` judges the pair with the witness.
* An output claim is an `OracleVerifier.Output StmtOut outputOracles`: the output statement
  together with the output oracle data. The output relation `outputRelation` judges that claim
  with the prover's output witness.

The honest prover's steps query only its private coins `unifSpec`, so `oracle` answers only the
challenge queries. -/
abbrev OracleReduction.completenessWithOracle
    {protocol : OracleProtocolSpec} {StmtIn : Type} {inputOracles : OracleBundle} {WitIn : Type}
    {StmtOut : Type} {outputOracles : OracleBundle} {WitOut : Type}
    (R : OracleReduction protocol StmtIn inputOracles WitIn StmtOut outputOracles WitOut)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (OracleVerifier.Output StmtOut outputOracles × WitOut))
    (ε : ℝ≥0∞) : Prop :=
  letI : MeasurableSpace (Outcome oracleRoles protocol
    (fun _ => OracleVerifier.Output StmtOut outputOracles × WitOut)
    (OracleVerifier.Output StmtOut outputOracles)) := ⊤
  Interactive.completeness inputRelation outputRelation OutputJudgement.ofPair
    (fun stmt wit => 𝒟[oracle.experiment (R.runOutcome stmt.1 stmt.2 wit)]) ε

/-- Completeness of the oracle reduction with the supplied challenge draw `draw`. -/
abbrev OracleReduction.completenessUsing
    {protocol : OracleProtocolSpec} {StmtIn : Type} {inputOracles : OracleBundle} {WitIn : Type}
    {StmtOut : Type} {outputOracles : OracleBundle} {WitOut : Type}
    (R : OracleReduction protocol StmtIn inputOracles WitIn StmtOut outputOracles WitOut)
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (OracleVerifier.Output StmtOut outputOracles × WitOut))
    (ε : ℝ≥0∞) : Prop :=
  R.completenessWithOracle (.ofStateless draw) inputRelation outputRelation ε

/-- Completeness of the oracle reduction with fresh uniform challenges. -/
abbrev OracleReduction.completeness
    {protocol : OracleProtocolSpec} {StmtIn : Type} {inputOracles : OracleBundle} {WitIn : Type}
    {StmtOut : Type} {outputOracles : OracleBundle} {WitOut : Type}
    [∀ c, SampleableType (challengeSpec oracleRoles protocol c)]
    (R : OracleReduction protocol StmtIn inputOracles WitIn StmtOut outputOracles WitOut)
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (OracleVerifier.Output StmtOut outputOracles × WitOut))
    (ε : ℝ≥0∞) : Prop :=
  R.completenessUsing (challengeQueryImpl oracleRoles protocol) inputRelation outputRelation ε

/-- `Reduction.completenessWithOracle` with error `ε` implies it with any larger error. -/
theorem Reduction.completeness_mono {ι : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
    {StmtIn WitIn StmtOut WitOut : Type}
    {R : Reduction ambient protocol StmtIn WitIn StmtOut WitOut}
    {oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol)}
    {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × WitOut)}
    {ε ε' : ℝ≥0∞} (h : R.completenessWithOracle oracle inputRelation outputRelation ε)
      (hε : ε ≤ ε') :
    R.completenessWithOracle oracle inputRelation outputRelation ε' :=
  fun stmt wit hrel => (tsub_le_tsub_left hε 1).trans (h stmt wit hrel)

/-- `OracleReduction.completenessWithOracle` with error `ε` implies it with any larger error. -/
theorem OracleReduction.completeness_mono
    {protocol : OracleProtocolSpec} {StmtIn : Type} {inputOracles : OracleBundle} {WitIn : Type}
    {StmtOut : Type} {outputOracles : OracleBundle} {WitOut : Type}
    {R : OracleReduction protocol StmtIn inputOracles WitIn StmtOut outputOracles WitOut}
    {oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol)}
    {inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn)}
    {outputRelation : Set (OracleVerifier.Output StmtOut outputOracles × WitOut)}
    {ε ε' : ℝ≥0∞}
    (h : R.completenessWithOracle oracle inputRelation outputRelation ε) (hε : ε ≤ ε') :
    R.completenessWithOracle oracle inputRelation outputRelation ε' :=
  fun stmt wit hrel => (tsub_le_tsub_left hε 1).trans (h stmt wit hrel)

end Interactive
