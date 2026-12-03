/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.Model

/-!
# Soundness

Soundness bounds the probability that a prover convinces the verifier of a false statement.
[ChiesaYogev2024] (Definitions 13.1.2 and 23.1.2) defines soundness for a proof of a relation
`R`. For every `x ∉ L(R)` and every malicious prover `P*`, the proof must satisfy
`Pr[⟨P*, V(x)⟩ = 1] ≤ ε(x)`. The Lean definition generalizes this to reductions. A verifier `V`
is sound for languages `L_in`, `L_out` with error `ε` if the following bound holds for every
`x ∉ L_in` and every prover `P*`.
```text
Pr[ V accepts with an output statement x' ∈ L_out ]  ≤  ε.
```
For a proof, `L_out` contains every output, and the event is just "V accepts". The legacy layer
states the reduction form as `Verifier.soundness` in `ArkLib/OracleReduction/Security/Basic.lean`.

## From the paper to the Lean definition

* **Languages.** `inputRelation : PromiseRelation StmtIn` is a promise relation, and
  `outputRelation : PromiseRelation.Family Ctx StmtOut` gives a promise relation for each context
  (`Relation/Basic.lean`). The predicates `inputRelation.language stmt` and
  `(outputRelation ctx).language t` assert that a witness exists for the corresponding statement.
* **Admissibility.** `inputRelation.admissible stmt` is a promise on the input, such as a degree
  bound. Admissible false statements are the NO instances of the promise problem. Coercing a
  `Relation` to a promise relation gives the trivial promise and recovers the paper's input
  condition.
* **The provers.** The adversary chooses the input statement. For an `AdversaryModel` `M`
  (`Security/Model.lean`), `M.Adv` is the type of adversaries, and `M.outcome adv` is the joint
  distribution of the chosen statement and the outcome. The classical model uses
  `AdversaryModel.ofFamily` to tag each prover strategy with its fixed input. The prover can use
  private state. The verifier-level definitions quantify over every prover output type.
* **The challenges.** The supplied oracle answers both ambient and challenge queries. The
  public-coin verifier can use `world.prod (.fresh _)` to sample independent uniform challenges.
* **The event.** For a pair `z` of the chosen statement and the outcome, the event requires
  `inputRelation.admissible z.1 ∧ ¬ inputRelation.language z.1` and
  `∃ t, verdict z.2 = some t ∧ (outputRelation (context z.2)).language t`. Rejection gives verdict
  `none`, and a failed run contributes no mass.
* **The bound.** `M.outcome adv event ≤ ε` bounds the event's outer measure. The event need not
  be measurable. The book allows `ε(x)` to depend on the input. Lean uses a single `ε` for every
  admissible false input.

`AdversaryModel.soundness` states the bound for any adversary model. `Verifier.soundness` and
`OracleVerifier.soundness` use the classical model. `soundnessUsing` and `soundnessWith` state
the same bound with another interpretation of oracle queries. `soundness_iff_soundnessUsing`
shows that the two forms agree for the classical interpretation.
`AdversaryModel.soundness_ofFamily_iff` recovers the per-statement bound for a family when
statement singletons are measurable. `Verifier.soundness_iff` and `OracleVerifier.soundness_iff`
recover the per-statement bound for their classical models.

The file ends with `validAcceptance`, the event "the verifier may accept this completed
transcript with a valid output". The round-by-round notions use it at the leaves.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

@[expose] public section

universe v v'

namespace Interactive
open PFunctor FreeM OracleComp Oracle
open scoped ENNReal

/-- Every adversary chooses a statement and produces an outcome. The probability that the
statement is admissible and false and the verdict accepts a true output is at most `ε`. -/
def AdversaryModel.soundness {StmtIn Outcome Context : Type} {StmtOut : Context → Type}
    [MeasurableSpace StmtIn] [MeasurableSpace Outcome]
    (M : AdversaryModel StmtIn Outcome) (inputRelation : PromiseRelation StmtIn) (outputRelation :
      PromiseRelation.Family Context StmtOut)
    (context : Outcome → Context) (verdict : (obs : Outcome) → Option (StmtOut (context obs)))
    (ε : ℝ≥0∞) : Prop :=
  ∀ adv, M.outcome adv {z | inputRelation.admissible z.1 ∧ ¬ inputRelation.language z.1 ∧
    ∃ t, verdict z.2 = some t ∧ (outputRelation (context z.2)).language t} ≤ ε

/-- Tagging a family gives the usual soundness bound for each admissible false statement. -/
theorem AdversaryModel.soundness_ofFamily_iff {StmtIn Outcome Context : Type} {StmtOut : Context →
    Type}
    [MeasurableSpace StmtIn] [MeasurableSingletonClass StmtIn] [MeasurableSpace Outcome]
    {Adv : StmtIn → Type*} {outcome : (stmt : StmtIn) → Adv stmt → MeasureTheory.Measure Outcome}
    {h : ∀ stmt adv, outcome stmt adv Set.univ ≤ 1} {inputRelation : PromiseRelation StmtIn}
    {outputRelation : PromiseRelation.Family Context StmtOut} {context : Outcome → Context}
    {verdict : (obs : Outcome) → Option (StmtOut (context obs))} {ε : ℝ≥0∞} :
    (AdversaryModel.ofFamily Adv outcome h).soundness inputRelation outputRelation context verdict
      ε ↔
      ∀ stmt, inputRelation.admissible stmt → ¬ inputRelation.language stmt → ∀ adv : Adv stmt,
        outcome stmt adv {obs | ∃ t, verdict obs = some t ∧
          (outputRelation (context obs)).language t} ≤ ε := by
  unfold AdversaryModel.soundness
  simp only [AdversaryModel.ofFamily, Sigma.forall, (measurableEmbedding_prodMk_left _).map_apply]
  constructor
  · intro hs stmt ha hf adv
    simpa [Set.preimage, ha, hf] using hs stmt adv
  · intro hs stmt adv
    by_cases ha : inputRelation.admissible stmt
    · by_cases hf : ¬ inputRelation.language stmt
      · simpa [Set.preimage, ha, hf] using hs stmt ha hf adv
      · simp [Set.preimage, hf]
    · simp [Set.preimage, ha]

/-- Soundness of a plain verifier, with the run interpreted by `run` in any monad `m` that has a
probability semantics.

For every prover output type `Out`, every admissible false `stmt` and every prover `path`, the run
`V.run stmt path` accepts with an output in the language with probability at most `ε`. A run that
fails in `m` adds no mass to this event. -/
def Verifier.soundnessUsing {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : Protocol}
    {StmtOut : Path protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (run : {α : Type} → OracleComp (ambient + challengeSpec plainRoles protocol) α → m α)
    (inputRelation : PromiseRelation StmtIn) (outputRelation : PromiseRelation.Family
      (Path protocol) StmtOut) (ε : ℝ≥0∞) : Prop :=
  ∀ (ProverOut : Transcript plainRoles protocol → Type) stmt,
    inputRelation.admissible stmt → ¬ inputRelation.language stmt →
    ∀ p : Prover plainRoles ambient protocol ProverOut,
      Pr{let obs ← run (V.run stmt p)}[
        ∃ t, obs.2.2 = some t ∧ (outputRelation (Transcript.path obs.1)).language t] ≤ ε

/-- `Verifier.soundnessUsing` with the run's oracle queries answered by `handler`. -/
abbrev Verifier.soundnessWith {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : Protocol}
    {StmtOut : Path protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (handler : QueryImpl (ambient + challengeSpec plainRoles protocol) m)
    (inputRelation : PromiseRelation StmtIn) (outputRelation : PromiseRelation.Family
      (Path protocol) StmtOut) (ε : ℝ≥0∞) : Prop :=
  V.soundnessUsing (simulateQ handler) inputRelation outputRelation ε

/-- At the completed transcript `tr`, the verifier's decision accepts with an output in
`langOut` with positive probability. `impl` answers the ambient queries in `m` and `run` maps
`m` into a monad with a probability semantics. -/
def Verifier.validAcceptanceUsing {m : Type → Type v} {n : Type → Type v'}
    [Monad m] [Monad n] [EvalDistSemantics n]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : Protocol}
    {StmtOut : Path protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut) (impl : QueryImpl ambient m)
    (run : {α : Type} → m α → n α) (langOut : (path : Path protocol) → StmtOut path → Prop)
    (stmt : StmtIn) (tr : Transcript plainRoles protocol) : Prop :=
  0 < Pr{let v ← run (simulateQ impl
      (V.decide stmt tr.path (toPlainView protocol tr)).run)}[
        ∃ t, v = some t ∧ langOut tr.path t]

/-- `Verifier.validAcceptanceUsing` when `impl` already lands in a monad with a probability
semantics. -/
def Verifier.validAcceptanceWith {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : Protocol}
    {StmtOut : Path protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut) (impl : QueryImpl ambient m)
    (langOut : (path : Path protocol) → StmtOut path → Prop)
    (stmt : StmtIn) (tr : Transcript plainRoles protocol) : Prop :=
  V.validAcceptanceUsing impl (fun x => x) langOut stmt tr

/-- `Verifier.soundnessUsing` for an oracle verifier. Two things change. The input is a pair
`(x, d)` of a statement and the data of the input oracles, so `inputRelation` is a promise relation
on `StmtIn × inputOracles.Data`. The output claim is the verifier's output statement together with
the data of its output oracles, read from the verifier's output map. An indexed family of input
oracles enters as `OracleBundle.ofIndexed A O`. -/
def OracleVerifier.soundnessUsing {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
    {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
    {outputOracles : Path protocol → OracleBundle}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (run : {α : Type} → OracleComp (ambient + challengeSpec oracleRoles protocol) α → m α)
    (inputRelation : PromiseRelation (StmtIn × inputOracles.Data))
    (outputRelation : PromiseRelation.Family (Path protocol) (OracleVerifier.Output StmtOut
      outputOracles))
    (ε : ℝ≥0∞) : Prop :=
  ∀ (ProverOut : Transcript oracleRoles protocol → Type) stmt,
    inputRelation.admissible stmt → ¬ inputRelation.language stmt →
    ∀ p : Prover oracleRoles ambient protocol ProverOut,
      Pr{let obs ← run (V.run stmt.1 stmt.2 p)}[
        ∃ t, obs.2.2 = some t ∧ (outputRelation (Transcript.path obs.1)).language t] ≤ ε

/-- `OracleVerifier.soundnessUsing` with the run's oracle queries answered by `handler`. -/
abbrev OracleVerifier.soundnessWith {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
    {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
    {outputOracles : Path protocol → OracleBundle}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (handler : QueryImpl (ambient + challengeSpec oracleRoles protocol) m)
    (inputRelation : PromiseRelation (StmtIn × inputOracles.Data))
    (outputRelation : PromiseRelation.Family (Path protocol) (OracleVerifier.Output StmtOut
      outputOracles))
    (ε : ℝ≥0∞) : Prop :=
  V.soundnessUsing (simulateQ handler) inputRelation outputRelation ε

/-- `Verifier.validAcceptanceUsing` for an oracle verifier. Its queries to the input oracles
and to the prover's oracle messages are answered from the input data `stmt.2` and the messages
in `tr`. The event judges the output statement together with its output oracle data. -/
def OracleVerifier.validAcceptanceUsing {m : Type → Type v} {n : Type → Type v'}
    [Monad m] [Monad n] [EvalDistSemantics n]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
    {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
    {outputOracles : Path protocol → OracleBundle}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
      (impl : QueryImpl ambient m)
    (run : {α : Type} → m α → n α)
    (langOut : (path : Path protocol) → OracleVerifier.Output StmtOut outputOracles path → Prop)
    (stmt : StmtIn × inputOracles.Data)
    (tr : Transcript oracleRoles protocol) : Prop :=
  let path := tr.path
  let view := toView protocol tr
  let pathData := (stmt.2, oracleMessages protocol tr)
  let handler : QueryImpl (ambient + (pathBundle inputOracles protocol path).spec) m :=
    QueryImpl.addLift impl
      ((pathBundle inputOracles protocol path).answer pathData)
  0 < Pr{let v ← run (simulateQ handler (V.decide stmt.1 path view).run)}[
    ∃ t, v = some t ∧ langOut path (t, (V.outputMap stmt.1 path view).f pathData)]

/-- `OracleVerifier.validAcceptanceUsing` when `impl` already lands in a monad with a
probability semantics. -/
def OracleVerifier.validAcceptanceWith {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
    {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
    {outputOracles : Path protocol → OracleBundle}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
      (impl : QueryImpl ambient m)
    (langOut : (path' : Path protocol) → OracleVerifier.Output StmtOut outputOracles path' → Prop)
    (stmt : StmtIn × inputOracles.Data)
    (tr : Transcript oracleRoles protocol) : Prop :=
  V.validAcceptanceUsing impl (fun x => x) langOut stmt tr

/-- Soundness of a plain verifier against every prover: `AdversaryModel.soundness` for the
classical model `V.classicalModel oracle`, for every prover output type `Out`.

The oracle answers world and challenge queries. Every prover can also draw uniform private
coins. The output language is judged at the shape path of the run. -/
abbrev Verifier.soundness {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol : Protocol} {StmtOut : Path protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputRelation : PromiseRelation StmtIn) (outputRelation : PromiseRelation.Family
      (Path protocol) StmtOut) (ε : ℝ≥0∞) : Prop :=
  ∀ ProverOut : Transcript plainRoles protocol → Type,
  letI : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut) := ⊤
  letI : MeasurableSpace StmtIn := ⊤
  (V.classicalModel (ProverOut := ProverOut) oracle).soundness inputRelation outputRelation
    (fun obs => Transcript.path obs.1) (fun obs => obs.2.2) ε

/-- Classical soundness bounds the outcome distribution separately for every admissible false
input. -/
theorem Verifier.soundness_iff {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol : Protocol} {StmtOut : Path protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputRelation : PromiseRelation StmtIn) (outputRelation : PromiseRelation.Family
      (Path protocol) StmtOut) (ε : ℝ≥0∞) :
    V.soundness oracle inputRelation outputRelation ε ↔
      ∀ (ProverOut : Transcript plainRoles protocol → Type),
        letI : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut) := ⊤
        ∀ stmt, inputRelation.admissible stmt → ¬ inputRelation.language stmt →
          ∀ p : Prover plainRoles (unifSpec + ambient) protocol ProverOut,
            𝒟[oracle.experiment (V.runWithCoins stmt p)]
              {obs | ∃ t, obs.2.2 = some t ∧ (outputRelation (Transcript.path obs.1)).language t} ≤
                ε := by
  unfold Verifier.soundness
  apply forall_congr'
  intro ProverOut
  let : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut) := ⊤
  let : MeasurableSpace StmtIn := ⊤
  exact AdversaryModel.soundness_ofFamily_iff

/-- Classical soundness is equivalent to `soundnessUsing` for the verifier lifted past the
private coin slot, when the interpretation reassociates the run's queries before evaluating
the classical experiment. -/
theorem Verifier.soundness_iff_soundnessUsing {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol : Protocol} {StmtOut : Path protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputRelation : PromiseRelation StmtIn) (outputRelation : PromiseRelation.Family
      (Path protocol) StmtOut) (ε : ℝ≥0∞) :
    V.soundness oracle inputRelation outputRelation ε ↔
      (V.liftWorld (ambient := unifSpec + ambient) inferInstance).soundnessUsing
        (fun program => oracle.experiment program.reassocRight)
        inputRelation outputRelation ε := by
  rw [Verifier.soundness_iff]
  unfold Verifier.soundnessUsing
  apply forall_congr'
  intro ProverOut
  let : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut) := ⊤
  simp only [prEvent_eq_evalDist_of_discrete, Verifier.runWithCoins_eq_reassocRight,
    Verifier.liftWorld_self, OracleComp.reassocRight]

/-- Classical soundness bounds each prover that uses only the world oracle. -/
theorem Verifier.soundnessUsing_of_soundness {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol : Protocol} {StmtOut : Path protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputRelation : PromiseRelation StmtIn) (outputRelation : PromiseRelation.Family
      (Path protocol) StmtOut) (ε : ℝ≥0∞)
    (h : V.soundness oracle inputRelation outputRelation ε) :
    V.soundnessUsing (fun program => oracle.experiment (liftComp program _)) inputRelation
      outputRelation ε := by
  intro ProverOut stmt hadm hfalse p
  let : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut) := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  have bound := (V.soundness_iff oracle inputRelation outputRelation ε).mp h ProverOut stmt hadm
    hfalse
    (p.simulate (QueryImpl.ofLift ambient (OracleComp (unifSpec + ambient))))
  rwa [V.runWithCoins_liftProver] at bound

/-- Soundness of an oracle verifier against every prover. The input is a pair `(x, d)` of a
statement and the data of the input oracles, and the output claim includes the data of the
output oracles. Otherwise it is `Verifier.soundness`. -/
abbrev OracleVerifier.soundness {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol : OracleProtocol} {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
    {outputOracles : Path protocol → OracleBundle}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (inputRelation : PromiseRelation (StmtIn × inputOracles.Data))
    (outputRelation : PromiseRelation.Family (Path protocol) (OracleVerifier.Output StmtOut
      outputOracles))
    (ε : ℝ≥0∞) : Prop :=
  ∀ ProverOut : Transcript oracleRoles protocol → Type,
  letI : MeasurableSpace (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
    outputOracles)) := ⊤
  letI : MeasurableSpace (StmtIn × inputOracles.Data) := ⊤
  (V.classicalModel (ProverOut := ProverOut) oracle).soundness inputRelation outputRelation
    (fun obs => Transcript.path obs.1) (fun obs => obs.2.2) ε

/-- Classical soundness bounds the outcome distribution separately for every admissible false
input. -/
theorem OracleVerifier.soundness_iff {ι : Type} {StmtIn : Type}
    {ambient : OracleSpec ι}
    {protocol : OracleProtocol} {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
    {outputOracles : Path protocol → OracleBundle}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (inputRelation : PromiseRelation (StmtIn × inputOracles.Data))
    (outputRelation : PromiseRelation.Family (Path protocol) (OracleVerifier.Output StmtOut
      outputOracles)) (ε : ℝ≥0∞) :
    V.soundness oracle inputRelation outputRelation ε ↔
      ∀ (ProverOut : Transcript oracleRoles protocol → Type),
        letI : MeasurableSpace (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output
          StmtOut outputOracles)) := ⊤
        ∀ stmt, inputRelation.admissible stmt → ¬ inputRelation.language stmt →
          ∀ p : Prover oracleRoles (unifSpec + ambient) protocol ProverOut,
            𝒟[oracle.experiment (V.runWithCoins stmt.1 stmt.2 p)]
              {obs | ∃ t, obs.2.2 = some t ∧ (outputRelation (Transcript.path obs.1)).language t} ≤
                ε := by
  unfold OracleVerifier.soundness
  apply forall_congr'
  intro ProverOut
  let : MeasurableSpace (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
    outputOracles)) := ⊤
  let : MeasurableSpace (StmtIn × inputOracles.Data) := ⊤
  exact AdversaryModel.soundness_ofFamily_iff

/-- Classical soundness is equivalent to `soundnessUsing` for the verifier lifted past the
private coin slot, when the interpretation reassociates the run's queries before evaluating
the classical experiment. -/
theorem OracleVerifier.soundness_iff_soundnessUsing {ι : Type} {StmtIn : Type}
    {ambient : OracleSpec ι}
    {protocol : OracleProtocol} {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
    {outputOracles : Path protocol → OracleBundle}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (inputRelation : PromiseRelation (StmtIn × inputOracles.Data))
    (outputRelation : PromiseRelation.Family (Path protocol) (OracleVerifier.Output StmtOut
      outputOracles)) (ε : ℝ≥0∞) :
    V.soundness oracle inputRelation outputRelation ε ↔
      (V.liftWorld (ambient := unifSpec + ambient) inferInstance).soundnessUsing
        (fun program => oracle.experiment program.reassocRight)
        inputRelation outputRelation ε := by
  rw [OracleVerifier.soundness_iff]
  unfold OracleVerifier.soundnessUsing
  apply forall_congr'
  intro ProverOut
  let : MeasurableSpace (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
    outputOracles)) := ⊤
  simp only [prEvent_eq_evalDist_of_discrete, OracleVerifier.runWithCoins_eq_reassocRight,
    OracleVerifier.liftWorld_self, OracleComp.reassocRight]

/-- Classical soundness bounds each prover that uses only the world oracle. -/
theorem OracleVerifier.soundnessUsing_of_soundness {ι : Type} {StmtIn : Type}
    {ambient : OracleSpec ι}
    {protocol : OracleProtocol} {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
    {outputOracles : Path protocol → OracleBundle}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (inputRelation : PromiseRelation (StmtIn × inputOracles.Data))
    (outputRelation : PromiseRelation.Family (Path protocol) (OracleVerifier.Output StmtOut
      outputOracles)) (ε : ℝ≥0∞)
    (h : V.soundness oracle inputRelation outputRelation ε) :
    V.soundnessUsing (fun program => oracle.experiment (liftComp program _)) inputRelation
      outputRelation ε := by
  intro ProverOut stmt hadm hfalse p
  let : MeasurableSpace (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
    outputOracles)) := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  have bound := (V.soundness_iff oracle inputRelation outputRelation ε).mp h ProverOut stmt hadm
    hfalse
    (p.simulate (QueryImpl.ofLift ambient (OracleComp (unifSpec + ambient))))
  rwa [V.runWithCoins_liftProver] at bound

/-! ### Valid acceptance at a completed transcript

Round-by-round soundness looks at a completed transcript and asks whether the verifier may
accept it with a valid output. `Verifier.validAcceptance` and `OracleVerifier.validAcceptance`
state this event when the ambient oracles keep a state of type `σ`. -/

open OracleSpec Interaction Interaction.TwoParty.Lens MeasureTheory

/-- The verifier may accept the completed transcript `tr` with an output satisfying `event`.

"May" means: for some ambient state, the decision accepts with such an output with positive
probability. The state is existential because the interaction before the decision may have left
the ambient oracles in any state. -/
def Verifier.validAcceptance {ι σ : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol :
    Protocol}
    {StmtOut : Path protocol → Type} (V : Verifier ambient protocol StmtIn StmtOut)
    (impl : QueryImpl ambient (StateT σ ProbComp)) (stmt : StmtIn) (tr : Transcript plainRoles
      protocol)
    (event : StmtOut tr.path → Prop) : Prop :=
  letI : MeasurableSpace (Option (StmtOut tr.path)) := ⊤
  ∃ state : σ, 0 < 𝒟[((simulateQ impl
    (V.decide stmt (Transcript.path tr) (toPlainView protocol tr)).run).run' state :
      ProbComp (Option (StmtOut tr.path)))] {v | ∃ t, v = some t ∧ event t}

/-- `validAcceptance` holds exactly when, from some ambient state, an accepting result with a
valid output lies in the support of the decision. -/
theorem Verifier.validAcceptance_iff_support {ι σ : Type} {StmtIn : Type}
    {ambient : OracleSpec ι} {protocol : Protocol} {StmtOut : Path protocol → Type} (V : Verifier
      ambient protocol StmtIn StmtOut)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (stmt : StmtIn) (tr : Transcript plainRoles protocol)
    (langOut : StmtOut tr.path → Prop) :
    V.validAcceptance impl stmt tr langOut ↔
      ∃ state t final, (some t, final) ∈ support
        ((simulateQ impl (V.decide stmt tr.path
          (toPlainView protocol tr)).run).run state) ∧ langOut t := by
  let : MeasurableSpace (Option (StmtOut tr.path)) := ⊤
  unfold Verifier.validAcceptance
  simp only [← prEvent_eq_evalDist _ _ measurable_from_top, prEvent_pos_iff,
    StateT.run'_eq, _root_.support_map, Set.mem_image]
  constructor
  · rintro ⟨state, v, ⟨⟨result, final⟩, hr, rfl⟩, t, rfl, ht⟩
    exact ⟨state, t, final, hr, ht⟩
  · rintro ⟨state, t, final, hr, ht⟩
    exact ⟨state, some t, ⟨(some t, final), hr, rfl⟩, t, rfl, ht⟩

/-- `validAcceptance` is `validAcceptanceUsing` run from some ambient state. -/
theorem Verifier.validAcceptance_iff_validAcceptanceUsing {ι σ : Type} {StmtIn : Type}
    {ambient : OracleSpec ι} {protocol : Protocol}
    {StmtOut : Path protocol → Type} (V : Verifier ambient protocol StmtIn StmtOut)
    (impl : QueryImpl ambient (StateT σ ProbComp)) (stmt : StmtIn) (tr : Transcript plainRoles
      protocol)
    (event : (path : Path protocol) → StmtOut path → Prop) :
    V.validAcceptance impl stmt tr (event tr.path) ↔
      ∃ state : σ, V.validAcceptanceUsing impl (fun x => x.run' state)
        event stmt tr := by
  unfold Verifier.validAcceptance Verifier.validAcceptanceUsing
  dsimp only
  let : MeasurableSpace (Option (StmtOut tr.path)) := ⊤
  exact exists_congr fun state => by rw [prEvent_eq_evalDist_of_discrete]

namespace OracleVerifier
variable {ι σ : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
  {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
  {outputOracles : Path protocol → OracleBundle}

/-- `Verifier.validAcceptance` for an oracle verifier. The decision's oracle queries are
answered from the input data `stmt.2` and the oracle messages in `tr`, and `event` judges the
output statement together with its output oracle data. -/
def validAcceptance (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (stmt : StmtIn × inputOracles.Data) (tr : Transcript oracleRoles protocol)
    (event : OracleVerifier.Output StmtOut outputOracles tr.path → Prop) : Prop :=
  let path := Transcript.path tr
  let view := toView protocol tr
  let pathData : (pathBundle inputOracles protocol path).Data := (stmt.2, oracleMessages protocol
    tr)
  letI : MeasurableSpace (Option (StmtOut path)) := ⊤
  let handler : QueryImpl (ambient + (pathBundle inputOracles protocol path).spec)
      (StateT σ ProbComp) := QueryImpl.addLift impl
        ((pathBundle inputOracles protocol path).answer pathData)
  ∃ state : σ, 0 < 𝒟[(simulateQ handler (V.decide stmt.1 path view).run).run' state]
      {v | ∃ t, v = some t ∧ event (t, (V.outputMap stmt.1 path view).f pathData)}

/-- `validAcceptance` holds exactly when, from some ambient state, an accepting result with a
valid output lies in the support of the decision. -/
theorem validAcceptance_iff_support (V : OracleVerifier ambient protocol StmtIn StmtOut
    inputOracles outputOracles)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (stmt : StmtIn × inputOracles.Data) (tr : Transcript oracleRoles protocol)
    (langOut : OracleVerifier.Output StmtOut outputOracles tr.path → Prop) :
    V.validAcceptance impl stmt tr langOut ↔
      ∃ state t final, (some t, final) ∈ support
        ((simulateQ impl (V.decideWith stmt.1 tr.path
          (toView protocol tr) (stmt.2, oracleMessages protocol tr))).run state) ∧
        langOut (t, (V.outputMap stmt.1 tr.path (toView protocol tr)).f
          (stmt.2, oracleMessages protocol tr)) := by
  let : MeasurableSpace (Option (StmtOut tr.path)) := ⊤
  simp only [validAcceptance, OracleVerifier.simulateQ_decideWith,
    ← prEvent_eq_evalDist _ _ measurable_from_top, prEvent_pos_iff,
    StateT.run'_eq, _root_.support_map, Set.mem_image]
  constructor
  · rintro ⟨state, v, ⟨⟨result, final⟩, hr, rfl⟩, t, rfl, ht⟩
    exact ⟨state, t, final, hr, ht⟩
  · rintro ⟨state, t, final, hr, ht⟩
    exact ⟨state, some t, ⟨(some t, final), hr, rfl⟩, t, rfl, ht⟩

/-- `validAcceptance` is `validAcceptanceUsing` run from some ambient state. -/
theorem validAcceptance_iff_validAcceptanceUsing
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (stmt : StmtIn × inputOracles.Data) (tr : Transcript oracleRoles protocol)
    (event : (path : Path protocol) → OracleVerifier.Output StmtOut outputOracles path → Prop) :
    V.validAcceptance impl stmt tr (event tr.path) ↔
      ∃ state : σ, V.validAcceptanceUsing impl (fun x => x.run' state)
        event stmt tr := by
  unfold validAcceptance validAcceptanceUsing
  dsimp only
  let : MeasurableSpace (Option (StmtOut tr.path)) := ⊤
  exact exists_congr fun state => by rw [prEvent_eq_evalDist_of_discrete]

end OracleVerifier

end Interactive
