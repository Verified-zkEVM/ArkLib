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

* **Languages.** Soundness reads only languages: `inputLanguage : Set StmtIn`, and
  `outputLanguage ctx : Set (StmtOut ctx)` for each context `ctx`. For a relation `R`, pass
  `R.language`, the statements with a witness (`Relation/Basic.lean`); for a family of output
  relations `R'`, pass `R'.language`.
* **The provers.** The adversary chooses the input statement. For an `AdversaryModel` `M`
  (`Security/Model.lean`), `M.Adv` is the type of adversaries, and `M.outcome adv` is the joint
  distribution of the chosen statement and the outcome. The classical model uses
  `AdversaryModel.ofFamily` to tag each prover strategy with its fixed input. The prover can use
  private state. The verifier-level definitions quantify over every prover output type.
* **The challenges.** The supplied oracle answers both ambient and challenge queries. The
  public-coin verifier can use `world.prod (.fresh _)` to sample independent uniform challenges.
* **The event.** For the chosen statement `stmt` and the outcome `obs`, the event is
  `stmt ∉ inputLanguage ∧ ∃ stmtOut, verdict obs = some stmtOut ∧ stmtOut ∈ outputLanguage _`.
  Rejection gives verdict `none`, and a failed run contributes no mass.
* **The bound.** `M.outcome adv event ≤ ε`. The statement and outcome spaces are discrete, so the
  event is measurable and its measure is the probability of the event. The book allows `ε(x)` to
  depend on the input. Lean uses a single `ε` for every false input.

`AdversaryModel.soundness` states the bound for any adversary model. `Verifier.soundness` and
`OracleVerifier.soundness` use the classical model. `soundnessUsing` and `soundnessWith` state
the same bound with another interpretation of oracle queries. `soundness_iff_soundnessUsing`
shows that the two forms agree for the classical interpretation.
`AdversaryModel.soundness_ofFamily_iff` recovers the per-statement bound for a family.
`Verifier.soundness_iff` and `OracleVerifier.soundness_iff`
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

/-- Every adversary chooses a statement `stmt` and produces an outcome `obs`. The probability
that `stmt ∉ inputLanguage` and the verdict accepts an output in `outputLanguage` is at most `ε`.
The statement and outcome spaces are discrete. The event is the product of a set of statements
and a set of outcomes, so it is measurable in the product space and its measure is its
probability. -/
def AdversaryModel.soundness {StmtIn Outcome Context : Type} {StmtOut : Context → Type}
    [MeasurableSpace StmtIn] [DiscreteMeasurableSpace StmtIn]
    [MeasurableSpace Outcome] [DiscreteMeasurableSpace Outcome]
    (M : AdversaryModel StmtIn Outcome) (inputLanguage : Set StmtIn)
    (outputLanguage : (ctx : Context) → Set (StmtOut ctx))
    (context : Outcome → Context) (verdict : (obs : Outcome) → Option (StmtOut (context obs)))
    (ε : ℝ≥0∞) : Prop :=
  ∀ adv, M.outcome adv {(stmt, obs) : StmtIn × Outcome | stmt ∉ inputLanguage ∧
    ∃ stmtOut, verdict obs = some stmtOut ∧ stmtOut ∈ outputLanguage (context obs)} ≤ ε

/-- Tagging a family gives the usual soundness bound for each statement outside the input
language. -/
theorem AdversaryModel.soundness_ofFamily_iff {StmtIn Outcome Context : Type} {StmtOut : Context →
    Type}
    [MeasurableSpace StmtIn] [DiscreteMeasurableSpace StmtIn]
    [MeasurableSpace Outcome] [DiscreteMeasurableSpace Outcome]
    {Adv : StmtIn → Type*} {outcome : (stmt : StmtIn) → Adv stmt → MeasureTheory.Measure Outcome}
    {h : ∀ stmt adv, outcome stmt adv Set.univ ≤ 1} {inputLanguage : Set StmtIn}
    {outputLanguage : (ctx : Context) → Set (StmtOut ctx)} {context : Outcome → Context}
    {verdict : (obs : Outcome) → Option (StmtOut (context obs))} {ε : ℝ≥0∞} :
    (AdversaryModel.ofFamily Adv outcome h).soundness inputLanguage outputLanguage context verdict
      ε ↔
      ∀ stmt ∉ inputLanguage, ∀ adv : Adv stmt,
        outcome stmt adv {obs | ∃ stmtOut, verdict obs = some stmtOut ∧
          stmtOut ∈ outputLanguage (context obs)} ≤ ε := by
  unfold AdversaryModel.soundness
  simp only [AdversaryModel.ofFamily, Sigma.forall, (measurableEmbedding_prodMk_left _).map_apply]
  constructor
  · intro hs stmt hf adv
    simpa [Set.preimage, hf] using hs stmt adv
  · intro hs stmt adv
    by_cases hf : stmt ∈ inputLanguage
    · simp [Set.preimage, hf]
    · simpa [Set.preimage, hf] using hs stmt hf adv

/-- Soundness of a plain verifier, with the run interpreted by `run` in any monad `m` that has a
probability semantics.

For every prover output type `ProverOut`, every `stmt ∉ inputLanguage` and every prover, the run
`V.run stmt prover` accepts with an output in `outputLanguage` with probability at most `ε`. A run
that fails in `m` adds no mass to this event. -/
def Verifier.soundnessUsing {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : Protocol}
    {StmtOut : Path protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (run : {α : Type} → OracleComp (ambient + challengeSpec plainRoles protocol) α → m α)
    (inputLanguage : Set StmtIn) (outputLanguage : (path : Path protocol) → Set (StmtOut path))
    (ε : ℝ≥0∞) : Prop :=
  ∀ (ProverOut : Generic.Transcript plainRoles protocol → Type), ∀ stmt ∉ inputLanguage,
    ∀ prover : Generic.Prover plainRoles ambient protocol ProverOut,
      Pr{let ⟨transcript, _, decision⟩ ← run (V.run stmt prover)}[
        ∃ stmtOut, decision = some stmtOut ∧ stmtOut ∈ outputLanguage transcript.path] ≤ ε

/-- `Verifier.soundnessUsing` with the run's oracle queries answered by `handler`. -/
abbrev Verifier.soundnessWith {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : Protocol}
    {StmtOut : Path protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (handler : QueryImpl (ambient + challengeSpec plainRoles protocol) m)
    (inputLanguage : Set StmtIn) (outputLanguage : (path : Path protocol) → Set (StmtOut path))
    (ε : ℝ≥0∞) : Prop :=
  V.soundnessUsing (simulateQ handler) inputLanguage outputLanguage ε

/-- At the completed transcript `tr`, the verifier's decision accepts with an output in
`outputLanguage` with positive probability. `impl` answers the ambient queries in `m` and `run`
maps `m` into a monad with a probability semantics. -/
def Verifier.validAcceptanceUsing {m : Type → Type v} {n : Type → Type v'}
    [Monad m] [Monad n] [EvalDistSemantics n]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : Protocol}
    {StmtOut : Path protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut) (impl : QueryImpl ambient m)
    (run : {α : Type} → m α → n α)
    (outputLanguage : (path : Path protocol) → Set (StmtOut path))
    (stmt : StmtIn) (tr : Generic.Transcript plainRoles protocol) : Prop :=
  0 < Pr{let decision ← run (simulateQ impl
      (V.decide stmt tr.path (toPlainView protocol tr)).run)}[
        ∃ stmtOut, decision = some stmtOut ∧ stmtOut ∈ outputLanguage tr.path]

/-- `Verifier.validAcceptanceUsing` when `impl` already lands in a monad with a probability
semantics. -/
def Verifier.validAcceptanceWith {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : Protocol}
    {StmtOut : Path protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut) (impl : QueryImpl ambient m)
    (outputLanguage : (path : Path protocol) → Set (StmtOut path))
    (stmt : StmtIn) (tr : Generic.Transcript plainRoles protocol) : Prop :=
  V.validAcceptanceUsing impl (fun x => x) outputLanguage stmt tr

/-- `Verifier.soundnessUsing` for an oracle verifier. Two things change. The input is a pair
`(stmt, data)` of a statement and the data of the input oracles, so `inputLanguage` is a set of
such pairs. The output claim is the verifier's output statement together with the data of its
output oracles, read from the verifier's output map. An indexed family of input oracles enters as
`OracleBundle.ofIndexed A O`. -/
def OracleVerifier.soundnessUsing {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
    {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
    {outputOracles : Path protocol → OracleBundle}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (run : {α : Type} → OracleComp (ambient + challengeSpec oracleRoles protocol) α → m α)
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : (path : Path protocol) → Set (OracleVerifier.Output StmtOut outputOracles
      path))
    (ε : ℝ≥0∞) : Prop :=
  ∀ (ProverOut : Generic.Transcript oracleRoles protocol → Type), ∀ stmt ∉ inputLanguage,
    ∀ prover : Generic.Prover oracleRoles ambient protocol ProverOut,
      Pr{let ⟨transcript, _, decision⟩ ← run (V.run stmt.1 stmt.2 prover)}[
        ∃ stmtOut, decision = some stmtOut ∧ stmtOut ∈ outputLanguage transcript.path] ≤ ε

/-- `OracleVerifier.soundnessUsing` with the run's oracle queries answered by `handler`. -/
abbrev OracleVerifier.soundnessWith {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
    {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
    {outputOracles : Path protocol → OracleBundle}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (handler : QueryImpl (ambient + challengeSpec oracleRoles protocol) m)
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : (path : Path protocol) → Set (OracleVerifier.Output StmtOut outputOracles
      path))
    (ε : ℝ≥0∞) : Prop :=
  V.soundnessUsing (simulateQ handler) inputLanguage outputLanguage ε

/-- `Verifier.validAcceptanceUsing` for an oracle verifier. Its queries to the input oracles
and to the prover's oracle messages are answered from the input data `stmt.2` and the messages
in `tr`. The event asks for the output statement together with its output oracle data to lie in
`outputLanguage`. -/
def OracleVerifier.validAcceptanceUsing {m : Type → Type v} {n : Type → Type v'}
    [Monad m] [Monad n] [EvalDistSemantics n]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
    {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
    {outputOracles : Path protocol → OracleBundle}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
      (impl : QueryImpl ambient m)
    (run : {α : Type} → m α → n α)
    (outputLanguage : (path : Path protocol) → Set (OracleVerifier.Output StmtOut outputOracles
      path))
    (stmt : StmtIn × inputOracles.Data)
    (tr : Generic.Transcript oracleRoles protocol) : Prop :=
  let path := tr.path
  let view := toView protocol tr
  let pathData := (stmt.2, oracleMessages protocol tr)
  let handler : QueryImpl (ambient + (pathBundle inputOracles protocol path).spec) m :=
    QueryImpl.addLift impl
      ((pathBundle inputOracles protocol path).answer pathData)
  0 < Pr{let decision ← run (simulateQ handler (V.decide stmt.1 path view).run)}[
    ∃ stmtOut, decision = some stmtOut ∧
      (stmtOut, (V.outputMap stmt.1 path view).f pathData) ∈ outputLanguage path]

/-- `OracleVerifier.validAcceptanceUsing` when `impl` already lands in a monad with a
probability semantics. -/
def OracleVerifier.validAcceptanceWith {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
    {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
    {outputOracles : Path protocol → OracleBundle}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
      (impl : QueryImpl ambient m)
    (outputLanguage : (path : Path protocol) → Set (OracleVerifier.Output StmtOut outputOracles
      path))
    (stmt : StmtIn × inputOracles.Data)
    (tr : Generic.Transcript oracleRoles protocol) : Prop :=
  V.validAcceptanceUsing impl (fun x => x) outputLanguage stmt tr

/-- Soundness of a plain verifier against every prover: `AdversaryModel.soundness` for the
classical model `V.classicalModel oracle`, for every prover output type `ProverOut`.

The oracle answers world and challenge queries. Every prover can also draw uniform private
coins. The output language is judged at the shape path of the run. -/
abbrev Verifier.soundness {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol : Protocol} {StmtOut : Path protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputLanguage : Set StmtIn) (outputLanguage : (path : Path protocol) → Set (StmtOut path))
    (ε : ℝ≥0∞) : Prop :=
  ∀ ProverOut : Generic.Transcript plainRoles protocol → Type,
  letI : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut) := ⊤
  letI : MeasurableSpace StmtIn := ⊤
  (V.classicalModel (ProverOut := ProverOut) oracle).soundness inputLanguage outputLanguage
    (fun obs => Generic.Transcript.path obs.1) (fun obs => obs.2.2) ε

/-- Classical soundness bounds the outcome distribution separately for every statement outside
the input language. -/
theorem Verifier.soundness_iff {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol : Protocol} {StmtOut : Path protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputLanguage : Set StmtIn) (outputLanguage : (path : Path protocol) → Set (StmtOut path))
    (ε : ℝ≥0∞) :
    V.soundness oracle inputLanguage outputLanguage ε ↔
      ∀ (ProverOut : Generic.Transcript plainRoles protocol → Type),
        letI : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut) := ⊤
        ∀ stmt ∉ inputLanguage,
          ∀ prover : Generic.Prover plainRoles (unifSpec + ambient) protocol ProverOut,
            𝒟[oracle.experiment (V.runWithCoins stmt prover)]
              {⟨transcript, _, decision⟩ : Outcome plainRoles protocol ProverOut StmtOut |
                ∃ stmtOut, decision = some stmtOut ∧ stmtOut ∈ outputLanguage transcript.path} ≤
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
    (inputLanguage : Set StmtIn) (outputLanguage : (path : Path protocol) → Set (StmtOut path))
    (ε : ℝ≥0∞) :
    V.soundness oracle inputLanguage outputLanguage ε ↔
      (V.liftWorld (ambient := unifSpec + ambient) inferInstance).soundnessUsing
        (fun program => oracle.experiment program.reassocRight)
        inputLanguage outputLanguage ε := by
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
    (inputLanguage : Set StmtIn) (outputLanguage : (path : Path protocol) → Set (StmtOut path))
    (ε : ℝ≥0∞)
    (h : V.soundness oracle inputLanguage outputLanguage ε) :
    V.soundnessUsing (fun program => oracle.experiment (liftComp program _)) inputLanguage
      outputLanguage ε := by
  intro ProverOut stmt hfalse p
  let : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut) := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  have bound := (V.soundness_iff oracle inputLanguage outputLanguage ε).mp h ProverOut stmt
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
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : (path : Path protocol) → Set (OracleVerifier.Output StmtOut outputOracles
      path))
    (ε : ℝ≥0∞) : Prop :=
  ∀ ProverOut : Generic.Transcript oracleRoles protocol → Type,
  letI : MeasurableSpace (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
    outputOracles)) := ⊤
  letI : MeasurableSpace (StmtIn × inputOracles.Data) := ⊤
  (V.classicalModel (ProverOut := ProverOut) oracle).soundness inputLanguage outputLanguage
    (fun obs => Generic.Transcript.path obs.1) (fun obs => obs.2.2) ε

/-- Classical soundness bounds the outcome distribution separately for every statement outside
the input language. -/
theorem OracleVerifier.soundness_iff {ι : Type} {StmtIn : Type}
    {ambient : OracleSpec ι}
    {protocol : OracleProtocol} {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
    {outputOracles : Path protocol → OracleBundle}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : (path : Path protocol) → Set (OracleVerifier.Output StmtOut outputOracles
      path)) (ε : ℝ≥0∞) :
    V.soundness oracle inputLanguage outputLanguage ε ↔
      ∀ (ProverOut : Generic.Transcript oracleRoles protocol → Type),
        letI : MeasurableSpace (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output
          StmtOut outputOracles)) := ⊤
        ∀ stmt ∉ inputLanguage,
          ∀ prover : Generic.Prover oracleRoles (unifSpec + ambient) protocol ProverOut,
            𝒟[oracle.experiment (V.runWithCoins stmt.1 stmt.2 prover)]
              {⟨transcript, _, decision⟩ : Outcome oracleRoles protocol ProverOut
                  (OracleVerifier.Output StmtOut outputOracles) |
                ∃ stmtOut, decision = some stmtOut ∧ stmtOut ∈ outputLanguage transcript.path} ≤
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
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : (path : Path protocol) → Set (OracleVerifier.Output StmtOut outputOracles
      path)) (ε : ℝ≥0∞) :
    V.soundness oracle inputLanguage outputLanguage ε ↔
      (V.liftWorld (ambient := unifSpec + ambient) inferInstance).soundnessUsing
        (fun program => oracle.experiment program.reassocRight)
        inputLanguage outputLanguage ε := by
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
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : (path : Path protocol) → Set (OracleVerifier.Output StmtOut outputOracles
      path)) (ε : ℝ≥0∞)
    (h : V.soundness oracle inputLanguage outputLanguage ε) :
    V.soundnessUsing (fun program => oracle.experiment (liftComp program _)) inputLanguage
      outputLanguage ε := by
  intro ProverOut stmt hfalse p
  let : MeasurableSpace (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
    outputOracles)) := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  have bound := (V.soundness_iff oracle inputLanguage outputLanguage ε).mp h ProverOut stmt
    hfalse
    (p.simulate (QueryImpl.ofLift ambient (OracleComp (unifSpec + ambient))))
  rwa [V.runWithCoins_liftProver] at bound

/-! ### Valid acceptance at a completed transcript

Round-by-round soundness looks at a completed transcript and asks whether the verifier may
accept it with a valid output. `Verifier.validAcceptance` and `OracleVerifier.validAcceptance`
state this event when the ambient oracles keep a state of type `σ`. -/

open OracleSpec Interaction Interaction.TwoParty.Lens MeasureTheory

/-- The verifier may accept the completed transcript `tr` with an output in `outputLanguage`.

"May" means: for some ambient state, the decision accepts with such an output with positive
probability. The state is existential because the interaction before the decision may have left
the ambient oracles in any state. -/
def Verifier.validAcceptance {ι σ : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol :
    Protocol}
    {StmtOut : Path protocol → Type} (V : Verifier ambient protocol StmtIn StmtOut)
    (impl : QueryImpl ambient (StateT σ ProbComp)) (stmt : StmtIn) (tr : Generic.Transcript
      plainRoles
      protocol)
    (outputLanguage : Set (StmtOut tr.path)) : Prop :=
  letI : MeasurableSpace (Option (StmtOut tr.path)) := ⊤
  ∃ state : σ, 0 < 𝒟[((simulateQ impl
    (V.decide stmt (Generic.Transcript.path tr) (toPlainView protocol tr)).run).run' state :
      ProbComp (Option (StmtOut tr.path)))]
        {decision | ∃ stmtOut, decision = some stmtOut ∧ stmtOut ∈ outputLanguage}

/-- `validAcceptance` holds exactly when, from some ambient state, an accepting result with a
valid output lies in the support of the decision. -/
theorem Verifier.validAcceptance_iff_support {ι σ : Type} {StmtIn : Type}
    {ambient : OracleSpec ι} {protocol : Protocol} {StmtOut : Path protocol → Type} (V : Verifier
      ambient protocol StmtIn StmtOut)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (stmt : StmtIn) (tr : Generic.Transcript plainRoles protocol)
    (outputLanguage : Set (StmtOut tr.path)) :
    V.validAcceptance impl stmt tr outputLanguage ↔
      ∃ state stmtOut final, (some stmtOut, final) ∈ support
        ((simulateQ impl (V.decide stmt tr.path
          (toPlainView protocol tr)).run).run state) ∧ stmtOut ∈ outputLanguage := by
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
    (impl : QueryImpl ambient (StateT σ ProbComp)) (stmt : StmtIn) (tr : Generic.Transcript
      plainRoles
      protocol)
    (outputLanguage : (path : Path protocol) → Set (StmtOut path)) :
    V.validAcceptance impl stmt tr (outputLanguage tr.path) ↔
      ∃ state : σ, V.validAcceptanceUsing impl (fun x => x.run' state)
        outputLanguage stmt tr := by
  unfold Verifier.validAcceptance Verifier.validAcceptanceUsing
  dsimp only
  let : MeasurableSpace (Option (StmtOut tr.path)) := ⊤
  exact exists_congr fun state => by rw [prEvent_eq_evalDist_of_discrete]

namespace OracleVerifier
variable {ι σ : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
  {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
  {outputOracles : Path protocol → OracleBundle}

/-- `Verifier.validAcceptance` for an oracle verifier. The decision's oracle queries are
answered from the input data `stmt.2` and the oracle messages in `tr`. The output statement
together with its output oracle data must lie in `outputLanguage`. -/
def validAcceptance (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (stmt : StmtIn × inputOracles.Data) (tr : Generic.Transcript oracleRoles protocol)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles tr.path)) : Prop :=
  let path := Generic.Transcript.path tr
  let view := toView protocol tr
  let pathData : (pathBundle inputOracles protocol path).Data := (stmt.2, oracleMessages protocol
    tr)
  letI : MeasurableSpace (Option (StmtOut path)) := ⊤
  let handler : QueryImpl (ambient + (pathBundle inputOracles protocol path).spec)
      (StateT σ ProbComp) := QueryImpl.addLift impl
        ((pathBundle inputOracles protocol path).answer pathData)
  ∃ state : σ, 0 < 𝒟[(simulateQ handler (V.decide stmt.1 path view).run).run' state]
      {decision | ∃ stmtOut, decision = some stmtOut ∧
        (stmtOut, (V.outputMap stmt.1 path view).f pathData) ∈ outputLanguage}

/-- `validAcceptance` holds exactly when, from some ambient state, an accepting result with a
valid output lies in the support of the decision. -/
theorem validAcceptance_iff_support (V : OracleVerifier ambient protocol StmtIn StmtOut
    inputOracles outputOracles)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (stmt : StmtIn × inputOracles.Data) (tr : Generic.Transcript oracleRoles protocol)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles tr.path)) :
    V.validAcceptance impl stmt tr outputLanguage ↔
      ∃ state stmtOut final, (some stmtOut, final) ∈ support
        ((simulateQ impl (V.decideWith stmt.1 tr.path
          (toView protocol tr) (stmt.2, oracleMessages protocol tr))).run state) ∧
        (stmtOut, (V.outputMap stmt.1 tr.path (toView protocol tr)).f
          (stmt.2, oracleMessages protocol tr)) ∈ outputLanguage := by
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
    (stmt : StmtIn × inputOracles.Data) (tr : Generic.Transcript oracleRoles protocol)
    (outputLanguage : (path : Path protocol) →
      Set (OracleVerifier.Output StmtOut outputOracles path)) :
    V.validAcceptance impl stmt tr (outputLanguage tr.path) ↔
      ∃ state : σ, V.validAcceptanceUsing impl (fun x => x.run' state)
        outputLanguage stmt tr := by
  unfold validAcceptance validAcceptanceUsing
  dsimp only
  let : MeasurableSpace (Option (StmtOut tr.path)) := ⊤
  exact exists_congr fun state => by rw [prEvent_eq_evalDist_of_discrete]

end OracleVerifier

end Interactive
