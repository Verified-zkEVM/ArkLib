/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.ToPlain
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
  `outputLanguage : Set StmtOut`. For a relation `R`, pass `R.language`, the statements with a
  witness (`Relation/Basic.lean`).
* **The provers.** The adversary chooses the input statement. For an `AdversaryModel` `M`
  (`Security/Model.lean`), `M.Adv` is the type of adversaries, and `M.outcome adv` is the joint
  distribution of the chosen statement and the outcome. The classical model uses
  `AdversaryModel.ofFamily` to tag each prover strategy with its fixed input. The prover can use
  private state. The verifier-level definitions quantify over every prover output type.
* **The challenges.** The supplied oracle answers both ambient and challenge queries. The
  public-coin verifier can use `world.prod (.fresh _)` to sample independent uniform challenges.
* **The event.** For the chosen statement `stmt` and the outcome `obs`, the event is
  `stmt ∉ inputLanguage ∧ ∃ stmtOut, verdict obs = some stmtOut ∧ stmtOut ∈ outputLanguage`.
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

The last section states each oracle notion as the plain notion of `V.toPlain`
(`Oracle/ToPlain.lean`). `OracleVerifier.soundness_iff_toPlain` and
`OracleVerifier.validAcceptance_iff_toPlain` hold as stated. The forms with a handler or an
interpretation, `soundnessWith_iff_toPlain`, `soundnessUsing_iff_toPlain`,
`validAcceptanceWith_iff_toPlain` and `validAcceptanceUsing_iff_toPlain`, assume lawful monads,
and the interpretation forms also assume that the interpretation commutes with `map`.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

@[expose] public section

universe v v'

namespace Interactive
open PFunctor FreeM OracleComp
open scoped ENNReal

/-- Every adversary chooses a statement `stmt` and produces an outcome `obs`. The probability
that `stmt ∉ inputLanguage` and the verdict accepts an output in `outputLanguage` is at most `ε`.
The statement and outcome spaces are discrete. The event is the product of a set of statements
and a set of outcomes, so it is measurable in the product space and its measure is its
probability. -/
def AdversaryModel.soundness {StmtIn Outcome StmtOut : Type}
    [MeasurableSpace StmtIn] [DiscreteMeasurableSpace StmtIn]
    [MeasurableSpace Outcome] [DiscreteMeasurableSpace Outcome]
    (M : AdversaryModel StmtIn Outcome) (inputLanguage : Set StmtIn)
    (outputLanguage : Set StmtOut) (verdict : Outcome → Option StmtOut) (ε : ℝ≥0∞) : Prop :=
  ∀ adv, M.outcome adv {(stmt, obs) : StmtIn × Outcome | stmt ∉ inputLanguage ∧
    ∃ stmtOut, verdict obs = some stmtOut ∧ stmtOut ∈ outputLanguage} ≤ ε

/-- Tagging a family gives the usual soundness bound for each statement outside the input
language. -/
theorem AdversaryModel.soundness_ofFamily_iff {StmtIn Outcome StmtOut : Type}
    [MeasurableSpace StmtIn] [DiscreteMeasurableSpace StmtIn]
    [MeasurableSpace Outcome] [DiscreteMeasurableSpace Outcome]
    {Adv : StmtIn → Type*} {outcome : (stmt : StmtIn) → Adv stmt → MeasureTheory.Measure Outcome}
    {h : ∀ stmt adv, outcome stmt adv Set.univ ≤ 1} {inputLanguage : Set StmtIn}
    {outputLanguage : Set StmtOut} {verdict : Outcome → Option StmtOut} {ε : ℝ≥0∞} :
    (AdversaryModel.ofFamily Adv outcome h).soundness inputLanguage outputLanguage verdict ε ↔
      ∀ stmt ∉ inputLanguage, ∀ adv : Adv stmt,
        outcome stmt adv {obs | ∃ stmtOut, verdict obs = some stmtOut ∧
          stmtOut ∈ outputLanguage} ≤ ε := by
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
    {StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (run : {α : Type} → OracleComp (ambient + challengeSpec plainRoles protocol) α → m α)
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (ε : ℝ≥0∞) : Prop :=
  ∀ (ProverOut : Transcript protocol → Type), ∀ stmt ∉ inputLanguage,
    ∀ prover : ProverStrategy ambient protocol ProverOut,
      Pr{let ⟨_, _, decision⟩ ← run (V.run stmt prover)}[
        ∃ stmtOut, decision = some stmtOut ∧ stmtOut ∈ outputLanguage] ≤ ε

/-- `Verifier.soundnessUsing` with the run's oracle queries answered by `handler`. -/
abbrev Verifier.soundnessWith {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : Protocol}
    {StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (handler : QueryImpl (ambient + challengeSpec plainRoles protocol) m)
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (ε : ℝ≥0∞) : Prop :=
  V.soundnessUsing (simulateQ handler) inputLanguage outputLanguage ε

/-- At the completed transcript `tr`, the verifier's decision accepts with an output in
`outputLanguage` with positive probability. `impl` answers the ambient queries in `m` and `run`
maps `m` into a monad with a probability semantics. -/
def Verifier.validAcceptanceUsing {m : Type → Type v} {n : Type → Type v'}
    [Monad m] [Monad n] [EvalDistSemantics n]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : Protocol}
    {StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut) (impl : QueryImpl ambient m)
    (run : {α : Type} → m α → n α)
    (outputLanguage : Set StmtOut)
    (stmt : StmtIn) (tr : Transcript protocol) : Prop :=
  0 < Pr{let decision ← run (simulateQ impl
      (V.verify stmt tr).run)}[
        ∃ stmtOut, decision = some stmtOut ∧ stmtOut ∈ outputLanguage]

/-- `Verifier.validAcceptanceUsing` when `impl` already lands in a monad with a probability
semantics. -/
def Verifier.validAcceptanceWith {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : Protocol}
    {StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut) (impl : QueryImpl ambient m)
    (outputLanguage : Set StmtOut)
    (stmt : StmtIn) (tr : Transcript protocol) : Prop :=
  V.validAcceptanceUsing impl (fun x => x) outputLanguage stmt tr

/-- `Verifier.soundnessUsing` for an oracle verifier. Two things change. The input is a pair
`(stmt, data)` of a statement and the data of the input oracles, so `inputLanguage` is a set of
such pairs. The output claim is the verifier's output statement together with the data of its
output oracles, read from the verifier's output map. An indexed family of input oracles enters as
`OracleBundle.ofIndexed A O`. -/
def OracleVerifier.soundnessUsing {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
    {StmtOut : Type} {inputOracles : OracleBundle}
    {outputOracles : OracleBundle}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (run : {α : Type} → OracleComp (ambient + challengeSpec oracleRoles protocol) α → m α)
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (ε : ℝ≥0∞) : Prop :=
  ∀ (ProverOut : OracleTranscript protocol → Type), ∀ stmt ∉ inputLanguage,
    ∀ prover : OracleProverStrategy ambient protocol ProverOut,
      Pr{let ⟨_, _, decision⟩ ← run (V.run stmt.1 stmt.2 prover)}[
        ∃ stmtOut, decision = some stmtOut ∧ stmtOut ∈ outputLanguage] ≤ ε

/-- `OracleVerifier.soundnessUsing` with the run's oracle queries answered by `handler`. -/
abbrev OracleVerifier.soundnessWith {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
    {StmtOut : Type} {inputOracles : OracleBundle}
    {outputOracles : OracleBundle}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (handler : QueryImpl (ambient + challengeSpec oracleRoles protocol) m)
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (ε : ℝ≥0∞) : Prop :=
  V.soundnessUsing (simulateQ handler) inputLanguage outputLanguage ε

/-- `Verifier.validAcceptanceUsing` for an oracle verifier. Its queries to the input oracles
and to the prover's oracle messages are answered from the input data `stmt.2` and the messages
in `tr`. The event asks for the output statement together with its output oracle data to lie in
`outputLanguage`. -/
def OracleVerifier.validAcceptanceUsing {m : Type → Type v} {n : Type → Type v'}
    [Monad m] [Monad n] [EvalDistSemantics n]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
    {StmtOut : Type} {inputOracles : OracleBundle}
    {outputOracles : OracleBundle}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
      (impl : QueryImpl ambient m)
    (run : {α : Type} → m α → n α)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (stmt : StmtIn × inputOracles.Data)
    (tr : OracleTranscript protocol) : Prop :=
  let view := toView protocol tr
  let pathData := (stmt.2, viewMessages protocol tr)
  let handler : QueryImpl (ambient + (pathBundle inputOracles protocol view.path).spec) m :=
    QueryImpl.addLift impl
      ((pathBundle inputOracles protocol view.path).answer pathData)
  0 < Pr{let decision ← run (simulateQ handler (V.verify stmt.1 view).run)}[
    ∃ stmtOut, decision = some stmtOut ∧
      (stmtOut, (V.outputMap stmt.1 view).f pathData) ∈ outputLanguage]

/-- `OracleVerifier.validAcceptanceUsing` when `impl` already lands in a monad with a
probability semantics. -/
def OracleVerifier.validAcceptanceWith {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
    {StmtOut : Type} {inputOracles : OracleBundle}
    {outputOracles : OracleBundle}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
      (impl : QueryImpl ambient m)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (stmt : StmtIn × inputOracles.Data)
    (tr : OracleTranscript protocol) : Prop :=
  V.validAcceptanceUsing impl (fun x => x) outputLanguage stmt tr

/-- Soundness of a plain verifier against every prover: `AdversaryModel.soundness` for the
classical model `V.classicalModel oracle`, for every prover output type `ProverOut`.

The oracle answers world and challenge queries. Every prover can also draw uniform private
coins. -/
abbrev Verifier.soundness {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol : Protocol} {StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (ε : ℝ≥0∞) : Prop :=
  ∀ ProverOut : Transcript protocol → Type,
  letI : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut) := ⊤
  letI : MeasurableSpace StmtIn := ⊤
  (V.classicalModel (ProverOut := ProverOut) oracle).soundness inputLanguage outputLanguage
    (fun obs => obs.2.2) ε

/-- Classical soundness bounds the outcome distribution separately for every statement outside
the input language. -/
theorem Verifier.soundness_iff {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol : Protocol} {StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (ε : ℝ≥0∞) :
    V.soundness oracle inputLanguage outputLanguage ε ↔
      ∀ (ProverOut : Transcript protocol → Type),
        letI : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut) := ⊤
        ∀ stmt ∉ inputLanguage,
          ∀ prover : ProverStrategy (unifSpec + ambient) protocol ProverOut,
            𝒟[oracle.experiment (V.runWithCoins stmt prover)]
              {⟨_, _, decision⟩ : Outcome plainRoles protocol ProverOut StmtOut |
                ∃ stmtOut, decision = some stmtOut ∧ stmtOut ∈ outputLanguage} ≤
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
    {protocol : Protocol} {StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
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
    {protocol : Protocol} {StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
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
    {protocol : OracleProtocol} {StmtOut : Type} {inputOracles : OracleBundle}
    {outputOracles : OracleBundle}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (ε : ℝ≥0∞) : Prop :=
  ∀ ProverOut : OracleTranscript protocol → Type,
  letI : MeasurableSpace (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
    outputOracles)) := ⊤
  letI : MeasurableSpace (StmtIn × inputOracles.Data) := ⊤
  (V.classicalModel (ProverOut := ProverOut) oracle).soundness inputLanguage outputLanguage
    (fun obs => obs.2.2) ε

/-- Classical soundness bounds the outcome distribution separately for every statement outside
the input language. -/
theorem OracleVerifier.soundness_iff {ι : Type} {StmtIn : Type}
    {ambient : OracleSpec ι}
    {protocol : OracleProtocol} {StmtOut : Type} {inputOracles : OracleBundle}
    {outputOracles : OracleBundle}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) (ε : ℝ≥0∞) :
    V.soundness oracle inputLanguage outputLanguage ε ↔
      ∀ (ProverOut : OracleTranscript protocol → Type),
        letI : MeasurableSpace (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output
          StmtOut outputOracles)) := ⊤
        ∀ stmt ∉ inputLanguage,
          ∀ prover : OracleProverStrategy (unifSpec + ambient) protocol ProverOut,
            𝒟[oracle.experiment (V.runWithCoins stmt.1 stmt.2 prover)]
              {⟨_, _, decision⟩ : Outcome oracleRoles protocol ProverOut
                  (OracleVerifier.Output StmtOut outputOracles) |
                ∃ stmtOut, decision = some stmtOut ∧ stmtOut ∈ outputLanguage} ≤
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
    {protocol : OracleProtocol} {StmtOut : Type} {inputOracles : OracleBundle}
    {outputOracles : OracleBundle}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) (ε : ℝ≥0∞) :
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
    {protocol : OracleProtocol} {StmtOut : Type} {inputOracles : OracleBundle}
    {outputOracles : OracleBundle}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) (ε : ℝ≥0∞)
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
    {StmtOut : Type} (V : Verifier ambient protocol StmtIn StmtOut)
    (impl : QueryImpl ambient (StateT σ ProbComp)) (stmt : StmtIn) (tr : Transcript
      protocol)
    (outputLanguage : Set StmtOut) : Prop :=
  letI : MeasurableSpace (Option StmtOut) := ⊤
  ∃ state : σ, 0 < 𝒟[((simulateQ impl
    (V.verify stmt tr).run).run' state :
      ProbComp (Option StmtOut))]
        {decision | ∃ stmtOut, decision = some stmtOut ∧ stmtOut ∈ outputLanguage}

/-- `validAcceptance` holds exactly when, from some ambient state, an accepting result with a
valid output lies in the support of the decision. -/
theorem Verifier.validAcceptance_iff_support {ι σ : Type} {StmtIn : Type}
    {ambient : OracleSpec ι} {protocol : Protocol} {StmtOut : Type} (V : Verifier
      ambient protocol StmtIn StmtOut)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (stmt : StmtIn) (tr : Transcript protocol)
    (outputLanguage : Set StmtOut) :
    V.validAcceptance impl stmt tr outputLanguage ↔
      ∃ state stmtOut final, (some stmtOut, final) ∈ support
        ((simulateQ impl (V.verify stmt tr).run).run state) ∧ stmtOut ∈ outputLanguage := by
  let : MeasurableSpace (Option StmtOut) := ⊤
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
    {StmtOut : Type} (V : Verifier ambient protocol StmtIn StmtOut)
    (impl : QueryImpl ambient (StateT σ ProbComp)) (stmt : StmtIn) (tr : Transcript
      protocol)
    (outputLanguage : Set StmtOut) :
    V.validAcceptance impl stmt tr outputLanguage ↔
      ∃ state : σ, V.validAcceptanceUsing impl (fun x => x.run' state)
        outputLanguage stmt tr := by
  unfold Verifier.validAcceptance Verifier.validAcceptanceUsing
  dsimp only
  let : MeasurableSpace (Option StmtOut) := ⊤
  exact exists_congr fun state => by rw [prEvent_eq_evalDist_of_discrete]

namespace OracleVerifier
variable {ι σ : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
  {StmtOut : Type} {inputOracles : OracleBundle}
  {outputOracles : OracleBundle}

/-- `Verifier.validAcceptance` for an oracle verifier. The decision's oracle queries are
answered from the input data `stmt.2` and the oracle messages in `tr`. The output statement
together with its output oracle data must lie in `outputLanguage`. -/
def validAcceptance (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) : Prop :=
  let view := toView protocol tr
  let pathData : (pathBundle inputOracles protocol view.path).Data := (stmt.2, viewMessages protocol
    tr)
  letI : MeasurableSpace (Option StmtOut) := ⊤
  let handler : QueryImpl (ambient + (pathBundle inputOracles protocol view.path).spec)
      (StateT σ ProbComp) := QueryImpl.addLift impl
        ((pathBundle inputOracles protocol view.path).answer pathData)
  ∃ state : σ, 0 < 𝒟[(simulateQ handler (V.verify stmt.1 view).run).run' state]
      {decision | ∃ stmtOut, decision = some stmtOut ∧
        (stmtOut, (V.outputMap stmt.1 view).f pathData) ∈ outputLanguage}

/-- `validAcceptance` holds exactly when, from some ambient state, an accepting result with a
valid output lies in the support of the decision. -/
theorem validAcceptance_iff_support (V : OracleVerifier ambient protocol StmtIn StmtOut
    inputOracles outputOracles)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) :
    V.validAcceptance impl stmt tr outputLanguage ↔
      ∃ state stmtOut final, (some stmtOut, final) ∈ support
        ((simulateQ impl (V.verifyWith stmt.1 (toView protocol tr)
          (stmt.2, viewMessages protocol tr))).run state) ∧
        (stmtOut, (V.outputMap stmt.1 (toView protocol tr)).f
          (stmt.2, viewMessages protocol tr)) ∈ outputLanguage := by
  let : MeasurableSpace (Option StmtOut) := ⊤
  simp only [validAcceptance, OracleVerifier.simulateQ_verifyWith,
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
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) :
    V.validAcceptance impl stmt tr outputLanguage ↔
      ∃ state : σ, V.validAcceptanceUsing impl (fun x => x.run' state)
        outputLanguage stmt tr := by
  unfold validAcceptance validAcceptanceUsing
  dsimp only
  let : MeasurableSpace (Option StmtOut) := ⊤
  exact exists_congr fun state => by rw [prEvent_eq_evalDist_of_discrete]

/-! ### The oracle notions as plain notions of `V.toPlain` -/

/-- Valid acceptance of an oracle verifier at a full transcript is valid acceptance of its plain
verifier at the same transcript. -/
theorem validAcceptance_iff_toPlain
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) :
    V.validAcceptance impl stmt tr outputLanguage ↔
      V.toPlain.validAcceptance impl stmt (protocol.toPlainTranscript tr) outputLanguage := by
  rw [validAcceptance_iff_support, Verifier.validAcceptance_iff_support]
  simp only [toPlain_verify]
  rw [OracleProtocol.ofPlainTranscript_toPlainTranscript]
  simp only [decisionOn, simulateQ_map, StateT.run_map, _root_.support_map, Set.mem_image]
  constructor
  · rintro ⟨state, t, final, ht, hL⟩
    exact ⟨state, _, final, ⟨(some t, final), ht, rfl⟩, hL⟩
  · rintro ⟨state, out, final, ⟨⟨verdict, final'⟩, hv, heq⟩, hL⟩
    cases verdict with
    | none => simp at heq
    | some t =>
      simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨state, t, final', hv, hL⟩

/-- `validAcceptanceWith` of an oracle verifier at a full transcript is `validAcceptanceWith` of
its plain verifier at the same transcript, for a lawful monad. -/
theorem validAcceptanceWith_iff_toPlain {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m]
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (impl : QueryImpl ambient m)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol) :
    V.validAcceptanceWith impl outputLanguage stmt tr ↔
      V.toPlain.validAcceptanceWith impl outputLanguage stmt (protocol.toPlainTranscript tr) := by
  unfold validAcceptanceWith validAcceptanceUsing Verifier.validAcceptanceWith
    Verifier.validAcceptanceUsing
  simp only [toPlain_verify]
  rw [OracleProtocol.ofPlainTranscript_toPlainTranscript]
  simp only [decisionOn, simulateQ_map, simulateQ_verifyWith, Functor.map_map]
  refine Iff.of_eq (congrArg (fun event => 0 < prEvent (event <$> _))
    (funext fun decision => ?_))
  cases decision <;> simp

/-- `validAcceptanceUsing` of an oracle verifier at a full transcript is `validAcceptanceUsing`
of its plain verifier at the same transcript, when the monads are lawful and `run` commutes with
`map`. -/
theorem validAcceptanceUsing_iff_toPlain {m : Type → Type v} {n : Type → Type v'}
    [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n] [EvalDistSemantics n]
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (impl : QueryImpl ambient m) (run : {α : Type} → m α → n α)
    (run_map : ∀ {α β : Type} (f : α → β) (program : m α), run (f <$> program) = f <$> run program)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol) :
    V.validAcceptanceUsing impl run outputLanguage stmt tr ↔
      V.toPlain.validAcceptanceUsing impl run outputLanguage stmt
        (protocol.toPlainTranscript tr) := by
  unfold validAcceptanceUsing Verifier.validAcceptanceUsing
  simp only [toPlain_verify]
  rw [OracleProtocol.ofPlainTranscript_toPlainTranscript]
  simp only [decisionOn, simulateQ_map, simulateQ_verifyWith, run_map, Functor.map_map]
  refine Iff.of_eq (congrArg (fun event => 0 < prEvent (event <$> _))
    (funext fun decision => ?_))
  cases decision <;> simp

/-- Soundness of an oracle verifier with the run's queries answered by `handler` is soundness of
its plain verifier with the queries answered by `protocol.plainHandler handler`, which draws the
challenge at each plain node from `handler` at the erased node. The monad must be lawful. -/
theorem soundnessWith_iff_toPlain {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m]
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (handler : QueryImpl (ambient + challengeSpec oracleRoles protocol) m)
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) (ε : ℝ≥0∞) :
    V.soundnessWith handler inputLanguage outputLanguage ε ↔
      V.toPlain.soundnessWith (protocol.plainHandler handler) inputLanguage outputLanguage ε := by
  unfold OracleVerifier.soundnessWith OracleVerifier.soundnessUsing Verifier.soundnessWith
    Verifier.soundnessUsing
  constructor
  · intro h ProverOut stmt hstmt prover
    obtain ⟨statement, data⟩ := stmt
    refine le_of_eq_of_le ?_ (h (fun tr => ProverOut (protocol.toPlainTranscript tr))
      (statement, data) hstmt (protocol.focalOfPlain prover))
    dsimp only
    rw [← OracleProtocol.simulateQ_routeChallenges, ← V.map_run_focalOfPlain statement data prover,
      simulateQ_map, Functor.map_map]
  · intro h ProverOut stmt hstmt prover
    obtain ⟨statement, data⟩ := stmt
    refine le_of_eq_of_le ?_ (h (fun tr => ProverOut (protocol.ofPlainTranscript tr))
      (statement, data) hstmt (protocol.focalToPlain prover))
    dsimp only
    rw [← V.map_simulateQ_run_toPlain_focalToPlain statement data prover, simulateQ_map,
      OracleProtocol.simulateQ_routeChallenges, Functor.map_map]

/-- Soundness of an oracle verifier with the run interpreted by `run` is soundness of its plain
verifier with the run interpreted by `run` after `OracleProtocol.routeChallenges`, when the target
monad is lawful and `run` commutes with `map`. -/
theorem soundnessUsing_iff_toPlain {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m]
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (run : {α : Type} → OracleComp (ambient + challengeSpec oracleRoles protocol) α → m α)
    (run_map : ∀ {α β : Type} (f : α → β)
      (program : OracleComp (ambient + challengeSpec oracleRoles protocol) α),
      run (f <$> program) = f <$> run program)
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) (ε : ℝ≥0∞) :
    V.soundnessUsing run inputLanguage outputLanguage ε ↔
      V.toPlain.soundnessUsing
        (fun program => run (simulateQ (OracleProtocol.routeChallenges ambient protocol) program))
        inputLanguage outputLanguage ε := by
  unfold OracleVerifier.soundnessUsing Verifier.soundnessUsing
  constructor
  · intro h ProverOut stmt hstmt prover
    obtain ⟨statement, data⟩ := stmt
    refine le_of_eq_of_le ?_ (h (fun tr => ProverOut (protocol.toPlainTranscript tr))
      (statement, data) hstmt (protocol.focalOfPlain prover))
    dsimp only
    rw [← V.map_run_focalOfPlain statement data prover, run_map, Functor.map_map]
  · intro h ProverOut stmt hstmt prover
    obtain ⟨statement, data⟩ := stmt
    refine le_of_eq_of_le ?_ (h (fun tr => ProverOut (protocol.ofPlainTranscript tr))
      (statement, data) hstmt (protocol.focalToPlain prover))
    dsimp only
    rw [← V.map_simulateQ_run_toPlain_focalToPlain statement data prover, run_map,
      Functor.map_map]

/-- The plain verifier of an oracle verifier lifted past the private coin slot is the plain
verifier lifted past the same slot. -/
theorem toPlain_liftWorld_coins
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles) :
    (V.liftWorld (ambient := unifSpec + ambient)).toPlain =
      V.toPlain.liftWorld (ambient := unifSpec + ambient) := by
  unfold OracleVerifier.toPlain Verifier.liftWorld
  congr 1
  funext stmt tr
  simp only [decisionOn, verifyWith_liftWorld_coins, OptionT.run_mk, liftComp_map]
  rfl

/-- Routing the challenge queries of a plain classical run and then running the experiment of
`oracle` is running the experiment of `oracle.route (routeChallenges ambient protocol)`. -/
theorem experiment_route_routeChallenges
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol)) {α : Type}
    (program : OracleComp ((unifSpec + ambient) + challengeSpec plainRoles protocol.toPlain) α) :
    oracle.experiment
        (simulateQ (OracleProtocol.routeChallenges (unifSpec + ambient) protocol)
          program).reassocRight =
      (oracle.route (OracleProtocol.routeChallenges ambient protocol)).experiment
        program.reassocRight := by
  rw [StatefulOracle.experiment_eq_map_experimentWithState,
    StatefulOracle.experiment_eq_map_experimentWithState,
    ← StatefulOracle.experimentWithState_simulateQ]
  congr 2
  unfold OracleComp.reassocRight
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  congr 1
  ext q
  rcases q with (coin | q) | c
  · rfl
  · rfl
  · rw [QueryImpl.apply_compose, QueryImpl.apply_compose, QueryImpl.reassocRight_apply_inr,
      simulateQ_HasQuery_query]
    refine (OracleProtocol.plainDraw_map
      (fun {β}
          (program : OracleComp ((unifSpec + ambient) + challengeSpec oracleRoles protocol) β) =>
        simulateQ QueryImpl.reassocRight program) protocol _ c).symm.trans ?_
    refine Eq.trans ?_ (OracleProtocol.plainDraw_map
      (fun {β} (program : OracleComp (ambient + challengeSpec oracleRoles protocol) β) =>
        (liftM program : OracleComp (unifSpec + (ambient + challengeSpec oracleRoles protocol)) β))
      protocol _ c)
    congr 1

/-- Classical soundness of an oracle verifier is classical soundness of its plain verifier, with
the challenge at each plain node drawn by `oracle` at the erased node. -/
theorem soundness_iff_toPlain
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) (ε : ℝ≥0∞) :
    V.soundness oracle inputLanguage outputLanguage ε ↔
      V.toPlain.soundness (oracle.route (OracleProtocol.routeChallenges ambient protocol))
        inputLanguage outputLanguage ε := by
  rw [OracleVerifier.soundness_iff_soundnessUsing, Verifier.soundness_iff_soundnessUsing,
    soundnessUsing_iff_toPlain _ _ (fun f program => by
      rw [OracleComp.reassocRight, simulateQ_map, StatefulOracle.experiment_map]; rfl),
    toPlain_liftWorld_coins]
  simp only [experiment_route_routeChallenges]

end OracleVerifier

end Interactive
