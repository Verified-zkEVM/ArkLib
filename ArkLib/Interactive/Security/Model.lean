/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.Verifier
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.SimSemantics.StateT.Measure
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# Adversary models and the classical experiment

The security notions of the interaction layer share one interface. An adversary model
(`AdversaryModel`) supplies a class of adversaries and the joint subprobability law of the input
statement and the completed outcome. An output judgement (`OutputJudgement`) reads the verifier's
verdict, the prover's claimed statement and the output witness from an outcome. A rejected run
returns a negative verdict. A failed run contributes no mass.

The classical model (`Verifier.classicalModel`, `OracleVerifier.classicalModel`) contains every
prover. Its oracle answers both ambient and challenge queries and can update its state after either.
The relation objects retain their explicit admissibility boundary.

## How the pieces fit

A security game in a paper says: run the prover against the verifier, then ask whether some event
holds of the result. Here each part has its own definition.

* `Verifier.run` (in `Execution.lean`) is one run. It returns an `Outcome`: the transcript, the
  prover's output and the verdict, where `none` is rejection. The run is a program that still
  makes queries to the ambient oracle and the challenge oracle.
* `experiment` draws the initial state of a `StatefulOracle` and runs the program as one stage.
  To sample independent public challenges, use `world.prod (.fresh _)` with the ambient
  oracle `world`. To share state across several stages, compose them in `StateT` and pass the
  resulting game to `StatefulOracle.runGame`. The distribution of the result is `𝒟[...]`.
* In an adaptive `AdversaryModel`, the adversary chooses the input statement. Soundness and
  knowledge soundness bound events in its joint law with the outcome. `AdversaryModel.ofFamily`
  gives the fixed-statement case. The classical models tag each prover with its input and run
  `experiment` on that input.
* `OutputJudgement` names the event. It reads the verdict, the prover's output statement and the
  output witness from an outcome. `OutputJudgement.honest` is the completeness event, and
  `OutputJudgement.valid` is the acceptance event that knowledge soundness asks the extractor to
  explain.

`Security/Completeness.lean` walks through how the paper definition of completeness becomes these
arguments.
-/

@[expose] public section

universe uA w

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle MeasureTheory
open scoped ENNReal

/-- Adversaries that choose the input statement, with the joint law of statement and outcome. -/
structure AdversaryModel (S Obs : Type) [MeasurableSpace S] [MeasurableSpace Obs] where
  /-- The adversaries in the model. -/
  Adv : Type w
  /-- The joint law of the chosen statement and the completed outcome. -/
  outcome : Adv → Measure (S × Obs)
  /-- Failed runs may leave the joint law with total mass below one. -/
  mass_le_one : ∀ adv, outcome adv Set.univ ≤ 1

/-- Tag each fixed-statement adversary and each outcome of its run with its input statement. -/
noncomputable def AdversaryModel.ofFamily {S Obs : Type} [MeasurableSpace S] [MeasurableSpace Obs]
    (Adv : S → Type w) (outcome : (stmt : S) → Adv stmt → Measure Obs)
    (mass_le_one : ∀ stmt adv, outcome stmt adv Set.univ ≤ 1) : AdversaryModel S Obs where
  Adv := (stmt : S) × Adv stmt
  outcome adv := (outcome adv.1 adv.2).map (Prod.mk adv.1)
  mass_le_one adv := by
    simpa only [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, Set.preimage_univ]
      using mass_le_one adv.1 adv.2

/-- The accepted statement and witness used to judge a completed outcome.

The output statement's type `T ctx` may depend on a public context `ctx` read from the outcome,
such as the shape path of the run. The family `P` gives the promise relation at each context.
A judgement with one statement type uses `PromiseRelation.const`. The witness may depend on the
context and the accepted statement. A rejected outcome need not supply one. The judgement keeps the
prover's own output statement separately, to state honest output agreement.
-/
structure OutputJudgement (Obs : Type) {Ctx : Type} {T : Ctx → Type}
    (P : PromiseRelation.Family Ctx T) where
  /-- The public context of an outcome, which selects its statement type. -/
  context : Obs → Ctx
  /-- The verifier's verdict, a statement at the outcome's context, or `none` for rejection. -/
  verdict : (obs : Obs) → Option (T (context obs))
  /-- The prover's claimed statement at the outcome's context. -/
  proverStatement : (obs : Obs) → T (context obs)
  /-- The witness judged against an accepted statement. -/
  witness : ∀ obs stmt, verdict obs = some stmt → (P (context obs)).Witness stmt

/-- Judge an actual outcome using its verifier verdict and decoded prover output. The context
is the shape path of the outcome's transcript. -/
def OutputJudgement.ofOutcome {P : PFunctor.{uA, 0}}
    {l : PFunctor.Lens P rolePoly} {s : FreeM P PUnit}
    {Out : Transcript l s → Type} {T : Path s → Type} (output : PromiseRelation.Family (Path s) T)
    (readStatement : ∀ tr, Out tr → T tr.path)
    (readWitness : ∀ obs : Outcome l s Out T, ∀ t,
      obs.2.2 = some t → (output (Transcript.path obs.1)).Witness t) :
    OutputJudgement (Outcome l s Out T) output where
  context obs := Transcript.path obs.1
  verdict obs := obs.2.2
  proverStatement obs := readStatement obs.1 obs.2.1
  witness := readWitness

/-- The verifier accepts with an output statement `stmt`, and `stmt` with the outcome's output
witness is in the relation `P`. Knowledge soundness (`KnowledgeSoundness.lean`) bounds the
probability that this event holds while the extractor finds no valid input witness. -/
def OutputJudgement.valid {Obs Ctx : Type} {T : Ctx → Type} {P : PromiseRelation.Family Ctx T}
    (J : OutputJudgement Obs P) (obs : Obs) : Prop :=
  ∃ stmt, ∃ h : J.verdict obs = some stmt, (P (J.context obs)).rel stmt (J.witness obs stmt h)

/-- The completeness event: the verifier accepts with an output statement `stmt`, the prover's
own output statement is also `stmt`, and `stmt` with the output witness is in the relation `P`.
-/
def OutputJudgement.honest {Obs Ctx : Type} {T : Ctx → Type} {P : PromiseRelation.Family Ctx T}
    (J : OutputJudgement Obs P) (obs : Obs) : Prop :=
  ∃ stmt, ∃ h : J.verdict obs = some stmt,
    J.proverStatement obs = stmt ∧ (P (J.context obs)).rel stmt (J.witness obs stmt h)

/-- An oracle specifies how to initialize its state and answer queries. -/
structure StatefulOracle {ι : Type} (spec : OracleSpec ι) where
  /-- The state shared by all queries. -/
  State : Type
  /-- The distribution of the initial state. -/
  init : ProbComp State
  /-- Answer a query and update the state. -/
  impl : QueryImpl spec (StateT State ProbComp)

namespace StatefulOracle

variable {ι κ α : Type} {spec : OracleSpec ι}

/-- Lift a stateless query handler to an oracle with unit state. -/
def ofStateless (impl : QueryImpl spec ProbComp) : StatefulOracle spec where
  State := PUnit
  init := pure ⟨⟩
  impl := impl.liftTarget _

/-- Sample an independent uniform answer to each query. -/
def fresh (spec : OracleSpec ι) [∀ i, SampleableType (spec.Range i)] : StatefulOracle spec :=
  ofStateless uniformSampleImpl

/-- Sample a uniform answer on the first query to each key and cache it for later queries. -/
def cached (spec : OracleSpec ι) [DecidableEq ι] [∀ i, SampleableType (spec.Range i)] :
    StatefulOracle spec where
  State := spec.QueryCache
  init := pure ∅
  impl := spec.randomOracle

/-- Run two independent oracles side by side, routing each query to its summand. -/
def prod {other : OracleSpec κ} (a : StatefulOracle spec) (b : StatefulOracle other) :
    StatefulOracle (spec + other) where
  State := a.State × b.State
  init := do return (← a.init, ← b.init)
  impl := a.impl.parallelStateT b.impl

/-- Run one adversary stage from the current oracle state. -/
def runStage (oracle : StatefulOracle spec) (program : OracleComp spec α) :
    StateT oracle.State ProbComp α :=
  simulateQ oracle.impl program

/-- Draw the initial state once and return the result of the game. -/
def runGame (oracle : StatefulOracle spec) (game : StateT oracle.State ProbComp α) : ProbComp α :=
  do game.run' (← oracle.init)

/-- Interpret a stage's queries in another interface and retain that oracle's state. -/
def route {other : OracleSpec κ} (oracle : StatefulOracle spec)
    (routing : QueryImpl other (OracleComp spec)) :
    StatefulOracle other where
  State := oracle.State
  init := oracle.init
  impl := ⟨fun q => oracle.runStage (routing q)⟩

/-- Routing queries before running a stage gives the same result and state as the routed oracle. -/
theorem runStage_simulateQ {other : OracleSpec κ} (oracle : StatefulOracle spec)
    (routing : QueryImpl other (OracleComp spec)) (program : OracleComp other α) :
    oracle.runStage (simulateQ routing program) = (oracle.route routing).runStage program :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply (fun _ => rfl) program

end StatefulOracle

/-- Run a single adversary stage from a freshly initialized oracle state. -/
def experiment {ι α : Type} {spec : OracleSpec ι} (oracle : StatefulOracle spec)
    (program : OracleComp spec α) : ProbComp α :=
  oracle.runGame (oracle.runStage program)

/-- Running a mapped program in the experiment maps the experiment's result. -/
theorem experiment_map {ι α β : Type} {spec : OracleSpec ι} (oracle : StatefulOracle spec)
    (f : α → β) (program : OracleComp spec α) :
    experiment oracle (f <$> program) = f <$> experiment oracle program := by
  simp only [experiment, StatefulOracle.runGame, StatefulOracle.runStage, simulateQ_map,
    StateT.run'_eq, StateT.run_map, Functor.map_map, _root_.map_bind]

/-- The experiment's possible results are possible results of the program. -/
theorem support_experiment_subset {ι α : Type} {spec : OracleSpec ι}
    (oracle : StatefulOracle spec) (program : OracleComp spec α) :
    support (experiment oracle program) ⊆ support program := by
  intro x hx
  simp only [experiment, StatefulOracle.runGame, mem_support_bind_iff] at hx
  obtain ⟨state, -, hx⟩ := hx
  exact support_simulateQ_run'_subset _ program state hx

/-- A product with a stateless handler can discard its unit state at every query. -/
theorem experiment_prod_ofStateless {ι κ α : Type} {spec : OracleSpec ι} {other : OracleSpec κ}
    (world : StatefulOracle spec) (answers : QueryImpl other ProbComp)
    (program : OracleComp (spec + other) α) :
    experiment (world.prod (.ofStateless answers)) program =
      world.init >>= fun state =>
        (simulateQ (QueryImpl.addLift world.impl answers :
          QueryImpl _ (StateT world.State ProbComp))
          program).run' state := by
  simp only [experiment, StatefulOracle.runGame, StatefulOracle.runStage, StatefulOracle.prod,
    StatefulOracle.ofStateless, bind_assoc]
  apply bind_congr
  intro state
  simp only [LawfulMonad.pure_bind]
  apply run'_simulateQ_eq_of_query_map_eq _ _ Prod.fst _ program (state, PUnit.unit)
  rintro (q | q) ⟨s, u⟩
  · simp only [OracleSpec.add_apply_inl, QueryImpl.parallelStateT_apply, StateT.run_mk,
      Functor.map_map, QueryImpl.addLift_def, QueryImpl.liftTarget_self, QueryImpl.add_apply_inl]
    exact LawfulFunctor.id_map _
  · simp [QueryImpl.parallelStateT, QueryImpl.addLift_def, QueryImpl.liftTarget, Functor.map_map]

/-- Specialize `uniformSampleImpl` to protocol challenges. `StatefulOracle.fresh` uses the same
uniform handler. -/
@[simps!]
def challengeQueryImpl {P : PFunctor.{uA, 0}} (l : PFunctor.Lens P rolePoly)
    (s : FreeM P PUnit) [∀ c, SampleableType (challengeSpec l s c)] :
    QueryImpl (challengeSpec l s) ProbComp :=
  uniformSampleImpl

/-- The classical model tags every prover with its input statement. The outcome follows the law
of `V.run` in `experiment` on that statement.

A prover here may query the ambient oracle. It has no other randomness unless `ambient` provides
one, for example a coin oracle. -/
noncomputable def Verifier.classicalModel {ι : Type} {ambient : OracleSpec ι}
    {s : Protocol} {S : Type} {T : Path s → Type} {Out : Transcript plainSig s → Type}
    [MeasurableSpace S] [MeasurableSpace (Outcome plainSig s Out T)]
    (V : Verifier ambient s S T)
    (oracle : StatefulOracle (ambient + challengeSpec plainSig s)) :
    AdversaryModel S (Outcome plainSig s Out T) :=
  .ofFamily (fun _ => Prover plainSig ambient s Out)
    (fun stmt adv => 𝒟[experiment oracle (V.run stmt adv)])
    (fun _ _ => evalDist_apply_univ_le_one _)

/-- The classical oracle model tags every prover with its statement and input oracle data.

The verifier itself obtains that data only through its declared query interface.
-/
noncomputable def OracleVerifier.classicalModel {ι : Type}
    {ambient : OracleSpec ι}
    {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle}
    {outputs : Path s → OracleBundle}
    {Out : Transcript oracleSig s → Type}
    [MeasurableSpace (S × inputs.Data)]
    [MeasurableSpace (Outcome oracleSig s Out (OracleVerifier.Output T outputs))]
    (V : OracleVerifier ambient s S T inputs outputs)
    (oracle : StatefulOracle (ambient + challengeSpec oracleSig s)) :
    AdversaryModel (S × inputs.Data)
      (Outcome oracleSig s Out (OracleVerifier.Output T outputs)) :=
  .ofFamily (fun _ => Prover oracleSig ambient s Out)
    (fun stmt adv => 𝒟[experiment oracle (V.run stmt.1 stmt.2 adv)])
    (fun _ _ => evalDist_apply_univ_le_one _)

end Interactive
