/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.Verifier
public import ArkLib.Security.PrivateCoins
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
prover with private coins. The slots are coins, world, and challenges in that order.
A verifier embeds its queries into the world. The stateful oracle answers world and challenge
queries, while private draws preserve its state.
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

namespace OracleSpec

/-- The identity inclusion gives a verifier over the world spec its own queries. -/
@[instance_reducible]
def SubSpec.identity {ι : Type} (spec : OracleSpec ι) :
    spec ⊂ₒ spec where
  monadLift q := q
  onQuery := id
  onResponse _ := id
  liftM_eq_lift := by rintro _ ⟨_, _⟩; rfl

/-- The identity inclusion preserves the response to each query. -/
theorem SubSpec.identity_lawful {ι : Type} (spec : OracleSpec ι) :
    @LawfulSubSpec _ _ spec spec (SubSpec.identity spec) := by
  let := SubSpec.identity spec
  exact ⟨fun _ => Function.bijective_id⟩

end OracleSpec

namespace QueryImpl

open OracleSpec OracleComp

variable {ι κ ν : Type} {a : OracleSpec ι} {b : OracleSpec κ} {c : OracleSpec ν}

/-- Reassociate three oracle slots while preserving each query and its response type. -/
def reassocRight : QueryImpl ((a + b) + c) (OracleComp (a + (b + c))) where
  toFun
  | .inl (.inl q) => liftM ((a + (b + c)).query (.inl q))
  | .inl (.inr q) => liftM ((a + (b + c)).query (.inr (.inl q)))
  | .inr q => liftM ((a + (b + c)).query (.inr (.inr q)))

/-- Reassociating the handlers with the slots preserves the interpreted computation. -/
theorem simulateQ_reassocRight {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (ha : QueryImpl a m) (hb : QueryImpl b m) (hc : QueryImpl c m)
    (program : OracleComp ((a + b) + c) α) :
    simulateQ (ha + (hb + hc)) (simulateQ reassocRight program) =
      simulateQ ((ha + hb) + hc) program := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro ((q | q) | q)
  · exact simulateQ_spec_query (ha + (hb + hc)) (.inl q)
  · exact simulateQ_spec_query (ha + (hb + hc)) (.inr (.inl q))
  · exact simulateQ_spec_query (ha + (hb + hc)) (.inr (.inr q))

variable {ambient : OracleSpec ι} {chal : OracleSpec κ}

/-- Apply a routing to the world queries of a stage, keeping its private coin queries. -/
def routeWithCoins (routing : QueryImpl a (OracleComp b)) :
    QueryImpl (unifSpec + a) (OracleComp (unifSpec + b)) :=
  QueryImpl.ofLift unifSpec (OracleComp (unifSpec + b)) +
    routing.liftTarget (OracleComp (unifSpec + b))

/-- Route the prover's private coins and world queries to the first two slots. -/
def proverWithCoins : QueryImpl (unifSpec + ambient)
    (OracleComp (unifSpec + (ambient + chal))) :=
  reassocRight.restrictLeft

/-- Route challenge draws to the third slot. -/
def challengeWithCoins : QueryImpl chal (OracleComp (unifSpec + (ambient + chal))) :=
  reassocRight.restrictRight

/-- Route a verifier's world queries to the second slot. -/
def verifierWithCoins : QueryImpl ambient (OracleComp (unifSpec + (ambient + chal))) :=
  proverWithCoins.restrictRight

end QueryImpl

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle OracleSpec MeasureTheory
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

/-- Sample private coins independently and send all other queries to the current oracle. -/
def runStage (oracle : StatefulOracle spec) (program : OracleComp (unifSpec + spec) α) :
    StateT oracle.State ProbComp α :=
  simulateQ ((QueryImpl.id' unifSpec).liftTarget (StateT oracle.State ProbComp) + oracle.impl)
    program

/-- A stage with no private draws uses only the stateful handler. -/
@[simp] theorem runStage_liftComp (oracle : StatefulOracle spec) (program : OracleComp spec α) :
    oracle.runStage (liftComp program (unifSpec + spec)) = simulateQ oracle.impl program :=
  QueryImpl.simulateQ_add_liftComp_right _ _ _

/-- A private sample has the uniform law and leaves the oracle state unchanged. -/
theorem runStage_samplePrivateUniform (oracle : StatefulOracle spec) (β : Type)
    [SampleableType β] (state : oracle.State) :
    (oracle.runStage (samplePrivateUniform β)).run state =
      (fun x => (x, state)) <$> ($ᵗ β : ProbComp β) := by
  unfold runStage
  change (simulateQ ((QueryImpl.id' unifSpec).liftTarget (StateT oracle.State ProbComp) +
    oracle.impl) (liftComp ($ᵗ β) (unifSpec + spec))).run state = _
  rw [QueryImpl.simulateQ_add_liftComp_left, simulateQ_liftTarget, simulateQ_id']
  simp [map_eq_bind_pure_comp]

/-- Draw the initial state once and return the result of the game. -/
def runGame (oracle : StatefulOracle spec) (game : StateT oracle.State ProbComp α) : ProbComp α :=
  do game.run' (← oracle.init)

/-- Interpret a stage's queries in another interface and retain that oracle's state. -/
def route {other : OracleSpec κ} (oracle : StatefulOracle spec)
    (routing : QueryImpl other (OracleComp spec)) :
    StatefulOracle other where
  State := oracle.State
  init := oracle.init
  impl := ⟨fun q => simulateQ oracle.impl (routing q)⟩

/-- Routing world queries before running a stage gives the same result and state as the routed
oracle. The coin queries use the same uniform handler in both stages. -/
theorem runStage_simulateQ {other : OracleSpec κ} (oracle : StatefulOracle spec)
    (routing : QueryImpl other (OracleComp spec)) (program : OracleComp (unifSpec + other) α) :
    oracle.runStage (simulateQ routing.routeWithCoins program) =
      (oracle.route routing).runStage program := by
  change simulateQ _ (simulateQ routing.routeWithCoins program) = simulateQ _ program
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (q | q)
  · exact simulateQ_spec_query
      ((QueryImpl.id' unifSpec).liftTarget (StateT oracle.State ProbComp) + oracle.impl) (.inl q)
  · exact oracle.runStage_liftComp (routing q)

end StatefulOracle

/-- Run a single adversary stage from a freshly initialized oracle state. -/
def experiment {ι α : Type} {spec : OracleSpec ι} (oracle : StatefulOracle spec)
    (program : OracleComp (unifSpec + spec) α) : ProbComp α :=
  oracle.runGame (oracle.runStage program)

/-- A freshly initialized experiment without private draws runs the original public program. -/
@[simp] theorem experiment_liftComp {ι α : Type} {spec : OracleSpec ι}
    (oracle : StatefulOracle spec) (program : OracleComp spec α) :
    experiment oracle (liftComp program (unifSpec + spec)) =
      oracle.runGame (simulateQ oracle.impl program) := by
  rw [experiment, StatefulOracle.runStage_liftComp]

/-- Running a mapped program in the experiment maps the experiment's result. -/
theorem experiment_map {ι α β : Type} {spec : OracleSpec ι} (oracle : StatefulOracle spec)
    (f : α → β) (program : OracleComp (unifSpec + spec) α) :
    experiment oracle (f <$> program) = f <$> experiment oracle program := by
  simp only [experiment, StatefulOracle.runGame, StatefulOracle.runStage, simulateQ_map,
    StateT.run'_eq, StateT.run_map, Functor.map_map, _root_.map_bind]

/-- The experiment's possible results are possible results of the program. -/
theorem support_experiment_subset {ι α : Type} {spec : OracleSpec ι}
    (oracle : StatefulOracle spec) (program : OracleComp (unifSpec + spec) α) :
    support (experiment oracle program) ⊆ support program := by
  intro x hx
  simp only [experiment, StatefulOracle.runGame, mem_support_bind_iff] at hx
  obtain ⟨state, -, hx⟩ := hx
  exact support_simulateQ_run'_subset _ program state hx

/-- A product with a stateless handler can discard its unit state at every query. -/
theorem experiment_prod_ofStateless {ι κ α : Type} {spec : OracleSpec ι} {other : OracleSpec κ}
    (world : StatefulOracle spec) (answers : QueryImpl other ProbComp)
    (program : OracleComp (spec + other) α) :
    experiment (world.prod (.ofStateless answers)) (liftComp program _) =
      world.init >>= fun state =>
        (simulateQ (QueryImpl.addLift world.impl answers :
          QueryImpl _ (StateT world.State ProbComp))
          program).run' state := by
  unfold experiment StatefulOracle.runStage
  rw [simulateQ_add_liftComp_sum_right]
  simp only [StatefulOracle.runGame, StatefulOracle.prod,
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

/-- Lift a verifier's decision into the world through its declared inclusion. -/
def Verifier.liftWorld {ι κ : Type} {verifierSpec : OracleSpec ι} {ambient : OracleSpec κ}
    {s : Protocol} {S : Type} {T : Path s → Type}
    (V : Verifier verifierSpec s S T)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    Verifier ambient s S T :=
  letI := embedding
  ⟨fun stmt p view => OptionT.mk (liftComp (V.decide stmt p view).run ambient)⟩

/-- The identity inclusion preserves the verifier. -/
@[simp] theorem Verifier.liftWorld_self {ι : Type} {ambient : OracleSpec ι} {s : Protocol}
    {S : Type} {T : Path s → Type} (V : Verifier ambient s S T) :
    V.liftWorld (ambient := ambient) = V := by
  cases V
  unfold Verifier.liftWorld
  congr
  funext stmt p view
  change liftComp _ ambient = _
  exact liftComp_self _

/-- Lift a verifier's world queries through its declared inclusion, retaining the decision's
access to the input oracles and oracle messages. -/
def OracleVerifier.liftWorld {ι κ : Type} {verifierSpec : OracleSpec ι} {ambient : OracleSpec κ}
    {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle} {outputs : Path s → OracleBundle}
    (V : OracleVerifier verifierSpec s S T inputs outputs)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    OracleVerifier ambient s S T inputs outputs :=
  letI := embedding
  { decide := fun stmt p view => OptionT.mk
      (liftComp (V.decide stmt p view).run (ambient + (pathBundle inputs s p).spec))
    outputMap := V.outputMap }

/-- Answering the bundle queries commutes with adding an unused private coin slot. -/
theorem OracleVerifier.decideWith_liftWorld_coins {ι : Type} {ambient : OracleSpec ι}
    {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle} {outputs : Path s → OracleBundle}
    (V : OracleVerifier ambient s S T inputs outputs) (stmt : S) (p : Path s)
    (view : View s p) (data : (pathBundle inputs s p).Data) :
    (V.liftWorld (ambient := unifSpec + ambient)).decideWith stmt p view data =
      liftComp (V.decideWith stmt p view data) (unifSpec + ambient) := by
  rw [OracleVerifier.decideWith, OracleVerifier.decideWith, OracleVerifier.liftWorld]
  simp only [OptionT.run_mk, liftComp_def]
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  congr 1
  ext q
  rcases q with q | q
  · change simulateQ _ (liftM (((unifSpec + ambient) + (pathBundle inputs s p).spec).query
        (.inl (.inr q)))) = simulateQ _ (liftM (ambient.query q))
    rw [simulateQ_spec_query, simulateQ_spec_query]
    rfl
  · change simulateQ _ (liftM (((unifSpec + ambient) + (pathBundle inputs s p).spec).query
        (.inr q))) = simulateQ (QueryImpl.ofLift ambient (OracleComp (unifSpec + ambient)))
        (pure ((pathBundle inputs s p).answer data q) : OracleComp ambient _)
    rw [simulateQ_spec_query, simulateQ_pure]
    rfl

/-- The identity inclusion preserves the oracle verifier. -/
@[simp] theorem OracleVerifier.liftWorld_self {ι : Type} {ambient : OracleSpec ι}
    {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle} {outputs : Path s → OracleBundle}
    (V : OracleVerifier ambient s S T inputs outputs) :
    V.liftWorld (ambient := ambient) = V := by
  cases V
  unfold OracleVerifier.liftWorld
  congr
  funext stmt p view
  rename_i decide outputMap
  apply congrArg OptionT.mk
  calc
    _ = simulateQ (QueryImpl.id' _) (decide stmt p view).run := by
      rw [liftComp_def]
      congr 1
      ext q
      cases q <;> rfl
    _ = _ := simulateQ_id' _

/-- Run a prover with private coins and embed the verifier's decision into the world.
The run orders its slots as coins, world and challenges. -/
def Verifier.runWithCoins {ι κ : Type} {verifierSpec : OracleSpec ι} {ambient : OracleSpec κ}
    {s : Protocol} {S : Type} {T : Path s → Type} {Out : Transcript plainSig s → Type}
    (V : Verifier verifierSpec s S T) (stmt : S) (p : Prover plainSig (unifSpec + ambient) s Out)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    OracleComp (unifSpec + (ambient + challengeSpec plainSig s)) (Outcome plainSig s Out T) := do
  let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run s (p.simulate QueryImpl.proverWithCoins)
    (sampler plainSig s QueryImpl.challengeWithCoins)
  let verdict ← simulateQ QueryImpl.verifierWithCoins
    ((V.liftWorld embedding).decide stmt (Transcript.path tr) (toPlainView s tr)).run
  pure ⟨tr, out, verdict⟩

/-- Run a prover with private coins and embed the verifier's ambient queries into the world.
The run orders its slots as coins, world and challenges. The verifier's remaining decision queries
are answered from the input data and the oracle messages. -/
def OracleVerifier.runWithCoins {ι κ : Type} {verifierSpec : OracleSpec ι}
    {ambient : OracleSpec κ}
    {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle} {outputs : Path s → OracleBundle}
    {Out : Transcript oracleSig s → Type}
    (V : OracleVerifier verifierSpec s S T inputs outputs) (stmt : S) (data : inputs.Data)
    (p : Prover oracleSig (unifSpec + ambient) s Out)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    OracleComp (unifSpec + (ambient + challengeSpec oracleSig s))
      (Outcome oracleSig s Out (OracleVerifier.Output T outputs)) :=
  let V' := V.liftWorld embedding
  Sigma.fst <$> V'.executeWith stmt data
    (ITrace := PUnit) (DTrace := fun _ => PUnit)
    (fun action => (fun result => (result, PUnit.unit)) <$> action)
    (p.simulate QueryImpl.proverWithCoins)
    (sampler oracleSig s QueryImpl.challengeWithCoins)
    (fun path view pathData => (fun verdict => (verdict, PUnit.unit)) <$>
      simulateQ (QueryImpl.addLift
        (QueryImpl.verifierWithCoins (ambient := ambient) (chal := challengeSpec oracleSig s))
        ((pathBundle inputs s path).answer pathData)) (V'.decide stmt path view).run)

/-- The run first interacts with the prover, then interprets the verifier's decision. -/
theorem OracleVerifier.runWithCoins_eq {ι κ : Type} {verifierSpec : OracleSpec ι}
    {ambient : OracleSpec κ} {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle} {outputs : Path s → OracleBundle}
    {Out : Transcript oracleSig s → Type}
    (V : OracleVerifier verifierSpec s S T inputs outputs) (stmt : S) (data : inputs.Data)
    (p : Prover oracleSig (unifSpec + ambient) s Out)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    V.runWithCoins stmt data p embedding = (do
      let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run s
        (p.simulate QueryImpl.proverWithCoins) (sampler oracleSig s QueryImpl.challengeWithCoins)
      let path := Transcript.path tr
      let view := toView s tr
      let pathData : (pathBundle inputs s path).Data := (data, oracleMessages s tr)
      let verdict ← simulateQ
        (QueryImpl.addLift
          (QueryImpl.verifierWithCoins (ambient := ambient) (chal := challengeSpec oracleSig s))
          ((pathBundle inputs s path).answer pathData))
        ((V.liftWorld embedding).decide stmt path view).run
      pure ⟨tr, out, verdict.map fun t => (t, (V.outputMap stmt path view).f pathData)⟩) := by
  unfold OracleVerifier.runWithCoins OracleVerifier.executeWith
  simp only [_root_.map_bind, bind_map_left]
  rfl

/-- Reassociating a prover and sampler run routes their queries to coins, world and challenges. -/
theorem reassocRight_run {ι : Type} {ambient : OracleSpec ι} {P : PFunctor.{uA, 0}}
    {l : PFunctor.Lens P rolePoly0} {s : FreeM P Unit} {Out : Transcript l s → Type}
    (proverRoute : QueryImpl (unifSpec + ambient)
      (OracleComp ((unifSpec + ambient) + challengeSpec l s)))
    (challengeRoute : QueryImpl (challengeSpec l s)
      (OracleComp ((unifSpec + ambient) + challengeSpec l s)))
    (prover_query : ∀ q, proverRoute q =
      liftM (((unifSpec + ambient) + challengeSpec l s).query (.inl q)))
    (challenge_query : ∀ q, challengeRoute q =
      liftM (((unifSpec + ambient) + challengeSpec l s).query (.inr q)))
    (p : Prover l (unifSpec + ambient) s Out) :
    simulateQ QueryImpl.reassocRight
      (Interaction.TwoParty.Lens.run s (p.simulate proverRoute) (sampler l s challengeRoute)) =
      Interaction.TwoParty.Lens.run s (p.simulate QueryImpl.proverWithCoins)
        (sampler l s QueryImpl.challengeWithCoins) := by
  rw [simulateQ_run_simulate_sampler]
  have hp : (⟨fun q => simulateQ QueryImpl.reassocRight (proverRoute q)⟩ :
      QueryImpl (unifSpec + ambient) _) = QueryImpl.proverWithCoins := by
    ext q
    rw [QueryImpl.mk_apply, prover_query, simulateQ_spec_query]
    rfl
  have hc : (fun q => simulateQ QueryImpl.reassocRight (challengeRoute q)) =
      (QueryImpl.challengeWithCoins (ambient := ambient) (chal := challengeSpec l s)).toFun := by
    funext q
    rw [challenge_query, simulateQ_spec_query]
    rfl
  rw [hp, hc]

/-- Lifting the verifier and reassociating the resulting run gives the same coin-aware run. -/
theorem Verifier.runWithCoins_eq_reassocRight {ι κ : Type}
    {verifierSpec : OracleSpec ι} {ambient : OracleSpec κ}
    {s : Protocol} {S : Type} {T : Path s → Type} {Out : Transcript plainSig s → Type}
    (V : Verifier verifierSpec s S T) (stmt : S) (p : Prover plainSig (unifSpec + ambient) s Out)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    V.runWithCoins stmt p embedding =
      simulateQ QueryImpl.reassocRight
        (((V.liftWorld embedding).liftWorld (ambient := unifSpec + ambient)).run stmt p) := by
  rw [Verifier.runWithCoins, Verifier.run, simulateQ_bind]
  congr 1
  · exact (reassocRight_run _ _ (by rintro (q | q) <;> rfl) (fun _ => rfl) p).symm
  funext result
  obtain ⟨tr, out, ⟨⟩⟩ := result
  simp only [simulateQ_bind, simulateQ_pure]
  congr 1
  rw [QueryImpl.simulateQ_liftComp_left_eq_of_apply _ QueryImpl.proverWithCoins (fun _ => rfl)]
  exact (QueryImpl.simulateQ_liftComp_right_eq_of_apply _
    QueryImpl.verifierWithCoins (fun _ => rfl) _).symm

/-- Lifting the oracle verifier and reassociating the resulting run preserves its output. -/
theorem OracleVerifier.runWithCoins_eq_reassocRight {ι κ : Type}
    {verifierSpec : OracleSpec ι} {ambient : OracleSpec κ}
    {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle} {outputs : Path s → OracleBundle}
    {Out : Transcript oracleSig s → Type}
    (V : OracleVerifier verifierSpec s S T inputs outputs) (stmt : S) (data : inputs.Data)
    (p : Prover oracleSig (unifSpec + ambient) s Out)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    V.runWithCoins stmt data p embedding =
      simulateQ QueryImpl.reassocRight
        (((V.liftWorld embedding).liftWorld (ambient := unifSpec + ambient)).run stmt data p) := by
  rw [OracleVerifier.runWithCoins_eq V stmt data p embedding, OracleVerifier.run_eq,
    simulateQ_bind]
  congr 1
  · exact (reassocRight_run _ ⟨fun q =>
        liftM (((unifSpec + ambient) + challengeSpec oracleSig s).query (.inr q))⟩
      (fun _ => rfl) (fun _ => rfl) p).symm
  funext result
  obtain ⟨tr, out, ⟨⟩⟩ := result
  simp only [simulateQ_bind, simulateQ_pure]
  congr 1
  let answer := (pathBundle inputs s (Transcript.path tr)).answer (data, oracleMessages s tr)
  have routeAnswers :
      simulateQ (QueryImpl.reassocRight (a := unifSpec) (b := ambient)
        (c := challengeSpec oracleSig s)) (simulateQ
        (QueryImpl.addLift
          (⟨fun q =>
            liftM (((unifSpec + ambient) + challengeSpec oracleSig s).query (.inl q))⟩ :
            QueryImpl _ (OracleComp ((unifSpec + ambient) + challengeSpec oracleSig s)))
          answer) (((V.liftWorld embedding).liftWorld (ambient := unifSpec + ambient)).decide
            stmt (Transcript.path tr) (toView s tr)).run) =
      simulateQ (QueryImpl.addLift
        (QueryImpl.proverWithCoins (ambient := ambient) (chal := challengeSpec oracleSig s)) answer)
        (((V.liftWorld embedding).liftWorld (ambient := unifSpec + ambient)).decide
          stmt (Transcript.path tr) (toView s tr)).run := by
    apply QueryImpl.simulateQ_simulateQ_eq_of_apply
    rintro (q | q)
    · exact simulateQ_spec_query _ _
    · change simulateQ _ (pure (answer q)) = pure (answer q)
      rw [simulateQ_pure]
  rw [routeAnswers]
  symm
  simp only [OracleVerifier.liftWorld, OptionT.run_mk]
  rw [liftComp_def]
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (q | q)
  · exact simulateQ_spec_query _ _
  · exact simulateQ_spec_query _ _

/-- Add the unused coin slot either before or after running the prover and challenge sampler.
Both programs route the same world and challenge queries. -/
theorem liftComp_run_liftProver {ι : Type} {ambient : OracleSpec ι} {P : PFunctor.{uA, 0}}
    {l : PFunctor.Lens P rolePoly0} {s : FreeM P Unit} {Out : Transcript l s → Type}
    (proverRoute : QueryImpl ambient (OracleComp (ambient + challengeSpec l s)))
    (challengeRoute : (q : ChallengeNode l s) →
      OracleComp (ambient + challengeSpec l s) (challengeSpec l s q))
    (prover_query : ∀ q, proverRoute q = liftM ((ambient + challengeSpec l s).query (.inl q)))
    (challenge_query : ∀ q,
      challengeRoute q = liftM ((ambient + challengeSpec l s).query (.inr q)))
    (p : Prover l ambient s Out) :
    liftComp (Interaction.TwoParty.Lens.run s (p.simulate proverRoute)
      (sampler l s challengeRoute)) (unifSpec + (ambient + challengeSpec l s)) =
      Interaction.TwoParty.Lens.run s
        (Prover.simulate QueryImpl.proverWithCoins
          (p.simulate (QueryImpl.ofLift ambient (OracleComp (unifSpec + ambient)))))
        (sampler l s QueryImpl.challengeWithCoins) := by
  rw [liftComp_def, simulateQ_run_simulate_sampler, Prover.simulate_simulate]
  congr 1
  · apply congrArg (fun handler => Prover.simulate handler p)
    ext q
    simp only [prover_query]
    change simulateQ _ (liftM ((ambient + challengeSpec l s).query (.inl q))) =
      simulateQ _ (liftM ((unifSpec + ambient).query (.inr q)))
    rw [simulateQ_spec_query, simulateQ_spec_query]
    rfl
  · congr 1
    funext q
    rw [challenge_query, simulateQ_spec_query]
    rfl

/-- Giving a prover access to an unused coin slot preserves the program and its query order. -/
theorem Verifier.runWithCoins_liftProver {ι : Type} {ambient : OracleSpec ι}
    {s : Protocol} {S : Type} {T : Path s → Type} {Out : Transcript plainSig s → Type}
    (V : Verifier ambient s S T) (stmt : S) (p : Prover plainSig ambient s Out) :
    V.runWithCoins stmt (p.simulate (QueryImpl.ofLift ambient (OracleComp (unifSpec + ambient)))) =
      liftComp (V.run stmt p) (unifSpec + (ambient + challengeSpec plainSig s)) := by
  rw [Verifier.runWithCoins, Verifier.liftWorld_self, Verifier.run, liftComp_bind]
  congr 1
  · refine (liftComp_run_liftProver _ _ ?_ ?_ p).symm <;> intro q <;> rfl
  funext result
  obtain ⟨tr, out, ⟨⟩⟩ := result
  simp only [liftComp_bind, liftComp_pure]
  congr 1
  symm
  rw [liftComp_def]
  exact QueryImpl.simulateQ_liftComp_left_eq_of_apply _ _ (fun _ => rfl) _

/-- Giving an oracle prover access to an unused coin slot preserves the program and its queries. -/
theorem OracleVerifier.runWithCoins_liftProver {ι : Type} {ambient : OracleSpec ι}
    {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle} {outputs : Path s → OracleBundle}
    {Out : Transcript oracleSig s → Type}
    (V : OracleVerifier ambient s S T inputs outputs) (stmt : S) (data : inputs.Data)
    (p : Prover oracleSig ambient s Out) :
    V.runWithCoins stmt data
      (p.simulate (QueryImpl.ofLift ambient (OracleComp (unifSpec + ambient)))) =
      liftComp (V.run stmt data p) (unifSpec + (ambient + challengeSpec oracleSig s)) := by
  rw [@OracleVerifier.runWithCoins_eq, OracleVerifier.liftWorld_self,
    OracleVerifier.run_eq, liftComp_bind]
  congr 1
  · refine (liftComp_run_liftProver _ _ ?_ ?_ p).symm <;> intro q <;> rfl
  funext result
  obtain ⟨tr, out, ⟨⟩⟩ := result
  simp only [liftComp_bind, liftComp_pure]
  congr 1
  symm
  rw [liftComp_def]
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (q | q)
  · exact simulateQ_spec_query _ _
  · let answer := (pathBundle inputs s (Transcript.path tr)).answer (data, oracleMessages s tr) q
    change simulateQ _ (pure answer) = pure answer
    rw [simulateQ_pure]

/-- The experiment has the original outcome law when the prover uses only world queries. -/
theorem Verifier.experiment_runWithCoins_liftProver {ι : Type} {ambient : OracleSpec ι}
    {s : Protocol} {S : Type} {T : Path s → Type} {Out : Transcript plainSig s → Type}
    (V : Verifier ambient s S T) (stmt : S) (p : Prover plainSig ambient s Out)
    (oracle : StatefulOracle (ambient + challengeSpec plainSig s)) :
    experiment oracle (V.runWithCoins stmt
      (p.simulate (QueryImpl.ofLift ambient (OracleComp (unifSpec + ambient))))) =
      oracle.runGame (simulateQ oracle.impl (V.run stmt p)) := by
  rw [V.runWithCoins_liftProver, experiment_liftComp]

/-- The experiment has the original oracle outcome law for a prover using only world queries. -/
theorem OracleVerifier.experiment_runWithCoins_liftProver {ι : Type} {ambient : OracleSpec ι}
    {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle} {outputs : Path s → OracleBundle}
    {Out : Transcript oracleSig s → Type}
    (V : OracleVerifier ambient s S T inputs outputs) (stmt : S) (data : inputs.Data)
    (p : Prover oracleSig ambient s Out)
    (oracle : StatefulOracle (ambient + challengeSpec oracleSig s)) :
    experiment oracle (V.runWithCoins stmt data
      (p.simulate (QueryImpl.ofLift ambient (OracleComp (unifSpec + ambient))))) =
      oracle.runGame (simulateQ oracle.impl (V.run stmt data p)) := by
  rw [V.runWithCoins_liftProver, experiment_liftComp]

/-- The classical model tags every prover with its input statement. The prover can use uniform
private coins and the world. The verifier reaches the world through a lawful inclusion with an
distinct world query for every query in its spec. -/
noncomputable def Verifier.classicalModel {ι : Type} {ambient : OracleSpec ι}
    {κ : Type} {verifierSpec : OracleSpec κ}
    {s : Protocol} {S : Type} {T : Path s → Type} {Out : Transcript plainSig s → Type}
    [MeasurableSpace S] [MeasurableSpace (Outcome plainSig s Out T)]
    (V : Verifier verifierSpec s S T)
    (oracle : StatefulOracle (ambient + challengeSpec plainSig s))
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (_ : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (_ : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    AdversaryModel S (Outcome plainSig s Out T) :=
  .ofFamily (fun _ => Prover plainSig (unifSpec + ambient) s Out)
    (fun stmt adv => 𝒟[experiment oracle (V.runWithCoins stmt adv embedding)])
    (fun _ _ => evalDist_apply_univ_le_one _)

/-- The classical oracle model tags every prover with its statement and input oracle data.

The verifier reaches the world through a lawful inclusion that sends distinct queries to distinct
world queries. It obtains the input oracle data through its declared query interface. -/
noncomputable def OracleVerifier.classicalModel {ι : Type}
    {ambient : OracleSpec ι}
    {κ : Type} {verifierSpec : OracleSpec κ}
    {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle}
    {outputs : Path s → OracleBundle}
    {Out : Transcript oracleSig s → Type}
    [MeasurableSpace (S × inputs.Data)]
    [MeasurableSpace (Outcome oracleSig s Out (OracleVerifier.Output T outputs))]
    (V : OracleVerifier verifierSpec s S T inputs outputs)
    (oracle : StatefulOracle (ambient + challengeSpec oracleSig s))
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (_ : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (_ : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    AdversaryModel (S × inputs.Data)
      (Outcome oracleSig s Out (OracleVerifier.Output T outputs)) :=
  .ofFamily (fun _ => Prover oracleSig (unifSpec + ambient) s Out)
    (fun stmt adv => 𝒟[experiment oracle (V.runWithCoins stmt.1 stmt.2 adv embedding)])
    (fun _ _ => evalDist_apply_univ_le_one _)

end Interactive
