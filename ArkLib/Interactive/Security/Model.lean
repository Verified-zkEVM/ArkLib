/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.Verifier
public import ArkLib.Security.PrivateCoins
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import VCVio.OracleComp.StatefulOracle.Stages

/-!
# Adversary models and the non-adaptive experiment

The security notions of the interaction layer share one interface. An adversary model
(`AdversaryModel`) supplies a class of adversaries and the joint subprobability distribution of the
input statement and the completed outcome. An output judgement (`OutputJudgement`) reads the
verifier's verdict, the prover's claimed statement and an optional output witness from an outcome.
A rejected run has verdict `none`. A failed run contributes no mass.

The non-adaptive model (`Verifier.nonAdaptiveModel`, `OracleVerifier.nonAdaptiveModel`) contains
every prover with private coins, each run on a statement fixed in advance. For a plain verifier the
slots are coins, world, and challenges in that order, and the verifier embeds its queries into the
world. An oracle verifier queries only the input oracles and the oracle messages, so its run has
only coin and challenge slots. The stateful oracle answers world and challenge queries, while
private draws preserve its state. In the adaptive model (`Verifier.adaptiveModel`,
`Security/Adaptive.lean`) the prover chooses the statement. The unqualified notions
`Verifier.soundness` and `Verifier.knowledgeSoundness` use the adaptive model.

## How the pieces fit

A security game in a paper says: run the prover against the verifier, then ask whether some event
holds of the result. Here each part has its own definition.

* `Verifier.runWithCoins` produces an `Outcome` containing the transcript, prover output and
  verdict, with `none` for rejection. Its queries go to the private coin, world and challenge
  slots.
* `StatefulOracle.experiment` draws the initial state and runs one stage with
  `simulateQ oracle.withImports.impl program`. To sample independent public challenges, use
  `world.prod (.fresh _)` with the ambient oracle `world`. To share state across several
  stages, compose them in `StateT` and pass the game to `StatefulOracle.runGame`. The
  distribution of the result is `𝒟[...]`.
* In an adaptive `AdversaryModel`, the adversary chooses the input statement. Soundness and
  knowledge soundness bound events in its joint distribution with the outcome.
  `AdversaryModel.ofFamily` gives the fixed-statement case. The non-adaptive models tag each prover
  with its input and run `StatefulOracle.experiment` on that input.
* `OutputJudgement` names the event. It reads the verdict, the prover's output statement and the
  output witness from an outcome. `OutputJudgement.honest` is the completeness event, and
  `OutputJudgement.valid` is the acceptance event that knowledge soundness asks the extractor to
  explain.

-/

@[expose] public section

universe uA w

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec MeasureTheory
open scoped ENNReal

/-- Adversaries that choose the input statement, with the joint distribution of statement and
outcome. The distribution is a measure for the discrete measurable space `⊤` on the whole pair
type, so every set of statement–outcome pairs is an event. -/
structure AdversaryModel (StmtIn Outcome : Type) where
  /-- The adversaries in the model. -/
  Adv : Type w
  /-- The joint distribution of the chosen statement and the completed outcome. -/
  outcome : Adv → Measure[⊤] (StmtIn × Outcome)
  /-- Failed runs may leave the joint distribution with total mass below one. -/
  mass_le_one : ∀ adv, outcome adv Set.univ ≤ 1

/-- Tag each fixed-statement adversary and each outcome of its run with its input statement. -/
noncomputable def AdversaryModel.ofFamily {StmtIn Outcome : Type}
    (Adv : StmtIn → Type w) (outcome : (stmt : StmtIn) → Adv stmt → Measure[⊤] Outcome)
    (mass_le_one : ∀ stmt adv, outcome stmt adv Set.univ ≤ 1) : AdversaryModel StmtIn Outcome where
  Adv := (stmt : StmtIn) × Adv stmt
  outcome adv := @Measure.map _ _ ⊤ ⊤ (Prod.mk adv.1) (outcome adv.1 adv.2)
  mass_le_one adv := by
    let : MeasurableSpace Outcome := ⊤
    let : MeasurableSpace (StmtIn × Outcome) := ⊤
    simpa only [Measure.map_apply measurable_from_top MeasurableSet.univ, Set.preimage_univ]
      using mass_le_one adv.1 adv.2

/-- A tagged adversary gives a set of pairs the mass its fixed-statement outcome distribution
gives the outcomes paired with its statement. -/
theorem AdversaryModel.ofFamily_outcome_apply {StmtIn Outcome : Type}
    {Adv : StmtIn → Type w} {outcome : (stmt : StmtIn) → Adv stmt → Measure[⊤] Outcome}
    {mass_le_one : ∀ stmt adv, outcome stmt adv Set.univ ≤ 1} (stmt : StmtIn) (adv : Adv stmt)
    (s : Set (StmtIn × Outcome)) :
    (AdversaryModel.ofFamily Adv outcome mass_le_one).outcome ⟨stmt, adv⟩ s =
      outcome stmt adv (Prod.mk stmt ⁻¹' s) := by
  let : MeasurableSpace Outcome := ⊤
  let : MeasurableSpace (StmtIn × Outcome) := ⊤
  exact Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top

/-- Read the verifier verdict, optional prover claim and optional output witness from an
outcome. The witness decoder may read the statement the verifier accepts. -/
structure OutputJudgement (Outcome StmtOut WitOut : Type) where
  /-- The verifier's verdict, an output statement, or `none` for rejection. -/
  verdict : Outcome → Option StmtOut
  /-- The prover's claimed statement, if it supplies one. -/
  proverStatement : Outcome → Option StmtOut
  /-- Decode the prover's witness for an accepted statement, if the outcome supplies one. -/
  witness : ∀ obs stmt, verdict obs = some stmt → Option WitOut

/-- Judge an actual outcome using its verifier verdict and decoded prover output. -/
def OutputJudgement.ofOutcome {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly} {protocol : FreeM P PUnit}
    {ProverOut : Generic.Transcript roles protocol → Type} {StmtOut WitOut : Type}
    (readStatement : ∀ tr, ProverOut tr → Option StmtOut)
    (witness : ∀ obs : Outcome roles protocol ProverOut StmtOut, ∀ t,
      obs.2.2 = some t → Option WitOut) :
    OutputJudgement (Outcome roles protocol ProverOut StmtOut) StmtOut WitOut where
  verdict obs := obs.2.2
  proverStatement obs := readStatement obs.1 obs.2.1
  witness := witness

/-- The verifier accepts with an output statement `stmt`, and `stmt` with the outcome's output
witness is in the relation `R`. `AdversaryModel.knowledgeSoundness` bounds the probability that
this event holds while the extractor finds no valid input witness. -/
def OutputJudgement.valid {Outcome StmtOut WitOut : Type}
    (J : OutputJudgement Outcome StmtOut WitOut) (R : Set (StmtOut × WitOut)) (obs : Outcome) :
    Prop :=
  ∃ stmt, ∃ h : J.verdict obs = some stmt,
    ∃ wit, J.witness obs stmt h = some wit ∧ (stmt, wit) ∈ R

/-- The verifier accepts the prover's claimed statement, and the decoded witness is related to
that statement by `R`. -/
def OutputJudgement.honest {Outcome StmtOut WitOut : Type}
    (J : OutputJudgement Outcome StmtOut WitOut) (R : Set (StmtOut × WitOut)) (obs : Outcome) :
    Prop :=
  ∃ stmt, ∃ h : J.verdict obs = some stmt,
    J.proverStatement obs = some stmt ∧
    ∃ wit, J.witness obs stmt h = some wit ∧ (stmt, wit) ∈ R

section stages

variable {ι κ α : Type} {spec : OracleSpec ι}

/-- A private sample has the uniform distribution and leaves the oracle state unchanged. -/
theorem simulateQ_withImports_samplePrivateUniform (oracle : StatefulOracle unifSpec spec)
    (β : Type) [SampleableType β] (state : oracle.State) :
    (simulateQ oracle.withImports.impl (samplePrivateUniform β)).run state =
      (fun x => (x, state)) <$> ($ᵗ β : ProbComp β) := by
  change (simulateQ ((QueryImpl.id' unifSpec).liftTarget (StateT oracle.State ProbComp) +
    oracle.impl) (liftComp ($ᵗ β) (unifSpec + spec))).run state = _
  rw [QueryImpl.simulateQ_add_liftComp_left, simulateQ_liftTarget, simulateQ_id']
  simp [map_eq_bind_pure_comp]

/-- Routing world queries before running a stage gives the same result and state as the routed
oracle. The coin queries use the same uniform handler in both stages. -/
theorem simulateQ_withImports_route {other : OracleSpec κ} (oracle : StatefulOracle unifSpec spec)
    (routing : QueryImpl other (OracleComp spec)) (program : OracleComp (unifSpec + other) α) :
    simulateQ oracle.withImports.impl (simulateQ routing.routeWithCoins program) =
      simulateQ (oracle.route routing).withImports.impl program := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (q | q)
  · exact simulateQ_spec_query oracle.withImports.impl (.inl q)
  · exact QueryImpl.simulateQ_add_liftComp_right _ oracle.impl (routing q)

/-- The experiment of a stateless handler answers the coin queries directly and the other
queries with the handler. -/
theorem experiment_ofStateless (draw : QueryImpl spec ProbComp)
    (program : OracleComp (unifSpec + spec) α) :
    (StatefulOracle.ofStateless draw).experiment program =
      simulateQ (QueryImpl.id' unifSpec + draw) program := by
  have handler : (StatefulOracle.ofStateless draw).withImports.impl =
      (QueryImpl.id' unifSpec + draw).liftTarget (StateT PUnit ProbComp) := by
    ext (q | q) : 1 <;> apply StateT.ext <;> rintro ⟨⟩ <;>
      simp [QueryImpl.Stateful.ofStateless]
  rw [StatefulOracle.experiment, handler, simulateQ_liftTarget]
  simp [StatefulOracle.runGame]

/-- Running a coin-enabled program against a product with a stateless handler updates only the
first factor's state and leaves the unit state unchanged. Private coin queries use the uniform
handler on the left of the combined public handler. -/
theorem run_simulateQ_withImports_prod_ofStateless {other : OracleSpec κ}
    (world : StatefulOracle unifSpec spec) (answers : QueryImpl other ProbComp)
    (program : OracleComp (unifSpec + (spec + other)) α) (state : world.State) (u : PUnit) :
    (simulateQ (world.prod (.ofStateless answers)).withImports.impl program).run (state, u) =
      (fun z => (z.1, z.2, u)) <$>
        (simulateQ (unifSpec.passthrough +
          (world.impl.addLift answers : QueryImpl _ (StateT world.State ProbComp))) program).run
          state := by
  refine (map_run_simulateQ_eq_of_query_map_eq _ _ (·, u) (fun t s => ?_) program state).symm
  rcases t with t | t | t
  · simp [QueryImpl.passthrough_add, Functor.map_map]
  · rfl
  · simp [QueryImpl.passthrough_add, QueryImpl.parallelStateT_apply,
      QueryImpl.Stateful.ofStateless, QueryImpl.addLift_def, Functor.map_map]

/-- A product with a stateless handler runs a coin-enabled program in the first factor's state
alone. Private coin queries use the uniform handler on the left of the combined public handler. -/
theorem experiment_prod_ofStateless {other : OracleSpec κ}
    (world : StatefulOracle unifSpec spec) (answers : QueryImpl other ProbComp)
    (program : OracleComp (unifSpec + (spec + other)) α) :
    (world.prod (.ofStateless answers)).experiment program =
      world.runGame (simulateQ (unifSpec.passthrough +
        (world.impl.addLift answers : QueryImpl _ (StateT world.State ProbComp))) program) := by
  simp only [StatefulOracle.experiment, StatefulOracle.runGame, StatefulOracle.prod,
    StatefulOracle.ofStateless, StatefulOracle.ofHandler, bind_assoc]
  refine bind_congr fun state => ?_
  exact (congrArg (Prod.fst <$> ·)
    (run_simulateQ_withImports_prod_ofStateless world answers program state PUnit.unit)).trans
    (Functor.map_map _ _ _)

end stages

/-- Specialize `uniformSampleImpl` to protocol challenges. `StatefulOracle.fresh` uses the same
uniform handler. -/
@[simps!]
def challengeQueryImpl {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly)
    (protocol : FreeM P PUnit) [∀ c, SampleableType (challengeSpec roles protocol c)] :
    QueryImpl (challengeSpec roles protocol) ProbComp :=
  uniformSampleImpl

/-- Reassociating a prover and sampler run routes their queries to coins, world and challenges. -/
theorem reassocRight_run {ι : Type} {ambient : OracleSpec ι} {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly0} {protocol : FreeM P Unit}
    {ProverOut : Generic.Transcript roles protocol → Type}
    (proverRoute : QueryImpl (unifSpec + ambient)
      (OracleComp ((unifSpec + ambient) + challengeSpec roles protocol)))
    (challengeRoute : QueryImpl (challengeSpec roles protocol)
      (OracleComp ((unifSpec + ambient) + challengeSpec roles protocol)))
    (prover_query : ∀ q, proverRoute q =
      liftM (((unifSpec + ambient) + challengeSpec roles protocol).query (.inl q)))
    (challenge_query : ∀ q, challengeRoute q =
      liftM (((unifSpec + ambient) + challengeSpec roles protocol).query (.inr q)))
    (p : Generic.ProverStrategy roles (unifSpec + ambient) protocol ProverOut) :
    simulateQ QueryImpl.reassocRight
      (Interaction.TwoParty.Lens.run protocol (p.simulate proverRoute) (sampler roles protocol
        challengeRoute)) =
      Interaction.TwoParty.Lens.run protocol (p.simulate QueryImpl.proverWithCoins)
        (sampler roles protocol QueryImpl.challengeWithCoins) := by
  rw [simulateQ_run_simulate_sampler]
  have hp : (⟨fun q => simulateQ QueryImpl.reassocRight (proverRoute q)⟩ :
      QueryImpl (unifSpec + ambient) _) = QueryImpl.proverWithCoins := by
    ext q
    rw [QueryImpl.mk_apply, prover_query, simulateQ_spec_query]
    rfl
  have hc : (fun q => simulateQ QueryImpl.reassocRight (challengeRoute q)) =
      (QueryImpl.challengeWithCoins (ambient := ambient) (chal := challengeSpec roles
        protocol)).toFun := by
    funext q
    rw [challenge_query, simulateQ_spec_query]
    rfl
  rw [hp, hc]

/-- Lifting the verifier and reassociating the resulting run gives the same coin-aware run. -/
theorem Verifier.runWithCoins_eq_reassocRight {ι κ : Type}
    {verifierSpec : OracleSpec ι} {ambient : OracleSpec κ}
    {protocol : ProtocolSpec} {StmtIn : Type} {StmtOut : Type} {ProverOut : Transcript
      protocol → Type}
    (V : Verifier verifierSpec protocol StmtIn StmtOut) (stmt : StmtIn) (p : ProverStrategy
      (unifSpec + ambient) protocol ProverOut)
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

/-- Add the unused coin slot either before or after running the prover and challenge sampler.
Both programs route the same world and challenge queries. -/
theorem liftComp_run_liftProver {ι : Type} {ambient : OracleSpec ι} {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly0} {protocol : FreeM P Unit}
    {ProverOut : Generic.Transcript roles protocol → Type}
    (proverRoute : QueryImpl ambient (OracleComp (ambient + challengeSpec roles protocol)))
    (challengeRoute : (q : ChallengeNode roles protocol) →
      OracleComp (ambient + challengeSpec roles protocol) (challengeSpec roles protocol q))
    (prover_query : ∀ q, proverRoute q =
      liftM ((ambient + challengeSpec roles protocol).query (.inl q)))
    (challenge_query : ∀ q,
      challengeRoute q = liftM ((ambient + challengeSpec roles protocol).query (.inr q)))
    (p : Generic.ProverStrategy roles ambient protocol ProverOut) :
    liftComp (Interaction.TwoParty.Lens.run protocol (p.simulate proverRoute)
      (sampler roles protocol challengeRoute)) (unifSpec + (ambient + challengeSpec roles
        protocol)) =
      Interaction.TwoParty.Lens.run protocol
        (Generic.ProverStrategy.simulate QueryImpl.proverWithCoins p.withCoins)
        (sampler roles protocol QueryImpl.challengeWithCoins) := by
  rw [liftComp_def, simulateQ_run_simulate_sampler, Generic.ProverStrategy.simulate_simulate]
  congr 1
  · apply congrArg (fun handler => Generic.ProverStrategy.simulate handler p)
    ext q
    simp only [prover_query]
    change simulateQ _ (liftM ((ambient + challengeSpec roles protocol).query (.inl q))) =
      simulateQ _ (liftM ((unifSpec + ambient).query (.inr q)))
    rw [simulateQ_spec_query, simulateQ_spec_query]
    rfl
  · congr 1
    funext q
    rw [challenge_query, simulateQ_spec_query]
    rfl

/-- Giving a prover access to an unused coin slot preserves the program and its query order. -/
theorem Verifier.runWithCoins_liftProver {ι : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} {StmtIn : Type} {StmtOut : Type} {ProverOut : Transcript
      protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut) (stmt : StmtIn) (p : ProverStrategy ambient
      protocol ProverOut) :
    V.runWithCoins stmt p.withCoins =
      liftComp (V.run stmt p) (unifSpec + (ambient + challengeSpec plainRoles protocol)) := by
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

/-- For a prover that uses only world queries, the coin-slot experiment equals the game that
interprets `V.run` with `oracle.impl` from the same initial state distribution. -/
theorem Verifier.experiment_runWithCoins_liftProver {ι : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} {StmtIn : Type} {StmtOut : Type} {ProverOut : Transcript
      protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut) (stmt : StmtIn) (p : ProverStrategy ambient
      protocol ProverOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol)) :
    oracle.experiment (V.runWithCoins stmt p.withCoins) =
      oracle.runGame (simulateQ oracle.impl (V.run stmt p)) := by
  rw [V.runWithCoins_liftProver, StatefulOracle.experiment_liftComp]

/-- The non-adaptive model of a verifier `V`: every prover of the protocol with uniform private
coins and world queries is an adversary for a fixed input statement. The model tags each prover
with that statement and takes its outcome distribution from `V.runWithCoins` in
`StatefulOracle.experiment`.

The verifier reaches the world through a lawful inclusion that sends distinct queries to
distinct world queries. -/
noncomputable def Verifier.nonAdaptiveModel {ι : Type} {ambient : OracleSpec ι}
    {κ : Type} {verifierSpec : OracleSpec κ}
    {protocol' : ProtocolSpec} {StmtIn : Type} {StmtOut : Type} {ProverOut :
      Transcript protocol' → Type}
    (V : Verifier verifierSpec protocol' StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol'))
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (_ : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (_ : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    AdversaryModel StmtIn (Outcome plainRoles protocol' ProverOut StmtOut) :=
  .ofFamily (fun _ => ProverStrategy (unifSpec + ambient) protocol' ProverOut)
    (fun stmt adv => letI : MeasurableSpace (Outcome plainRoles protocol' ProverOut StmtOut) := ⊤
      𝒟[oracle.experiment (V.runWithCoins stmt adv embedding)])
    (fun _ _ => letI : MeasurableSpace (Outcome plainRoles protocol' ProverOut StmtOut) := ⊤
      evalDist_apply_univ_le_one _)

/-- Lifting the verifier preserves the outcome distribution for each tagged prover. -/
theorem Verifier.nonAdaptiveModel_liftWorld {ι κ : Type}
    {verifierSpec : OracleSpec ι} {ambient : OracleSpec κ}
    {protocol : ProtocolSpec} {StmtIn StmtOut : Type} {ProverOut : Transcript protocol → Type}
    (V : Verifier verifierSpec protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (embedding : verifierSpec ⊂ₒ ambient)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding)
    (injective : Function.Injective embedding.onQuery) :
    (V.liftWorld embedding).nonAdaptiveModel (ProverOut := ProverOut) oracle =
      V.nonAdaptiveModel oracle embedding lawful injective := by
  simp only [Verifier.nonAdaptiveModel, Verifier.runWithCoins_liftWorld]

/-- The non-adaptive model of an oracle verifier `V`: every prover of the protocol with uniform
private coins is an adversary for a fixed input, a statement paired with the input oracle data. The
model tags each prover with that input and takes its outcome distribution from `V.run` in
`StatefulOracle.experiment`, where `oracle` answers the challenge queries. The verifier queries
only the input oracles and the oracle messages, which the run answers from the input data and
the transcript. -/
noncomputable def OracleVerifier.nonAdaptiveModel
    {protocol : OracleProtocolSpec} {StmtIn : Type} {StmtOut : Type}
    {inputOracles : OracleBundle}
    {outputOracles : OracleBundle}
    {ProverOut : OracleTranscript protocol → Type}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol)) :
    AdversaryModel (StmtIn × inputOracles.Data)
      (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut outputOracles)) :=
  .ofFamily (fun _ => OracleProverStrategy unifSpec protocol ProverOut)
    (fun stmt adv => letI : MeasurableSpace (Outcome oracleRoles protocol ProverOut
        (OracleVerifier.Output StmtOut outputOracles)) := ⊤
      𝒟[oracle.experiment (V.run stmt.1 stmt.2 adv)])
    (fun _ _ => letI : MeasurableSpace (Outcome oracleRoles protocol ProverOut
        (OracleVerifier.Output StmtOut outputOracles)) := ⊤
      evalDist_apply_univ_le_one _)

end Interactive
