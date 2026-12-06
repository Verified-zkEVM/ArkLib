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
# Adversary models and the classical experiment

The security notions of the interaction layer share one interface. An adversary model
(`AdversaryModel`) supplies a class of adversaries and the joint subprobability distribution of the
input statement and the completed outcome. An output judgement (`OutputJudgement`) reads the
verifier's verdict, the prover's claimed statement and an optional output witness from an outcome.
A rejected run has verdict `none`. A failed run contributes no mass.

The classical model (`Verifier.classicalModel`, `OracleVerifier.classicalModel`) contains every
prover with private coins. The slots are coins, world, and challenges in that order.
A verifier embeds its queries into the world. The stateful oracle answers world and challenge
queries, while private draws preserve its state.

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
  `AdversaryModel.ofFamily` gives the fixed-statement case. The classical models tag each prover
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
    (readWitness : ∀ obs : Outcome roles protocol ProverOut StmtOut, ∀ t,
      obs.2.2 = some t → Option WitOut) :
    OutputJudgement (Outcome roles protocol ProverOut StmtOut) StmtOut WitOut where
  verdict obs := obs.2.2
  proverStatement obs := readStatement obs.1 obs.2.1
  witness := readWitness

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

end stages

/-- Specialize `uniformSampleImpl` to protocol challenges. `StatefulOracle.fresh` uses the same
uniform handler. -/
@[simps!]
def challengeQueryImpl {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly)
    (protocol : FreeM P PUnit) [∀ c, SampleableType (challengeSpec roles protocol c)] :
    QueryImpl (challengeSpec roles protocol) ProbComp :=
  uniformSampleImpl

/-- Lift a verifier's world queries through its declared inclusion, retaining the decision's
access to the input oracles and oracle messages. -/
def OracleVerifier.liftWorld {ι κ : Type} {verifierSpec : OracleSpec ι} {ambient : OracleSpec κ}
    {protocol : OracleProtocol} {StmtIn : Type} {StmtOut : Type}
    {inputOracles : OracleBundle} {outputOracles : OracleBundle}
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles :=
  letI := embedding
  { verify := fun stmt view => OptionT.mk
      (liftComp (V.verify stmt view).run (ambient + (pathBundle inputOracles protocol
        view.path).spec))
    outputMap := V.outputMap }

/-- Answering the bundle queries commutes with adding an unused private coin slot. -/
theorem OracleVerifier.verifyWith_liftWorld_coins {ι : Type} {ambient : OracleSpec ι}
    {protocol : OracleProtocol} {StmtIn : Type} {StmtOut : Type}
    {inputOracles : OracleBundle} {outputOracles : OracleBundle}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles) (stmt : StmtIn)
    (view : ViewTranscript protocol) (data : (pathBundle inputOracles protocol view.path).Data) :
    (V.liftWorld (ambient := unifSpec + ambient)).verifyWith stmt view data =
      liftComp (V.verifyWith stmt view data) (unifSpec + ambient) := by
  rw [OracleVerifier.verifyWith, OracleVerifier.verifyWith, OracleVerifier.liftWorld]
  simp only [OptionT.run_mk, liftComp_def]
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  congr 1
  ext q
  rcases q with q | q
  · change simulateQ _ (liftM (((unifSpec + ambient) + (pathBundle inputOracles protocol
    view.path).spec).query
        (.inl (.inr q)))) = simulateQ _ (liftM (ambient.query q))
    rw [simulateQ_spec_query, simulateQ_spec_query]
    rfl
  · change simulateQ _ (liftM (((unifSpec + ambient) + (pathBundle inputOracles protocol
    view.path).spec).query
        (.inr q))) = simulateQ (QueryImpl.ofLift ambient (OracleComp (unifSpec + ambient)))
        (pure ((pathBundle inputOracles protocol view.path).answer data q) : OracleComp ambient _)
    rw [simulateQ_spec_query, simulateQ_pure]
    rfl

/-- Answering the bundle queries commutes with lifting the world queries along an inclusion. -/
theorem OracleVerifier.verifyWith_liftWorld {ι κ : Type} {verifierSpec : OracleSpec.{0, 0} κ}
    {ambient : OracleSpec.{0, 0} ι} {protocol : OracleProtocol} {StmtIn : Type} {StmtOut : Type}
    {inputOracles : OracleBundle} {outputOracles : OracleBundle}
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
    (embedding : verifierSpec ⊂ₒ ambient) (stmt : StmtIn) (view : ViewTranscript protocol)
    (data : (pathBundle inputOracles protocol view.path).Data) :
    (V.liftWorld embedding).verifyWith stmt view data =
      liftComp (V.verifyWith stmt view data) ambient := by
  rw [OracleVerifier.verifyWith, OracleVerifier.verifyWith, OracleVerifier.liftWorld]
  simp only [OptionT.run_mk, liftComp_def]
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  congr 1
  ext q
  rcases q with q | q
  · simp only [QueryImpl.addLift_def, QueryImpl.liftTarget_self, QueryImpl.apply_compose]
    rw [show (liftM ((verifierSpec + (pathBundle inputOracles protocol view.path).spec).query
        (.inl q)) : OracleComp (ambient + (pathBundle inputOracles protocol view.path).spec) _) =
        liftM (OracleQuery.mk (spec := ambient + (pathBundle inputOracles protocol view.path).spec)
          (.inl (embedding.onQuery q)) (embedding.onResponse q)) from rfl, simulateQ_query]
    change _ = (liftM (embedding.monadLift (verifierSpec.query q)) : OracleComp ambient _)
    rw [embedding.liftM_eq_lift]
    rfl
  · simp only [QueryImpl.addLift_def, QueryImpl.liftTarget_self, QueryImpl.apply_compose]
    rw [show (liftM ((verifierSpec + (pathBundle inputOracles protocol view.path).spec).query
        (.inr q)) : OracleComp (ambient + (pathBundle inputOracles protocol view.path).spec) _) =
        liftM (OracleQuery.mk (spec := ambient + (pathBundle inputOracles protocol view.path).spec)
          (.inr q) id) from rfl, simulateQ_query]
    rfl

/-- The identity inclusion preserves the oracle verifier. -/
@[simp] theorem OracleVerifier.liftWorld_self {ι : Type} {ambient : OracleSpec ι}
    {protocol : OracleProtocol} {StmtIn : Type} {StmtOut : Type}
    {inputOracles : OracleBundle} {outputOracles : OracleBundle}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles) :
    V.liftWorld (ambient := ambient) = V := by
  cases V
  unfold OracleVerifier.liftWorld
  congr
  funext stmt view
  rename_i verify outputMap
  apply congrArg OptionT.mk
  calc
    _ = simulateQ (QueryImpl.id' _) (verify stmt view).run := by
      rw [liftComp_def]
      congr 1
      ext q
      cases q <;> rfl
    _ = _ := simulateQ_id' _

/-- Run a prover with private coins and embed the verifier's ambient queries into the world.
The run orders its slots as coins, world and challenges. The verifier's remaining decision queries
are answered from the input data and the oracle messages. -/
def OracleVerifier.runWithCoins {ι κ : Type} {verifierSpec : OracleSpec ι}
    {ambient : OracleSpec κ}
    {protocol : OracleProtocol} {StmtIn : Type} {StmtOut : Type}
    {inputOracles : OracleBundle} {outputOracles : OracleBundle}
    {ProverOut : OracleTranscript protocol → Type}
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
      (stmt : StmtIn) (data : inputOracles.Data)
    (p : OracleProverStrategy (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    OracleComp (unifSpec + (ambient + challengeSpec oracleRoles protocol))
      (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut outputOracles)) :=
  let V' := V.liftWorld embedding
  Sigma.fst <$> V'.executeWith stmt data
    (ITrace := PUnit) (DTrace := fun _ => PUnit)
    (fun action => (fun result => (result, PUnit.unit)) <$> action)
    (p.simulate QueryImpl.proverWithCoins)
    (sampler oracleRoles protocol QueryImpl.challengeWithCoins)
    (fun view pathData => (fun verdict => (verdict, PUnit.unit)) <$>
      simulateQ (QueryImpl.addLift
        (QueryImpl.verifierWithCoins (ambient := ambient) (chal := challengeSpec oracleRoles
          protocol))
        ((pathBundle inputOracles protocol view.path).answer pathData)) (V'.verify stmt view).run)

/-- `OracleVerifier.runWithCoins` runs the prover against the sampler, then answers the decision's
world queries through the verifier's embedding and its bundle queries from the run's data.
An accepted verdict includes the output oracle data computed by `outputMap`. -/
theorem OracleVerifier.runWithCoins_eq {ι κ : Type} {verifierSpec : OracleSpec ι}
    {ambient : OracleSpec κ} {protocol : OracleProtocol} {StmtIn : Type} {StmtOut : Type}
    {inputOracles : OracleBundle} {outputOracles : OracleBundle}
    {ProverOut : OracleTranscript protocol → Type}
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
      (stmt : StmtIn) (data : inputOracles.Data)
    (p : OracleProverStrategy (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    V.runWithCoins stmt data p embedding = (do
      let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run protocol
        (p.simulate QueryImpl.proverWithCoins) (sampler oracleRoles protocol
          QueryImpl.challengeWithCoins)
      let view := toView protocol tr
      let pathData : (pathBundle inputOracles protocol view.path).Data :=
        (data, viewMessages protocol tr)
      let verdict ← simulateQ
        (QueryImpl.addLift
          (QueryImpl.verifierWithCoins (ambient := ambient) (chal := challengeSpec oracleRoles
            protocol))
          ((pathBundle inputOracles protocol view.path).answer pathData))
        ((V.liftWorld embedding).verify stmt view).run
      pure ⟨tr, out, verdict.map fun t => (t, (V.outputMap stmt view).f pathData)⟩) := by
  unfold OracleVerifier.runWithCoins OracleVerifier.executeWith
  simp only [_root_.map_bind, bind_map_left]
  rfl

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
    {protocol : Protocol} {StmtIn : Type} {StmtOut : Type} {ProverOut : Transcript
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

/-- The full `OracleVerifier.runWithCoins` program equals the run of the verifier lifted through
`embedding` and then past the coin slot, with its queries reassociated. -/
theorem OracleVerifier.runWithCoins_eq_reassocRight {ι κ : Type}
    {verifierSpec : OracleSpec ι} {ambient : OracleSpec κ}
    {protocol : OracleProtocol} {StmtIn : Type} {StmtOut : Type}
    {inputOracles : OracleBundle} {outputOracles : OracleBundle}
    {ProverOut : OracleTranscript protocol → Type}
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
      (stmt : StmtIn) (data : inputOracles.Data)
    (p : OracleProverStrategy (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    V.runWithCoins stmt data p embedding =
      simulateQ QueryImpl.reassocRight
        (((V.liftWorld embedding).liftWorld (ambient := unifSpec + ambient)).run stmt data p) := by
  rw [OracleVerifier.runWithCoins_eq V stmt data p embedding, OracleVerifier.run_eq,
    simulateQ_bind]
  congr 1
  · exact (reassocRight_run _ ⟨fun q =>
        liftM (((unifSpec + ambient) + challengeSpec oracleRoles protocol).query (.inr q))⟩
      (fun _ => rfl) (fun _ => rfl) p).symm
  funext result
  obtain ⟨tr, out, ⟨⟩⟩ := result
  simp only [simulateQ_bind, simulateQ_pure]
  congr 1
  let answer := (pathBundle inputOracles protocol (toView protocol tr).path).answer (data,
    viewMessages protocol tr)
  have routeAnswers :
      simulateQ (QueryImpl.reassocRight (a := unifSpec) (b := ambient)
        (c := challengeSpec oracleRoles protocol)) (simulateQ
        (QueryImpl.addLift
          (⟨fun q =>
            liftM (((unifSpec + ambient) + challengeSpec oracleRoles protocol).query (.inl q))⟩ :
            QueryImpl _ (OracleComp ((unifSpec + ambient) + challengeSpec oracleRoles protocol)))
          answer) (((V.liftWorld embedding).liftWorld (ambient := unifSpec + ambient)).verify
            stmt (toView protocol tr)).run) =
      simulateQ (QueryImpl.addLift
        (QueryImpl.proverWithCoins (ambient := ambient) (chal := challengeSpec oracleRoles
          protocol))
          answer)
        (((V.liftWorld embedding).liftWorld (ambient := unifSpec + ambient)).verify
          stmt (toView protocol tr)).run := by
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
    {protocol : Protocol} {StmtIn : Type} {StmtOut : Type} {ProverOut : Transcript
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

/-- Giving an oracle prover access to an unused coin slot preserves the program and its queries. -/
theorem OracleVerifier.runWithCoins_liftProver {ι : Type} {ambient : OracleSpec ι}
    {protocol : OracleProtocol} {StmtIn : Type} {StmtOut : Type}
    {inputOracles : OracleBundle} {outputOracles : OracleBundle}
    {ProverOut : OracleTranscript protocol → Type}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles) (stmt : StmtIn)
      (data : inputOracles.Data)
    (p : OracleProverStrategy ambient protocol ProverOut) :
    V.runWithCoins stmt data p.withCoins =
      liftComp (V.run stmt data p) (unifSpec + (ambient + challengeSpec oracleRoles protocol)) := by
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
  · let answer := (pathBundle inputOracles protocol (toView protocol tr).path).answer (data,
    viewMessages protocol tr) q
    change simulateQ _ (pure answer) = pure answer
    rw [simulateQ_pure]

/-- For a prover that uses only world queries, the coin-slot experiment equals the game that
interprets `V.run` with `oracle.impl` from the same initial state distribution. -/
theorem Verifier.experiment_runWithCoins_liftProver {ι : Type} {ambient : OracleSpec ι}
    {protocol : Protocol} {StmtIn : Type} {StmtOut : Type} {ProverOut : Transcript
      protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut) (stmt : StmtIn) (p : ProverStrategy ambient
      protocol ProverOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol)) :
    oracle.experiment (V.runWithCoins stmt p.withCoins) =
      oracle.runGame (simulateQ oracle.impl (V.run stmt p)) := by
  rw [V.runWithCoins_liftProver, StatefulOracle.experiment_liftComp]

/-- For an oracle prover that uses only world queries, the coin-slot experiment equals the
game that interprets `V.run` with `oracle.impl` from the same initial state distribution. -/
theorem OracleVerifier.experiment_runWithCoins_liftProver {ι : Type} {ambient : OracleSpec ι}
    {protocol' : OracleProtocol} {StmtIn : Type} {StmtOut : Type}
    {inputOracles : OracleBundle} {outputOracles : OracleBundle}
    {ProverOut : OracleTranscript protocol' → Type}
    (V : OracleVerifier ambient protocol' StmtIn StmtOut inputOracles outputOracles)
      (stmt : StmtIn) (data : inputOracles.Data)
    (p : OracleProverStrategy ambient protocol' ProverOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol')) :
    oracle.experiment (V.runWithCoins stmt data p.withCoins) =
      oracle.runGame (simulateQ oracle.impl (V.run stmt data p)) := by
  rw [V.runWithCoins_liftProver, StatefulOracle.experiment_liftComp]

/-- The classical model of a verifier `V`: every prover of the protocol with uniform private
coins and world queries is an adversary for a fixed input statement. The model tags each prover
with that statement and takes its outcome distribution from `V.runWithCoins` in
`StatefulOracle.experiment`.

The verifier reaches the world through a lawful inclusion that sends distinct queries to
distinct world queries. -/
noncomputable def Verifier.classicalModel {ι : Type} {ambient : OracleSpec ι}
    {κ : Type} {verifierSpec : OracleSpec κ}
    {protocol' : Protocol} {StmtIn : Type} {StmtOut : Type} {ProverOut :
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

/-- The classical model of an oracle verifier `V`: every prover of the protocol with uniform
private coins and world queries is an adversary for a fixed input, a statement paired with the
input oracle data. The model tags each prover with that input and takes its outcome distribution
from `V.runWithCoins` in `StatefulOracle.experiment`.

The verifier reaches the world through a lawful inclusion that sends distinct queries to distinct
world queries. It obtains the input oracle data through its declared query interface. -/
noncomputable def OracleVerifier.classicalModel {ι : Type}
    {ambient : OracleSpec ι}
    {κ : Type} {verifierSpec : OracleSpec κ}
    {protocol : OracleProtocol} {StmtIn : Type} {StmtOut : Type}
    {inputOracles : OracleBundle}
    {outputOracles : OracleBundle}
    {ProverOut : OracleTranscript protocol → Type}
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (_ : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (_ : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    AdversaryModel (StmtIn × inputOracles.Data)
      (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut outputOracles)) :=
  .ofFamily (fun _ => OracleProverStrategy (unifSpec + ambient) protocol ProverOut)
    (fun stmt adv => letI : MeasurableSpace (Outcome oracleRoles protocol ProverOut
        (OracleVerifier.Output StmtOut outputOracles)) := ⊤
      𝒟[oracle.experiment (V.runWithCoins stmt.1 stmt.2 adv embedding)])
    (fun _ _ => letI : MeasurableSpace (Outcome oracleRoles protocol ProverOut
        (OracleVerifier.Output StmtOut outputOracles)) := ⊤
      evalDist_apply_univ_le_one _)

end Interactive
