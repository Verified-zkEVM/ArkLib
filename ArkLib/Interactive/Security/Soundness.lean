/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.ToPlain
public import ArkLib.Interactive.Security.Model

/-!
# Non-adaptive soundness

Soundness bounds the probability that a prover convinces the verifier of a false statement.
[ChiesaYogev2024] (Definitions 13.1.2 and 23.1.2) defines soundness for a proof of a relation
`R`. For every `x ∉ L(R)` and every malicious prover `P*`, the proof must satisfy
`Pr[⟨P*, V(x)⟩ = 1] ≤ ε(x)`. This textbook definition fixes the statement before the prover runs,
so this file calls it non-adaptive soundness (`Verifier.nonAdaptiveSoundness`). The Lean
definition generalizes it to reductions. A verifier `V` is non-adaptively sound for languages
`L_in`, `L_out` with error `ε` if the following bound holds for every `x ∉ L_in` and every
prover `P*`.
```text
Pr[ V accepts with an output statement x' ∈ L_out ]  ≤  ε.
```
For a proof, `L_out` contains every output, and the event is just "V accepts". The legacy layer
states the reduction form as `Verifier.soundness` in `ArkLib/OracleReduction/Security/Basic.lean`.

The unqualified `Verifier.soundness` (`Security/Adaptive.lean`) is the adaptive notion: the
prover chooses the statement with private coins and world queries before it interacts.
`Verifier.nonAdaptiveSoundness_of_soundness` shows that adaptive soundness with the world oracle
`world` implies non-adaptive soundness with the same error and fresh uniform challenges.
The implication need not hold for an arbitrary joint oracle. For example, a verifier
that accepts a false statement exactly
when its challenge bit is zero is adaptively sound with error ½. For a challenge oracle that always
returns zero, it is not non-adaptively sound with any error below 1.

## From the paper to the Lean definition

* **Languages.** Soundness reads only languages: `inputLanguage : Set StmtIn`, and
  `outputLanguage : Set StmtOut`. For a relation `R`, pass `R.language`, the statements with a
  witness (`Relation/Basic.lean`).
* **The provers.** For an `AdversaryModel` `M` (`Security/Model.lean`), `M.Adv` is the type of
  adversaries, and `M.outcome adv` is the joint distribution of the statement and the outcome. In
  an adaptive model the adversary chooses the statement. The non-adaptive model uses
  `AdversaryModel.ofFamily` to tag each prover strategy with its fixed input. The prover can use
  private state. The verifier-level definitions quantify over every prover output type.
* **The challenges.** `V.nonAdaptiveSoundness world` draws fresh uniform challenges.
  `V.nonAdaptiveSoundnessUsing world draw` pairs the ambient oracle with a supplied draw.
  `V.nonAdaptiveSoundnessWithOracle oracle` allows both kinds of query to share state.
  For an oracle verifier, omit `world`. Its stateful oracle handles only challenges.
* **The event.** For the statement `stmt` and the outcome `obs`, the event is
  `stmt ∉ inputLanguage ∧ ∃ stmtOut, verdict obs = some stmtOut ∧ stmtOut ∈ outputLanguage`.
  Rejection gives verdict `none`, and a failed run contributes no mass.
* **The bound.** `M.outcome adv event ≤ ε`. The statement and outcome spaces are discrete, so the
  event is measurable and its measure is the probability of the event. The book allows `ε(x)` to
  depend on the input. Lean uses a single `ε` for every false input.

`AdversaryModel.soundness` states the bound for any adversary model.
`Verifier.nonAdaptiveSoundness` and `OracleVerifier.nonAdaptiveSoundness` use the non-adaptive
model. For plain verifiers, `Verifier.nonAdaptiveSoundnessWithRun` and
`Verifier.nonAdaptiveSoundnessWithHandler` state the same bound with another interpretation of
oracle queries, and `Verifier.nonAdaptiveSoundness_iff_nonAdaptiveSoundnessWithRun` shows that the
two forms agree for the interpretation of the non-adaptive model.
`AdversaryModel.soundness_ofFamily_iff` recovers the per-statement bound for a family.
`Verifier.nonAdaptiveSoundness_iff` and `OracleVerifier.nonAdaptiveSoundness_iff` recover the
per-statement bound for their non-adaptive models.

The file ends with `validAcceptance`, the event "the verifier may accept this completed
transcript with a valid output". The round-by-round notions use it at the leaves.

The last section treats oracle verifiers. Non-adaptive soundness and `validAcceptance` of an
oracle verifier are the plain notions of `V.toPlain` (`Oracle/ToPlain.lean`), whose decision
queries no oracle. `OracleVerifier.nonAdaptiveSoundness_iff_nonAdaptiveModel` states non-adaptive
soundness for the runs of the oracle verifier itself. ArkLib has no adaptive model for oracle
verifiers, so `OracleVerifier.soundness` is not defined. Oracle `validAcceptance` reads the
decision of `V` as a value, and `toPlain_validAcceptance_iff` shows that it is
`Verifier.validAcceptanceWithImpl` for `V.toPlain` over any nonempty state of the empty spec.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

@[expose] public section

universe v v'

namespace Interactive
open PFunctor FreeM OracleComp
open scoped ENNReal MeasureTheory

/-- Every adversary chooses a statement `stmt` and produces an outcome `obs`. The probability
that `stmt ∉ inputLanguage` and the verdict accepts an output in `outputLanguage` is at most `ε`.
The model's distribution is a measure for the discrete measurable space `⊤`, so the event is
measurable and its measure is its probability. -/
def AdversaryModel.soundness {StmtIn Outcome StmtOut : Type}
    (M : AdversaryModel StmtIn Outcome) (inputLanguage : Set StmtIn)
    (outputLanguage : Set StmtOut) (verdict : Outcome → Option StmtOut) (ε : ℝ≥0∞) : Prop :=
  ∀ adv, M.outcome adv {(stmt, obs) : StmtIn × Outcome | stmt ∉ inputLanguage ∧
    ∃ stmtOut, verdict obs = some stmtOut ∧ stmtOut ∈ outputLanguage} ≤ ε

/-- Tagging a family gives the usual soundness bound for each statement outside the input
language. -/
theorem AdversaryModel.soundness_ofFamily_iff {StmtIn Outcome StmtOut : Type}
    {Adv : StmtIn → Type*} {outcome : (stmt : StmtIn) → Adv stmt → Measure[⊤] Outcome}
    {h : ∀ stmt adv, outcome stmt adv Set.univ ≤ 1} {inputLanguage : Set StmtIn}
    {outputLanguage : Set StmtOut} {verdict : Outcome → Option StmtOut} {ε : ℝ≥0∞} :
    (AdversaryModel.ofFamily Adv outcome h).soundness inputLanguage outputLanguage verdict ε ↔
      ∀ stmt ∉ inputLanguage, ∀ adv : Adv stmt,
        outcome stmt adv {obs | ∃ stmtOut, verdict obs = some stmtOut ∧
          stmtOut ∈ outputLanguage} ≤ ε := by
  unfold AdversaryModel.soundness
  constructor
  · intro hs stmt hf adv
    have := hs ⟨stmt, adv⟩
    rw [AdversaryModel.ofFamily_outcome_apply] at this
    simpa [Set.preimage, hf] using this
  · rintro hs ⟨stmt, adv⟩
    rw [AdversaryModel.ofFamily_outcome_apply]
    by_cases hf : stmt ∈ inputLanguage
    · simp [Set.preimage, hf]
    · simpa [Set.preimage, hf] using hs stmt hf adv

/-- Soundness of a plain verifier, with the run interpreted by `run` in any monad `m` that has a
probability semantics.

For every prover output type `ProverOut`, every `stmt ∉ inputLanguage` and every prover, the run
`V.run stmt prover` accepts with an output in `outputLanguage` with probability at most `ε`. A run
that fails in `m` adds no mass to this event. -/
def Verifier.nonAdaptiveSoundnessWithRun {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
    {StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (run : {α : Type} → OracleComp (ambient + challengeSpec plainRoles protocol) α → m α)
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (ε : ℝ≥0∞) : Prop :=
  ∀ (ProverOut : Transcript protocol → Type), ∀ stmt ∉ inputLanguage,
    ∀ prover : ProverStrategy ambient protocol ProverOut,
      Pr{let ⟨_, _, decision⟩ ← run (V.run stmt prover)}[
        ∃ stmtOut, decision = some stmtOut ∧ stmtOut ∈ outputLanguage] ≤ ε

/-- `Verifier.nonAdaptiveSoundnessWithRun` with the run's oracle queries answered by `handler`. -/
abbrev Verifier.nonAdaptiveSoundnessWithHandler {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
    {StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (handler : QueryImpl (ambient + challengeSpec plainRoles protocol) m)
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (ε : ℝ≥0∞) : Prop :=
  V.nonAdaptiveSoundnessWithRun (simulateQ handler) inputLanguage outputLanguage ε

/-- At the completed transcript `tr`, the verifier's decision accepts with an output in
`outputLanguage` with positive probability. `impl` answers the ambient queries in `m` and `run`
maps `m` into a monad with a probability semantics. -/
def Verifier.validAcceptanceWithRun {m : Type → Type v} {n : Type → Type v'}
    [Monad m] [Monad n] [EvalDistSemantics n]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
    {StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut) (impl : QueryImpl ambient m)
    (run : {α : Type} → m α → n α)
    (outputLanguage : Set StmtOut)
    (stmt : StmtIn) (tr : Transcript protocol) : Prop :=
  0 < Pr{let decision ← run (simulateQ impl
      (V.verify stmt tr).run)}[
        ∃ stmtOut, decision = some stmtOut ∧ stmtOut ∈ outputLanguage]

/-- `Verifier.validAcceptanceWithRun` when `impl` already lands in a monad with a probability
semantics. -/
def Verifier.validAcceptanceWithHandler {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
    {StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut) (impl : QueryImpl ambient m)
    (outputLanguage : Set StmtOut)
    (stmt : StmtIn) (tr : Transcript protocol) : Prop :=
  V.validAcceptanceWithRun impl (fun x => x) outputLanguage stmt tr

/-- Non-adaptive soundness of a plain verifier against every prover: `AdversaryModel.soundness`
for the non-adaptive model `V.nonAdaptiveModel oracle`, for every prover output type `ProverOut`.
Each prover receives a fixed input statement. This is the textbook definition [ChiesaYogev2024,
Definition 13.1.2]. `Verifier.soundness` (`Security/Adaptive.lean`) lets the prover choose the
statement. It implies this bound for fresh uniform challenges over the same ambient oracle
(`Verifier.nonAdaptiveSoundness_of_soundness`).

The oracle answers world and challenge queries. Every prover can also draw uniform private
coins. -/
abbrev Verifier.nonAdaptiveSoundnessWithOracle {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} {StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (ε : ℝ≥0∞) : Prop :=
  ∀ ProverOut : Transcript protocol → Type,
  (V.nonAdaptiveModel (ProverOut := ProverOut) oracle).soundness inputLanguage outputLanguage
    (fun obs => obs.2.2) ε

/-- Non-adaptive soundness with challenge draw `draw`. -/
abbrev Verifier.nonAdaptiveSoundnessUsing {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} {StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp)
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (ε : ℝ≥0∞) : Prop :=
  V.nonAdaptiveSoundnessWithOracle (world.prod (.ofStateless draw))
    inputLanguage outputLanguage ε

/-- Non-adaptive soundness with fresh uniform challenges. -/
abbrev Verifier.nonAdaptiveSoundness {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} {StmtOut : Type}
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    (V : Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (ε : ℝ≥0∞) : Prop :=
  V.nonAdaptiveSoundnessUsing world (challengeQueryImpl plainRoles protocol)
    inputLanguage outputLanguage ε

/-- Non-adaptive soundness bounds the outcome distribution separately for every statement outside
the input language. -/
theorem Verifier.nonAdaptiveSoundness_iff {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} {StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (ε : ℝ≥0∞) :
    V.nonAdaptiveSoundnessWithOracle oracle inputLanguage outputLanguage ε ↔
      ∀ (ProverOut : Transcript protocol → Type),
        letI : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut) := ⊤
        ∀ stmt ∉ inputLanguage,
          ∀ prover : ProverStrategy (unifSpec + ambient) protocol ProverOut,
            𝒟[oracle.experiment (V.runWithCoins stmt prover)]
              {⟨_, _, decision⟩ : Outcome plainRoles protocol ProverOut StmtOut |
                ∃ stmtOut, decision = some stmtOut ∧ stmtOut ∈ outputLanguage} ≤
              ε := by
  unfold Verifier.nonAdaptiveSoundnessWithOracle
  apply forall_congr'
  intro ProverOut
  exact AdversaryModel.soundness_ofFamily_iff

/-- For any joint ambient and challenge oracle, non-adaptive soundness holds at every larger
error. -/
theorem Verifier.nonAdaptiveSoundnessWithOracle_mono {ι StmtIn StmtOut : Type}
    {ambient : OracleSpec ι} {protocol : ProtocolSpec}
    {V : Verifier ambient protocol StmtIn StmtOut}
    {oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol)}
    {inputLanguage : Set StmtIn} {outputLanguage : Set StmtOut} {ε ε' : ℝ≥0∞}
    (h : V.nonAdaptiveSoundnessWithOracle oracle inputLanguage outputLanguage ε)
    (hε : ε ≤ ε') :
    V.nonAdaptiveSoundnessWithOracle oracle inputLanguage outputLanguage ε' := by
  rw [Verifier.nonAdaptiveSoundness_iff] at h ⊢
  intro ProverOut stmt hlang prover
  exact (h ProverOut stmt hlang prover).trans hε

/-- Non-adaptive soundness is equivalent to `nonAdaptiveSoundnessWithRun` for the verifier lifted
past the private coin slot, when the interpretation reassociates the run's queries before
evaluating the experiment of the non-adaptive model. -/
theorem Verifier.nonAdaptiveSoundness_iff_nonAdaptiveSoundnessWithRun {ι : Type} {StmtIn : Type}
    {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} {StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (ε : ℝ≥0∞) :
    V.nonAdaptiveSoundnessWithOracle oracle inputLanguage outputLanguage ε ↔
      (V.liftWorld (ambient := unifSpec + ambient) inferInstance).nonAdaptiveSoundnessWithRun
        (fun program => oracle.experiment program.reassocRight)
        inputLanguage outputLanguage ε := by
  rw [Verifier.nonAdaptiveSoundness_iff]
  unfold Verifier.nonAdaptiveSoundnessWithRun
  apply forall_congr'
  intro ProverOut
  let : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut) := ⊤
  simp only [prEvent_eq_evalDist_of_discrete, Verifier.runWithCoins_eq_reassocRight,
    Verifier.liftWorld_self, OracleComp.reassocRight]

/-- Non-adaptive soundness bounds each prover that uses only the world oracle. -/
theorem Verifier.nonAdaptiveSoundnessWithRun_of_nonAdaptiveSoundness {ι : Type} {StmtIn : Type}
    {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} {StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (ε : ℝ≥0∞)
    (h : V.nonAdaptiveSoundnessWithOracle oracle inputLanguage outputLanguage ε) :
    V.nonAdaptiveSoundnessWithRun (fun program => oracle.experiment (liftComp program _))
      inputLanguage outputLanguage ε := by
  intro ProverOut stmt hfalse p
  let : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut) := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  have bound := (V.nonAdaptiveSoundness_iff oracle inputLanguage outputLanguage ε).mp h ProverOut
    stmt hfalse
    (p.simulate (QueryImpl.ofLift ambient (OracleComp (unifSpec + ambient))))
  rwa [V.runWithCoins_liftProver] at bound

/-! ### Valid acceptance at a completed transcript

Round-by-round soundness looks at a completed transcript and asks whether the verifier may
accept it with a valid output. `Verifier.validAcceptance world` uses the handler `world.impl`.
The underlying `Verifier.validAcceptanceWithImpl` also applies to handlers with no initializer.
`OracleVerifier.validAcceptance` describes a decision that makes no ambient queries. -/

open OracleSpec Interaction Interaction.TwoParty.Lens MeasureTheory

/-- The verifier may accept the completed transcript `tr` with an output in `outputLanguage`.

"May" means: for some ambient state, the decision accepts with such an output with positive
probability. The state is existential because the interaction before the decision may have left
the ambient oracles in any state. -/
def Verifier.validAcceptanceWithImpl {ι σ : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec}
    {StmtOut : Type} (V : Verifier ambient protocol StmtIn StmtOut)
    (impl : QueryImpl ambient (StateT σ ProbComp)) (stmt : StmtIn) (tr : Transcript
      protocol)
    (outputLanguage : Set StmtOut) : Prop :=
  letI : MeasurableSpace (Option StmtOut) := ⊤
  ∃ state : σ, 0 < 𝒟[((simulateQ impl
    (V.verify stmt tr).run).run' state :
      ProbComp (Option StmtOut))]
        {decision | ∃ stmtOut, decision = some stmtOut ∧ stmtOut ∈ outputLanguage}

/-- The verifier can accept from some state of the ambient oracle. This state need not
occur in the support of the initial distribution. -/
abbrev Verifier.validAcceptance {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} {StmtOut : Type} (V : Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient) (stmt : StmtIn) (tr : Transcript protocol)
    (outputLanguage : Set StmtOut) : Prop :=
  V.validAcceptanceWithImpl world.impl stmt tr outputLanguage

/-- `validAcceptanceWithImpl` holds if and only if the support of the decision from some
ambient state contains an accepting result with a valid output. -/
theorem Verifier.validAcceptance_iff_support {ι σ : Type} {StmtIn : Type}
    {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtOut : Type} (V : Verifier
      ambient protocol StmtIn StmtOut)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (stmt : StmtIn) (tr : Transcript protocol)
    (outputLanguage : Set StmtOut) :
    V.validAcceptanceWithImpl impl stmt tr outputLanguage ↔
      ∃ state stmtOut final, (some stmtOut, final) ∈ support
        ((simulateQ impl (V.verify stmt tr).run).run state) ∧ stmtOut ∈ outputLanguage := by
  let : MeasurableSpace (Option StmtOut) := ⊤
  unfold Verifier.validAcceptanceWithImpl
  simp only [← prEvent_eq_evalDist _ _ measurable_from_top, prEvent_pos_iff,
    StateT.run'_eq, _root_.support_map, Set.mem_image]
  constructor
  · rintro ⟨state, v, ⟨⟨result, final⟩, hr, rfl⟩, t, rfl, ht⟩
    exact ⟨state, t, final, hr, ht⟩
  · rintro ⟨state, t, final, hr, ht⟩
    exact ⟨state, some t, ⟨(some t, final), hr, rfl⟩, t, rfl, ht⟩

/-- `validAcceptanceWithImpl` is `validAcceptanceWithRun` run from some ambient state. -/
theorem Verifier.validAcceptance_iff_validAcceptanceWithRun {ι σ : Type} {StmtIn : Type}
    {ambient : OracleSpec ι} {protocol : ProtocolSpec}
    {StmtOut : Type} (V : Verifier ambient protocol StmtIn StmtOut)
    (impl : QueryImpl ambient (StateT σ ProbComp)) (stmt : StmtIn) (tr : Transcript
      protocol)
    (outputLanguage : Set StmtOut) :
    V.validAcceptanceWithImpl impl stmt tr outputLanguage ↔
      ∃ state : σ, V.validAcceptanceWithRun impl (fun x => x.run' state)
        outputLanguage stmt tr := by
  unfold Verifier.validAcceptanceWithImpl Verifier.validAcceptanceWithRun
  dsimp only
  let : MeasurableSpace (Option StmtOut) := ⊤
  exact exists_congr fun state => by rw [prEvent_eq_evalDist_of_discrete]
/-! ### Oracle verifiers

Non-adaptive soundness and valid acceptance of an oracle verifier `V` are the plain notions of its
plain verifier `V.toPlain` (`Oracle/ToPlain.lean`), which queries no oracle and lives over the
empty spec `[]ₒ`. The input is a pair `(stmt, data)` of a statement and the data of the input
oracles, so `inputLanguage` is a set of such pairs. The output claim is the verifier's output
statement together with the data of its output oracles, read from the verifier's output map. An
indexed family of input oracles enters as `OracleBundle.ofIndexed A O`. A run of `V.toPlain`
queries the challenge at a plain node, and `OracleProtocolSpec.routeChallenges` sends that query to
the challenge query of `V` at the erased node (`ChallengeNode.erase`).

The lemmas `nonAdaptiveSoundness_iff` and `nonAdaptiveSoundness_iff_nonAdaptiveModel` state
non-adaptive soundness for the runs of `V` itself. Valid acceptance reads the decision of `V` as a
value, and `toPlain_validAcceptance_iff` relates it to
`Verifier.validAcceptanceWithImpl` for `V.toPlain`.
-/

namespace OracleProtocolSpec

/-- Routing the queries of a plain program with private coins and plain challenge queries, and
then running the experiment of `oracle`, is running the experiment of
`oracle.route (routeChallenges protocol)`. -/
theorem experiment_simulateQ_routeWithCoins (protocol : OracleProtocolSpec)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol)) {α : Type}
    (program : OracleComp (unifSpec + ([]ₒ + challengeSpec plainRoles protocol.toPlain)) α) :
    oracle.experiment (simulateQ (routeChallenges protocol).routeWithCoins program) =
      (oracle.route (routeChallenges protocol)).experiment program := by
  rw [StatefulOracle.experiment_eq_map_experimentWithState,
    StatefulOracle.experiment_eq_map_experimentWithState]
  exact congrArg (Prod.fst <$> ·) (StatefulOracle.experimentWithState_simulateQ oracle
    (routeChallenges protocol) program)

end OracleProtocolSpec

namespace OracleVerifier
variable {σ : Type} {StmtIn : Type} {protocol : OracleProtocolSpec}
  {StmtOut : Type} {inputOracles : OracleBundle}
  {outputOracles : OracleBundle}

/-- Non-adaptive soundness of an oracle verifier against every prover:
`Verifier.nonAdaptiveSoundnessWithOracle` for `V.toPlain`. Each plain node gets its challenge from
`oracle` at the erased node. Each prover receives a fixed input. `nonAdaptiveSoundness_iff`
states it for the runs of `V`. -/
abbrev nonAdaptiveSoundnessWithOracle
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (ε : ℝ≥0∞) : Prop :=
  V.toPlain.nonAdaptiveSoundnessWithOracle
    (oracle.route (OracleProtocolSpec.routeChallenges protocol))
    inputLanguage outputLanguage ε

/-- Non-adaptive soundness of the oracle verifier with the supplied challenge draw `draw`. -/
abbrev nonAdaptiveSoundnessUsing
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (ε : ℝ≥0∞) : Prop :=
  V.nonAdaptiveSoundnessWithOracle (.ofStateless draw) inputLanguage outputLanguage ε

/-- Non-adaptive soundness of the oracle verifier with fresh uniform challenges. -/
abbrev nonAdaptiveSoundness
    [∀ c, SampleableType (challengeSpec oracleRoles protocol c)]
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (ε : ℝ≥0∞) : Prop :=
  V.nonAdaptiveSoundnessUsing (challengeQueryImpl oracleRoles protocol)
    inputLanguage outputLanguage ε

/-- Non-adaptive soundness bounds the outcome distribution separately for every statement outside
the input language: for every prover with private coins, the run of `V` in the experiment of
`oracle` accepts with an output in `outputLanguage` with probability at most `ε`. -/
theorem nonAdaptiveSoundness_iff
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) (ε : ℝ≥0∞) :
    V.nonAdaptiveSoundnessWithOracle oracle inputLanguage outputLanguage ε ↔
      ∀ (ProverOut : OracleTranscript protocol → Type),
        letI : MeasurableSpace (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output
          StmtOut outputOracles)) := ⊤
        ∀ stmt ∉ inputLanguage,
          ∀ prover : OracleProverStrategy unifSpec protocol ProverOut,
            𝒟[oracle.experiment (V.run stmt.1 stmt.2 prover)]
              {⟨_, _, decision⟩ : Outcome oracleRoles protocol ProverOut
                  (OracleVerifier.Output StmtOut outputOracles) |
                ∃ stmtOut, decision = some stmtOut ∧ stmtOut ∈ outputLanguage} ≤
              ε := by
  rw [nonAdaptiveSoundnessWithOracle, Verifier.nonAdaptiveSoundness_iff]
  constructor
  · intro h ProverOut stmt hstmt prover
    let : MeasurableSpace (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
      outputOracles)) := ⊤
    let : MeasurableSpace (Outcome plainRoles protocol.toPlain
      (fun tr => ProverOut (protocol.ofPlainTranscript tr))
      (OracleVerifier.Output StmtOut outputOracles)) := ⊤
    have bound := h (fun tr => ProverOut (protocol.ofPlainTranscript tr)) stmt hstmt
      (protocol.classicalProverToPlain prover)
    rw [← OracleProtocolSpec.experiment_simulateQ_routeWithCoins] at bound
    rw [← V.map_simulateQ_runWithCoins_toPlain, StatefulOracle.experiment_map,
      evalDist_map_apply _ measurable_from_top (MeasurableSpace.measurableSet_top)]
    exact bound
  · intro h ProverOut stmt hstmt prover
    let : MeasurableSpace (Outcome plainRoles protocol.toPlain ProverOut
      (OracleVerifier.Output StmtOut outputOracles)) := ⊤
    let : MeasurableSpace (Outcome oracleRoles protocol
      (fun tr => ProverOut (protocol.toPlainTranscript tr))
      (OracleVerifier.Output StmtOut outputOracles)) := ⊤
    have bound := h (fun tr => ProverOut (protocol.toPlainTranscript tr)) stmt hstmt
      (protocol.classicalProverOfPlain prover)
    rw [← OracleProtocolSpec.experiment_simulateQ_routeWithCoins,
      ← V.map_run_classicalProverOfPlain, StatefulOracle.experiment_map,
      evalDist_map_apply _ measurable_from_top (MeasurableSpace.measurableSet_top)]
    exact bound

/-- For any stateful challenge oracle, non-adaptive soundness holds at every larger error. -/
theorem nonAdaptiveSoundnessWithOracle_mono
    {V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles}
    {oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol)}
    {inputLanguage : Set (StmtIn × inputOracles.Data)}
    {outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)}
    {ε ε' : ℝ≥0∞}
    (h : V.nonAdaptiveSoundnessWithOracle oracle inputLanguage outputLanguage ε)
    (hε : ε ≤ ε') :
    V.nonAdaptiveSoundnessWithOracle oracle inputLanguage outputLanguage ε' := by
  rw [nonAdaptiveSoundness_iff] at h ⊢
  intro ProverOut stmt hlang prover
  exact (h ProverOut stmt hlang prover).trans hε

/-- Non-adaptive soundness of an oracle verifier is `AdversaryModel.soundness` for its
non-adaptive model `V.nonAdaptiveModel oracle`, for every prover output type. -/
theorem nonAdaptiveSoundness_iff_nonAdaptiveModel
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) (ε : ℝ≥0∞) :
    V.nonAdaptiveSoundnessWithOracle oracle inputLanguage outputLanguage ε ↔
      ∀ ProverOut : OracleTranscript protocol → Type,
        (V.nonAdaptiveModel (ProverOut := ProverOut) oracle).soundness inputLanguage outputLanguage
          (fun obs => obs.2.2) ε := by
  rw [nonAdaptiveSoundness_iff]
  apply forall_congr'
  intro ProverOut
  exact AdversaryModel.soundness_ofFamily_iff.symm

/-- Valid acceptance of an oracle verifier at a completed full transcript: the decision of `V`,
with its queries to the input oracles and to the prover's oracle messages answered from the input
data `stmt.2` and the messages in `tr`, accepts with an output in `outputLanguage`. The decision
queries no other oracle, so this is a statement about one value. `toPlain_validAcceptance_iff`
relates it to
`Verifier.validAcceptanceWithImpl` for `V.toPlain`. -/
def validAcceptance (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) : Prop :=
  ∃ stmtOut, V.decisionOn stmt tr = some stmtOut ∧ stmtOut ∈ outputLanguage

/-- `validAcceptance` reads the decision of `V`: it accepts with an output statement whose pair
with the output oracle data lies in `outputLanguage`. -/
theorem validAcceptance_iff_verifyWith
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) :
    V.validAcceptance stmt tr outputLanguage ↔
      ∃ stmtOut, V.verifyWith stmt.1 (toView protocol tr) (stmt.2, viewMessages protocol tr) =
          some stmtOut ∧
        (stmtOut, (V.outputMap stmt.1 (toView protocol tr)).f
          (stmt.2, viewMessages protocol tr)) ∈ outputLanguage := by
  unfold validAcceptance decisionOn
  constructor
  · rintro ⟨out, hout, hL⟩
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hout
    exact ⟨t, ht, hL⟩
  · rintro ⟨t, ht, hL⟩
    exact ⟨_, by rw [ht]; rfl, hL⟩

/-- For every nonempty state type `σ` and every implementation `impl` of the empty spec,
`Verifier.validAcceptanceWithImpl` of `V.toPlain` at the plain transcript of `tr` is
`validAcceptance` of `V` at `tr`. The plain decision queries no oracle, so neither `impl` nor the
state matters. -/
theorem toPlain_validAcceptance_iff [Nonempty σ]
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (impl : QueryImpl []ₒ (StateT σ ProbComp))
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) :
    V.toPlain.validAcceptanceWithImpl impl stmt (protocol.toPlainTranscript tr) outputLanguage ↔
      V.validAcceptance stmt tr outputLanguage := by
  rw [Verifier.validAcceptance_iff_support, toPlain_verify,
    OracleProtocolSpec.ofPlainTranscript_toPlainTranscript]
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_, out, _, ⟨hout, -⟩, hL⟩
    exact ⟨out, hout.symm, hL⟩
  · rintro ⟨out, hout, hL⟩
    obtain ⟨state⟩ := ‹Nonempty σ›
    exact ⟨state, out, state, ⟨hout.symm, rfl⟩, hL⟩

end OracleVerifier

end Interactive
