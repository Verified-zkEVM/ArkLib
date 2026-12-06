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

The last section defines each oracle notion as the plain notion of `V.toPlain`
(`Oracle/ToPlain.lean`). The handler `h` becomes `plainHandler h`, and an interpretation `run`
becomes `run ∘ simulateQ routeChallenges`. The lemmas `soundnessUsing_iff_run`,
`soundnessWith_iff_run`, `validAcceptanceUsing_iff_verify` and `validAcceptanceWith_iff_verify`
restate each notion in terms of the oracle verifier's own run. They assume lawful monads, and the
interpretation forms also assume that the interpretation commutes with `map`.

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
/-! ### Oracle verifiers

The security notions of an oracle verifier `V` are the plain notions of its plain verifier
`V.toPlain` (`Oracle/ToPlain.lean`). The input is a pair `(stmt, data)` of a statement and the data
of the input oracles, so `inputLanguage` is a set of such pairs. The output claim is the verifier's
output statement together with the data of its output oracles, read from the verifier's output
map. An indexed family of input oracles enters as `OracleBundle.ofIndexed A O`. A run of
`V.toPlain` queries the challenge at a plain node, and `OracleProtocol.routeChallenges` sends that
query to the challenge query of `V` at the erased node (`ChallengeNode.erase`).

The lemmas `soundnessUsing_iff_run`, `soundnessWith_iff_run`, `soundness_iff`,
`validAcceptanceUsing_iff_verify`, `validAcceptanceWith_iff_verify` and
`validAcceptance_iff_verify` state each notion for the runs and the decision of `V` itself. -/

namespace OracleVerifier
variable {ι σ : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
  {StmtOut : Type} {inputOracles : OracleBundle}
  {outputOracles : OracleBundle}

/-- Soundness of an oracle verifier with the run interpreted by `run`: `Verifier.soundnessUsing`
for `V.toPlain`, whose challenge queries reach `run` as the challenge queries of `V` at the erased
nodes. `soundnessUsing_iff_run` states it for the runs of `V`. -/
def soundnessUsing {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (run : {α : Type} → OracleComp (ambient + challengeSpec oracleRoles protocol) α → m α)
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (ε : ℝ≥0∞) : Prop :=
  V.toPlain.soundnessUsing
    (fun program => run (simulateQ (OracleProtocol.routeChallenges ambient protocol) program))
    inputLanguage outputLanguage ε

/-- Soundness of an oracle verifier with the run's queries answered by `handler`:
`Verifier.soundnessWith` for `V.toPlain` with the handler `protocol.plainHandler handler`, which
answers the challenge query at a plain node with `handler` at the erased node.
`soundnessWith_iff_run` states it for the runs of `V`. -/
abbrev soundnessWith {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (handler : QueryImpl (ambient + challengeSpec oracleRoles protocol) m)
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (ε : ℝ≥0∞) : Prop :=
  V.toPlain.soundnessWith (protocol.plainHandler handler) inputLanguage outputLanguage ε

/-- `V.soundnessUsing run` holds exactly when the runs of `V` itself, interpreted by `run`, meet
the bound. For every prover output type, every input pair outside `inputLanguage` and every
oracle prover, the run accepts with an output in `outputLanguage` with probability at most `ε`.

The statement needs a lawful monad and a `run` that commutes with `map`. `EvalDistSemantics` has
no monad laws and `run` is an arbitrary polymorphic function, and the runs of `V` and of
`V.toPlain` have different outcome types, so without these conditions nothing relates the two
bounds. Every interpretation in the library meets both: `ProbComp`, `StateT σ ProbComp`,
`simulateQ` handlers, `StateT.run'`, `experiment ∘ reassocRight` and `experiment ∘ liftComp`. -/
theorem soundnessUsing_iff_run {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m]
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (run : {α : Type} → OracleComp (ambient + challengeSpec oracleRoles protocol) α → m α)
    (run_map : ∀ {α β : Type} (f : α → β)
      (program : OracleComp (ambient + challengeSpec oracleRoles protocol) α),
      run (f <$> program) = f <$> run program)
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) (ε : ℝ≥0∞) :
    V.soundnessUsing run inputLanguage outputLanguage ε ↔
      ∀ (ProverOut : OracleTranscript protocol → Type), ∀ stmt ∉ inputLanguage,
        ∀ prover : OracleProverStrategy ambient protocol ProverOut,
          Pr{let ⟨_, _, decision⟩ ← run (V.run stmt.1 stmt.2 prover)}[
            ∃ stmtOut, decision = some stmtOut ∧ stmtOut ∈ outputLanguage] ≤ ε := by
  unfold soundnessUsing Verifier.soundnessUsing
  constructor
  · intro h ProverOut stmt hstmt prover
    obtain ⟨statement, data⟩ := stmt
    refine le_of_eq_of_le ?_ (h (fun tr => ProverOut (protocol.ofPlainTranscript tr))
      (statement, data) hstmt (protocol.focalToPlain prover))
    dsimp only
    rw [← V.map_simulateQ_run_toPlain_focalToPlain statement data prover, run_map,
      Functor.map_map]
  · intro h ProverOut stmt hstmt prover
    obtain ⟨statement, data⟩ := stmt
    refine le_of_eq_of_le ?_ (h (fun tr => ProverOut (protocol.toPlainTranscript tr))
      (statement, data) hstmt (protocol.focalOfPlain prover))
    dsimp only
    rw [← V.map_run_focalOfPlain statement data prover, run_map, Functor.map_map]

/-- Soundness of an oracle verifier with the run's queries answered by `handler` bounds the runs
of `V` itself, answered by `handler`. The monad must be lawful: `EvalDistSemantics` has no monad
laws, and every monad in the library is lawful. -/
theorem soundnessWith_iff_run {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m]
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (handler : QueryImpl (ambient + challengeSpec oracleRoles protocol) m)
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) (ε : ℝ≥0∞) :
    V.soundnessWith handler inputLanguage outputLanguage ε ↔
      ∀ (ProverOut : OracleTranscript protocol → Type), ∀ stmt ∉ inputLanguage,
        ∀ prover : OracleProverStrategy ambient protocol ProverOut,
          Pr{let ⟨_, _, decision⟩ ← simulateQ handler (V.run stmt.1 stmt.2 prover)}[
            ∃ stmtOut, decision = some stmtOut ∧ stmtOut ∈ outputLanguage] ≤ ε := by
  unfold soundnessWith Verifier.soundnessWith Verifier.soundnessUsing
  constructor
  · intro h ProverOut stmt hstmt prover
    obtain ⟨statement, data⟩ := stmt
    refine le_of_eq_of_le ?_ (h (fun tr => ProverOut (protocol.ofPlainTranscript tr))
      (statement, data) hstmt (protocol.focalToPlain prover))
    dsimp only
    rw [← V.map_simulateQ_run_toPlain_focalToPlain statement data prover, simulateQ_map,
      OracleProtocol.simulateQ_routeChallenges, Functor.map_map]
  · intro h ProverOut stmt hstmt prover
    obtain ⟨statement, data⟩ := stmt
    refine le_of_eq_of_le ?_ (h (fun tr => ProverOut (protocol.toPlainTranscript tr))
      (statement, data) hstmt (protocol.focalOfPlain prover))
    dsimp only
    rw [← OracleProtocol.simulateQ_routeChallenges, ← V.map_run_focalOfPlain statement data prover,
      simulateQ_map, Functor.map_map]

/-- `soundnessWith` is `soundnessUsing` for the interpretation `simulateQ handler`, when the
monad is lawful. -/
theorem soundnessWith_iff_soundnessUsing {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m]
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (handler : QueryImpl (ambient + challengeSpec oracleRoles protocol) m)
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) (ε : ℝ≥0∞) :
    V.soundnessWith handler inputLanguage outputLanguage ε ↔
      V.soundnessUsing (simulateQ handler) inputLanguage outputLanguage ε := by
  rw [soundnessWith_iff_run, soundnessUsing_iff_run _ _ fun f program => simulateQ_map _ _ _]

/-- Valid acceptance of an oracle verifier at a completed full transcript, with the ambient
queries answered by `impl` in `m` and the result mapped into `n` by `run`:
`Verifier.validAcceptanceUsing` for `V.toPlain` at the same transcript.
`validAcceptanceUsing_iff_verify` states it for the decision of `V`. -/
def validAcceptanceUsing {m : Type → Type v} {n : Type → Type v'}
    [Monad m] [Monad n] [EvalDistSemantics n]
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (impl : QueryImpl ambient m) (run : {α : Type} → m α → n α)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol) : Prop :=
  V.toPlain.validAcceptanceUsing impl run outputLanguage stmt (protocol.toPlainTranscript tr)

/-- `validAcceptanceUsing` when `impl` already lands in a monad with a probability semantics. -/
def validAcceptanceWith {m : Type → Type v} [Monad m] [EvalDistSemantics m]
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (impl : QueryImpl ambient m)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol) : Prop :=
  V.toPlain.validAcceptanceWith impl outputLanguage stmt (protocol.toPlainTranscript tr)

/-- `validAcceptanceUsing` reads the decision of `V`: its queries to the input oracles and to the
prover's oracle messages are answered from the input data `stmt.2` and the messages in `tr`, and
the output statement together with its output oracle data must lie in `outputLanguage`.

The statement needs lawful monads and a `run` that commutes with `map`, for the reasons given at
`soundnessUsing_iff_run`. Every interpretation in the library meets them. -/
theorem validAcceptanceUsing_iff_verify {m : Type → Type v} {n : Type → Type v'}
    [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n] [EvalDistSemantics n]
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (impl : QueryImpl ambient m) (run : {α : Type} → m α → n α)
    (run_map : ∀ {α β : Type} (f : α → β) (program : m α), run (f <$> program) = f <$> run program)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol) :
    V.validAcceptanceUsing impl run outputLanguage stmt tr ↔
      0 < Pr{let decision ← run (simulateQ (QueryImpl.addLift impl
          ((pathBundle inputOracles protocol (toView protocol tr).path).answer
            (stmt.2, viewMessages protocol tr)) :
          QueryImpl (ambient + (pathBundle inputOracles protocol (toView protocol tr).path).spec) m)
          (V.verify stmt.1 (toView protocol tr)).run)}[
        ∃ stmtOut, decision = some stmtOut ∧
          (stmtOut, (V.outputMap stmt.1 (toView protocol tr)).f
            (stmt.2, viewMessages protocol tr)) ∈ outputLanguage] := by
  unfold validAcceptanceUsing Verifier.validAcceptanceUsing
  simp only [toPlain_verify]
  rw [OracleProtocol.ofPlainTranscript_toPlainTranscript]
  simp only [decisionOn, simulateQ_map, simulateQ_verifyWith, run_map, Functor.map_map]
  refine Iff.of_eq (congrArg (fun event => 0 < prEvent (event <$> _))
    (funext fun decision => ?_))
  cases decision <;> simp

/-- `validAcceptanceWith` reads the decision of `V`, as in `validAcceptanceUsing_iff_verify`.
The monad must be lawful. -/
theorem validAcceptanceWith_iff_verify {m : Type → Type v} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m]
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (impl : QueryImpl ambient m)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol) :
    V.validAcceptanceWith impl outputLanguage stmt tr ↔
      0 < Pr{let decision ← (simulateQ (QueryImpl.addLift impl
          ((pathBundle inputOracles protocol (toView protocol tr).path).answer
            (stmt.2, viewMessages protocol tr)) :
          QueryImpl (ambient + (pathBundle inputOracles protocol (toView protocol tr).path).spec) m)
          (V.verify stmt.1 (toView protocol tr)).run)}[
        ∃ stmtOut, decision = some stmtOut ∧
          (stmtOut, (V.outputMap stmt.1 (toView protocol tr)).f
            (stmt.2, viewMessages protocol tr)) ∈ outputLanguage] :=
  V.validAcceptanceUsing_iff_verify impl (fun x => x) (fun _ _ => rfl) outputLanguage stmt tr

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

/-- The classical experiment of `oracle` after `reassocRight` commutes with `map`. -/
theorem experiment_reassocRight_map
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    {α β : Type} (f : α → β)
    (program : OracleComp ((unifSpec + ambient) + challengeSpec oracleRoles protocol) α) :
    oracle.experiment (f <$> program).reassocRight =
      f <$> oracle.experiment program.reassocRight := by
  rw [OracleComp.reassocRight, simulateQ_map, StatefulOracle.experiment_map]
  rfl

/-- Soundness of an oracle verifier against every prover: `Verifier.soundness` for `V.toPlain`,
with the challenge at each plain node drawn by `oracle` at the erased node. `soundness_iff`
states it for the classical runs of `V`. -/
abbrev soundness
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (ε : ℝ≥0∞) : Prop :=
  V.toPlain.soundness (oracle.route (OracleProtocol.routeChallenges ambient protocol))
    inputLanguage outputLanguage ε

/-- Classical soundness is equivalent to `soundnessUsing` for the verifier lifted past the
private coin slot, when the interpretation reassociates the run's queries before evaluating
the classical experiment. -/
theorem soundness_iff_soundnessUsing
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) (ε : ℝ≥0∞) :
    V.soundness oracle inputLanguage outputLanguage ε ↔
      (V.liftWorld (ambient := unifSpec + ambient) inferInstance).soundnessUsing
        (fun program => oracle.experiment program.reassocRight)
        inputLanguage outputLanguage ε := by
  rw [soundness, Verifier.soundness_iff_soundnessUsing, soundnessUsing, toPlain_liftWorld_coins]
  simp only [experiment_route_routeChallenges]

/-- Classical soundness bounds the outcome distribution separately for every statement outside
the input language. -/
theorem soundness_iff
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
  rw [soundness_iff_soundnessUsing,
    soundnessUsing_iff_run _ _ (experiment_reassocRight_map oracle)]
  apply forall_congr'
  intro ProverOut
  let : MeasurableSpace (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
    outputOracles)) := ⊤
  simp only [prEvent_eq_evalDist_of_discrete, OracleVerifier.runWithCoins_eq_reassocRight,
    OracleVerifier.liftWorld_self, OracleComp.reassocRight]

/-- Classical soundness of an oracle verifier is `AdversaryModel.soundness` for its classical
model `V.classicalModel oracle`, for every prover output type. -/
theorem soundness_iff_classicalModel
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) (ε : ℝ≥0∞) :
    V.soundness oracle inputLanguage outputLanguage ε ↔
      ∀ ProverOut : OracleTranscript protocol → Type,
        (V.classicalModel (ProverOut := ProverOut) oracle).soundness inputLanguage outputLanguage
          (fun obs => obs.2.2) ε := by
  rw [soundness_iff]
  apply forall_congr'
  intro ProverOut
  exact AdversaryModel.soundness_ofFamily_iff.symm

/-- Classical soundness bounds each prover that uses only the world oracle. -/
theorem soundnessUsing_of_soundness
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) (ε : ℝ≥0∞)
    (h : V.soundness oracle inputLanguage outputLanguage ε) :
    V.soundnessUsing (fun program => oracle.experiment (liftComp program _)) inputLanguage
      outputLanguage ε := by
  rw [soundnessUsing_iff_run _ _ fun f program => by
    rw [liftComp_map, StatefulOracle.experiment_map]]
  intro ProverOut stmt hfalse p
  let : MeasurableSpace (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
    outputOracles)) := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  have bound := (V.soundness_iff oracle inputLanguage outputLanguage ε).mp h ProverOut stmt
    hfalse
    (p.simulate (QueryImpl.ofLift ambient (OracleComp (unifSpec + ambient))))
  rwa [V.runWithCoins_liftProver] at bound

/-- Valid acceptance of an oracle verifier at a completed full transcript:
`Verifier.validAcceptance` for `V.toPlain` at the same transcript. `validAcceptance_iff_verify`
states it for the decision of `V`. -/
def validAcceptance (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) : Prop :=
  V.toPlain.validAcceptance impl stmt (protocol.toPlainTranscript tr) outputLanguage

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
  rw [validAcceptance, Verifier.validAcceptance_iff_support]
  simp only [toPlain_verify]
  rw [OracleProtocol.ofPlainTranscript_toPlainTranscript]
  simp only [decisionOn, simulateQ_map, StateT.run_map, _root_.support_map, Set.mem_image]
  constructor
  · rintro ⟨state, out, final, ⟨⟨verdict, final'⟩, hv, heq⟩, hL⟩
    cases verdict with
    | none => simp at heq
    | some t =>
      simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨state, t, final', hv, hL⟩
  · rintro ⟨state, t, final, ht, hL⟩
    exact ⟨state, _, final, ⟨(some t, final), ht, rfl⟩, hL⟩

/-- `validAcceptance` reads the decision of `V`: from some ambient state, the decision accepts
with positive probability with an output whose statement and output oracle data lie in
`outputLanguage`. The queries to the input oracles and to the prover's oracle messages are
answered from the input data `stmt.2` and the messages in `tr`. -/
theorem validAcceptance_iff_verify
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) :
    V.validAcceptance impl stmt tr outputLanguage ↔
      letI : MeasurableSpace (Option StmtOut) := ⊤
      ∃ state : σ, 0 < 𝒟[(simulateQ (QueryImpl.addLift impl
          ((pathBundle inputOracles protocol (toView protocol tr).path).answer
            (stmt.2, viewMessages protocol tr)) :
          QueryImpl (ambient + (pathBundle inputOracles protocol (toView protocol tr).path).spec)
            (StateT σ ProbComp))
          (V.verify stmt.1 (toView protocol tr)).run).run' state]
        {decision | ∃ stmtOut, decision = some stmtOut ∧
          (stmtOut, (V.outputMap stmt.1 (toView protocol tr)).f
            (stmt.2, viewMessages protocol tr)) ∈ outputLanguage} := by
  let : MeasurableSpace (Option StmtOut) := ⊤
  rw [validAcceptance_iff_support]
  simp only [OracleVerifier.simulateQ_verifyWith, ← prEvent_eq_evalDist _ _ measurable_from_top,
    prEvent_pos_iff, StateT.run'_eq, _root_.support_map, Set.mem_image]
  constructor
  · rintro ⟨state, t, final, hr, ht⟩
    exact ⟨state, some t, ⟨(some t, final), hr, rfl⟩, t, rfl, ht⟩
  · rintro ⟨state, v, ⟨⟨result, final⟩, hr, rfl⟩, t, rfl, ht⟩
    exact ⟨state, t, final, hr, ht⟩

/-- `validAcceptance` is `validAcceptanceUsing` run from some ambient state. -/
theorem validAcceptance_iff_validAcceptanceUsing
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) :
    V.validAcceptance impl stmt tr outputLanguage ↔
      ∃ state : σ, V.validAcceptanceUsing impl (fun x => x.run' state)
        outputLanguage stmt tr :=
  V.toPlain.validAcceptance_iff_validAcceptanceUsing impl stmt _ outputLanguage

end OracleVerifier

end Interactive
