/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.Verifier
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.SimSemantics.StateT.Measure

/-!
# Adversary models and the classical experiment

The security notions of the interaction layer share one interface. An adversary model
(`AdversaryModel`) supplies a class of adversaries and the subprobability law of each completed
outcome. An output judgement (`OutputJudgement`) reads the verifier's verdict, the prover's claimed
statement and the output witness from an outcome. Rejection is an outcome with a negative verdict;
missing mass remains missing mass.

The classical model (`Verifier.classicalModel`, `OracleVerifier.classicalModel`) contains every
prover. It interprets ambient queries with shared state and challenges with a separate stateless
implementation (`experiment`). The relation objects retain their explicit admissibility boundary.

## How the pieces fit

A security game in a paper says: run the prover against the verifier, then ask whether some event
holds of the result. Here each part has its own definition.

* `Verifier.run` (in `Execution.lean`) is one run. It returns an `Outcome`: the transcript, the
  prover's output and the verdict, where `none` is rejection. The run is a program that still
  makes queries to the ambient oracle and the challenge oracle.
* `experiment` answers those queries. Ambient queries go to `impl`, which keeps a state that
  starts from a draw of `init`. This is how a lazily sampled random oracle is modelled. Each
  challenge goes to a challenge handler, an argument that keeps no state. The handler may be any
  distribution. The uniform handler `Interactive.challengeQueryImpl` draws each challenge afresh
  with `$ᵗ`, as in the papers' public-coin protocols. The result is a `ProbComp`, a
  probabilistic program, and `𝒟[...]` is its distribution.
* `AdversaryModel` collects the provers that a notion talks about and the outcome distribution
  of each. The classical model has every prover, and its distribution is that of `experiment`.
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

/-- A claim problem with no additional public context. Context can be included in the statement. -/
abbrev StatementProblem (S : Type) := Problem (⟨fun _ : Unit => S⟩ : ClaimFamily Unit)

/-- An adversary class and the outcome distribution it induces on each input.

`Adv stmt` is the type of adversaries on the input statement `stmt`; for the classical model it
is every prover. `outcome stmt adv` is the distribution of outcomes when `adv` runs on `stmt`. It
is a subprobability measure (`mass_le_one`): a run that fails contributes no mass. -/
structure AdversaryModel (S Obs : Type) [MeasurableSpace Obs] where
  Adv : S → Type w
  outcome : (stmt : S) → Adv stmt → Measure Obs
  mass_le_one : ∀ stmt adv, outcome stmt adv Set.univ ≤ 1

/-- A claim problem whose claim type is indexed by a protocol's shape path. -/
abbrev PathProblem {P : PFunctor.{uA, 0}} (s : FreeM P Unit) (T : Path s → Type) :=
  Problem (⟨T⟩ : ClaimFamily (Path s))

/-- The path problem that judges a claim at every shape path by one statement problem. -/
abbrev StatementProblem.toPathProblem {P : PFunctor.{uA, 0}} {S : Type}
    (s : FreeM P Unit) (problem : StatementProblem S) : PathProblem s (fun _ => S) where
  Witness _ claim := problem.Witness () claim
  admissible _ claim := problem.admissible () claim
  rel _ claim wit := problem.rel () claim wit
  rel_admissible _ claim wit h := problem.rel_admissible () claim wit h

/-- The accepted claim and witness used to judge a completed outcome.

The claim type may depend on a public context read from the outcome, such as the shape path
of the run; a judgement with one claim type uses the context `Unit`. The witness may depend on the
context and the accepted claim. A rejected outcome need not supply one. The prover's claimed
statement is retained separately to state honest output agreement.
-/
structure OutputJudgement (Obs : Type) {Ctx : Type} {T : ClaimFamily Ctx}
    (P : Problem T) where
  /-- The public context of an outcome, which selects its claim type. -/
  context : Obs → Ctx
  /-- The verifier's verdict, a claim at the outcome's context. -/
  verdict : (obs : Obs) → Option (T.Claim (context obs))
  /-- The prover's claimed statement at the outcome's context. -/
  proverStatement : (obs : Obs) → T.Claim (context obs)
  /-- The witness judged against an accepted claim. -/
  witness : ∀ obs stmt, verdict obs = some stmt → P.Witness (context obs) stmt

/-- Judge an actual outcome using its verifier verdict and decoded prover output. The claim
type is indexed by the shape path of the outcome's transcript. -/
def OutputJudgement.ofOutcome {P : PFunctor.{uA, 0}}
    {l : PFunctor.Lens P rolePoly} {s : FreeM P PUnit}
    {Out : Transcript l s → Type} {T : Path s → Type} (output : PathProblem s T)
    (readStatement : ∀ tr, Out tr → T tr.path)
    (readWitness : ∀ obs : Outcome l s Out T, ∀ t,
      obs.2.2 = some t → output.Witness (Transcript.path obs.1) t) :
    OutputJudgement (Outcome l s Out T) output where
  context obs := Transcript.path obs.1
  verdict obs := obs.2.2
  proverStatement obs := readStatement obs.1 obs.2.1
  witness := readWitness

/-- The verifier accepts with an output statement `stmt`, and `stmt` with the outcome's output
witness is in the relation `P`. Knowledge soundness (`KnowledgeSoundness.lean`) bounds the
probability that this event holds while the extractor finds no valid input witness. -/
def OutputJudgement.valid {Obs Ctx : Type} {T : ClaimFamily Ctx} {P : Problem T}
    (J : OutputJudgement Obs P) (obs : Obs) : Prop :=
  ∃ stmt, ∃ h : J.verdict obs = some stmt, P.rel (J.context obs) stmt (J.witness obs stmt h)

/-- The completeness event: the verifier accepts with an output statement `stmt`, the prover's
own output statement is also `stmt`, and `stmt` with the output witness is in the relation `P`.
-/
def OutputJudgement.honest {Obs Ctx : Type} {T : ClaimFamily Ctx} {P : Problem T}
    (J : OutputJudgement Obs P) (obs : Obs) : Prop :=
  ∃ stmt, ∃ h : J.verdict obs = some stmt,
    J.proverStatement obs = stmt ∧ P.rel (J.context obs) stmt (J.witness obs stmt h)

/-- Run `program` with its oracle queries answered, as in the legacy security game.

`program` makes queries to two oracles: `ambient` and the challenge oracle `chal`. The
experiment draws a starting state from `init`, answers each ambient query with `impl` (which may
read and update the state), and answers each challenge with `challengeQueryImpl`, which keeps
no state. The result is a probabilistic program whose distribution is the game's outcome
distribution. -/
def experiment {ι κ σ α : Type} {ambient : OracleSpec ι} {chal : OracleSpec κ}
    (init : ProbComp σ) (impl : QueryImpl ambient (StateT σ ProbComp))
    (challengeQueryImpl : QueryImpl chal ProbComp) (program : OracleComp (ambient + chal) α) :
    ProbComp α := do
  let handler : QueryImpl (ambient + chal) (StateT σ ProbComp) :=
    QueryImpl.addLift impl challengeQueryImpl
  (simulateQ handler program).run' (← init)

/-- Running a mapped program in the experiment maps the experiment's result. -/
theorem experiment_map {ι κ σ α β : Type} {ambient : OracleSpec ι} {chal : OracleSpec κ}
    (init : ProbComp σ) (impl : QueryImpl ambient (StateT σ ProbComp))
    (challengeQueryImpl : QueryImpl chal ProbComp) (f : α → β)
    (program : OracleComp (ambient + chal) α) :
    experiment init impl challengeQueryImpl (f <$> program) =
      f <$> experiment init impl challengeQueryImpl program := by
  simp only [experiment, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map,
    _root_.map_bind]

/-- The usual fresh challenge implementation, sampled separately from shared oracle state. -/
def challengeQueryImpl {P : PFunctor.{uA, 0}} (l : PFunctor.Lens P rolePoly)
    (s : FreeM P PUnit) [∀ c, SampleableType (challengeSpec l s c)] :
    QueryImpl (challengeSpec l s) ProbComp := fun c => $ᵗ (challengeSpec l s c)

/-- The classical model of a verifier `V`: every prover of the protocol is an adversary, and the
outcome distribution of a prover is that of `V.run` in `experiment`.

A prover here may query the ambient oracle. It has no other randomness unless `ambient` provides
one, for example a coin oracle. -/
noncomputable def Verifier.classicalModel {ι σ : Type} {ambient : OracleSpec ι}
    {s : Protocol} {S : Type} {T : Path s → Type} {Out : Transcript plainSig s → Type}
    [MeasurableSpace (Outcome plainSig s Out T)]
    (V : Verifier ambient s S T) (init : ProbComp σ)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (challenges : QueryImpl (challengeSpec plainSig s) ProbComp) :
    AdversaryModel S (Outcome plainSig s Out T) where
  Adv _ := Prover plainSig ambient s Out
  outcome stmt adv := 𝒟[experiment init impl challenges (V.run stmt adv)]
  mass_le_one _ _ := evalDist_apply_univ_le_one _

/-- The classical oracle model also supplies the input oracle data to the run.

The verifier itself obtains that data only through its declared query interface.
-/
noncomputable def OracleVerifier.classicalModel {ι σ : Type}
    {ambient : OracleSpec ι}
    {s : OracleProtocol} {S : Type} {T : Path s → Type}
    {inputs : OracleBundle}
    {outputs : Path s → OracleBundle}
    {Out : Transcript oracleSig s → Type}
    [MeasurableSpace (Outcome oracleSig s Out (OracleVerifier.Output T outputs))]
    (V : OracleVerifier ambient s S T inputs outputs) (init : ProbComp σ)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (challenges : QueryImpl (challengeSpec oracleSig s) ProbComp) :
    AdversaryModel (S × inputs.Data)
      (Outcome oracleSig s Out (OracleVerifier.Output T outputs)) where
  Adv _ := Prover oracleSig ambient s Out
  outcome stmt adv := 𝒟[experiment init impl challenges (V.run stmt.1 stmt.2 adv)]
  mass_le_one _ _ := evalDist_apply_univ_le_one _

end Interactive
