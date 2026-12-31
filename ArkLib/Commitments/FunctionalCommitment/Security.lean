/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Commitments.FunctionalCommitment.Basic
public import ArkLib.Interactive.Security.Model
public import ArkLib.Security.PrivateCoins
public import ToMathlib.Control.Monad.Fold
public import VCVio.OracleComp.SimSemantics.StateT.Basic

/-!
# Security games for functional commitments

This file defines adaptive correctness and `L`-claim fixed-claim binding for functional
commitments. Both games give the public parameters to the chooser or adversary.

## Running a game

A game is a program over `unifSpec + ambient`. `runGame init impl` runs it as VCVio's
`StatefulOracle.experiment` with the handler `ambientImpl impl`, which is ArkLib's
`QueryImpl.withUniformCoins impl`: `unifSpec` queries pass through to `ProbComp`, and `ambient`
queries go to the stateful implementation `impl`, whose initial state `init` samples. The same
state serves every phase of the game. A random oracle therefore answers the commit phase and the
opening phase consistently. Without a shared oracle (`ambient = emptySpec0`),
`runGame_emptySpec0` reduces a game to `init` followed by the program run on coins alone
(`coinsImpl`).

The verifier can query only `ambient` and cannot call the private-coin oracle. The games take a
challenge sampler `chal` as a parameter. The interactive functional commitments of [CGKY25]
§3.3.2 draw uniform challenges, which `ChallengeSampler.uniform` draws using
`Interactive.challengeQueryImpl`. Neither [KZG10] nor [CGKY25] Definition 3.17 has opening
challenges. The `interact` function runs the prover against `chal q` and returns the verifier's
decision as a computation. The fixed-claim binding game runs all opening interactions before it
runs the decisions.

## Executable runs and mathematical events

The games and experiments are executable programs. The correctness game returns the verifier's
decision. The fixed-claim binding game returns a `BindingOutcome`: the claims and whether the
verifier accepted every opening. The winning event `BindingOutcome.Wins` is a proposition: every
opening was accepted and the claims are not `ConsistentData`, that is, no data answers all of
them. In general no algorithm decides whether such data exists. The game therefore reports the
claims and leaves the event to the probability. The advantage `fixedClaimBindingAdvantage` is the
probability of this event in `ℝ≥0∞`. The advantages and the predicates `Correctness`,
`FixedDataCorrectness` and `FixedClaimBinding` are mathematical statements about the runs.

## Games

* `correctnessExperiment` gives `pp` to the chooser, who supplies data `d` and a continuation.
  The honest committer commits to `d`, the continuation sees `cm` and chooses `q`, and the
  honest prover opens `cm` to `I.answer d q`. `Correctness Adv ε` requires acceptance with
  probability at least `1 - ε` for every chooser in `Adv`.
* `fixedClaimBindingExperiment L` gives `pp` to the adversary, who returns a commitment `cm`
  and fixes every claim and opening prover before any opening runs. The adversary wins when
  the verifier accepts every opening and no data agrees with all claimed answers.
  `FixedClaimBinding L Adv ε` bounds the advantage of each adversary in `Adv` by `ε`.

## Relation to the papers

Correctness and binding relate to the papers in different ways. The paper pages
`docs/kb/papers/KZG10.md` and `docs/kb/papers/CGKY25.md` compare each definition here with the
papers in detail.

* **Correctness.** The evaluation clause of [KZG10] Definition 5 requires that the verifier
  accepts every honest opening. The requirement holds for every honest output, with no
  adversary and no circuit budget. The security notions of [KZG10], by contrast, quantify over
  probabilistic polynomial-time adversaries.
  `Correctness` recovers the pointwise requirement for every honest output reachable under the
  sampler `chal` when there is no shared oracle (`ambient = emptySpec0`), the error is `0`, and
  `Adv` contains the constant chooser `fixed d (fun _ _ => pure q)` for every data `d` and query
  `q`. KZG10 openings have no challenges. For openings with challenges, the requirement covers
  every challenge only if `chal` has full support. A uniform `chal` matches the challenge law
  of the interactive functional commitments of [CGKY25] §3.3.2. A class that omits some of
  these choosers, or a positive error, can weaken the guarantee: the probability averages over
  setup and the chooser, and rare failures are allowed.
* **Binding.** The winning event of the fixed-claim binding game is the event of function
  binding in [CGKY25] Definition 3.17: one commitment, every opening accepted, and no data
  consistent with all claims. Definition 3.17 bounds this event over all security parameters,
  all size-bounded circuits and an independent auxiliary-input distribution. `FixedClaimBinding`
  fixes the scheme, the parameters and `L`, bounds the advantage of each adversary in a given
  class `Adv` by one error `ε`, and takes no auxiliary input. Auxiliary input enters through the
  class: an adversary can hardwire the auxiliary input or sample it itself. To cover the
  auxiliary input of Definition 3.17, `Adv` must be closed under hardwiring or sampling it. A
  bound that holds for every hardwired value then extends to sampled auxiliary input by
  averaging.
* **Interactive openings.** For one-message openings, which have no challenges, the fixed-claim
  game has the shape of the game in [CGKY25] Definition 3.17. [CGKY25] §3.3.2 gives functional
  commitments an interactive syntax and a state-restoration binding game. The fixed-claim game
  for openings with challenges runs a fixed list of separate opening strategies. It is not the
  state-restoration game. In `ArkLib.Commitments.FunctionalCommitment.JointBinding`, a joint
  adversary can choose later claims after seeing earlier challenges.
* **Empty classes.** An empty class satisfies any bound. Every scheme, even one that always
  rejects or always accepts, is correct and binding against the empty class.

The online extraction game in `ArkLib.Commitments.FunctionalCommitment.Extraction` records
the adversary's world log at each publication. The adversary wins if an accepted claim disagrees
with the data extracted at publication or if extraction from the final adversary log changes
any published commitment's data. Hiding and the state-restoration game with setup are planned.

## References

* [Kate, A., Zaverucha, G. M., and Goldberg, I.,
  *Constant-Size Commitments to Polynomials and Their Applications*][KZG10]
* [Chiesa, A., Guan, Z., Knabenhans, C., and Yu, Z.,
  *On the Fiat–Shamir Security of Succinct Arguments from Functional Commitments*][CGKY25]
-/

@[expose] public section

open OracleComp OracleSpec Interactive Interaction PFunctor FreeM
open scoped ENNReal

namespace FunctionalCommitment

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {Data : Type} {I : OracleInterface Data}

section Run

/-- The handler of a game: `unifSpec` queries pass through to `ProbComp`, and `ambient` queries
go to `impl`. It is `QueryImpl.withUniformCoins impl`. -/
abbrev ambientImpl {σ : Type} (impl : QueryImpl ambient (StateT σ ProbComp)) :
    QueryImpl (unifSpec + ambient) (StateT σ ProbComp) :=
  QueryImpl.withUniformCoins impl

/-- Run a game: sample the initial state with `init` and interpret the program with
`ambientImpl impl`. It is VCVio's `StatefulOracle.experiment` for the stateful oracle
`⟨σ, init, impl⟩`. -/
def runGame {σ α : Type} (init : ProbComp σ) (impl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (unifSpec + ambient) α) : ProbComp α :=
  (⟨σ, init, impl⟩ : StatefulOracle unifSpec ambient).experiment program

/-- A run of a game samples the initial state and interprets the program with
`ambientImpl impl`. -/
theorem runGame_eq {σ α : Type} (init : ProbComp σ) (impl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (unifSpec + ambient) α) :
    runGame init impl program =
      init >>= fun s => (simulateQ (ambientImpl impl) program).run' s :=
  rfl

/-- Every possible result of a run of a game is a possible result of the game program. -/
theorem support_runGame_subset {σ α : Type} (init : ProbComp σ)
    (impl : QueryImpl ambient (StateT σ ProbComp)) (program : OracleComp (unifSpec + ambient) α) :
    support (runGame init impl program) ⊆ support program :=
  StatefulOracle.support_experiment_subset
    (⟨σ, init, impl⟩ : StatefulOracle unifSpec ambient) program

/-! ### Games without a shared oracle -/

/-- Interpret a program over `unifSpec + emptySpec0` in `ProbComp`: coin queries pass through,
and the empty specification has no queries. -/
def coinsImpl : QueryImpl (unifSpec + emptySpec0) ProbComp :=
  QueryImpl.ofLift unifSpec ProbComp + (⟨fun t => PEmpty.elim t⟩ : QueryImpl emptySpec0 ProbComp)

/-- Without a shared oracle, the handler of a game is `coinsImpl` lifted to the state monad. -/
theorem ambientImpl_emptySpec0 {σ : Type} (impl : QueryImpl emptySpec0 (StateT σ ProbComp)) :
    ambientImpl impl = coinsImpl.liftTarget (StateT σ ProbComp) := by
  ext (t | t)
  · rfl
  · exact t.elim

/-- Without a shared oracle, interpreting a program with `ambientImpl impl` from any state gives
the program run on coins alone. -/
theorem run'_simulateQ_ambientImpl_emptySpec0 {σ α : Type}
    (impl : QueryImpl emptySpec0 (StateT σ ProbComp))
    (program : OracleComp (unifSpec + emptySpec0) α) (s : σ) :
    (simulateQ (ambientImpl impl) program).run' s = simulateQ coinsImpl program := by
  rw [ambientImpl_emptySpec0, simulateQ_liftTarget]
  simp

/-- Without a shared oracle, a game runs `init` and then the program on coins alone. -/
theorem runGame_emptySpec0 {σ α : Type} (init : ProbComp σ)
    (impl : QueryImpl emptySpec0 (StateT σ ProbComp))
    (program : OracleComp (unifSpec + emptySpec0) α) :
    runGame init impl program = init >>= fun _ => simulateQ coinsImpl program := by
  simp only [runGame_eq, run'_simulateQ_ambientImpl_emptySpec0]

end Run

variable (FC : FunctionalCommitment ambient Data I)

/-- A challenge sampler draws the challenges of each opening protocol. -/
abbrev ChallengeSampler :=
  (q : I.Query) → QueryImpl (challengeSpec plainRoles (FC.openProtocolSpec q)) ProbComp

/-- Sample fresh challenges with the uniform sampler from `Interactive.challengeQueryImpl`
for each opening protocol. -/
def ChallengeSampler.uniform
    [∀ q c, SampleableType (challengeSpec plainRoles (FC.openProtocolSpec q) c)] :
    FC.ChallengeSampler :=
  fun q => Interactive.challengeQueryImpl plainRoles (FC.openProtocolSpec q)

/-- Run the opening interaction for the query `q` and return the verifier's decision on
`stmt` and the transcript as a computation that has not run yet. The prover interacts with the
sampler, whose challenges `chal q` draws with private coins. -/
def interact (chal : FC.ChallengeSampler) (q : I.Query) (stmt : FC.PP × FC.Cm × I.spec q)
    (P : ProverStrategy (unifSpec + ambient) (FC.openProtocolSpec q) (fun _ => PUnit)) :
    OracleComp (unifSpec + ambient) (OracleComp (unifSpec + ambient) Bool) :=
  (fun r => Option.isSome <$> ((FC.verifier q).liftAmbient.verify stmt r.1).run) <$>
    TwoParty.Lens.run (FC.openProtocolSpec q) P
      (sampler plainRoles (FC.openProtocolSpec q) fun c => liftComp (chal q c) (unifSpec + ambient))

/-! ### Correctness -/

/-- A data chooser sees the public parameters and returns data and a continuation. The
continuation sees the public commitment and chooses the query. -/
abbrev DataChooser :=
  FC.PP → OracleComp (unifSpec + ambient) (Data × (FC.Cm → OracleComp (unifSpec + ambient) I.Query))

/-- The chooser supplies data after setup and chooses the query after seeing the commitment.
The game returns the verifier's decision on the honest opening. -/
def correctnessGame (chal : FC.ChallengeSampler) (chooser : FC.DataChooser) :
    OracleComp (unifSpec + ambient) Bool := do
  let pp ← FC.setup
  let (d, next) ← chooser pp
  let (cm, aux) ← FC.commit pp d
  let q ← next cm
  let r := I.answer d q
  let decision ← FC.interact chal q (pp, cm, r) (FC.prover q pp cm r d aux)
  decision

/-- Run the correctness game with initial state sampled by `init` and ambient handler `impl`. -/
def correctnessExperiment {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl ambient (StateT σ ProbComp)) (chal : FC.ChallengeSampler)
    (chooser : FC.DataChooser) : ProbComp Bool :=
  runGame init impl (FC.correctnessGame chal chooser)

/-- For each chooser in `Adv`, the verifier accepts the honest evaluation opening with
probability at least `1 - ε`. The predicate holds at fixed parameters for the given class `Adv`.
It holds trivially for an empty class. -/
def Correctness {σ : Type} (init : ProbComp σ) (impl : QueryImpl ambient (StateT σ ProbComp))
    (chal : FC.ChallengeSampler) (Adv : Set FC.DataChooser) (ε : ℝ≥0∞) : Prop :=
  ∀ chooser ∈ Adv, 1 - ε ≤ Pr{let b ← FC.correctnessExperiment init impl chal chooser}[b = true]

/-! ### Fixed-data correctness -/

/-- An adaptive query chooser sees the public parameters and the commitment. -/
abbrev QueryChooser := FC.PP → FC.Cm → OracleComp (unifSpec + ambient) I.Query

/-- The committer uses the fixed data `d`. After seeing the public parameters and the
commitment, the chooser picks a query. The game returns the verifier's decision on the honest
opening. -/
def fixedDataCorrectnessGame (chal : FC.ChallengeSampler) (d : Data) (chooser : FC.QueryChooser) :
    OracleComp (unifSpec + ambient) Bool := do
  let pp ← FC.setup
  let ca ← FC.commit pp d
  let q ← chooser pp ca.1
  let decision ← FC.interact chal q (pp, ca.1, I.answer d q)
    (FC.prover q pp ca.1 (I.answer d q) d ca.2)
  decision

/-- For every fixed data value and each query chooser in `Adv`, the verifier accepts the honest
opening with probability at least `1 - ε`. -/
def FixedDataCorrectness {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (chal : FC.ChallengeSampler) (Adv : Set FC.QueryChooser) (ε : ℝ≥0∞) : Prop :=
  ∀ d : Data, ∀ chooser ∈ Adv,
    1 - ε ≤ Pr{let b ← runGame init impl (FC.fixedDataCorrectnessGame chal d chooser)}[b = true]

/-- Embed a fixed data value and a query chooser into the adaptive chooser class. -/
def fixed (d : Data) (chooser : FC.QueryChooser) : FC.DataChooser :=
  fun pp => pure (d, chooser pp)

/-- The correctness game with an embedded chooser runs the fixed-data game. -/
theorem correctnessGame_fixed (chal : FC.ChallengeSampler) (d : Data)
    (chooser : FC.QueryChooser) :
    FC.correctnessGame chal (FC.fixed d chooser) = FC.fixedDataCorrectnessGame chal d chooser := by
  simp [correctnessGame, fixed, fixedDataCorrectnessGame]

variable {FC} in
/-- Adaptive correctness implies fixed-data correctness when the adaptive class contains
every embedding of the fixed-data class. -/
theorem Correctness.toFixedData {σ : Type} {init : ProbComp σ}
    {impl : QueryImpl ambient (StateT σ ProbComp)} {chal : FC.ChallengeSampler}
    {D : Set FC.DataChooser} {Q : Set FC.QueryChooser} {ε : ℝ≥0∞}
    (ok : FC.Correctness init impl chal D ε) (incl : ∀ d, ∀ a ∈ Q, FC.fixed d a ∈ D) :
    FC.FixedDataCorrectness init impl chal Q ε := by
  intro d a ha
  simpa only [correctnessExperiment, correctnessGame_fixed] using ok (FC.fixed d a) (incl d a ha)

/-! ### Fixed-claim binding -/

section Outcome

variable {L : ℕ}

/-- Some data answers every claim `(qᵢ, rᵢ)`: there is `d` with `I.answer d qᵢ = rᵢ` for every
`i`. It is a proposition. Deciding it may require a search over all data. -/
def ConsistentData (claims : Fin L → (q : I.Query) × I.spec q) : Prop :=
  ∃ d : Data, ∀ i, I.answer d (claims i).1 = (claims i).2

variable (I L) in
/-- The result of a run of a binding game: the claims `(qᵢ, rᵢ)` and whether the verifier
accepted every opening. -/
structure BindingOutcome where
  /-- The claimed queries and answers. -/
  claims : Fin L → (q : I.Query) × I.spec q
  /-- Whether the verifier accepted every opening. -/
  accepted : Bool

/-- The adversary wins a binding game when the verifier accepted every opening and no data
answers all claims. -/
def BindingOutcome.Wins (o : BindingOutcome I L) : Prop :=
  o.accepted = true ∧ ¬ ConsistentData o.claims

end Outcome

/-- A claim for fixed-claim binding consists of a query `q`, a claimed answer `r` and an opening
prover for `q`. -/
abbrev Claim :=
  (q : I.Query) × I.spec q ×
    ProverStrategy (unifSpec + ambient) (FC.openProtocolSpec q) (fun _ => PUnit)

/-- The adversary sees the public parameters and fixes its commitment, all `L` claims and all
opening provers before any opening runs. -/
abbrev FixedClaimAdversary (L : ℕ) :=
  FC.PP → OracleComp (unifSpec + ambient) (FC.Cm × (Fin L → FC.Claim))

/-- The adversary fixes all claims and provers before any opening runs. The game runs every
opening and returns the claims and whether the verifier accepted every opening. The adversary
wins when the outcome satisfies `BindingOutcome.Wins`. In `functionBindingGame`, the joint
adversary can also use earlier challenges to choose later claims. -/
def fixedClaimBindingGame (chal : FC.ChallengeSampler) (L : ℕ)
    (A : FC.FixedClaimAdversary L) : OracleComp (unifSpec + ambient) (BindingOutcome I L) := do
  let pp ← FC.setup
  let out ← A pp
  let decisions ← Fin.mOfFn L fun i =>
    FC.interact chal (out.2 i).1 (pp, out.1, (out.2 i).2.1) (out.2 i).2.2
  let verdicts ← Fin.mOfFn L decisions
  return ⟨fun i => ⟨(out.2 i).1, (out.2 i).2.1⟩, decide (∀ i, verdicts i = true)⟩

/-- Run the fixed-claim binding game with initial state sampled by `init` and ambient handler
`impl`. -/
def fixedClaimBindingExperiment {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl ambient (StateT σ ProbComp)) (chal : FC.ChallengeSampler) (L : ℕ)
    (A : FC.FixedClaimAdversary L) : ProbComp (BindingOutcome I L) :=
  runGame init impl (FC.fixedClaimBindingGame chal L A)

/-- The probability that the adversary wins the fixed-claim binding experiment: that the
verifier accepts every opening and no data answers all claims. -/
noncomputable def fixedClaimBindingAdvantage {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl ambient (StateT σ ProbComp)) (chal : FC.ChallengeSampler) (L : ℕ)
    (A : FC.FixedClaimAdversary L) : ℝ≥0∞ :=
  Pr{let o ← FC.fixedClaimBindingExperiment init impl chal L A}[o.Wins]

/-- Every adversary in `Adv` has fixed-claim binding advantage at most `ε`.
The adversary fixes all claims and provers before any opening runs. The predicate holds at fixed
parameters for the given class `Adv`. It holds trivially for an empty class.
`ArkLib.Commitments.FunctionalCommitment.JointBinding` defines `FunctionBinding` for joint
adversaries that can choose later claims after seeing earlier challenges. -/
def FixedClaimBinding {σ : Type} (init : ProbComp σ) (impl : QueryImpl ambient (StateT σ ProbComp))
    (chal : FC.ChallengeSampler) (L : ℕ) (Adv : Set (FC.FixedClaimAdversary L))
    (ε : ℝ≥0∞) : Prop :=
  ∀ A ∈ Adv, FC.fixedClaimBindingAdvantage init impl chal L A ≤ ε

end FunctionalCommitment
