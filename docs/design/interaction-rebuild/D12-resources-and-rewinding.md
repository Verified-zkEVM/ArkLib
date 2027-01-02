# D12. Security models with resources, and the rewinding design

**Status:** Proposed: awaiting maintainer approval.
**Implemented by:** Interface rework 5 (measurable spaces inside the definitions, plain
extraction outcomes), rework 7 (resources on adversary and extraction models) and rework 8
(distinguisher and simulator interfaces); see the order of work in the
[README](README.md#interface-rework). Section 5 (rewinding) is a design note only: no rework
implements it, and [issue #1410](https://github.com/Verified-zkEVM/ArkLib/issues/1410) tracks the
implementation.

Names are those on `main` since PR #1698 (`Transcript`, `ViewTranscript`, `ProverStrategy`,
`Generic.*`) and those of records D10 and D11 (plain relations and plain interfaces). Lean blocks
marked "intended, not existing" specify work; the other blocks quote `main`.

## Decision

### 1. Adversary models carry resources

On `main` an adversary model is a class of adversaries and the distribution of each one's run
(`ArkLib/Interactive/Security/Model.lean:64`):

```lean
structure AdversaryModel (StmtIn Outcome : Type) [MeasurableSpace StmtIn] [MeasurableSpace
    Outcome] where
  Adv : Type w
  outcome : Adv → Measure (StmtIn × Outcome)
  mass_le_one : ∀ adv, outcome adv Set.univ ≤ 1
```

Rework 7 adds a resource type and a cost. Rework 5 has already moved the measurable space
inside:

```lean
-- intended, not existing
structure AdversaryModel (StmtIn Outcome : Type) where
  Adv : Type w
  /-- What the model measures about an adversary: `Unit`, a query count, a runtime record. -/
  Resource : Type
  cost : Adv → Resource
  outcome : Adv → @Measure (StmtIn × Outcome) ⊤
  mass_le_one : ∀ adv, outcome adv Set.univ ≤ 1
```

- **Errors are functions of resources.** Every notion stated over an adversary model (soundness
  and knowledge soundness) takes `ε : M.Resource → ℝ≥0∞` and bounds the bad event of adversary
  `adv` by `ε (M.cost adv)`. One statement then gives a whole trade-off curve, such as
  `fun Q => (Q + L) * ε₀` for state restoration. For each such notion a wrapper over models with
  `Resource := Unit` takes a plain `ε : ℝ≥0∞`, which is how most statements read today.
  Completeness and the round-by-round notions quantify over no adversary model (record D7,
  section 1) and keep their errors.
- **`Resource : Type`**, a fixed universe. `scripts/UniverseRule.lean` checks every module under
  `ArkLib.Interactive` and `ArkLib.Relation` for universe parameters that no argument type
  determines. The adversary universe `w` of `AdversaryModel` is the one allowlisted exception
  (`scripts/universe_rule_allowlist.txt`). New model declarations use a determined or a fixed
  universe: `Ext : Type w` below is determined by the model `M`, and the zero-knowledge
  interfaces of section 3 use `Type`.
- **The measurable space is `⊤` inside the definitions of the classical models.** The
  `[MeasurableSpace …]` and `[DiscreteMeasurableSpace …]` binders on every security statement
  (for example `AdversaryModel.knowledgeSoundnessWith`,
  `ArkLib/Interactive/Security/KnowledgeSoundness.lean:99`) go away, and every event is
  measurable for `⊤`. Record D9 leaves open whether a quantum outcome is a measure on a smaller
  sigma algebra. A distribution on a smaller sigma algebra does not by itself give a measure on all
  subsets with the same meaning. The quantum model is therefore an instance only with evidence that
  its outcome is a discrete distribution; otherwise the generic model keeps a measurable-space
  parameter, and the classical wrappers fix it to `⊤` (open point 11).

The instances below are models, not new definitions of soundness:

| Model | `Resource` | `cost` | Where the bound comes from on `main` |
|---|---|---|---|
| Classical (`Verifier.nonAdaptiveModel`, `Model.lean:511`) | `Unit` | `fun _ => ()` | today's notions |
| Query-bounded state restoration | `ℕ` | the adversary's total query bound | `stateRestoration_knowledge_soundness` (`StateRestoration/KnowledgeSoundness.lean:295`), error `(Q + rounds.length) * error` |
| Concrete runtime | a record of step and query counts | the adversary's declared bounds | needs a cost backend (section 4) |
| Quantum query count (record D9) | `ℕ` | number of quantum random-oracle queries | D9's quantum track |

> **Update, December 12, 2026.** The state-restoration row describes `main` when the record was
> written. `stateRestoration_knowledge_soundness` and its fixed-round game were removed. The
> query-bounded model is now `Verifier.srModel`, whose budget counts the queries that a counting
> predicate selects. `Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness_uniform`
> (`StateRestoration/OfRoundByRound.lean`) requires the predicate to count every keyed prover
> query. [Current status](../00-current-status.md#interaction-layer-security) describes the game
> and states the theorem's other hypotheses and its error bound.

**Soundness quantifies over provers with output `Unit`.** Verifier-level soundness on `main`
quantifies over every prover output family (`∀ ProverOut` in
`ArkLib/Interactive/Security/Soundness.lean`). Since soundness never reads the prover's output,
the classical soundness model fixes it to `Unit`. One lemma covers the other output types:

```lean
-- intended, not existing
/-- Mapping a prover's output does not change the distribution of the transcript and verdict. -/
theorem run_mapOutput (V : Verifier ambient protocol StmtIn StmtOut) (stmt : StmtIn)
    (P : ProverStrategy ambient protocol (fun _ => Out)) (f : Out → Out') :
    (fun o => (o.1, o.2.2)) <$> V.run stmt (P.mapOutput f) =
      (fun o => (o.1, o.2.2)) <$> V.run stmt P
```

`Verifier.run` takes the input statement (`ArkLib/Interactive/Execution.lean:138`).

### 2. Extraction interfaces carry resources and a marginal slack

On `main` an extraction interface fixes the extractors, the joint distribution of the run and the
extracted witness, and a cost in `ℝ≥0∞` (`ArkLib/Interactive/Security/Extractor.lean:59`).
Knowledge soundness bounds that cost by a budget in `ℝ≥0∞` and requires the run's marginal to be
exactly the model's outcome (`KnowledgeSoundness.lean:99–112`). Rework 5 makes the outcome
types plain, and rework 7 adds the resource, the budget relation and the slack:

```lean
-- intended, not existing
-- Every type below carries `⊤` as its measurable space. `Measure.map` and the events use these
-- same instances on `StmtIn × Outcome × Option WitIn` and on `StmtIn × Outcome`.
structure ExtractionInterface (M : AdversaryModel.{w} StmtIn Outcome) (WitIn : Type) where
  Ext : Type w
  Resource : Type
  cost : Ext → M.Adv → Resource
  experiment : Ext → M.Adv → @Measure (StmtIn × Outcome × Option WitIn) ⊤
  mass_le_one : ∀ E adv, experiment E adv Set.univ ≤ 1

def AdversaryModel.knowledgeSoundnessWith (M : AdversaryModel StmtIn Outcome)
    (relIn : Set (StmtIn × WitIn)) (valid : StmtIn → Outcome → Prop)
    (I : ExtractionInterface M WitIn) (E : I.Ext)
    (budget : M.Resource → I.Resource → Prop) (δ ε : M.Resource → ℝ≥0∞) : Prop :=
  ∀ adv,
    Measure.statEDist ((I.experiment E adv).map fun x => (x.1, x.2.1)) (M.outcome adv)
      ≤ δ (M.cost adv) ∧
    budget (M.cost adv) (I.cost E adv) ∧
    I.experiment E adv {x | valid x.1 x.2.1 ∧ ∀ w ∈ x.2.2, (x.1, w) ∉ relIn} ≤ ε (M.cost adv)
```

- **Validity reads the input statement.** Two inputs can produce the same transcript, prover
  output and verdict but differ in whether the output is valid. Today's game takes
  `J : StmtIn → OutputJudgement …` and tests `(J stmt).valid obs`
  (`ArkLib/Interactive/Security/KnowledgeSoundness.lean:99–114`); the output relation of
  `stateRestoration_knowledge_soundness` reads the input statement
  (`ArkLib/Interactive/Security/StateRestoration/KnowledgeSoundness.lean:295`). `valid` therefore
  takes the tagged statement and the outcome.

  > **Update, December 12, 2026.** That theorem and its file were removed. In the current
  > `Verifier.srKnowledgeSoundness`, the output relation is a set of pairs of an output statement
  > and a decoded witness. Validity can still depend on the input: the payload reader takes the
  > input statement, which `SROutcome` records.

- **Plain types.** With plain witnesses (record D10) the experiment returns a product, not
  `Σ stmt, Outcome × Option (WitIn stmt)`.
- **`budget` is a relation** between the adversary's resources and the extractor's cost. A
  statement can then say "at most `∏ kᵢ` expected resumes" or "at most `Q · T` steps for an
  adversary with `Q` queries". Today's `cost ≤ budget` is the `Resource := ℝ≥0∞` case.
- **The marginal slack `δ`** bounds the distance between the run inside the extraction experiment
  and the model's run. The default is `0`, today's exact marginal. Online extraction in the
  quantum random-oracle model needs `δ > 0` (record D9, section 4). With slack `δ`, knowledge
  soundness implies soundness with error `ε + δ` on statements outside the language, because the
  projected validity event can lose up to `δ` (a target lemma). The distance is
  `Measure.statEDist` from VCVio's `ToMathlib/MeasureTheory/Measure/TotalVariation.lean`, the
  supremum over events of `ENNReal.absDiff (μ s) (ν s)`, in `ℝ≥0∞`. VCVio's `measureTVDist` and
  `measureETVDist` (`VCVio/EvalDist/MeasureTVDist/Basic.lean`) are the same distance between the
  output distributions of two computations. The extraction experiment is a measure, and `statEDist`
  applies to it directly.

### 3. Zero knowledge: distinguisher and simulator interfaces

On `main`, `hvzkWith` bounds `ENNReal.ofReal (discreteTVDist (some <$> honestVerifierView …)
(simulator stmt))` by `error stmt` (`ArkLib/Interactive/Security/ZeroKnowledge.lean:101`), and
`hvzk` asks for one simulator. Rework 8 states zero knowledge against two interfaces:

```lean
-- intended, not existing
structure DistinguisherModel (StmtIn View : Type) where
  Dist : Type
  Resource : Type
  cost : Dist → Resource
  /-- A distinguisher tests one sample of the view; `none` is a failed simulation. -/
  test : Dist → StmtIn → Option View → ProbComp Bool

structure SimulatorInterface (StmtIn View : Type) where
  Sim : Type
  Resource : Type
  cost : Sim → Resource
  simulate : Sim → StmtIn → ProbComp (Option View)

/-- The advantage of `D` at `stmt`: the difference of acceptance probabilities. -/
noncomputable def DistinguisherModel.advantage (DM : DistinguisherModel StmtIn View)
    (D : DM.Dist) (stmt : StmtIn) (real ideal : ProbComp (Option View)) : ℝ≥0∞ :=
  ENNReal.absDiff Pr[= true | real >>= DM.test D stmt] Pr[= true | ideal >>= DM.test D stmt]
```

`View` is the honest-verifier view, after rework 3 a `Transcript protocol` with the ambient query
log. `ENNReal.absDiff` (`ToMathlib/Data/ENNReal/AbsDiff.lean` in VCVio) is `(a - b) + (b - a)`,
the absolute difference in `ℝ≥0∞`; the plain `|a - b|` is not defined there.

The error depends on the statement and on the distinguisher's resources, and the simulator is
chosen before the statement:

```lean
-- intended, not existing
def zkWith (DM : DistinguisherModel StmtIn View) (SI : SimulatorInterface StmtIn View)
    (relIn : Set (StmtIn × WitIn)) (real : StmtIn → WitIn → ProbComp (Option View))
    (S : SI.Sim) (ε : StmtIn → DM.Resource → ℝ≥0∞) : Prop :=
  ∀ stmt w, (stmt, w) ∈ relIn → ∀ D : DM.Dist,
    DM.advantage D stmt (real stmt w) (SI.simulate S stmt) ≤ ε stmt (DM.cost D)

def zk (DM : DistinguisherModel StmtIn View) (SI : SimulatorInterface StmtIn View)
    (relIn : Set (StmtIn × WitIn)) (real : StmtIn → WitIn → ProbComp (Option View))
    (simBudget : SI.Resource → Prop) (ε : StmtIn → DM.Resource → ℝ≥0∞) : Prop :=
  ∃ S : SI.Sim, simBudget (SI.cost S) ∧ zkWith DM SI relIn real S ε
```

On `main`, `hvzkWith` and `hvzk` take `error : StmtIn → ℝ≥0∞`, and `hvzk` chooses one simulator
for all related pairs (`ArkLib/Interactive/Security/ZeroKnowledge.lean:101–115`). The form above
keeps both: `ε stmt ()` is today's `error stmt` when `DM.Resource := Unit`.

**A distinguisher reads one sample, not the distribution.** Suppose instead a distinguisher were
a function of the view's distribution, `prob : Dist → StmtIn → Measure View → ℝ≥0∞`. Then the
function that returns `1` on the honest distribution and `0` on every other measure is a
distinguisher. Its advantage is `1` against every simulator that is not exact. Statistical zero
knowledge with any error below `1` would then force perfect simulation, and the supremum over
distinguishers would not be the statistical distance. A computational notion would fail too, since
"efficient" constrains a program that samples and decides, not a function on measures.

**`hvzk` becomes the statistical instance.** Its distinguishers are events,
`Dist := Set (Option View)`, with `Resource := Unit`, `ε stmt () := error stmt`, and the test
`fun S _ v => pure (decide (v ∈ S))` under classical decidability. The supremum of the advantage
over these tests is `Measure.statEDist` of the two distributions by the definition of `statEDist`.
Rework 8 proves `hvzk_iff` against today's `discreteTVDist` form, and proves that randomized tests
reach the same supremum.

### 4. Realization certificates stay separate

The definitions above never mention a machine model or a cost backend. A runtime bound is a
separate certificate that a program in some backend realizes a prover, verifier, extractor or
simulator within a stated cost, and it instantiates `Resource` and `cost` of a model. The backend
route through PolyFun's cost semantics waits for PolyFun PRs #648 and #649 (open on 2026-12-05)
and a PolyFun pin bump in ArkLib; ArkLib pins PolyFun at `0e115dce98` today. The efficiency
chapters [03a](../03a-extractor-efficiency.md) and [03b](../03b-extractor-execution.md) keep
their accounting boundary.

### 5. Rewinding (design note)

This section specifies a classical rewinding interface for plain protocols. Oracle protocols use
it through `toPlain` (record D11). It is one more extraction interface in the sense of section 2.

#### 5.1 Existing interfaces

- **A strategy at a challenge node is a continuation.** On `main`,
  `ProverStrategy.challenge_eq` (`ArkLib/Interactive/Prover.lean:106`) unfolds the strategy at
  `ProtocolSpec.challenge C rest` to `OracleComp ambient ((c : C) → ProverStrategy ambient rest …)`.
  The slot runs before the challenge is known and returns a function of the challenge. Record D9,
  section 4, observes that applying this function to a second challenge is rewinding to that
  node, and that quantum provers do not allow it.
- **Issue #1410's decisions.** The prover's private randomness is a fixed tape. Extractors are
  bounded by expected and by truncated run counts; truncating at `N` runs adds `T / N` to the
  error by Markov's inequality, for expected count `T`. Verifiers are public-coin: the verdict is a
  function of the statement and the transcript, stated as a named hypothesis. The protocol-free
  rerun engine and tree finder belong in VCVio; ArkLib supplies the instances and consumers.
- **VCVio's rerun engine** (at ArkLib's VCVio pin, `VCVio/CryptoFoundations/Rewinding/`).
  `ResetPolicy` (`Basic.lean:44`) splits an oracle's state into a persistent world and a cursor
  local to one execution. `ResetPolicy.faithful` says one execution has the honest distribution, and
  the field `frozen` says a completed query is answered the same way in any larger world.
  `rerunSpec Q α := Q →ₒ α` (`Basic.lean:91`) is the interface of complete reruns: a query `q`
  selects one complete run. `ResetPolicy.rerun` (`Basic.lean:104`) answers it by running the
  selected computation from `P.begin` in the current world, and returns the output with the
  extended world and the run count incremented.
  `fixedTape` (`FixedTape.lean:145`), `ofRandomOracle`, `persistent`, `stateless` and `product`
  (`Instances.lean`) are reset policies. `IsFinder` and `IsTreeFinder` (`Finder.lean`) state what
  a tree finder must achieve. The program `thresholdFinder` (`Threshold.lean:144`, after Attema,
  Cramer and Kohl, CRYPTO 2021) works on rounds indexed by `Fin n`, and its contract
  `isTreeFinder_thresholdFinder` (`ThresholdFinder.lean:190`) gives at most `∏ᵢ kᵢ` expected calls
  and `ε ≤ κ + (1 − κ) p` with `κ = 1 − ∏ᵢ (1 − (kᵢ − 1)/|Cᵢ|)`, where `ε` averages acceptance
  over uniform complete challenge vectors. `ResetPolicy.finder_bounds` (`FinderBridge.lean:129`)
  transfers finder bounds to frozen reruns. `chargedAttempt` and `costAdapter` (`Cost.lean`) add
  to each rerun a charge: the declared oracle-query cost of the run under a cost model, or a
  charge that the run reports. They do not measure all prover work (the accounting boundary in
  the module docstring of `Cost.lean`).
- **Expected-cost requirements**, from chapter
  [03b](../03b-extractor-execution.md#expected-time-rewinding-and-tree-acquisition). Rewinding
  cost must count work spent in failed and timed-out attempts, and composing random
  numbers of calls needs stopping-time arguments, not pathwise bind laws.
- **Legacy.** `ArkLib/OracleReduction/Security/Rewinding.lean` declares an unfinished
  `Extractor.Rewinding` whose prover oracle is indexed by partial transcripts. Its execution is
  not formalized.

#### 5.2 Handles and the rewinding oracle

A rewinding extractor never holds the prover. It holds *handles*, and it uses them through one
oracle, `rewindSpec`.

```lean
-- intended, not existing (ArkLib/Interactive/Security/Rewinding/Spec.lean)
/-- A recorded visit to a challenge node. `id` tells apart visits to the same node, which
differ in the challenges before it. -/
structure Handle (protocol : ProtocolSpec) where
  node : ChallengeNode plainRoles protocol
  id : ℕ

/-- A challenge for every challenge node. A resume reads it at the handle's node and at every
later challenge node of the new run. -/
abbrev ChallengeScript (protocol : ProtocolSpec) :=
  (n : ChallengeNode plainRoles protocol) → challengeSpec plainRoles protocol n

/-- What a resume returns: the completed transcript, the prover's output, the verdict, the
ambient queries of the prover and of the verifier during the resume, and the handles recorded at
the challenge nodes after the resumed one. -/
structure Resumed (ambient : OracleSpec ι) (protocol : ProtocolSpec) (Out StmtOut : Type) where
  transcript : Transcript protocol
  out : Out
  verdict : Option StmtOut
  proverLog : QueryLog ambient
  verifierLog : QueryLog ambient
  handles : List (Handle protocol)

/-- One query, `(h, script)`: resume handle `h` under `script`. The answer is `none` when `h`
names no recorded visit, or when the resumed run fails. -/
def rewindSpec (ambient : OracleSpec ι) (protocol : ProtocolSpec) (Out StmtOut : Type) :
    OracleSpec (Handle protocol × ChallengeScript protocol) :=
  fun _ => Option (Resumed ambient protocol Out StmtOut)
```

`ChallengeNode` and `challengeSpec` (both in `ArkLib/Interactive/ProtocolSpec.lean`) exist on
`main`. A challenge node records the prover messages before it but not the challenges, because a
challenge never branches the tree (`ProtocolSpec.challenge`). Two visits to one node with different
earlier challenges are different visits, hence the `id`.

**The main run supplies the first handles.** The extraction experiment runs the adversary once,
with challenges from the experiment's challenge oracle. The harness records a handle at every
challenge node of that run. It passes the list to the extractor with the outcome and the main
run's query logs. There is no operation that restarts from the root. When the run has at least
one challenge, the moves before the first challenge node are the same in every run of a frozen
world, and resuming the first handle is a restart. A run with no challenge has no handle; its
main run is the only leaf, and the extractor works from it alone.

**What a handle denotes.** The harness keeps a table that the extractor never sees. Entry `id`
holds five things:

- the node;
- the transcript prefix up to the node, a `PartialTranscriptAt` along the node's spine
  (`ArkLib/Interactive/Security/RoundByRound/Prefix.lean:57`);
- the challenges of that prefix;
- the continuation `f : (c : C) → ProverStrategy …` that the prover's slot returned at the node;
- the reset policy's cursor after that slot ran.

The table is append-only and starts empty in each experiment, and IDs are allocated per
experiment.

**Lookup, not provenance.**

- A query `(h, script)` is answered by table lookup. If the table has no entry `h.id`, or the
  entry's node differs from `h.node`, the harness answers `none` and runs no prover code. The
  query still counts as a resume. The harness compares nodes with classical decidable equality;
  it is a semantics, not executed code.
- An ID does not authenticate where a handle came from. A handle `⟨node, id⟩` whose `id` has an
  entry at `node` passes the lookup whether the extractor guessed it, reused it, or read it from a
  `Resumed` value. This is the intended behavior: every handle that passes denotes a recorded visit
  of this experiment. A design that needs provenance must add a session or issuance boundary
  (open point 4).
- No handle becomes stale. A continuation is a value, and a classical extractor may apply it any
  number of times (record D9, section 4). Since an entry is never removed, a handle stays valid
  for the rest of the experiment. Resuming it again runs the same continuation from the same
  cursor, in the world as extended so far.

**Resuming.** On query `(h, script)` with an entry, the harness restores the entry's cursor,
applies `f` to `script h.node`, and runs the rest of the protocol. At each later challenge node it
records a new entry and answers the challenge with `script` at that node. At the leaf it runs the
prover's terminal computation and the verifier, as in section 5.4, and returns a `Resumed` value
with the queries made during the resume. A failure of the resumed run is returned as `none`.
The extractor's computation therefore loses no mass through it. One resume is one run from the
node to the leaf, and a tree extractor's run count is its resume count.

#### 5.3 The reset policy

The experiment's oracles must form a VCVio `ResetPolicy`, a `product` of the policies below. A
resume restores the cursor stored at the node and keeps the world.

| Oracle | Main run | Resume | Policy |
|---|---|---|---|
| Prover's private coins | drawn from a fixed tape | the tape is kept; the cursor is restored to the node | `fixedTape` (issue #1410) |
| Ambient oracles, for example a lazy random oracle | lazily sampled into the world | the world is kept and extended, never reprogrammed | `ofRandomOracle` or `persistent` |
| Challenges | the experiment's challenge oracle | the extractor's script | none needed |
| Verifier's ambient queries at the leaf | the same world | the same world | as for ambient oracles |
| Extractor's own coins | not used | fresh | `unifSpec` of the extractor |

An oracle with state local to one execution has a reset policy. A counter that starts at zero in
each run is the policy with `World := Unit`, `Cursor := ℕ`, `begin := 0`, and the deterministic
answer that returns the cursor and increments it. A counter shared across resumes is different: its
answer to a completed query changes in a larger world, which violates `frozen`, and the rewinding
interface does not apply to it. A policy that draws fresh coins for the prover after the fork
also violates `frozen`; section "Alternatives considered" discusses it.

The table allows the verifier's verdict to read the frozen world through its ambient queries.
The target bounds of section 5.6 do not cover such verifiers: they assume #1410's public-coin
hypothesis, under which the verdict is a function of the statement and the transcript. A
verifier whose verdict depends on the world needs its own hypotheses and its own
special-soundness statement.

#### 5.4 Harness traversal

The harness is defined by recursion on the protocol and the strategy, in the same cases as
`ProverStrategy.done_eq`, `ProverStrategy.message_eq` and `ProverStrategy.challenge_eq`:

- at a message node it runs the slot under the reset policy, appends the message to the prefix
  and continues;
- at a challenge node it runs the slot, which returns `f`, records the entry
  `(node, prefix, challenges so far, f, cursor)` under a fresh `id`, obtains the challenge (from
  the challenge oracle in the main run, from the script in a resume) and continues with `f c`;
- at the leaf it runs the prover's terminal computation, which by `ProverStrategy.done_eq` is an
  `OracleComp ambient` computation of the output, and records its ambient queries in the prover's
  log. It then runs the verifier on the completed transcript and returns the output, the verdict,
  the query logs and the handles it recorded.

The main run is this recursion from the root. By `ResetPolicy.faithful`, its distribution is the
honest distribution of the run, which is the model's outcome.

#### 5.5 Rewinding extractors and their cost

```lean
-- intended, not existing
abbrev RewindingExtractor (ambient : OracleSpec ι) (protocol : ProtocolSpec)
    (StmtIn Out StmtOut WitIn : Type) :=
  StmtIn → (Transcript protocol × Out × Option StmtOut) →
    (proverLog verifierLog : QueryLog ambient) → List (Handle protocol) →
    OptionT (OracleComp (unifSpec + (ambient + rewindSpec ambient protocol Out StmtOut))) WitIn
```

The extractor receives the statement, the main run's outcome, the prover's and the verifier's
ambient query logs of the main run, and its handles. These are the logs that today's
straight-line game passes (`Extractor.StraightLine`,
`ArkLib/Interactive/Security/Extractor.lean:262`). Its own ambient queries go through the same
persistent world, starting at the ambient cursor with which the main run ended. That cursor
belongs to the extractor and is kept apart from the cursors that resumes restore. For the
ambient policies of section 5.3, `persistent` and `ofRandomOracle`, the cursor is `Unit` and
this makes no difference. For a policy with a real
cursor, such as an execution-local counter, it matches today's straight-line game, which
continues from the full state after the run (`nonAdaptiveStraightLine`, `Extractor.lean:418`).

**Failure and timeout.** The experiment is the main run followed by the extractor. An extraction
fault or timeout is recorded as the returned value `none` on the fixed main-run outcome. The
extractor's `OptionT` failure becomes `none`, a truncated extractor that reaches its cap returns
`none`, and a failed resume is already `none` (section 5.2). The cost spent on that path is kept
with the returned value. The joint distribution then has mass at most one, and its projection to the
main-run outcome is the main run's distribution.

**Cost.** The cost of an extractor against an adversary is its number of `rewindSpec` queries,
lookups that fail included. The main run is not a resume and is not counted; a statement that
counts all prover runs adds one. Here resume counts replace the slot-execution counts of record
D9, section 4. Two forms:

- *expected* (`Resource := ℝ≥0∞`). VCVio's `expectedCalls` (`Basic.lean:119–123`) integrates the
  counter on returned outputs. Under the convention above every fault and timeout is a returned
  output, and its resumes are counted. `OracleComp.expectedSimulatedQueryCount_bind` keeps the
  charge of a failing step for a partial handler. An extractor that is not totalized this way
  still needs the totalization or prefix-cost proof of chapter
  [03b](../03b-extractor-execution.md#expected-time-rewinding-and-tree-acquisition);
- *truncated* (`Resource := ℕ`): a cap `N > 0` on the number of resumes in every execution.
  Truncating an extractor with expected count `T` at `N` adds `T / N` to the knowledge error by
  Markov's inequality (issue #1410), given the counting and failure convention above.

Charging each resume by declared oracle-query costs, or by a charge the run reports, instead of
counting it as one, uses VCVio's `chargedAttempt` and `costAdapter`.

**The interface.** `ExtractionInterface.rewinding P` (intended name) has `Ext :=
RewindingExtractor …`, one of the two costs above, and as `experiment` the distribution of the main
run followed by the extractor with `rewindSpec` answered by the harness. Under the failure
convention above, the marginal condition holds with `δ = 0`: the extractor acts only after the main
run, it loses no mass, and the main run has the model's distribution. Without that convention, lost
mass enters `δ`. `nonAdaptiveStraightLine_marginal_tagged`
(`ArkLib/Interactive/Security/Extractor.lean:554`) proves the same for straight-line extractors. The
classical interfaces stay nested as in record D9, section 4. A query-log extractor is a rewinding
extractor that never resumes: it receives the same transcript, output and logs. Straight-line
knowledge therefore implies rewinding knowledge with cost `0`.

#### 5.6 Consumers and target bounds

The first consumers are special soundness (a two-special-sound Σ-protocol first), coordinate-wise
special soundness (legacy development in
`ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/`), and the tree extractor for
`(k₁, …, k_μ)`-special-sound multi-round protocols (legacy tree machinery in
`ArkLib/OracleReduction/Security/TranscriptTree/`; client `ArkLib/Commitments/Functional/Hachi/`).

The bounds below are **targets to prove**, after Attema, Cramer and Kohl (CRYPTO 2021) and
Attema, Fehr and Klooß (TCC 2022, ePrint 2021/1377). They are not facts about the library, and
docstrings state them only once proved.

Targets 2 to 4 assume the following hypotheses, and fail without them:

- the protocol has a fixed protocol spec, with challenge rounds indexed by `Fin μ` and challenge
  sets `Cᵢ`;
- in the main run, the challenges are independent and uniform on each `Cᵢ`, and independent of
  the frozen prover world. The finder's challenges are not of this form: the finder draws them
  with independent private coins that drive an adaptive query schedule. VCVio's threshold
  finder samples its first child uniformly, stops if that child fails, and otherwise samples the
  remaining children without replacement (`ThresholdRound.lean`). Its contract averages
  acceptance over uniform complete challenge vectors (`FinderBridge.lean:119`), which is the
  main run's acceptance probability under this hypothesis;
- the verifier satisfies #1410's named public-coin hypothesis: the verdict is a function of the
  statement and the transcript;
- the finder searches for the same event that the knowledge game tests: an accepting run whose
  outcome is valid for the input statement (`valid stmt obs`, section 2).

A counterexample shows why the challenge distribution matters. Take one Boolean challenge and
`k = 2`, let the main run's challenge oracle always return `true`, and let the verifier accept
exactly on `true`. Then the main run accepts with probability `1` and `κ = 1/2`, but no accepting
tree with two leaves exists.

1. *Resume is a frozen rerun.* Let `h` be a handle of the main run. Project the answer to
   `(h, script)` to its transcript, prover output and verdict. This drops handle allocation (the
   `handles` field and the IDs of new entries) and the resume's logs, which hold only the queries
   after `h.node`, while a complete rerun's logs also hold the replayed prefix. The projection has
   the distribution of the transcript, output and verdict of a complete frozen rerun
   (`ResetPolicy.rerun` on `rerunSpec`) under a combined challenge script: the challenges recorded
   for the prefix before `h.node`, and `script` from `h.node` on. A statement about logs compares
   the resume's logs with the rerun's logs after the replayed prefix is removed.
   Both runs share the same extended world, or the same eager table. After a resume has run once,
   a repeat conditioned on that history sees the answers it fixed; the equation holds against a
   rerun with the same history. To bring `ResetPolicy.finder_bounds` and `thresholdFinder` to the
   handle interface, the target also needs a joint simulation for adaptive sequences of resumes,
   and a comparison of the resume count with the rerun count. That simulation compares IDs only
   through a correspondence between the entries of the two tables.
2. *Tree extractor, expected cost.* For thresholds `1 ≤ kᵢ ≤ |Cᵢ|`, the threshold tree extractor
   makes at most `∏ᵢ kᵢ` resumes in expectation, counting failed attempts.
3. *Tree extractor, success.* Let `ε` be the probability that the main run produces a valid
   accepting outcome, and `κ = 1 − ∏ᵢ (1 − (kᵢ − 1)/|Cᵢ|)`. The extractor finds an accepting
   `(k₁, …, k_μ)`-tree with probability at least `ε − κ`. A special-soundness extractor then
   computes a witness from the tree. How this success bound becomes the coupled bound of
   `knowledgeSoundnessWith` (acceptance without a witness at most `κ'`) is a separate proof
   obligation, and `κ'` may differ from `κ`.
4. *Truncation.* Capping the extractor at `N > 0` resumes adds `∏ᵢ kᵢ / N` to the error.
5. *Fiat–Shamir.* The knowledge error `(Q + 1) κ` with an expected `K + Q (K − 1)` runs,
   `K = ∏ᵢ kᵢ`, for a NARG adversary with `Q` random-oracle queries. This is a target for the
   separate ROM forking interface, not for this one.

#### 5.7 Relation to the other interfaces

- **Quantum.** Record D9, section 4: a quantum prover's state at a challenge node cannot be
  copied, and `rewindSpec` therefore has no quantum instance. Quantum rewinding is a different
  interface over unitary-presented provers.
- **ROM forking.** Rewinding a Fiat–Shamir NARG adversary at a random-oracle query forks a
  non-interactive adversary, not a strategy at a challenge node. It is a separate extraction
  interface on NARG adversaries.

## Rationale

**Resources.** State restoration, concrete runtime and quantum query counts differ only in what
they measure about the adversary. With `Resource` and `cost` in the model, each is an instance,
and soundness and knowledge soundness are defined once. Composition theorems need laws for how
the resources of the parts combine, which this record does not fix. An error that
is a function of the resource states the trade-off curve in one theorem, where a restricted
model (`M.restrict (cost ≤ B)`) needs one theorem per bound. The two say the same thing for an
ordered resource and a monotone `ε`, when both sides use the same fixed extractor and the same
bounds. A family of per-budget theorems may choose a different extractor at each budget, and is
then a weaker statement.

**Measurable spaces inside.** Security statements on `main` carry discrete measurable-space
binders on statements, outcomes and witness families. With `⊤` inside the definitions every
event is measurable and the binders go away. Nothing is lost for the classical models, whose
outcomes are distributions of discrete computations. The quantum model needs the evidence that
section 1 asks for.

**A test-based distinguisher**, for the reason given in section 3.

**Rewinding through handles.** A handle lets the extractor say "this node, on this run" without
holding the prover. The extractor therefore cannot read the prover's code, and its cost counts
operations. Resuming a continuation costs one run from the node, not a complete rerun. Target 1,
with its joint simulation, would make the complete-rerun results of VCVio available. A handle
that fails lookup has a defined answer, and no handle becomes stale. The interface therefore
needs no well-formedness side condition on extractors.

## Alternatives considered

- **`ε : ℝ≥0∞` with restricted models.** Equivalent for an ordered resource and a monotone `ε`
  when one fixed extractor serves every bound, but one theorem per resource bound.
- **A distinguisher on whole distributions.** Rejected in section 3.
- **A step-wise resume** that stops at every challenge node and asks for the next challenge.
  The script form gets the same adaptivity. A resume returns the handles of its later nodes, and
  the extractor can resume one of them after reading the message before it. That costs one more
  resume. The script form makes one resume one run, which matches the run counts of the
  tree-extraction literature.
- **A root restart operation.** Redundant in a frozen world when the run has a challenge
  (section 5.2). It would matter only for worlds that change between runs, which this design
  excludes.
- **Fresh coins for the prover after the fork.** This is a different policy, and it violates
  `frozen`. The special-soundness literature assumes a fixed tape, and issue #1410 adopted it.
- **Rewinding through `rerunSpec` only** (complete reruns from the root on a challenge script).
  This works today with VCVio's engine, and target 1 would reduce the handle interface to it. As the
  interface itself it repeats the prefix before the forking node in every branch, which is prover
  work that a resume skips.

## Consequences

- Every soundness and knowledge-soundness statement over an adversary model gains a
  resource-typed error; completeness and the round-by-round notions keep their errors. The `Unit`
  wrappers keep existing statements readable. Each changed statement is reviewed for the same
  meaning.
- `knowledgeSoundnessWith` takes `budget` as a relation, a slack `δ` and a validity predicate on
  the input statement and the outcome; today's form is the `Resource := ℝ≥0∞`, `δ = 0` case.
- `hvzkWith` and `hvzk` are restated as the statistical instance with an `_iff` lemma, keeping the
  statement-dependent error and the one simulator chosen before the statement.
- The rewinding interface needs no change to `ProverStrategy`. It adds a harness, a handle type and
  an extraction-interface instance, and consumes VCVio's rewinding engine at the current pin.

## Open points

Questions for the maintainer, mostly about rewinding:

1. **Variable protocol spec.** VCVio's threshold finder indexes rounds by `Fin n` with a fixed
   challenge set per round. In the interaction layer a message can change the rest of the protocol,
   and the challenge nodes and their types then depend on the path. Either the tree extractor is
   stated for protocols with a fixed spec first, or the finder is generalized to
   `ChallengeNode`-indexed trees. Transcript trees are now indexed by protocol nodes, with a node
   shape at each challenge node (`ArkLib/Interactive/TranscriptTree.lean`); the finder question
   stays open.
2. **Root restart.** Whether a root restart operation is wanted for worlds that are not frozen,
   and which worlds those would be.
3. **A computable harness.** The harness compares nodes with classical decidable equality.
   Whether a computable harness (needing `DecidableEq` on challenge nodes, hence on message types)
   is wanted for testing.
4. **Failed lookups and provenance.** This note charges a query that fails lookup as one resume.
   The alternative charges nothing, which is harmless for a well-formed extractor but lets a cost
   bound ignore wasted queries. Separately, a handle ID does not show where the handle came from.
   Whether some consumer needs a session or issuance boundary for that.
5. **Expected cost through failure.** Section 5.5 records every fault and timeout as a returned
   `none`, and `expectedCalls` then counts its resumes. Whether to adopt this totalization or a
   prefix-cost semantics (chapter 03b) for extractors that fail inside the base monad.
6. **Composing rewinding extractors.** Two ordinary sequential stages add their expected costs.
   Nested calls, where each step of one extractor runs another, multiply them; that is a target
   that needs conditional cost bounds over reachable histories (chapter 03b). Whether the
   interface needs either theorem before the first consumer, or only after.
7. **Logs of resumes.** Section 5.2 returns the queries made during a resume. Whether a resume
   should also return the prefix's queries, which the extractor already has from the main run's
   logs or from the resume that recorded the handle.
8. **Sparse trees.** Coordinate-wise special soundness extracts from trees that are not products
   of thresholds. Its finder is VCVio's `OracleComp.blockFinder`
   (`VCVio/CryptoFoundations/CoordinateFork/BlockFinder.lean:48`).
   `ArkLib/Security/CoordinateWise/LayoutBlockFinder.lean` relates it to layouts.
   Whether a future sparse-tree or layout-level composition of such finders belongs in VCVio
   beside `IsTreeFinder`, or in ArkLib. Transcript trees are now indexed by protocol nodes, with a
   node shape at each challenge node, such as the star shape of coordinate-wise special soundness
   (`ArkLib/Interactive/TranscriptTree.lean`); the finder question stays open.
9. **Las Vegas or capped.** Whether the primary statement is the expected-cost (Las Vegas)
   extractor with truncation as a corollary, or the capped extractor with its own error.
10. **Resources elsewhere.** Whether the round-by-round notions, which take no adversary model,
    also take resource-typed errors.
11. **Quantum outcomes.** Whether record D9's quantum model can supply a discrete outcome
    distribution. If it can, `⊤` serves every model; if not, the generic model keeps a
    measurable-space parameter (section 1).
