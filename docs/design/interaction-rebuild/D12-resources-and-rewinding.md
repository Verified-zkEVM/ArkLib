# D12. Security models with resources, and the rewinding design

**Status:** Proposed: awaiting maintainer approval.
**Implemented by:** Interface rework 5 (measurable spaces inside the definitions, plain
extraction outcomes), rework 7 (resources on adversary and extraction models) and rework 8
(distinguisher and simulator interfaces); see the order of work in the
[README](README.md#interface-rework). Section 5 (rewinding) is a design note only: no rework
implements it, and [issue #1410](https://github.com/Verified-zkEVM/ArkLib/issues/1410) tracks the
implementation.

Names follow PR #1698 (`Transcript`, `ViewTranscript`, `ProverStrategy`, `Generic.*`) and records
D10 and D11 (plain relations and plain interfaces). Lean blocks marked "intended, not existing"
specify work; the other blocks quote `main`.

## Decision

### 1. Adversary models carry resources

On `main` an adversary model is a class of adversaries and the law of each one's run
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

- **Errors are functions of resources.** Every notion takes `ε : M.Resource → ℝ≥0∞` and bounds
  the bad event of adversary `adv` by `ε (M.cost adv)`. One statement then gives a whole
  trade-off curve, such as `fun Q => (Q + L) * ε₀` for state restoration. For each notion a
  wrapper over models with `Resource := Unit` takes a plain `ε : ℝ≥0∞`, which is how most
  statements read today.
- **`Resource : Type`**, not a universe-polymorphic type, because `scripts/UniverseRule.lean`
  checks the `ArkLib.Interactive` namespace.
- **The measurable space is `⊤` inside the definitions.** The `[MeasurableSpace …]` and
  `[DiscreteMeasurableSpace …]` binders on every security statement (for example
  `AdversaryModel.knowledgeSoundnessWith`,
  `ArkLib/Interactive/Security/KnowledgeSoundness.lean:99`) go away. Every event is measurable
  for `⊤`.

The instances below are models, not new definitions of soundness:

| Model | `Resource` | `cost` | Where the bound comes from on `main` |
|---|---|---|---|
| Classical (`Verifier.classicalModel`, `Model.lean:511`) | `Unit` | `fun _ => ()` | today's notions |
| Query-bounded state restoration | `ℕ` | the adversary's total query bound | `stateRestoration_knowledge_soundness` (`StateRestoration/KnowledgeSoundness.lean:295`), error `(Q + rounds.length) * error` |
| Concrete runtime | a record of step and query counts | the adversary's declared bounds | needs a cost backend (section 4) |
| Quantum query count (record D9) | `ℕ` | number of quantum random-oracle queries | D9's quantum track |

**Soundness quantifies over provers with output `Unit`.** Verifier-level soundness on `main`
quantifies over every prover output family (`∀ ProverOut` in
`ArkLib/Interactive/Security/Soundness.lean`). Since soundness never reads the prover's output,
the classical soundness model fixes it to `Unit`. One lemma covers the other output types:

```lean
-- intended, not existing
/-- Mapping a prover's output does not change the law of the transcript and the verdict. -/
theorem run_mapOutput (V : Verifier ambient protocol StmtIn StmtOut)
    (P : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) (f : Out → Out') :
    (fun o => (o.1, o.2.2)) <$> run V (P.mapOutput f) = (fun o => (o.1, o.2.2)) <$> run V P
```

### 2. Extraction interfaces carry resources and a marginal slack

On `main` an extraction interface fixes the extractors, the joint law of the run and the
extracted witness, and a cost in `ℝ≥0∞` (`ArkLib/Interactive/Security/Extractor.lean:59`).
Knowledge soundness bounds that cost by a budget in `ℝ≥0∞` and requires the run's marginal to be
exactly the model's outcome (`KnowledgeSoundness.lean:99–112`). Rework 5 makes the outcome
types plain, and rework 7 adds the resource, the budget relation and the slack:

```lean
-- intended, not existing
structure ExtractionInterface (M : AdversaryModel StmtIn Outcome) (WitIn : Type) where
  Ext : Type w
  Resource : Type
  cost : Ext → M.Adv → Resource
  experiment : Ext → M.Adv → @Measure (StmtIn × Outcome × Option WitIn) ⊤

def AdversaryModel.knowledgeSoundnessWith (M : AdversaryModel StmtIn Outcome)
    (relIn : Set (StmtIn × WitIn)) (valid : Outcome → Prop)
    (I : ExtractionInterface M WitIn) (E : I.Ext)
    (budget : M.Resource → I.Resource → Prop) (δ ε : M.Resource → ℝ≥0∞) : Prop :=
  ∀ adv,
    Measure.statEDist ((I.experiment E adv).map fun x => (x.1, x.2.1)) (M.outcome adv)
      ≤ δ (M.cost adv) ∧
    budget (M.cost adv) (I.cost E adv) ∧
    I.experiment E adv {x | valid x.2.1 ∧ ∀ w ∈ x.2.2, (x.1, w) ∉ relIn} ≤ ε (M.cost adv)
```

- **Plain types.** With plain witnesses (record D10) the experiment returns a product, not
  `Σ stmt, Outcome × Option (WitIn stmt)`.
- **`budget` is a relation** between the adversary's resources and the extractor's cost. A
  statement can then say "at most `∏ kᵢ` expected resumes" or "at most `Q · T` steps for an
  adversary with `Q` queries". Today's `cost ≤ budget` is the `Resource := ℝ≥0∞` case.
- **The marginal slack `δ`** bounds the distance between the run inside the extraction experiment
  and the model's run. The default is `0`, today's exact marginal. Online extraction in the
  quantum random-oracle model needs `δ > 0` (record D9, section 4). The distance is
  `Measure.statEDist` from VCVio's `ToMathlib/MeasureTheory/Measure/TotalVariation.lean`, the
  supremum over events of `ENNReal.absDiff (μ s) (ν s)`, in `ℝ≥0∞`. VCVio's `measureTVDist` and
  `measureETVDist` (`VCVio/EvalDist/MeasureTVDist/Basic.lean`) are the same distance between the
  laws of two computations. The extraction experiment is a measure, and `statEDist` applies to
  it directly.

### 3. Zero knowledge: distinguisher and simulator interfaces

On `main`, `hvzkWith` bounds `ENNReal.ofReal (discreteTVDist (some <$> honestVerifierView …)
(simulator stmt))` by `error stmt` (`ArkLib/Interactive/Security/ZeroKnowledge.lean:101`), and
`hvzk` asks for one simulator. Rework 8 states zero knowledge against two interfaces:

```lean
-- intended, not existing
structure DistinguisherModel (StmtIn View : Type) where
  Dist : Type w
  Resource : Type
  cost : Dist → Resource
  /-- A distinguisher tests one sample of the view; `none` is a failed simulation. -/
  test : Dist → StmtIn → Option View → ProbComp Bool

structure SimulatorInterface (StmtIn View : Type) where
  Sim : Type w
  Resource : Type
  cost : Sim → Resource
  simulate : Sim → StmtIn → ProbComp (Option View)

/-- The advantage of `D` at `stmt`: the difference of acceptance probabilities. -/
noncomputable def DistinguisherModel.advantage (DM : DistinguisherModel StmtIn View)
    (D : DM.Dist) (stmt : StmtIn) (real ideal : ProbComp (Option View)) : ℝ≥0∞ :=
  ENNReal.absDiff Pr[= true | real >>= DM.test D stmt] Pr[= true | ideal >>= DM.test D stmt]
```

`View` is the honest-verifier view, after rework 3 a `Transcript protocol` with the ambient query
log. Zero knowledge with error `ε : DM.Resource → ℝ≥0∞` asks for a simulator within a simulator
budget such that every distinguisher `D` has advantage at most `ε (DM.cost D)` on every related
statement and witness. `ENNReal.absDiff` (`ToMathlib/Data/ENNReal/AbsDiff.lean` in VCVio) is
`(a - b) + (b - a)`, the absolute difference in `ℝ≥0∞`; the plain `|a - b|` is not defined there.

**A distinguisher reads one sample, not the distribution.** Suppose instead a distinguisher were
a function of the view's law, `prob : Dist → StmtIn → Measure View → ℝ≥0∞`. Then the function
that returns `1` on the honest law and `0` on every other measure is a distinguisher. Its
advantage is `1` against every simulator that is not exact. Statistical zero knowledge with any
error below `1` would then force perfect simulation, and the supremum over distinguishers would
not be the statistical distance. A computational notion would fail too, since "efficient" constrains
a program that samples and decides, not a function on measures.

**`hvzk` becomes the statistical instance.** Its distinguishers are events,
`Dist := Set (Option View)`, with `Resource := Unit` and the test
`fun S _ v => pure (decide (v ∈ S))` under classical decidability. The supremum of the advantage
over these tests is `Measure.statEDist` of the two laws by the definition of `statEDist`.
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

#### 5.1 What exists

- **A strategy at a challenge node is a continuation.** On `main`,
  `Prover.challenge_eq` (`ArkLib/Interactive/Prover.lean:94`) unfolds the prover at
  `Protocol.challenge C rest` to `OracleComp ambient ((c : C) → Prover … rest …)`. The slot runs
  before the challenge is known and returns a function of the challenge. Record D9, section 4,
  observes that applying this function to a second challenge is rewinding to that node, and that
  quantum provers do not allow it.
- **Issue #1410's decisions.** The prover's private randomness is a fixed tape. Extractors are
  bounded by expected and by truncated run counts; truncating at `N` runs adds `T / N` to the
  error by Markov's inequality, for expected count `T`. Verifiers are public-coin: the verdict is a
  function of the statement and the transcript, stated as a named hypothesis. The protocol-free
  rerun engine and tree finder belong in VCVio; ArkLib supplies the instances and consumers.
- **VCVio's rerun engine** (at ArkLib's VCVio pin, `VCVio/CryptoFoundations/Rewinding/`).
  `ResetPolicy` (`Basic.lean:44`) splits an oracle's state into a persistent world and a cursor
  local to one execution. `ResetPolicy.faithful` says one execution has the honest law, and the
  field `frozen` says a completed query is answered the same way in any larger world.
  `rerunSpec Q α := Q →ₒ α` (`Basic.lean:91`) is the interface of complete reruns: a query `q`
  selects one complete run.
  `fixedTape` (`FixedTape.lean:145`), `ofRandomOracle`, `stateless` and `product`
  (`Instances.lean`) are reset policies. `IsFinder` and `IsTreeFinder` (`Finder.lean`) state what
  a tree finder must achieve. `thresholdFinder` (`ThresholdFinder.lean`, after Attema, Cramer and
  Kohl, CRYPTO 2021) proves, for rounds indexed by `Fin n`, at most `∏ᵢ kᵢ` expected calls and
  `ε ≤ κ + (1 − κ) p` with `κ = 1 − ∏ᵢ (1 − (kᵢ − 1)/|Cᵢ|)`. `ResetPolicy.finder_bounds`
  (`FinderBridge.lean:129`) transfers finder bounds to frozen reruns, and `chargedAttempt` and
  `costAdapter` (`Cost.lean`) charge each rerun by its cost.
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
structure Handle (protocol : Protocol) where
  node : ChallengeNode plainRoles protocol
  id : ℕ

/-- A challenge for every challenge node. A resume reads it at the handle's node and at every
later challenge node of the new run. -/
abbrev ChallengeScript (protocol : Protocol) :=
  (n : ChallengeNode plainRoles protocol) → challengeSpec plainRoles protocol n

/-- What a resume returns: the completed transcript, the prover's output, the verdict, and the
handles recorded at the challenge nodes after the resumed one. -/
structure Resumed (protocol : Protocol) (Out StmtOut : Type) where
  transcript : Transcript protocol
  out : Out
  verdict : Option StmtOut
  handles : List (Handle protocol)

/-- One query, `(h, script)`: resume handle `h` under `script`. The answer is `none` for a
forged handle. -/
def rewindSpec (protocol : Protocol) (Out StmtOut : Type) :
    OracleSpec (Handle protocol × ChallengeScript protocol) :=
  fun _ => Option (Resumed protocol Out StmtOut)
```

`ChallengeNode` (`ArkLib/Interactive/Protocol.lean:227`) and `challengeSpec` (`:254`) exist on
`main`. A challenge node records the prover messages before it but not the challenges, because a
challenge never branches the tree (`Protocol.challenge`, `Protocol.lean:100`). Two visits to one
node with different earlier challenges are different visits, hence the `id`.

**The main run supplies the first handles.** The extraction experiment runs the adversary once,
with challenges from the experiment's challenge oracle. The harness records a handle at every
challenge node of that run and passes the list to the extractor with the outcome. There is no
operation that restarts from the root. In a frozen world the moves before the first challenge
node are the same in every run, and resuming the first handle is a restart.

**What a handle denotes.** The harness keeps a table that the extractor never sees. Entry `id`
holds the node, the transcript prefix up to the node (a `PartialTranscriptAt` along the node's
spine, `ArkLib/Interactive/Security/RoundByRound/Prefix.lean:57`), the continuation
`f : (c : C) → ProverStrategy …` that the prover's slot returned at the node, and the reset
policy's cursor after that slot ran. The table is append-only and starts empty in each
experiment.

**Forged and stale handles.**

- A handle is *forged* when its `id` has no entry, or the entry's node differs from `h.node`. The
  harness answers `none` and runs no prover code. The query still counts as a resume. The harness
  compares nodes with classical decidable equality; it is a semantics, not executed code.
- No handle is ever *stale*. A continuation is a value, and a classical extractor may apply it any
  number of times (record D9, section 4). Since an entry is never removed, a handle stays valid
  for the rest of the experiment, and resuming it twice with the same script gives the same law.
  A handle from one experiment is meaningless in another: the extractor is chosen before the
  adversary, and each experiment starts with an empty table.

**Resuming.** On query `(h, script)` with a valid handle, the harness restores the entry's
cursor, applies `f` to `script h.node`, and runs the rest of the protocol. At each later
challenge node it records a new entry and answers the challenge with `script` at that node. At the
leaf it runs the verifier on the completed transcript and returns a `Resumed` value. One resume is
one run from the node to the leaf. A tree extractor's run count is therefore its resume count.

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

A world whose answers depend on the order of queries, such as a counter, has no reset policy, and
the rewinding interface does not apply to it. A policy that draws fresh coins for the prover after
the fork violates `frozen`; section "Alternatives considered" discusses it.

#### 5.4 How the harness records continuations

The harness is defined by recursion on the protocol and the strategy, in the same cases as
`Prover.done_eq`, `Prover.message_eq` and `Prover.challenge_eq`:

- at a message node it runs the slot under the reset policy, appends the message to the prefix
  and continues;
- at a challenge node it runs the slot, which returns `f`, records the entry
  `(node, prefix, f, cursor)` under a fresh `id`, obtains the challenge (from the challenge oracle
  in the main run, from the script in a resume) and continues with `f c`;
- at the leaf it runs the verifier on the completed transcript and returns the output, the
  verdict and the handles it recorded.

The main run is this recursion from the root. By `ResetPolicy.faithful`, its law is the honest
law of the run, which is the model's outcome.

#### 5.5 Rewinding extractors and their cost

```lean
-- intended, not existing
abbrev RewindingExtractor (ambient : OracleSpec ι) (protocol : Protocol)
    (StmtIn Out StmtOut WitIn : Type) :=
  StmtIn → (Transcript protocol × Out × Option StmtOut) → List (Handle protocol) →
    OptionT (OracleComp (unifSpec + (ambient + rewindSpec protocol Out StmtOut))) WitIn
```

The extractor receives the statement, the main run's outcome and its handles. Its own ambient
queries go through the same persistent world.

**Cost.** The cost of an extractor against an adversary is its number of `rewindSpec` queries,
forged ones included, in two forms:

- *expected* (`Resource := ℝ≥0∞`), counted with VCVio's query counting so that resumes spent in
  attempts that fail or time out still count, as chapter 03b requires;
- *truncated* (`Resource := ℕ`): a cap `N` on the number of resumes in every execution. Truncating
  an extractor with expected count `T` at `N` adds `T / N` to the knowledge error (issue #1410).

Charging each resume by the prover work it performs, instead of counting it as one, uses VCVio's
`chargedAttempt` and `costAdapter`.

**The interface.** `ExtractionInterface.rewinding P` (intended name) has `Ext :=
RewindingExtractor …`, one of the two costs above, and as `experiment` the law of the main run
followed by the extractor with `rewindSpec` answered by the harness. The marginal condition holds
with `δ = 0`, because the extractor acts only after the main run and the main run has the
model's law. `classicalStraightLine_marginal_tagged` in
`ArkLib/Interactive/Security/Extractor.lean` proves the same for straight-line extractors. The
classical interfaces stay nested as in record D9. A query-log extractor is a rewinding extractor
that never resumes, and straight-line knowledge therefore implies rewinding knowledge with cost
`0`.

#### 5.6 Consumers and target bounds

The first consumers are special soundness (a two-special-sound Σ-protocol first), coordinate-wise
special soundness (legacy development in
`ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/`), and the tree extractor for
`(k₁, …, k_μ)`-special-sound multi-round protocols (legacy tree machinery in
`ArkLib/OracleReduction/Security/TranscriptTree/`; client `ArkLib/Commitments/Functional/Hachi/`).

The bounds below are **targets to prove**, after Attema, Cramer and Kohl (CRYPTO 2021) and
Attema, Fehr and Klooß (TCC 2022, ePrint 2021/1377). They are not facts about the library, and
docstrings state them only once proved.

1. *Resume is a frozen rerun.* Let `h` be a handle of the main run. The answer to `(h, script)`
   has the law of a complete frozen rerun (`rerunSpec`) on a combined challenge script: the main
   run's challenges before `h.node`, and `script` from `h.node` on. This theorem brings
   `ResetPolicy.finder_bounds` and `thresholdFinder` to the handle interface.
2. *Tree extractor, expected cost.* For fixed challenge sets `Cᵢ` and thresholds
   `1 ≤ kᵢ ≤ |Cᵢ|`, the threshold tree extractor makes at most `∏ᵢ kᵢ` resumes in expectation,
   counting failed attempts.
3. *Tree extractor, success.* With `κ = 1 − ∏ᵢ (1 − (kᵢ − 1)/|Cᵢ|)` and acceptance probability `ε`,
   it finds an accepting `(k₁, …, k_μ)`-tree with probability at least `ε − κ`. A
   special-soundness extractor then computes a witness from the tree. How this success bound
   becomes the coupled bound of `knowledgeSoundnessWith` (acceptance without a witness at most
   `κ'`) is part of the target, and `κ'` may differ from `κ`.
4. *Truncation.* Capping the extractor at `N` resumes adds `∏ᵢ kᵢ / N` to the error.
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

## Why

**Resources.** State restoration, concrete runtime and quantum query counts differ only in what
they measure about the adversary. With `Resource` and `cost` in the model, each is an instance,
and soundness, knowledge soundness and their composition theorems are stated once. An error that
is a function of the resource states the trade-off curve in one theorem, where a restricted
model (`M.restrict (cost ≤ B)`) needs one theorem per bound. For a monotone `ε` the two say the
same thing.

**Measurable spaces inside.** Security statements on `main` carry discrete measurable-space
binders on statements, outcomes and witness families. With `⊤` inside the definitions every
event is measurable and the binders go away. Nothing is lost: the outcomes are laws of discrete
computations.

**A test-based distinguisher**, for the reason given in section 3.

**Rewinding through handles.** A handle lets the extractor say "this node, on this run" without
holding the prover. The extractor therefore cannot read the prover's code, and its cost counts
operations. Resuming a continuation costs one run from the node, not a complete rerun, and
target 1 makes every complete-rerun result of VCVio available. Forged and stale handles have a
defined meaning. The interface therefore needs no well-formedness side condition on extractors.

## Alternatives considered

- **`ε : ℝ≥0∞` with restricted models.** Equivalent for monotone `ε`, but one theorem per
  resource bound.
- **A distinguisher on whole distributions.** Rejected in section 3.
- **A step-wise resume** that stops at every challenge node and asks for the next challenge.
  The script form gets the same adaptivity. A resume returns the handles of its later nodes, and
  the extractor can resume one of them after reading the message before it. That costs one more
  resume. The script form makes one resume one run, which matches the run counts of the
  tree-extraction literature.
- **A root restart operation.** Redundant in a frozen world (section 5.2). It would matter only
  for worlds that change between runs, which this design excludes.
- **Fresh coins for the prover after the fork.** This is a different policy, and it violates
  `frozen`. The special-soundness literature assumes a fixed tape, and issue #1410 adopted it.
- **Rewinding through `rerunSpec` only** (complete reruns from the root on a challenge script).
  This works today with VCVio's engine, and target 1 reduces the handle interface to it. As the
  interface itself it repeats the prefix before the forking node in every branch, which is prover
  work that a resume skips.

## Consequences

- Every security statement gains a resource-typed error. The `Unit` wrappers keep existing
  statements readable. Each changed statement is reviewed for the same meaning.
- `knowledgeSoundnessWith` takes `budget` as a relation and a slack `δ`; today's form is the
  `Resource := ℝ≥0∞`, `δ = 0` case.
- `hvzkWith` and `hvzk` are restated as the statistical instance with an `_iff` lemma.
- The rewinding interface needs no change to `ProverStrategy`. It adds a harness, a handle type and
  an extraction-interface instance, and consumes VCVio's rewinding engine at the current pin.

## Open points

Questions for the maintainer, mostly about rewinding:

1. **Variable shape.** VCVio's threshold finder indexes rounds by `Fin n` with a fixed challenge
   set per round. In the interaction layer a message can change the rest of the protocol, and the
   challenge nodes and their types then depend on the path. Either the tree extractor is stated for
   fixed-shape protocols first, or the finder is generalized to `ChallengeNode`-indexed trees.
2. **Root restart.** Whether a root restart operation is wanted for worlds that are not frozen,
   and which worlds those would be.
3. **A computable harness.** The harness compares nodes with classical decidable equality.
   Whether a computable harness (needing `DecidableEq` on challenge nodes, hence on message types)
   is wanted for testing.
4. **Charging forged handles.** This note charges a forged-handle query as one resume. The
   alternative charges nothing, which is harmless for a well-formed extractor but lets a cost bound
   ignore wasted queries.
5. **Expected cost through failure.** Which expected-cost semantics carries cost through failure
   and timeout (chapter 03b), and whether VCVio's `expectedCalls` already provides it for
   `rewindSpec`.
6. **Composing rewinding extractors.** Sequential composition multiplies expected costs. Whether
   the interface needs a composition theorem before the first consumer, or only after.
7. **Query logs.** Whether a rewinding extractor also sees the query logs of the main run and of
   each resume, as D9's table suggests ("also the logs of reruns").
8. **Sparse trees.** Coordinate-wise special soundness extracts from trees that are not products
   of thresholds. Whether its finder (`LayoutBlockFinder` in the legacy development) moves to VCVio
   beside `IsTreeFinder`, or stays in ArkLib.
9. **Las Vegas or capped.** Whether the primary statement is the expected-cost (Las Vegas)
   extractor with truncation as a corollary, or the capped extractor with its own error.
10. **Resources elsewhere.** Whether the round-by-round notions, which take no adversary model,
    also take resource-typed errors.
