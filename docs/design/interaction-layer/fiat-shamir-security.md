# Fiat–Shamir security on the interaction layer

This note proposes the oracle model, security notions and Fiat–Shamir definitions that
`ArkLib/Interactive/` needs before it can host the duplex-sponge Fiat–Shamir (DSFS) theorems of
[CO25](../../kb/papers/CO25.md) ([ePrint 2025/536](https://eprint.iacr.org/2025/536)). It states
every notion for reductions, of which proofs are a special case, extends DSFS from fixed-round
protocols toward every plain `Protocol`, and orders the work into stacked PRs. Nothing here is
implemented yet. The Lean in this note is a sketch: names and signatures show the intended shape and
have not been compiled.

The proposal in brief:

1. An experiment runs a game against three oracle slots: a **coin** oracle (`unifSpec`), the
   **world** oracle (the public oracle every party may query, for example an ideal permutation),
   and the **challenge** oracle. Programs query `unifSpec + (worldSpec + challengeOracleSpec)`:
   coins first, as merged and agreed on #1491. The world and challenge slots share one stateful
   handler, and a game can run several adversary stages against that state.
2. **Interactive proofs (IP) and state restoration (SR) differ in two places only:** the challenge
   handler (fresh samples or a cached random oracle) and whether the prover may query the challenge
   oracle.
3. **Challenges are keyed by the input statement and the challenge node** whenever one oracle
   serves several statements, as in the SR and Fiat–Shamir games. The keying is a reindexing
   handler in those games. `challengeSpec`, `Verifier.run` and every existing proof stay as they
   are.
4. **Every notion is a reduction notion**, with an input promise relation and an output relation
   indexed by the shape path, as `soundness` and `knowledgeSoundness` on `main` already are. A
   proof is the reduction with unit output.
5. **Adaptive notions are the definitions.** An adaptive adversary model lets the adversary pick the
   input statement. A fixed-statement model becomes adaptive by tagging each adversary with its
   statement, and the fixed-statement notions on `main` become the adaptive notions of the tagged
   model. Every notion takes a query budget.
6. **Fiat–Shamir** compiles a reduction of a plain protocol into a one-message reduction whose
   message is the shape path of a run. Its adaptive soundness in the random-oracle world equals SR
   soundness of the source reduction, after explicit adapters between the two adversary types.
7. **Composition.** The main route composes interactive reductions and compiles once. A second
   theorem composes reductions that are already non-interactive.
8. **DSFS** is built as a walk over the protocol tree, with codecs per node. Its security proof goes
   through a reconstruction lemma that generalizes CO25's backtracking. The first proved instance is
   alternating fixed-round protocols, which gives CO25's theorems. The tree theorems follow once the
   reconstruction lemma is proved for tree schedules.
9. **Zero knowledge** (HVZK for the IP and adaptive NARG zero knowledge) is part of the plan, with
   a programmable world oracle that a game reprograms between stages.

An Astra review of the previous revision (`803758c6c4`) found errors in the tree construction, the
error terms and several interfaces. This revision fixes them. Each fix is stated where it applies.

## Notation

The sketches use these names throughout.

| Name | Meaning |
|---|---|
| `protocol : Protocol` | a plain protocol, as a tree of prover messages and challenges |
| `path : Path protocol` | a shape path of `protocol`: for a plain protocol, the prover messages of one run |
| `node : ChallengeNode plainSig protocol` | a challenge node: the position of one challenge, given the prior prover messages |
| `PlainView protocol path` | the verifier's view of a run along `path`: the full transcripts whose path is `path` |
| `StmtIn` | the type of input statements |
| `StmtOut : Path protocol → Type` | the type of output statements at each shape path |
| `stmt : StmtIn` | one input statement |
| `WitIn : StmtIn → Type` | the type of input witnesses for each input statement |
| `ProverOut` | the honest prover's output type after a run, for a reduction its output statement and witness |
| `inputRelation : PromiseRelation StmtIn` | the input promise relation: admissible statements, the language, and the witness relation |
| `outputRelation : PromiseRelation.Family (Path protocol) StmtOut` | the output relation at each shape path |
| `worldSpec : OracleSpec ι` | the oracle spec of the world oracle |
| `world : StatefulOracle worldSpec` | the world oracle: its initial state and handler |
| `challengeOracleSpec` | the oracle spec of the challenge slot of an experiment |
| `proverSpec`, `verifierSpec` | the oracle specs a prover and a verifier are written against |
| `queryBound : ℕ` | the number of counted queries a query budget allows |
| `ProofType` | the type of the single message of a non-interactive reduction |

DSFS adds:

| Name | Meaning |
|---|---|
| `SpongeUnit` | the alphabet of the duplex sponge, finite and nonempty: its state is a vector of `SpongeUnit` |
| `rate`, `capacity` | the sponge's rate and capacity, both positive, in elements of `SpongeUnit` |
| `saltLength : ℕ` | the length of the salt, in elements of `SpongeUnit` |
| `codec : SpongeCodec SpongeUnit protocol` | an encoder and parser for every message node and a decoder for every challenge node of `protocol` |
| `codec.blocks saltLength path` | an upper bound on the honest verifier's forward permutation calls along `path`, salt included |
| `maxBlocks : ℕ` | a bound on `codec.blocks saltLength path` over all paths |
| `codec.maxBias : ℝ≥0∞` | the supremum of the decoder biases over all challenge nodes, zero if there are none |
| `codec.pathBias path : ℝ≥0∞` | the sum of the decoder biases of the challenge nodes on `path` |
| `spongeSpec StmtIn SpongeUnit` | the sponge oracles: the hash `h` of the input statement, the permutation `p` and its inverse `p⁻¹` |
| `forwardSpongeSpec StmtIn SpongeUnit` | `h` and `p` only, for the honest verifier |
| `idealSponge` | the handler for `spongeSpec` with a random function `h` and a random permutation `p` |
| `srError`, `hvzkError` | the SR soundness error and the HVZK error of the source IP |
| `rounds : RoundSpec n` | a fixed-round protocol with `n` rounds |

## What DSFS needs from the layer

CO25 proves three results about a duplex-sponge Fiat–Shamir transformation of a public-coin IP with
a fixed number of alternating rounds:

- **Soundness.** If the IP is SR-sound with error `srError` against provers making `queryBound`
  challenge queries, then the DSFS NARG is adaptively sound against provers making `queryBound`
  sponge queries, with error `srError` plus a term from the key lemma (Lemma 5.1) and terms from the
  challenge decoders.
- **Knowledge soundness.** The same statement for SR knowledge soundness, with a straight-line
  extractor that reads the adversary's query trace.
- **Zero knowledge.** If the IP is honest-verifier zero knowledge (HVZK), then the DSFS NARG is
  adaptively zero knowledge, with a simulator that programs the ideal permutation.

The key lemma states that the DSFS game and a canonical salted Fiat–Shamir game with a random oracle
are close in statistical distance, after a translation of the adversary. Its proof (CO25 §§5.2–5.5)
reconstructs, from the adversary's permutation queries, the statement, salt and prior messages
behind each squeeze, through backtracking, lookahead and trace algorithms.

These results need the following from the host framework:

| Need | Used by |
|---|---|
| A world oracle with state: the ideal permutation and its inverse, plus a hash of the input statement | every game |
| Different access per role: the prover gets `h`, `p` and `p⁻¹`, the honest verifier only `h` and `p` | DSFS verifier, its query count |
| Private coins for provers, extractors and simulators, never counted, logged or programmed | every game |
| A challenge oracle keyed by input statement, salt and prior messages, answered by a cached random oracle | SR premise, canonical Fiat–Shamir |
| Adaptive choice of the input statement, by provers and by the zero-knowledge distinguisher | NARG soundness and zero knowledge |
| Query budgets that count chosen world queries and ignore coins | every bound |
| Straight-line extraction from query logs, with coins | knowledge soundness |
| HVZK for the IP and NARG zero knowledge with a world oracle reprogrammed between stages | zero knowledge |
| Codecs for messages and challenges | DSFS construction and its error |

The construction follows the [spongefish](https://github.com/arkworks-rs/spongefish) duplex-sponge
interface. #1552 formalizes the sponge, the round-indexed codecs, the canonical Fiat–Shamir
security and DSFS perfect completeness on the legacy types. It lists DSFS security as not yet
formalized.

## What the layer has today

`ArkLib/Interactive/` on `main` provides:

- `Protocol`, `Path`, `ChallengeNode` and `challengeSpec` ([Protocol.lean](../../../ArkLib/Interactive/Protocol.lean)).
  Branches are the directions of the polynomial functor: a prover message branches on its value
  and a challenge has one branch. A challenge node therefore records the prior prover messages and
  no challenge value. For a plain protocol, a shape path is exactly the list of prover messages of
  a run.
- `Prover plainSig ambient protocol ProverOut` and `Verifier ambient protocol StmtIn StmtOut`, both
  over one oracle spec `ambient`. `Verifier.run` returns an
  `OracleComp (ambient + challengeSpec plainSig protocol)`
  ([Execution.lean](../../../ArkLib/Interactive/Execution.lean)). `Verifier.runWithLog` also returns
  the prover's and the verifier's logs of ambient queries
  ([Security/Extractor.lean](../../../ArkLib/Interactive/Security/Extractor.lean)).
- `Reduction ambient protocol StmtIn WitIn StmtOut ProverOut`: an honest prover for each statement
  and witness, and a verifier. `Proof` is the reduction with unit output
  ([Reduction.lean](../../../ArkLib/Interactive/Reduction.lean)).
- `experiment init impl challengeQueryImpl program`, with a stateful ambient handler and any
  stateless challenge handler, and `AdversaryModel StmtIn Outcome`, an abstract class of adversaries
  per input statement with a subprobability measure of outcomes
  ([Security/Model.lean](../../../ArkLib/Interactive/Security/Model.lean)).
- `soundness` and `knowledgeSoundness` over any `AdversaryModel`, with an input `PromiseRelation`,
  an output `PromiseRelation.Family` indexed by a public context such as the shape path, an
  `OutputJudgement` and an `ExtractionInterface`. Completeness and round-by-round notions.
  Composition results for completeness, soundness and round-by-round knowledge soundness.
- A state-restoration game for fixed lists of oracle-message rounds, for an `OracleVerifier`, with
  per-round salts and a lazy random oracle, and the bound `(Q + rounds.length) * error` from
  round-by-round knowledge soundness ([StateRestoration/Game.lean](../../../ArkLib/Interactive/Security/StateRestoration/Game.lean)).
- Embeddings of legacy `ProtocolSpec n` protocols, provers and verifiers, with `Legacy.protocol`
  and `Legacy.transcriptEquiv` ([Legacy/Protocol.lean](../../../ArkLib/Interactive/Legacy/Protocol.lean)).

It lacks a coin slot, role-specific oracle access, a stateful challenge handler, statement-keyed
challenges, adaptive adversaries, query-bounded adversary classes, SR notions for plain protocols,
non-interactive reductions, Fiat–Shamir, simulators and zero knowledge. The CO25 definitions that
#1491 added (adaptive NARG soundness, salted SR soundness, HVZK, NARG zero knowledge) live in
`ArkLib/OracleReduction/InteractiveProof/`, `ArkLib/OracleReduction/NARG/` and
`ArkLib/NonInteractiveArgument/`, on the legacy types.

## Design

### Three settings per oracle

Every oracle in a game has three independent settings:

- **access:** which roles may query it;
- **behaviour:** how its handler answers (fresh samples, a cached table, shared state, a programmed
  table);
- **accounting:** whether its queries are logged and whether they count against a budget.

The notions below fix these settings per slot. A notion never needs a new execution semantics:
it picks handlers and access.

| Slot | Access | Behaviour | Accounting |
|---|---|---|---|
| coins (`unifSpec`) | prover, extractor, simulator, adversary; a verifier only through an explicit embedding | the canonical uniform handler | neither logged nor counted |
| world (`worldSpec`) | each role through its own embedding | a stateful handler chosen by the game | logged; a budget selects which queries count |
| challenges | sampler always; the prover in SR and Fiat–Shamir games | fresh (IP) or cached (SR, Fiat–Shamir) | counted in SR budgets only |

### Stateful oracles, stages and the experiment

```lean
/-- An oracle with its own state: the initial state's distribution and a handler. -/
structure StatefulOracle {Index : Type} (spec : OracleSpec Index) where
  State : Type
  init : ProbComp State
  impl : QueryImpl spec (StateT State ProbComp)

/-- Fresh challenges: each query gets a new uniform sample. No state. -/
def StatefulOracle.fresh (spec : OracleSpec Index) [∀ i, SampleableType (spec i)] :
    StatefulOracle spec

/-- Cached challenges: the lazy random oracle, starting from the empty table. -/
def StatefulOracle.cached (spec : OracleSpec Index) [DecidableEq Index]
    [∀ i, SampleableType (spec i)] : StatefulOracle spec

/-- Two oracles with independent states, side by side. -/
def StatefulOracle.prod (world : StatefulOracle worldSpec)
    (challenges : StatefulOracle challengeOracleSpec) :
    StatefulOracle (worldSpec + challengeOracleSpec)

/-- Run one adversary stage against the current state of the shared oracles. Coin queries go to
the uniform handler and are not logged. -/
def StatefulOracle.runStage (oracles : StatefulOracle (worldSpec + challengeOracleSpec))
    (stage : OracleComp (unifSpec + (worldSpec + challengeOracleSpec)) α) :
    StateT oracles.State ProbComp α

/-- Draw the initial state and run a game: adversary stages from `runStage`, and game-only
steps such as reprogramming, which no adversary can call. -/
def experiment (oracles : StatefulOracle (worldSpec + challengeOracleSpec))
    (game : StateT oracles.State ProbComp Result) : ProbComp Result

/-- The one-stage experiment. -/
abbrev experiment₁ (oracles : StatefulOracle (worldSpec + challengeOracleSpec))
    (program : OracleComp (unifSpec + (worldSpec + challengeOracleSpec)) Result) :
    ProbComp Result :=
  experiment oracles (oracles.runStage program)
```

The world and the challenges share one handler. Most games use `world.prod challenges`, whose
world handler cannot read the challenge table. A handler that reads or updates the table is allowed,
because the legacy SR game permits one, and its bridge needs it.

Today's `experiment init impl challengeQueryImpl` is `experiment₁` with a world of state type `σ`,
a challenge slot with unit state that answers by the supplied stateless handler, and a program that
makes no coin queries. The supplied handler need not be uniform. The first PR keeps the old name as
a definition in terms of the new one and proves the two equal. `Verifier.run` produces an
`OracleComp (worldSpec + challengeSpec plainSig protocol)`, which is the right summand of the
program spec, so it lifts into `experiment₁` without reassociation.

**Cached equals fresh on an honest run.** Along one path the challenge nodes are distinct: the
sampler's root key differs from the keys of the lifted children. A path induction proves this. With
an empty table that no world or role handler can reach, the cached handler then gives the honest
run the same outcome distribution as the fresh one:

```lean
theorem evalDist_experiment_cached_eq_fresh
    (verifier : Verifier worldSpec protocol StmtIn StmtOut) (stmt : StmtIn)
    (prover : Prover plainSig worldSpec protocol ProverOut) :
    evalDist (experiment₁ (world.prod (.cached _)) (liftComp (verifier.run stmt prover) _)) =
      evalDist (experiment₁ (world.prod (.fresh _)) (liftComp (verifier.run stmt prover) _))
```

Fiat–Shamir completeness also needs a **replay lemma**: after the honest prover has filled the
table, completing its path reads exactly the entries it filled and reconstructs its view.

### Role access

Provers and verifiers keep their own spec. A game lifts each into the slots through an embedding
(`proverSpec ⊂ₒ unifSpec + worldSpec`, `verifierSpec ⊂ₒ worldSpec`). An embedding preserves the
identity of each query, its response type, the order of the log and the counted cost. The identity
is the default only when the specs are equal. A verifier gets coins only through an explicit
embedding, for a game that needs a randomized decision. `Verifier.run` does not change: the game
lifts the prover with `Prover.simulate` and the verifier's decision with `liftComp` into one spec
before running. DSFS uses this for the honest verifier, whose spec has the hash and the forward
permutation only.

Forward-only access is not a security requirement: the adversary has the inverse permutation
either way. It matters in one place of the proof, the bound on the honest verifier's own
permutation queries.

### Coins

Coins come first: programs run over `unifSpec + (worldSpec + challengeOracleSpec)`, and provers,
extractors and simulators over `unifSpec + worldSpec`. This is the sum that #1491 merged
(`srSoundnessGame` in `StateRestorationSoundness.lean`), the order its review agreed on, and VCVio's
convention for private coins beside a shared oracle. Code written with the coins last, such as
#1552's uniform-salt sampler, moves to this order at the port boundary, with a lemma that the
rerouting preserves the distribution, the public logs and the costs.

Budgets exclude the coin slot by construction. The logged runner projects coin queries out of every
log, so an extractor never sees the prover's coins. A custom private sampler reaches the coin slot
by `simulateQ`. The legacy `normalizePrivateCoins` lemmas port unchanged.

### Statement-keyed challenges

When one challenge oracle serves several input statements, a challenge must depend on the
statement: otherwise a prover could reuse the challenges of one statement for another (weak
Fiat–Shamir). The keyed spec has one query per input statement and challenge node:

```lean
/-- The challenge oracle keyed by input statement: one query per input statement and challenge
node. -/
def keyedChallengeSpec (StmtIn : Type) (protocol : Protocol) :
    OracleSpec (StmtIn × ChallengeNode plainSig protocol) :=
  fun key => challengeSpec plainSig protocol key.2

/-- Answer the challenge queries of a run on `stmt` from the keyed oracle. -/
def keyByStatement (stmt : StmtIn) :
    QueryImpl (challengeSpec plainSig protocol) (OracleComp (keyedChallengeSpec StmtIn protocol)) :=
  fun node => query (stmt, node)
```

The key `(stmt, node)` is the right key for plain protocols: the node identifies its position even
when two challenges follow the same prior messages. The input statement stays the verifier's input.
A game keys a full run on `stmt` by simulating `verifier.run stmt prover` through the identity on
world queries and `keyByStatement stmt` on challenge queries. In IP mode with fresh challenges,
keying changes nothing. Keying therefore lives in the SR and Fiat–Shamir games only, and
`challengeSpec`, the sampler, `Verifier.run` and the composition lemmas stay as they are.

The salt is the first prover message of the salted protocol. Its challenge nodes record the salt
with the other prior messages, so `(stmt, node)` contains the input statement, the salt and the
messages, as in CO25's salted SR game. The random oracle starts empty and one table answers both the
adversary's queries and the verifier's completion.

### Adversary models

`AdversaryModel StmtIn Outcome` is abstract: `Adv stmt` is a type and `outcome stmt adv` a
subprobability measure. The adaptive counterpart lets the adversary choose the statement:

```lean
/-- Adversaries that choose the input statement, and the joint law of statement and outcome. -/
structure AdaptiveModel (StmtIn Outcome : Type) [MeasurableSpace (StmtIn × Outcome)] where
  Adv : Type
  outcome : Adv → Measure (StmtIn × Outcome)
  mass_le_one : ∀ adv, outcome adv Set.univ ≤ 1

/-- A fixed-statement model as an adaptive one: each adversary is tagged with its statement. -/
def AdversaryModel.toAdaptive (model : AdversaryModel StmtIn Outcome) :
    AdaptiveModel StmtIn Outcome where
  Adv := (stmt : StmtIn) × model.Adv stmt
  outcome := fun ⟨stmt, adv⟩ => (model.outcome stmt adv).map (fun obs => (stmt, obs))
```

**Adaptive notions are the definitions.** Soundness is stated once, over an adaptive model:

```lean
/-- Adaptive soundness: the adversary's chosen statement is admissible and false, and the
verifier accepts an output in the output language, with probability at most `ε`. -/
def adaptiveSoundness (model : AdaptiveModel StmtIn Outcome) (inputRelation : PromiseRelation StmtIn)
    (outputRelation : PromiseRelation.Family Ctx T) (context : Outcome → Ctx)
    (verdict : (obs : Outcome) → Option (T (context obs))) (ε : ℝ≥0∞) : Prop :=
  ∀ adv, model.outcome adv {⟨stmt, obs⟩ | inputRelation.admissible stmt ∧
    ¬ inputRelation.language stmt ∧
    ∃ t, verdict obs = some t ∧ (outputRelation (context obs)).language t} ≤ ε

theorem soundness_iff_adaptiveSoundness_toAdaptive :
    soundness model inputRelation outputRelation context verdict ε ↔
      adaptiveSoundness model.toAdaptive inputRelation outputRelation context verdict ε
```

PR 2 proves this equivalence and the one for knowledge soundness, then redefines `soundness` and
`knowledgeSoundness` on `main` as the adaptive notions of the tagged model. The equivalence keeps the
existing statements and proofs, including the admissibility promise, the output relation indexed by
the path, and the extraction interface's joint law and cost. The discussion on #1491 proposed
dropping the fixed-statement definitions. They stay, as abbreviations, because the composition
theorems on `main` are stated for them.

Knowledge soundness uses an adaptive extraction interface: one named extractor, chosen before the
adversary and the budget, and an experiment that gives the joint law of the statement, the outcome
and the extracted witness:

```lean
structure AdaptiveExtractionInterface (model : AdaptiveModel StmtIn Outcome)
    (Witness : StmtIn → Type) where
  Ext : Type
  experiment : Ext → model.Adv → Measure ((stmt : StmtIn) × Outcome × Option (Witness stmt))
  cost : Ext → model.Adv → ℝ≥0∞
```

The **concrete adaptive model** for a protocol has adaptive provers:

```lean
/-- An adaptive prover: it picks the input statement after querying its coins and the world,
then interacts. -/
structure AdaptiveProver (worldSpec : OracleSpec ι) (StmtIn : Type) (protocol : Protocol)
    (ProverOut : Transcript plainSig protocol → Type) where
  /-- What the prover keeps between choosing the statement and interacting. -/
  State : Type
  choose : OracleComp (unifSpec + worldSpec) (StmtIn × State)
  prover : StmtIn → State → Prover plainSig (unifSpec + worldSpec) protocol ProverOut
```

Relating the concrete model to the tagged classical model is a separate game equivalence. It
quantifies over pure constant choosers, which make no queries: a chooser that queries the world
before returning a constant can change the world's state and the extractor's log.

Three notions stay per statement, because their definitions quantify over each statement of a set:
completeness (every statement and witness in the relation), round-by-round soundness (a state
function on each statement) and HVZK (every related statement and witness). The lemmas that derive
SR and Fiat–Shamir bounds from them conclude adaptive notions, as the state-restoration game on
`main` already does.

**Query budgets.** A budget is a selector on the adversary's own queries and a bound `queryBound`.
`QueryBudget.admits adversary` says that on every sequence of oracle answers, the chooser and the
interaction together make at most `queryBound` selected queries. Verifier, completion, simulator
and extractor queries are not counted against it; a theorem that needs their cost bounds it
separately. For zero knowledge, one budget covers both stages of the distinguisher, for every proof
the second stage might receive. Every notion takes a budget, and the unbounded notion is the budget
that selects nothing. VCVio's query-bound predicates give the definition.

### Reductions and their notions

Every notion below is stated for a reduction: the verifier outputs a statement of type
`StmtOut path`, judged against `outputRelation path`, and knowledge soundness judges the prover's
output witness through an `OutputJudgement`, as on `main`. A proof is the case
`StmtOut := fun _ => Unit` with the output relation that holds everywhere, so soundness bounds
acceptance.

| Notion | Challenge mode | Input statement | Exists today |
|---|---|---|---|
| completeness | fresh | per statement | yes |
| soundness, knowledge soundness | fresh | adaptive; fixed through `toAdaptive` | fixed only |
| round-by-round soundness and knowledge soundness | fresh | per statement | yes |
| SR soundness, SR knowledge soundness | cached, keyed | adaptive | oracle round lists only |
| HVZK | fresh | per statement | no |
| non-interactive soundness, knowledge soundness | none (no challenges) | adaptive | legacy only |
| non-interactive zero knowledge | none, programmable world | adaptive | legacy only |

Every notion takes a world oracle and a budget.

Oracle reductions are out of scope. Fiat–Shamir applies to them after a BCS-style compilation of
the oracle messages into commitments, which is separate work.

### Names: proofs and arguments

`Interactive.Proof` and `Interactive.OracleProof` keep their names. In the literature, "proof"
and "argument" name the same syntax under two soundness notions: a proof is sound against every
prover, and an argument is sound against a bounded class of provers, for example provers that run
in polynomial time or make at most `queryBound` oracle queries. In this layer the type is the
syntax (an honest prover and a verifier that accepts or rejects) and the adversary class is a
parameter of the notion. One `Proof` value is therefore an interactive proof under soundness with
the classical model, and an interactive argument under soundness with a `QueryBudget`. Naming the
type `Argument` would put a security property into the syntax, and the same value would need two
names.

The names follow the standard terms where those already fix the adversary class:

- **IOP** (`OracleProof`): IOP soundness is information-theoretic, so "proof" is the standard term.
- **NARG** (a non-interactive reduction with unit output): a NARG obtained by Fiat–Shamir is sound
  only against provers with a query bound, so "argument" is the standard term. A non-interactive
  verifier that checks a witness directly is sound against every prover; the name does not exclude
  that case.
- **Fiat–Shamir and BCS** turn proofs into arguments. Their soundness theorems take an SR or
  round-by-round soundness hypothesis on a proof and conclude soundness against query-bounded
  provers.

The module docstrings of `Reduction.lean` and `Oracle/Reduction.lean` should say this in an
implementation note. The legacy directory `OracleReduction/InteractiveProof/` keeps its name and
retires with the legacy layer.

### State restoration as a native game

```lean
/-- Complete the prover messages `path` to the verifier's view of a run, querying the keyed oracle
at each challenge node on `path`. -/
def complete (stmt : StmtIn) : (path : Path protocol) →
    OracleComp (keyedChallengeSpec StmtIn protocol) (PlainView protocol path)

/-- A state-restoration prover: it queries its coins, the world and the keyed challenge oracle,
then outputs an input statement, the prover messages of a full run, and its output. -/
abbrev SRProver (worldSpec : OracleSpec ι) (StmtIn : Type) (protocol : Protocol)
    (ProverOut : StmtIn → Path protocol → Type) :=
  OracleComp (unifSpec + (worldSpec + keyedChallengeSpec StmtIn protocol))
    ((stmt : StmtIn) × (path : Path protocol) × ProverOut stmt path)

/-- The SR outcome: the statement, the completed view, the prover's output, the verdict, and the
two logs, with coin queries projected out of the adversary's log. -/
structure SROutcome … where
  stmt : StmtIn
  path : Path protocol
  view : PlainView protocol path
  proverOut : ProverOut stmt path
  verdict : Option (StmtOut path)
  adversaryLog : QueryLog (worldSpec + keyedChallengeSpec StmtIn protocol)
  verifierLog : QueryLog worldSpec

/-- The SR game: run the adversary, complete its messages with the same oracle, and decide. -/
def srGame (verifier : Verifier worldSpec protocol StmtIn StmtOut)
    (adversary : SRProver worldSpec StmtIn protocol ProverOut) :
    OracleComp (unifSpec + (worldSpec + keyedChallengeSpec StmtIn protocol)) SROutcome
```

SR soundness runs `srGame` in `experiment₁ (world.prod (.cached _))` and applies
`adaptiveSoundness` with the output relation at the returned path.

Knowledge soundness uses a straight-line extractor with coins. It reads the statement, the completed
view, the prover's output witness (through the output judgement), and both logs, and it may query
coins, the world and the keyed oracle in the state the game left:

```lean
structure SRExtractor (worldSpec : OracleSpec ι) (StmtIn : Type) (protocol : Protocol)
    (WitIn : StmtIn → Type) (WitOut : (stmt : StmtIn) → Path protocol → Type) where
  extract : (stmt : StmtIn) → (path : Path protocol) → PlainView protocol path →
    WitOut stmt path →
    (adversaryLog : QueryLog (worldSpec + keyedChallengeSpec StmtIn protocol)) →
    (verifierLog : QueryLog worldSpec) →
    OptionT (OracleComp (unifSpec + (worldSpec + keyedChallengeSpec StmtIn protocol))) (WitIn stmt)
```

Extraction fails on the bad event "the verifier accepts an output with a valid output witness and
the extractor returns no valid input witness". CO25's extractor (Definition 3.6) is deterministic
and reads the statement, the proof and the adversary's trace. It is the special case that ignores
coins, oracle access and the verifier's log. Each theorem states which of the two classes it covers.
`Security/Extractor.lean`'s `Extractor.StraightLine` gains the coin slot in the same PR.

**Round-by-round implies SR.** PR 3 also proves that round-by-round soundness and knowledge
soundness of a plain protocol imply SR soundness and knowledge soundness, with error
`(queryBound + k) * ε`, where `k` bounds the number of challenge nodes on a path. This is the step
that gives SR hypotheses for composed protocols (see "Composition").

**Bridges to the existing SR games.** The first bridge is to the legacy single-salt plain IP game
(`srSoundnessGame` in `StateRestorationSoundness.lean`), whose ambient handler may read and update
the challenge table; the shared handler above covers it. The native oracle-round game
(`StateRestoration/Game.lean`) is for an `OracleVerifier` with input oracles, opaque oracle
messages, one salt per round and an output witness, and its keys keep each oracle message and
salt. A bridge to it needs an explicit translation of the oracle verifier, the salts, the key
answers, admissibility, the output witness and the knowledge state function. It is not on the DSFS
path. Until it exists, the existing `(Q + k) * ε` theorem keeps its original scope.

### Non-interactive reductions

A non-interactive reduction is a reduction of the protocol with one prover message:

```lean
/-- The protocol with one prover message of type `ProofType` and nothing else. -/
def Protocol.narg (ProofType : Type) : Protocol := .message ProofType fun _ => .done

/-- Its shape paths are its messages. -/
def Protocol.narg.pathEquiv : Path (Protocol.narg ProofType) ≃ ProofType

/-- A non-interactive verifier, whose output statement type may depend on the proof. -/
abbrev NARG.Verifier (worldSpec : OracleSpec ι) (StmtIn ProofType : Type)
    (StmtOut : ProofType → Type) :=
  Verifier worldSpec (Protocol.narg ProofType) StmtIn
    (fun path => StmtOut (Protocol.narg.pathEquiv path))
```

It has no challenge nodes, so the fresh and cached modes coincide. Its soundness and knowledge
soundness are the adaptive notions of this protocol. A NARG is the case `StmtOut := fun _ => Unit`.
The legacy `NARG.Prover`, `NARG.Verifier` and `NARG.Extractor` become abbreviations.

The theorems below are about typed proofs: a proof is a `Path`, so a malformed proof does not
exist. A byte-facing verifier that parses a proof and rejects on a parse failure, as #1552's
serializer does, is a corollary through its canonical serializer.

### Fiat–Shamir

Fiat–Shamir compiles a reduction of a plain protocol into a non-interactive reduction in the world
extended by the keyed oracle. The proof is the shape path of a run:

```lean
def Verifier.fiatShamir (verifier : Verifier worldSpec protocol StmtIn StmtOut) :
    NARG.Verifier (worldSpec + keyedChallengeSpec StmtIn protocol) StmtIn (Path protocol) StmtOut
-- decide stmt narrowPath _ := do
--   let path := Protocol.narg.pathEquiv narrowPath
--   let view ← liftComp (complete stmt path) _
--   liftComp (verifier.decide stmt path view) _

def Reduction.fiatShamir
    (reduction : Reduction (unifSpec + worldSpec) protocol StmtIn WitIn StmtOut ProverOut) :
    Reduction (unifSpec + (worldSpec + keyedChallengeSpec StmtIn protocol))
      (Protocol.narg (Path protocol)) StmtIn WitIn … …
```

The compiled verifier ignores the view argument of the one-message protocol, lifts the completion
and the original decision into their summands, and keeps rejection.

The theorems:

- `fiatShamir_completeness`: from completeness of the reduction,
  `evalDist_experiment_cached_eq_fresh` and the replay lemma.
- `fiatShamir_soundness_iff_sr`: adaptive soundness of `verifier.fiatShamir` in the world
  `worldSpec + keyedChallengeSpec StmtIn protocol` with the cached handler is equivalent to SR
  soundness of `verifier` with the same budget. The two adversary types need adapters in both
  directions. A non-interactive adversary (a chooser, the one message, and its output) flattens into
  one SR computation. An SR computation embeds as a non-interactive adversary that outputs its
  statement and keeps its path as the message. Both adapters keep the adversary's world effects,
  its selected queries and its failure event. The theorem is an equality of the interpreted games
  after translation.
- `fiatShamir_knowledgeSoundness_iff_sr`: the same for knowledge soundness, stated for the
  translated extractor. The non-interactive verifier's log includes the completion queries, while
  the SR verifier's log has only world queries: the translation recovers the view from the former,
  projects the latter, and puts the chooser's queries into the prover's log. Both extractor classes
  have the same oracle access, so the translation exists in both directions.

These replace the legacy `NARG/FiatShamir/Canonical` construction and its completeness theorems.
They hold for every plain protocol, with no condition on its shape.

### Composition

**Compose, then compile.** This is the main route, and the one spongefish takes: one sponge for the
whole proof. Append the interactive reductions, get round-by-round soundness of the composition
from the composition results on `main`, turn it into SR soundness with the PR 3 theorem, and apply
Fiat–Shamir or DSFS once. The appended protocol is a tree when the continuation depends on the
first protocol's messages, which is one reason DSFS should cover trees. For DSFS, the codec of an
appended protocol is the appended codec: block counts add along a path, path biases add, and the
largest bias is the larger of the two.

**Compile, then compose.** Two non-interactive reductions compose sequentially: the second runs on
the first's output statement. If both are adaptively sound in the same world, the composition is
adaptively sound with error `ε₁ + ε₂`. The event "the input is false and the final output is true"
splits into "the input is false and the middle statement is true", bounded by the first
reduction's soundness, and "the middle statement is false and the final output is true", bounded
by the second's. The second bound needs adaptive soundness, because the adversary picks the middle
statement through its proof of the first step. The adversary for the second step runs the first
step's verifier, so the second step's budget must also count those queries. Reductions proved sound
in separate random-oracle worlds compose in a world with both oracles, or with one oracle whose
domains are separated. Knowledge soundness composes with the extractors run in sequence. The
honest proof of this route uses two sponge runs, so it is a general theorem, not spongefish's
construction.

Zero knowledge does not compose this way, since the simulator of the second step has no output
witness of the first. On the main route, HVZK is proved for the composed IP.

### Zero knowledge

- **HVZK.** The honest prover takes the statement and the witness:
  `reduction.prover : (stmt : StmtIn) → WitIn stmt → Prover …`. The honest view runs it with the
  fresh public-coin sampler and keeps the path and the view **before** the verifier decides, since
  the decision may fail or have effects. A simulator is
  `(stmt : StmtIn) → ProbComp ((path : Path protocol) × PlainView protocol path)`. HVZK says that for
  every related statement and witness, the statistical distance between the honest view and the
  simulated view is at most `hvzkError`. For a reduction, the verifier computes the output statement
  from the view, so the view suffices; the prover's output witness is private. A family indexed by a
  security parameter or an instance size states this for each index, as the legacy size-bounded
  notion does.
- **Non-interactive zero knowledge.** The world gets a programming interface:

  ```lean
  /-- A world oracle that a game can reprogram between stages. `install` returns `none` when the
  program conflicts with an entry already fixed. Programmed entries win; other queries go to the
  base handler. -/
  structure ProgrammableOracle (spec : OracleSpec Index) extends StatefulOracle spec where
    Program : Type
    install : Program → State → Option State
  ```

  The state holds the base realization, its lazy tables and the installed program. A distinguisher
  has two stages over `unifSpec + worldSpec`, under one budget. The first stage picks an input
  statement and witness in the relation. In the real game it gets an honest proof. In the simulated
  game the simulator, with the same state, returns a proof and a program, the game installs the
  program as a game-only step, and the second stage runs against the reprogrammed state. This
  matches CO25's definition and the legacy `adaptiveNARGZKRealExp` and `adaptiveNARGZKSimExp`.

  DSFS programs the permutation in pairs: each programmed forward entry comes with its inverse
  entry, and the hash is untouched (CO25 Construction 7.5). An overlay that programmed only one
  direction would leave the honest verifier with the base forward answers.

**A shared world and HVZK.** If an adaptive chooser sees the same world as the honest prover, a
per-statement HVZK guarantee need not hold conditional on what the chooser learned. The DSFS
zero-knowledge theorem therefore takes a source IP that uses only coins. A source IP that queries
the world needs a joint, history-conditional HVZK hypothesis, which this plan does not define.

## DSFS

### Scope

The construction is defined for every plain `Protocol` with a codec. The security theorems are
stated for every plain protocol whose codec meets the conditions below. The proof goes through a
reconstruction lemma for the protocol's sponge schedule. Stage 7 proves it first for alternating
fixed-round schedules, which gives CO25's theorems, and then for tree schedules, which gives the
tree theorems. The decision to target trees rests on the argument in "Why trees are plausible".
That argument identifies the property the proof uses; the tree theorems are not proved until the
reconstruction lemma is.

### The sponge and the walk

The sponge is #1552's `DuplexSponge`. It starts from the hash of the input statement in the capacity
and zeros in the rate. It absorbs by overwriting rate units at an absorb cursor and permuting when
the cursor reaches the end of the rate. It squeezes from a squeeze cursor, permuting at the end of
the rate. There is no padding: an absorb of a short message overwrites only that many units and
leaves the rest of the rate in place. Consecutive absorbs are one absorb of the concatenation
(`DuplexSponge.absorb_append`).

The DSFS verifier walks the salted protocol:

1. Start the sponge from `h stmt` and absorb the salt.
2. At a message node, absorb the node's encoding of the message and continue at the child the
   message selects.
3. At a challenge node, squeeze the node's number of units, decode them to the challenge, and
   continue at the node's only child.
4. At a leaf, run `verifier.decide` on the path and the view.

The DSFS prover runs the same walk with the IP prover's messages. #1552's prover omits the squeezes
of trailing challenges, which no later message depends on, and its completeness theorem assumes
that the omitted handlers leave the world's state unchanged. The new construction runs the whole
walk; a bridge lemma relates the two provers for the fixed-round corollary.

### Codecs per node

```lean
/-- The status of the units read so far for one message. -/
inductive ParseStep (X : Type)
  | more            -- a proper prefix of some encoding
  | done (message : X)  -- exactly the encoding of `message`
  | invalid         -- no encoding starts with these units

/-- An encoding of prover messages of type `X` as sponge units, with an incremental parser. -/
structure MessageCodec (SpongeUnit X : Type) where
  encode : X → List SpongeUnit
  step : List SpongeUnit → ParseStep X
  step_eq_done : ∀ units message, step units = .done message ↔ units = encode message
  step_eq_more : ∀ units,
    step units = .more ↔ ∃ message rest, rest ≠ [] ∧ encode message = units ++ rest

/-- A decoder from a fixed number of sponge units to challenges of type `C`, with its bias. -/
structure ChallengeCodec (SpongeUnit C : Type) [Fintype SpongeUnit] [Nonempty SpongeUnit] where
  length : ℕ
  decode : Vector SpongeUnit length → C
  decode_surjective : Function.Surjective decode
  bias : ℝ≥0∞
  decode_isBiased : tvDist (decode <$> $ᵗ (Vector SpongeUnit length)) ($ᵗ C) ≤ bias

/-- A codec for every node of a protocol, by recursion on the protocol. -/
def SpongeCodec (SpongeUnit : Type) [Fintype SpongeUnit] [Nonempty SpongeUnit] :
    Protocol → Type
  | .pure _ => PUnit
  | .message X rest =>
      MessageCodec SpongeUnit X × ((message : X) → SpongeCodec SpongeUnit (rest message))
  | .liftBind (.challenge C) rest => ChallengeCodec SpongeUnit C × SpongeCodec SpongeUnit (rest ())
```

The two laws of `step` say that the parser accepts exactly the encodings and continues exactly on
their proper prefixes. Together they make the encoding injective and prefix-free, and they cover
every list of units, not only honest encodings: the reconstruction reads units the adversary chose.
A fixed-length injective encoder with a decidable inverse on its image, as in #1552's `Codec`, is
the main instance. Variable-length prefix-free codes arise when consecutive messages are merged.

The decoder's alphabet is finite (it is the surjective image of a finite type). A uniform preimage
of a challenge is computable from `Fintype` and decidable equality on `SpongeUnit`. Biases and their
suprema live in `ℝ≥0∞`, so a supremum over an infinite family of nodes exists, and the supremum over
no challenge nodes is zero.

### Sponge schedules

The reconstruction needs to know, at each point of a candidate trace, which operation the honest
walk performs next. That depends on more than the absorbed units: right after a squeeze the
absorbed units are the same as before it, but the next operation differs. A schedule is therefore a
machine with a cursor:

```lean
/-- The next operation of a sponge schedule. -/
inductive SpongeOp
  | absorbUnit
  | squeeze (length : ℕ)
  | finish

/-- A sponge schedule. Its state moves on each absorbed unit and on each squeeze, and never reads
the squeezed units. -/
structure SpongeSchedule (SpongeUnit : Type) where
  Cursor : Type
  start : Cursor
  next : Cursor → SpongeOp
  /-- `none`: the units absorbed so far are not a prefix of any honest walk. -/
  afterAbsorb : Cursor → SpongeUnit → Option Cursor
  afterSqueeze : Cursor → Cursor
```

The tree walk with a codec gives a schedule whose cursor is the current node, the units of the
current message read so far, and the message prefix parsed so far. `afterAbsorb` feeds one unit to
the node's `step`. On `done message` it moves to the child that the message selects, and on
`invalid` it returns `none`. A fixed-round protocol gives a schedule whose cursor is a round index
and an offset. `afterSqueeze` takes no squeezed units because a challenge never selects the rest of
a plain protocol.

### The reconstruction lemma

The key lemma's reduction translates a DSFS adversary into a canonical Fiat–Shamir adversary. For
each squeeze in the adversary's permutation trace, it must find the key `(stmt, node)` of the salted
protocol whose honest walk reaches that squeeze, and query the keyed oracle there.

```lean
/-- Outside the collision and abort events, every squeeze of a trace has at most one key whose
honest walk reaches it, and the reduction computes that key. -/
theorem SpongeSchedule.reconstruct_unique …
```

The proof backtracks along permutation chains to a hash root, which fixes the statement, and then
runs the schedule forward over the rate units that each permutation input carries. It must handle
short overwrites that leave old rate units in place, multi-block squeezes, partial last blocks, and
the cursor that carries from the salt into the first message. The parser laws of `step` let it
recover the typed message prefix from the units, so two nodes with codecs of the same length but
different images are told apart. This generalizes CO25's backtracking, lookahead and trace
algorithms (§§5.2–5.5). The fact that challenges never select the shape is one step of this proof,
not all of it.

Two more bounds go with it:

- the translated adversary makes at most as many keyed queries as it makes forward permutation
  queries, so at most `queryBound`;
- the honest verifier makes at most `maxBlocks` forward permutation calls on any accepted path,
  salt and cursor carry included, and its queries for the IP decision go to the world only.

### Why trees are plausible

In the fixed-round case the schedule ignores the absorbed units. In a tree it reads them, but only
through the node's parser, and only the absorbed units: squeezed units never move the cursor. So,
outside collisions, the absorbed units of a chain determine the cursor at every point of the chain,
as they determine the round and offset in the fixed-round case. The reconstruction lemma is the
statement that turns this into a proof, and its fixed-round proof is the template. If that proof
uses round structure only to compute the next operation, it ports to schedules by replacing the
round arithmetic with `next`, `afterAbsorb` and `afterSqueeze`.

### Conditions

- **Finite nonempty sponge alphabet, positive rate and capacity, and an ideal permutation
  independent of the world.**
- **Per-node codecs** with the parser laws above.
- **A uniform bound `maxBlocks`** on the honest verifier's forward permutation calls over all
  paths. The capacity term grows with this count, and the adversary chooses the path. If the counts
  are unbounded, this proof gives no bound; a verifier restricted to paths within a budget gets one.
- **Alternation.** CO25 assumes alternating rounds. `codec.Alternating` states CO25's condition
  along every path. Its exact form (the first and last moves, the empty protocol, the move after
  the salt) is copied from the fixed-round proof during the audit.
- **The query regime.** CO25's Lemma 5.1 has a forward-query regime (Eq. (6)), and Lemma 5.8 uses a
  lower bound on the query count. The theorem states the regime as a hypothesis `hRegime`.
- **Finite key domains are not needed.** The proofs use the lazy cached oracle with deferred
  decisions at each first query and a consistency invariant. An eager table conditioned on the keys
  the adversary chooses would bias the answers.

### Normalization

A protocol that does not alternate can be brought into alternating form, but normalization is a
separate compiler theorem, not a free step:

- **Messages.** Merge each maximal run of consecutive messages into one node whose type is the
  dependent type of the whole run, including where it stops. A run can have unbounded length in a
  tree, since a message can select how many messages follow. The merged encoding is the
  concatenation, which is prefix-free under the parser laws. By `DuplexSponge.absorb_append`, the
  merged node absorbs exactly what the run absorbed, so DSFS is unchanged.
- **Challenges.** Merge each run of consecutive challenges into one node with a product type. The
  merged decoder decodes the concatenated units piecewise; its output is the product of the
  component laws, so its bias is at most the sum of the component biases. A lemma must show that one
  squeeze of the concatenated length equals the consecutive squeezes. SR soundness transfers only
  for runs of length at most `R`: a simulator answers `queryBound` merged queries with `R *
  queryBound` original ones, so an original bound at `R * queryBound` gives a normalized bound at
  `queryBound`. A tree whose challenge runs are unbounded has no such `R`, and this transfer does
  not apply to it.
- **Nothing is dropped.** A message or challenge of a type with one element still absorbs or
  squeezes units in DSFS, so removing it would change the construction.

Normalization preserves completeness and HVZK. Stage 7 proves the theorems for alternating
protocols first and adds normalization after.

### Splitting off the decoders

Replacing each challenge type of a protocol by `Vector SpongeUnit length`, with the verifier
applying the node's decoder, gives a protocol with the same tree shape. `Path`, `ChallengeNode` and
`PlainView` are indexed by the protocol, so the equivalences between the two protocols' paths, nodes
and views must be constructed, together with the map from a raw view to the decoded view. The
decoder lemma compares the two SR games:

```lean
theorem tvDist_srGame_decodeChallenges_le (codec : SpongeCodec SpongeUnit protocol)
    (adversary : SRProver …) (hBudget : (QueryBudget.challengeQueries queryBound).admits adversary) :
    tvDist (srOutcome (verifier.decodeChallenges codec) adversary)
      (srOutcome verifier (adversary.decodeChallenges codec))
      ≤ queryBound * codec.maxBias + ⨆ path, codec.pathBias path
```

The translated adversary answers each new key by querying the source oracle for a challenge `c`,
sampling a uniform preimage `b` of `c`, and caching that same `b` under the key, so that a repeated
query gets the same units. For one key the distance between this law of `b` and uniform units is
exactly the node's bias. A coupling up to the first mismatch charges each new key once: at most
`queryBound` adversary keys and the keys on one completion path. The bound is on the joint law of
the whole SR outcome (statement, output, verdict, completed view, translated logs), so soundness and
knowledge soundness both follow from it, with the extractor run on the translated data under the
same budget.

The key lemma is then proved for codecs whose decoders are the identity. CO25 handles the decoders
inside its reduction (§5.8, with the `ψ⁻¹` sampler); this split reorganizes that argument.

### Theorems

```lean
/-- Soundness of DSFS for a reduction of a plain protocol. -/
theorem dsfs_soundness [Fintype SpongeUnit] [Nonempty SpongeUnit]
    (hRate : 0 < rate) (hCapacity : 0 < capacity)
    (codec : SpongeCodec SpongeUnit protocol) (hAlternating : codec.Alternating)
    (maxBlocks : ℕ) (hBlocks : ∀ path, codec.blocks saltLength path ≤ maxBlocks)
    (verifier : Verifier worldSpec protocol StmtIn StmtOut)
    (inputRelation : PromiseRelation StmtIn)
    (outputRelation : PromiseRelation.Family (Path protocol) StmtOut)
    (queryBound : ℕ) (hRegime : spongeRegime SpongeUnit capacity queryBound maxBlocks)
    (srError : ℝ≥0∞)
    (hStateRestoration : (verifier.salted saltLength).srSoundness world inputRelation
      (outputRelation.salted saltLength) (.challengeQueries queryBound) srError) :
    (verifier.dsfs codec saltLength).adaptiveSoundness (world.extend idealSponge) inputRelation
      (outputRelation.dsfs codec saltLength) (.spongeQueries queryBound)
      (srError + spongeError SpongeUnit capacity queryBound maxBlocks
        + queryBound * codec.maxBias + ⨆ path, codec.pathBias path)

/-- Knowledge soundness, with the SR extractor translated through the reconstruction. -/
theorem dsfs_knowledgeSoundness …
    (extractor : SRExtractor worldSpec StmtIn (protocol.salted saltLength) WitIn WitOut)
    (hStateRestoration : ∀ queryBound, (verifier.salted saltLength).srKnowledgeSoundness world
      inputRelation outputJudgement extractor (.challengeQueries queryBound) (srError queryBound)) :
    ∀ queryBound, (verifier.dsfs codec saltLength).adaptiveKnowledgeSoundness
      (world.extend idealSponge) inputRelation outputJudgement (extractor.dsfs codec saltLength)
      (.spongeQueries queryBound) (srError queryBound + …)

/-- Zero knowledge, from HVZK of a reduction that uses only coins. -/
theorem dsfs_zeroKnowledge …
    (reduction : Reduction unifSpec protocol StmtIn WitIn StmtOut ProverOut)
    (simulator : HVZKSimulator protocol StmtIn)
    (hHVZK : reduction.hvzk inputRelation simulator hvzkError) :
    (reduction.dsfs codec saltLength).nargZeroKnowledge idealSpongeProgrammable inputRelation
      (simulator.dsfs codec saltLength)
      (fun queryBound => hvzkError + saltGuessError … + programmedSqueezeError …
        + ⨆ path, codec.pathBias path)
```

Here:

- `protocol.salted saltLength` and `verifier.salted saltLength` add the salt as the first prover
  message; the verifier ignores it. `outputRelation.salted` and `outputRelation.dsfs` transport the
  output relation along the path equivalences.
- `world.extend idealSponge` is the world oracle extended by the sponge oracles, as an independent
  slot.
- `verifier.dsfs codec saltLength` is the walk above, a `NARG.Verifier` over
  `worldSpec + forwardSpongeSpec StmtIn SpongeUnit` whose output type follows the path in the proof.
- `.spongeQueries queryBound` counts the adversary's `h`, `p` and `p⁻¹` queries.
  `.challengeQueries queryBound` counts its keyed challenge queries.
- `spongeError` is the bound of CO25 Lemma 5.1, Eq. (5): a function of the adversary's query count
  and the verifier's block count, taken as separate arguments and monotone in both. The tree theorem
  substitutes the uniform bound `maxBlocks`.
- `saltGuessError` and `programmedSqueezeError` are the two terms of CO25 Claim 7.6: the
  adversary guessing the salt, and its queries hitting a programmed squeeze block. The second counts
  squeeze blocks only, bounded on each path. Their exact forms are copied from the paper in PR 7.5.
- The decoder term of the zero-knowledge theorem is the sum along a path. The review of the previous
  revision reports that CO25's Theorem 7.1 displays the largest single-round bias while Claim 7.10
  proves the sum. The port uses the sum, which the hybrid argument supports, until this is checked
  against the paper.

**Fixed-round corollaries.** For `rounds : RoundSpec n` with a round-indexed codec, the codec on
`rounds.protocol` has the same block count on every path, `codec.maxBias = ⨆ i, decodingBias i` and
`codec.pathBias path = ∑ i, decodingBias i`. With `maxBlocks` set to the fixed-round count, each
theorem specializes to the corresponding CO25 statement with its Eq. (5) bound.
`dsfs_soundness_rounds`, `dsfs_knowledgeSoundness_rounds` and `dsfs_zeroKnowledge_rounds` state these
corollaries. The simplified capacity term of CO25 Section 6 is a further corollary under that
section's hypotheses.

The DSFS verifier is defined directly, not as `verifier.fiatShamir` with the keyed oracle simulated
by a stateless hash: the sponge absorbs incrementally, and its number of permutation queries enters
the error.

### What breaks in the fixed-round development

| Indexed by round | Tree counterpart | Repair |
|---|---|---|
| construction by recursion on `Fin n`, branching on `dir i` | the walk, by recursion on the protocol | rewrite; short |
| codecs indexed by `MessageIdx` and `ChallengeIdx` | `SpongeCodec` by recursion on the protocol | rewrite; the round codec is an instance |
| block count as a sum over rounds | `codec.blocks saltLength path` and the bound `maxBlocks` | restate |
| decoder bias as a maximum and a sum over rounds | `codec.maxBias` and `⨆ path, codec.pathBias path` | restate |
| challenge keys as the encoded messages before round `i` | `ChallengeNode`, the prior messages, and their encoding | reindex |
| alternation as a condition on adjacent round indices | `codec.Alternating` | restate |
| schedule positions computed from the round index | `SpongeSchedule` | reindex or reprove, decided by the audit |
| zero-knowledge views built round by round | built by recursion on the path | rewrite |

**Audit first.** Before the schedule API is fixed, an audit of CO25's proof of Lemma 5.1, and of
any formalization of it, classifies each use of round indexing: uses that compute the next
operation are reindexed against `SpongeSchedule`, and uses that need round structure are reproved.
The audit also compares an alternating fixed-round instance and a branching instance against the
sponge semantics, including a short overwrite and a multi-block squeeze.

**Linearizing to fixed rounds does not work in general.** Padding every message at a depth to the
longest one, or tagging it with its node, changes what the sponge absorbs. A tree is a round list
only when the nodes at each depth have the same kind of move, the same type and the same codec on
every path; equal lengths alone are not enough.

### Outside the layer

A protocol whose shape depends on a challenge cannot be written as a plain `Protocol`. It has a
plain version in which the prover echoes the challenge as a message that selects the shape, and the
verifier rejects a wrong echo. In ordinary IP execution the two have the same completeness and
soundness. In SR the echo becomes part of later keys, and in DSFS it is absorbed, so SR or DSFS
security of the echoed protocol needs its own argument.

## Mapping of the legacy CO25 definitions

| Legacy definition | New home |
|---|---|
| `AdaptiveGame.run`, `runWithExtractor` (`Security/Game.lean`) | `experiment` with stages; adaptive models |
| `normalizePrivateCoins`, `publicQuerySelector` (`Security/PrivateCoins.lean`) | the coin slot; lemmas port unchanged |
| `NonInteractiveArgument`, `NARG.Prover`, `NARG.Verifier`, `NARG.Extractor` | `Protocol.narg` and abbreviations |
| `adaptiveNARGSoundness*`, `adaptiveNARGKnowledgeSoundness*` | adaptive notions on `Protocol.narg` |
| `InteractiveProver`, `InteractiveVerifier`, `InteractiveProtocol` | `Prover`, `Verifier`, `Reduction` |
| `AdaptiveProver`, `adaptiveSoundness*`, `adaptiveKnowledgeSoundness*` | `AdaptiveProver` and adaptive notions |
| `Prover.StateRestoration.*`, `Extractor.StateRestoration`, `srSoundness*` | `SRProver`, `SRExtractor`, `srGame` |
| `srVerifierMessageOracle (StmtIn × Salt)` | `keyedChallengeSpec StmtIn protocol` on the salted protocol |
| `honestVerifierView`, `HonestVerifierSimulator`, `honestVerifierZeroKnowledge*` | HVZK |
| `NARGZKAdversary`, `NARGZKSimulator`, `adaptiveNARGZeroKnowledge*` | non-interactive zero knowledge with `ProgrammableOracle` |
| `Prover.fiatShamir`, `Verifier.fiatShamir`, `fiatShamir_*completeness*` | `Reduction.fiatShamir`, `fiatShamir_completeness` |
| `Codec pSpec U` (#1552) | `SpongeCodec SpongeUnit rounds.protocol`, as the round-indexed instance |

Each legacy definition stays until its replacement and a bridge lemma land. The legacy files then
go with the rest of the legacy layer.

## Stacked PRs

1. **Oracle slots.** `StatefulOracle`, `fresh`, `cached`, `prod`, `runStage`, `experiment` with
   game-only steps, `experiment₁`, the old `experiment` as a special case, the cached-equals-fresh
   and replay lemmas, role embeddings, and the logged runner that projects coins out of the logs.
   Existing notions keep their statements.
2. **Adversary models and budgets.** `AdaptiveModel`, `toAdaptive`, adaptive soundness and knowledge
   soundness for reductions, `AdaptiveExtractionInterface`, the equivalences that turn the existing
   notions into abbreviations, `AdaptiveProver` and the concrete model, `QueryBudget`, and the coin
   slot in `Extractor.StraightLine`.
3. **State restoration.** `keyedChallengeSpec`, `keyByStatement`, `complete`, `SRProver`,
   `SROutcome`, `srGame`, `SRExtractor`, the SR notions, round-by-round implies SR for plain
   protocols, and the bridge to the legacy single-salt game.
4. **Non-interactive reductions and Fiat–Shamir.** `Protocol.narg`, `NARG.Verifier` with a
   proof-indexed output, the legacy abbreviations, `Reduction.fiatShamir`, completeness, the
   adapters, `fiatShamir_soundness_iff_sr`, `fiatShamir_knowledgeSoundness_iff_sr`, and sequential
   composition of non-interactive reductions.
5. **Round-list view.** `RoundSpec`, `RoundSpec.protocol`, the equivalence between shape paths and
   message tuples (proved separately from `Legacy.transcriptEquiv`, which is about full
   transcripts), the equivalence between challenge nodes and round prefixes, and the transport of
   response types.
6. **Zero knowledge.** HVZK can start after PR 1. `ProgrammableOracle` and non-interactive zero
   knowledge need PR 2's budgets and PR 4's interface.
7. **DSFS**, after the audit, in several PRs:
   1. the sponge from #1552, `SpongeCodec`, `SpongeSchedule`, the walk, its completeness, and the
      bridge to #1552's prover;
   2. the decoder lemma on the joint law of the SR outcome;
   3. the reconstruction lemma, the query-count bounds and the key lemma, first for alternating
      fixed-round schedules;
   4. the soundness and knowledge-soundness theorems with their fixed-round corollaries (which need
      PR 5), and the byte-facing corollary;
   5. the zero-knowledge theorem and its corollary (which need PR 6);
   6. the reconstruction lemma for tree schedules, which turns the theorems of 7.4 and 7.5 into tree
      theorems, and normalization.
8. **Retirement.** Bridge lemmas from each legacy CO25 definition to its new home, then deprecation.

PRs 1–4 are independent of DSFS and useful on their own. PR 5 and the HVZK part of PR 6 can start in
parallel with PRs 2–4. Stage 7 needs PRs 1–4; only its zero-knowledge part needs PR 6, and only its
corollaries need PR 5.

## Decisions

1. **Coins first,** as `unifSpec + (worldSpec + challengeOracleSpec)`, the sum #1491 merged.
2. **Adaptive notions are the definitions.** The existing fixed-statement notions become the
   adaptive notions of the tagged model. Completeness, round-by-round soundness and HVZK stay per
   statement.
3. **Every notion is a reduction notion**, with input and output promise relations; proofs are the
   unit-output case. Oracle reductions are out of scope until BCS.
4. **Composition goes compose-then-compile**, as spongefish does. Sequential composition of
   non-interactive reductions is a separate theorem.
5. **Zero knowledge is in the plan,** with a staged experiment and a programmable world.
6. **DSFS is defined for every plain protocol with a codec.** Its theorems are proved first for
   alternating fixed-round protocols and then, through the reconstruction lemma for tree schedules,
   for trees.

## Checks before the PRs

These are facts to confirm, not open design choices:

- the exact form of CO25's alternation condition and of the query regime of Lemma 5.1;
- the zero-knowledge decoder term (Theorem 7.1 against Claim 7.10);
- whether the key-lemma proof uses round structure beyond computing the next operation (the audit).
