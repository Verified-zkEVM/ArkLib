# Fiat–Shamir security on the interaction layer

This note proposes the oracle model, security notions and Fiat–Shamir definitions that
`ArkLib/Interactive/` needs before it can host the duplex-sponge Fiat–Shamir (DSFS) theorems of
[CO25](../../kb/papers/CO25.md) ([ePrint 2025/536](https://eprint.iacr.org/2025/536)). It also
generalizes those theorems from fixed-round protocols to every plain `Protocol`, restates them over
the new layer, and orders the work into stacked PRs. Nothing here is implemented yet. The Lean in
this note is a sketch: names and signatures show the intended shape and have not been compiled.

The proposal in brief:

1. An experiment runs a program against three oracle slots: a **coin** oracle (`unifSpec`), the
   **world** oracle (the public oracle every party may query, for example an ideal permutation),
   and the **challenge** oracle. Each slot has a handler with its own state. Coins come first, as
   agreed on #1491.
2. **Interactive proofs (IP) and state restoration (SR) differ in two places only:** the challenge
   handler (fresh samples or a cached random oracle) and whether the prover may query the challenge
   oracle.
3. **Challenges are keyed by the input statement and the challenge node** whenever one oracle
   serves several statements, as in the SR and Fiat–Shamir games. The keying is a reindexing
   handler in those games. `challengeSpec`, `Verifier.run` and every existing proof stay as they
   are.
4. **Adaptive notions are the definitions.** An adversary picks the input statement after querying
   the world. Fixed-statement soundness and knowledge soundness become abbreviations: the
   restriction to adversaries that pick a constant. Every notion takes a query budget. A NARG is a
   one-message protocol, so NARG soundness is adaptive soundness of that protocol.
5. **Fiat–Shamir** compiles a plain protocol into a NARG whose proof is the shape path of a run.
   Its adaptive soundness in the random-oracle world is SR soundness of the source verifier.
6. **DSFS covers every plain protocol**, including protocols whose shape depends on prover
   messages. The sponge walks the protocol tree, codecs are given per node, and the error terms take
   suprema over nodes and paths. CO25's fixed-round theorems are the instance for a round list.
7. **Zero knowledge** (HVZK for the IP and adaptive NARG zero knowledge) is part of the plan, with
   a programmable world oracle.

## Notation

The sketches use these names throughout.

| Name | Meaning |
|---|---|
| `protocol : Protocol` | a plain protocol, as a tree of prover messages and challenges |
| `path : Path protocol` | a shape path of `protocol`: for a plain protocol, the prover messages of one run |
| `node : ChallengeNode plainSig protocol` | a challenge node: the position of one challenge, given the prior prover messages |
| `PlainView protocol path` | the verifier's view of a run along `path`: its prover messages and challenges |
| `StmtIn` | the type of input statements |
| `StmtOut : Path protocol → Type` | the type of output statements at each shape path |
| `stmt : StmtIn` | one input statement |
| `WitIn : StmtIn → Type` | the type of input witnesses for each input statement |
| `ProverOut` | the prover's output type after a run |
| `worldSpec : OracleSpec ι` | the oracle spec of the world oracle |
| `world : StatefulOracle worldSpec` | the world oracle: its initial state and handler |
| `challengeOracleSpec` | the oracle spec of the challenge slot of an experiment |
| `proverSpec`, `verifierSpec` | the oracle specs a prover and a verifier are written against |
| `queryBound : ℕ` | the number of counted queries a query budget allows |
| `language : Set StmtIn` | the true input statements; soundness bounds acceptance of statements outside it |
| `relation` | the input relation for knowledge soundness and zero knowledge |
| `ProofType` | the type of a NARG proof |

DSFS adds:

| Name | Meaning |
|---|---|
| `SpongeUnit` | the alphabet of the duplex sponge: its state is a vector of `SpongeUnit` |
| `rate`, `capacity` | the sponge's rate and capacity, in elements of `SpongeUnit` |
| `saltLength : ℕ` | the length of the salt, in elements of `SpongeUnit` |
| `codec : SpongeCodec SpongeUnit protocol` | an encoder for every message node and a decoder for every challenge node of `protocol` |
| `codec.blocks saltLength path` | the number of rate blocks the honest verifier absorbs and squeezes along `path`, salt included |
| `maxBlocks : ℕ` | a bound on `codec.blocks saltLength path` over all paths |
| `codec.maxBias` | the largest decoder bias over all challenge nodes |
| `codec.pathBias path` | the sum of the decoder biases of the challenge nodes on `path` |
| `spongeSpec StmtIn SpongeUnit` | the sponge oracles: the hash `h` of the input statement, the permutation `p` and its inverse `p⁻¹` |
| `forwardSpongeSpec StmtIn SpongeUnit` | `h` and `p` only, for the honest verifier |
| `idealSponge` | the handler for `spongeSpec` with a random function `h` and a random permutation `p` |
| `srError`, `hvzkError` | the SR soundness error and the HVZK error of the source IP |
| `rounds : RoundSpec n` | a fixed-round protocol with `n` rounds, for the fixed-round corollaries |

## What DSFS needs from the layer

CO25 proves three results about a duplex-sponge Fiat–Shamir transformation of a public-coin IP with
a fixed number of alternating rounds:

- **Soundness.** If the IP is SR-sound with error `srError` against provers making `queryBound`
  challenge queries, then the DSFS NARG is adaptively sound against provers making `queryBound`
  sponge queries, with error `srError + η*`. Here `η*` depends on `queryBound`, on the number of
  rate blocks the honest verifier absorbs and squeezes, on the sponge capacity, and on the bias of
  the challenge decoders.
- **Knowledge soundness.** The same statement for SR knowledge soundness, with a straight-line
  extractor that reads the adversary's query log.
- **Zero knowledge.** If the IP is honest-verifier zero knowledge (HVZK), then the DSFS NARG is
  adaptively zero knowledge, with a simulator that programs the ideal permutation.

The proofs pass through a key lemma: the DSFS game and a canonical salted Fiat–Shamir game with a
random oracle are close in statistical distance.

These results need the following from the host framework:

| Need | Used by |
|---|---|
| A world oracle with state: the ideal permutation and its inverse, plus a hash of the input statement | every game |
| Different access per role: the prover gets `h`, `p` and `p⁻¹`, the honest verifier only `h` and `p` | DSFS verifier, its query count |
| Private coins for provers, extractors and simulators, never counted and never programmed | every game |
| A challenge oracle keyed by input statement, salt and prior messages, answered by a cached random oracle | SR premise, canonical Fiat–Shamir |
| Adaptive choice of the input statement, by provers and by the zero-knowledge distinguisher | NARG soundness and zero knowledge |
| Query budgets that count chosen world queries and ignore coins | every bound |
| Straight-line extraction from query logs, with coins | knowledge soundness |
| HVZK for the IP and NARG zero knowledge with a programmable world oracle | zero knowledge |
| Codecs for messages and challenges, one per node of the protocol | DSFS construction and `η*` |

The construction follows the [spongefish](https://github.com/arkworks-rs/spongefish) duplex-sponge
interface: the prover absorbs the encoded messages and squeezes the encoded challenges, starting
from a state that absorbs the input statement and a salt. The round-indexed construction and codecs
of #1552 implement the fixed-round case on the legacy types.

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
  ([Execution.lean](../../../ArkLib/Interactive/Execution.lean)).
- `experiment init impl challengeQueryImpl program`, with a stateful ambient handler and a
  stateless challenge handler, and `AdversaryModel StmtIn Outcome`, whose adversaries are indexed
  by the input statement ([Security/Model.lean](../../../ArkLib/Interactive/Security/Model.lean)).
- Completeness, soundness, knowledge soundness and round-by-round notions, all over any
  `AdversaryModel`.
- A state-restoration game for fixed lists of oracle-message rounds, with per-round salts and a
  lazy random oracle, and the bound `(Q + rounds.length) * error` from round-by-round knowledge
  soundness ([StateRestoration/Game.lean](../../../ArkLib/Interactive/Security/StateRestoration/Game.lean)).
  Its adversary already outputs the input statement, so this game is adaptive.
- Embeddings of legacy `ProtocolSpec n` protocols, provers and verifiers, with `Legacy.protocol`
  and `Legacy.transcriptEquiv` ([Legacy/Protocol.lean](../../../ArkLib/Interactive/Legacy/Protocol.lean)).

It lacks a coin slot, role-specific oracle access, a stateful challenge handler, statement-keyed
challenges, adaptive adversaries, query-bounded adversary classes, NARGs, Fiat–Shamir, simulators
and zero knowledge. The CO25 definitions that #1491 added (adaptive NARG soundness, salted SR
soundness, HVZK, NARG zero knowledge) live in `ArkLib/OracleReduction/InteractiveProof/`,
`ArkLib/OracleReduction/NARG/` and `ArkLib/NonInteractiveArgument/`, on the legacy types. No proof
system and no file in `ArkLib/Interactive/` uses them.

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
| coins (`unifSpec`) | prover, extractor, simulator, adversary | the canonical uniform handler | neither logged nor counted |
| world (`worldSpec`) | each role through its own inclusion | a stateful handler chosen by the game | logged; a budget selects which queries count |
| challenges | sampler always; the prover in SR and Fiat–Shamir games | fresh (IP) or cached (SR, Fiat–Shamir) | counted in SR budgets only |

### Stateful oracles and the experiment

```lean
/-- An oracle with its own state: the initial state's distribution and a handler. -/
structure StatefulOracle {Index : Type} (spec : OracleSpec Index) where
  State : Type
  init : ProbComp State
  impl : QueryImpl spec (StateT State ProbComp)

/-- Fresh challenges: each query gets a new uniform sample. No state. -/
def StatefulOracle.fresh (spec : OracleSpec Index) [∀ i, SampleableType (spec i)] :
    StatefulOracle spec

/-- Cached challenges: the lazy random oracle. -/
def StatefulOracle.cached (spec : OracleSpec Index) [DecidableEq Index]
    [∀ i, SampleableType (spec i)] : StatefulOracle spec

/-- Run `program` with its coin, world and challenge queries answered. -/
def experiment (world : StatefulOracle worldSpec) (challenges : StatefulOracle challengeOracleSpec)
    (program : OracleComp ((unifSpec + worldSpec) + challengeOracleSpec) Result) : ProbComp Result
```

Today's `experiment init impl challengeQueryImpl` becomes the case `challenges := .fresh _` with a
program that makes no coin queries. The existing notions keep their meaning. The first PR keeps the
old name as a definition in terms of the new one and proves the two equal.

**Cached equals fresh on an honest run.** `Verifier.run` queries each challenge node of the run at
most once, because the nodes along one path are distinct. Under that condition the cached handler
gives the same distribution as the fresh one:

```lean
theorem experiment_cached_eq_fresh (verifier : Verifier worldSpec protocol StmtIn StmtOut)
    (stmt : StmtIn) (prover : Prover plainSig worldSpec protocol ProverOut) :
    experiment world (.cached _) (verifier.run stmt prover) =
      experiment world (.fresh _) (verifier.run stmt prover)
```

This lemma carries completeness from the IP to its Fiat–Shamir compilation.

### Role access

Provers and verifiers keep their own spec. A game lifts each into the world through an inclusion
(`proverSpec ⊂ₒ unifSpec + worldSpec`, `verifierSpec ⊂ₒ worldSpec`), and the default inclusion is
the identity. `Verifier.run` does not change: the game lifts the prover with `Prover.simulate` and
the verifier's decision with `liftComp` before running. DSFS uses this for the honest verifier,
whose spec has the hash and the forward permutation only.

Forward-only access is not a security requirement: the adversary has the inverse permutation
either way. It matters in one place of the proof, the bound that counts the honest verifier's own
permutation queries. A notion that never inspects the verifier's queries can give the verifier
the full world spec.

### Coins

`unifSpec` is a dedicated slot with the canonical handler, and it comes first: programs run over
`(unifSpec + worldSpec) + challengeOracleSpec`, and provers, extractors and simulators over
`unifSpec + worldSpec`. This is the order #1491 merged with, agreed in its review, and VCVio's
convention for private coins beside a shared oracle. A proof written with the coins last moves to
this order through the equivalence that swaps the two summands of an oracle spec, applied once per
game.

Budgets and logs exclude the coin slot by construction, so no notion needs a selector to filter
coin queries out. A custom private sampler reaches the coin slot by `simulateQ`. The legacy
`normalizePrivateCoins` lemmas port unchanged.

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

The input statement stays the verifier's input. It is not sent as a first message, which would
change it from an input to a protocol move. A game keys a run on `stmt` by simulating
`verifier.run stmt prover` through `keyByStatement stmt`. In IP mode with fresh challenges, keying
changes nothing, since every query gets a new sample anyway. Keying therefore lives in the SR and
Fiat–Shamir games only, and `challengeSpec`, the sampler, `Verifier.run` and the composition lemmas
stay as they are.

The salt is the first prover message. A challenge node of the salted protocol records the salt with
the other prior messages, so the key `(stmt, node)` contains the input statement, the salt and the
messages, as in CO25's salted SR game.

### Adversary classes

`AdversaryModel StmtIn Outcome` indexes adversaries by a fixed input statement. Two more classes
are needed:

```lean
/-- An adaptive prover: it picks the input statement after querying the world, then interacts. -/
structure AdaptiveProver (worldSpec : OracleSpec ι) (StmtIn : Type) (protocol : Protocol)
    (ProverOut : Transcript plainSig protocol → Type) where
  /-- What the prover keeps between choosing the statement and interacting. -/
  State : Type
  choose : OracleComp (unifSpec + worldSpec) (StmtIn × State)
  prover : StmtIn → State → Prover plainSig (unifSpec + worldSpec) protocol ProverOut

/-- A state-restoration prover: it queries its coins, the world and the keyed challenge oracle,
then outputs an input statement, the prover messages of a full run, and an output. -/
abbrev SRProver (worldSpec : OracleSpec ι) (StmtIn : Type) (protocol : Protocol)
    (ProverOut : StmtIn → Path protocol → Type) :=
  OracleComp ((unifSpec + worldSpec) + keyedChallengeSpec StmtIn protocol)
    ((stmt : StmtIn) × (path : Path protocol) × ProverOut stmt path)
```

An `AdaptiveModel Outcome` has `Adv : Type` and `outcome : Adv → Measure (StmtIn × Outcome)`.

**Adaptive notions are the definitions.** Soundness, knowledge soundness, SR soundness, SR
knowledge soundness and NARG zero knowledge are each defined once, over an adaptive model. The
fixed-statement form is the restriction to adversaries whose `choose` makes no queries and returns
a constant, and it is an abbreviation, not a second definition. With a world oracle the two differ:
an adaptive prover can pick a statement that depends on the world's answers. The discussion on
#1491 proposed dropping the fixed-statement definitions altogether. This note keeps them as
abbreviations because the composition theorems on `main` are stated for them. PR 2 proves that each
existing fixed-statement notion equals the restriction of the adaptive one, then redefines it as
that restriction and uses the equality to keep the existing proofs.

Three notions stay per statement, because their definitions quantify over each statement of a set:
completeness (every statement and witness in the relation), round-by-round soundness (a state
function on each statement) and HVZK (every statement in the relation). The lemmas that derive SR
and Fiat–Shamir bounds from them conclude the adaptive notions, as the state-restoration game on
`main` already does.

A **query budget** is a selector on world queries (and, for SR, on keyed challenge queries) and a
bound `queryBound`. `QueryBudget.admits adversary` says that every run of `adversary` makes at most
`queryBound` selected queries. Every notion takes a budget. The unbounded notion is the budget that
selects nothing.

### State restoration as a native game

```lean
/-- Complete the prover messages `path` to the verifier's view of a run, querying the keyed oracle
at each challenge node on `path`. -/
def complete (stmt : StmtIn) : (path : Path protocol) →
    OracleComp (keyedChallengeSpec StmtIn protocol) (PlainView protocol path)

/-- The SR game: run the adversary, complete its messages with the same oracle, and decide. -/
def srGame (verifier : Verifier worldSpec protocol StmtIn StmtOut)
    (adversary : SRProver worldSpec StmtIn protocol ProverOut) :
    OracleComp ((unifSpec + worldSpec) + keyedChallengeSpec StmtIn protocol)
      ((stmt : StmtIn) × (path : Path protocol) × Option (StmtOut path))
```

SR soundness runs `srGame` in `experiment world (.cached _)`. The existing round-list game
`StateRestoration.verificationGame` becomes the fixed-round instance: a lemma shows that its
select-then-complete adversary and a native `SRProver` have the same advantage, up to the `k`
extra queries that completion makes for a protocol with `k` challenge rounds. The existing
`stateRestoration_knowledge_soundness` bound then transfers to the native notion.

Knowledge soundness uses a straight-line extractor with coins, which reads the input statement, the
completed view, the adversary's output, the adversary's query log and the verifier's query log:

```lean
structure SRExtractor (worldSpec : OracleSpec ι) (StmtIn : Type) (protocol : Protocol)
    (WitIn : StmtIn → Type) where
  extract : (stmt : StmtIn) → (path : Path protocol) → PlainView protocol path →
    (adversaryLog : QueryLog (worldSpec + keyedChallengeSpec StmtIn protocol)) →
    (verifierLog : QueryLog worldSpec) → OptionT (OracleComp (unifSpec + worldSpec)) (WitIn stmt)
```

`Security/Extractor.lean`'s `Extractor.StraightLine` gains the coin slot in the same PR.

### Security notions

| Notion | Challenge mode | Input statement | Exists today |
|---|---|---|---|
| completeness | fresh | per statement | yes |
| soundness, knowledge soundness | fresh | adaptive; fixed as abbreviation | fixed only |
| round-by-round soundness and knowledge soundness | fresh | per statement | yes |
| SR soundness, SR knowledge soundness | cached, keyed | adaptive | round lists only |
| HVZK | fresh | per statement | no |
| NARG soundness, knowledge soundness | none (no challenges) | adaptive | legacy only |
| NARG zero knowledge | none, programmable world | adaptive | legacy only |

Every notion takes a world oracle and a budget.

### Names: proofs and arguments

`Interactive.Proof` and `Interactive.OracleProof` keep their names. In the literature, "proof"
and "argument" name the same syntax under two soundness notions: a proof is sound against every
prover, and an argument is sound against a bounded class of provers, for example provers that run
in polynomial time or make at most `queryBound` oracle queries. In this layer the type is the
syntax (an honest prover and a verifier that accepts or rejects) and the adversary class is a
parameter of the notion. One `Proof` value is therefore an interactive proof under
`Verifier.soundness` with the classical model, and an interactive argument under soundness with a
`QueryBudget`. Naming the type `Argument` would put a security property into the syntax, and the
same value would need two names.

The names follow the standard terms where those already fix the adversary class:

- **IOP** (`OracleProof`): IOP soundness is information-theoretic, so "proof" is the standard term.
- **NARG** (`NARG.Verifier` on `Protocol.narg`): a non-interactive protocol in the random-oracle
  model can be sound only against provers with a query bound, so "argument" is the standard term.
- **Fiat–Shamir and BCS** turn proofs into arguments. Their soundness theorems take an SR or
  round-by-round soundness hypothesis on a proof and conclude soundness against query-bounded
  provers.

The module docstrings of `Reduction.lean` and `Oracle/Reduction.lean` should say this in an
implementation note. The legacy directory `OracleReduction/InteractiveProof/` keeps its name and
retires with the legacy layer.

### NARGs as one-message protocols

A NARG is the protocol with one prover message, the proof:

```lean
/-- The protocol with one prover message of type `ProofType` and nothing else. -/
def Protocol.narg (ProofType : Type) : Protocol := .message ProofType fun _ => .done

abbrev NARG.Verifier (worldSpec : OracleSpec ι) (StmtIn ProofType StmtOut : Type) :=
  Verifier worldSpec (Protocol.narg ProofType) StmtIn (fun _ => StmtOut)
```

It has no challenge nodes, so the fresh and cached modes coincide and an adaptive prover is an
`OracleComp (unifSpec + worldSpec) (StmtIn × ProofType)`. NARG soundness is adaptive soundness of
this protocol, and NARG knowledge soundness is its adaptive knowledge soundness. The legacy
`NARG.Prover`, `NARG.Verifier` and `NARG.Extractor` become abbreviations.

### Fiat–Shamir

Fiat–Shamir compiles a verifier of a plain protocol into a NARG verifier in the world extended by
the keyed oracle. The proof is the shape path of a run, which is the list of prover messages:

```lean
def Verifier.fiatShamir (verifier : Verifier worldSpec protocol StmtIn StmtOut) :
    Verifier (worldSpec + keyedChallengeSpec StmtIn protocol) (Protocol.narg (Path protocol))
      StmtIn (fun ⟨path, _⟩ => StmtOut path)
-- decide stmt path := do
--   let view ← complete stmt path
--   verifier.decide stmt path view

def Prover.fiatShamir (prover : Prover plainSig (unifSpec + worldSpec) protocol ProverOut)
    (stmt : StmtIn) :
    OracleComp ((unifSpec + worldSpec) + keyedChallengeSpec StmtIn protocol)
      ((path : Path protocol) × …)
```

Two theorems follow:

- `fiatShamir_completeness`: from completeness of the IP and `experiment_cached_eq_fresh`.
- `fiatShamir_soundness_iff_sr`: adaptive soundness of `verifier.fiatShamir` in the world
  `worldSpec + keyedChallengeSpec StmtIn protocol` with the cached handler equals SR soundness of
  `verifier` with the same budget. The NARG game for `verifier.fiatShamir` unfolds to `srGame`, so
  this is nearly definitional. The same holds for knowledge soundness.

These replace the legacy `NARG/FiatShamir/Canonical` construction and its completeness theorems.
Both hold for every plain protocol, with no condition on its shape.

### The round-list view

Most protocols in ArkLib are written round by round, and CO25 states DSFS that way. A round-list
view gives a fixed-round protocol the same API as legacy `ProtocolSpec n`:

- `RoundSpec n` with `dir`, `Message i`, `Challenge i`, `MessagesUpTo i` and `ChallengeIdx`;
- `RoundSpec.protocol : RoundSpec n → Protocol`, which is `Legacy.protocol` today;
- `Path rounds.protocol ≃ rounds.Messages`, from `Legacy.transcriptEquiv`;
- `ChallengeNode plainSig rounds.protocol ≃ (i : rounds.ChallengeIdx) × rounds.MessagesUpTo i`, so
  that `keyedChallengeSpec StmtIn rounds.protocol` is the legacy `srVerifierMessageOracle StmtIn`
  up to reindexing.

The second equivalence is new. DSFS does not depend on this view: it is stated for every plain
protocol, and the view supplies the fixed-round corollaries in CO25's form and the bridge to the
legacy definitions. `StateRestoration.Round` is the oracle-message counterpart. The two can share
this view later.

### Zero knowledge

- **HVZK.** The honest view is the verifier's view of `verifier.run stmt prover` with fresh
  challenges, which `publicCoinSampler` already produces. A simulator is
  `(stmt : StmtIn) → ProbComp ((path : Path protocol) × PlainView protocol path)`. HVZK bounds the
  statistical distance between the two views by `hvzkError stmt` on every input statement in the
  relation.
- **NARG zero knowledge.** The world gets a programming interface:

  ```lean
  structure ProgrammableOracle (spec : OracleSpec Index) extends StatefulOracle spec where
    /-- The data a simulator returns to reprogram the oracle. -/
    Program : Type
    install : Program → State → State
  ```

  A distinguisher has two stages over `unifSpec + worldSpec`. The first stage picks an input
  statement and witness in the relation. In the real game it gets an honest proof. In the simulated
  game the simulator returns a proof and a program, the game installs the program, and only the
  second stage sees the programmed world. This matches CO25's definition and the legacy
  `adaptiveNARGZKRealExp` and `adaptiveNARGZKSimExp`. DSFS programs the inverse permutation only.

Zero knowledge is in the plan, not deferred. NARG zero knowledge is the one notion whose world
handler changes between the stages of a game, so PR 1's `StatefulOracle` must leave room for
`ProgrammableOracle`, and PR 6 checks that before the slot design is used elsewhere.

## DSFS for tree protocols

CO25 defines DSFS for protocols with a fixed number of alternating rounds. This section extends it
to every plain `Protocol`, including protocols whose remaining moves depend on earlier prover
messages, and states what changes.

### Why the generalization goes through

In a plain `Protocol`, a prover message selects the rest of the protocol and a challenge never
does, since a challenge node has one branch. The sponge can therefore walk the tree:

1. Absorb the input statement through `h` and the salt.
2. At a message node, absorb the node's encoding of the message, padded to whole rate blocks, and
   continue at the child that the message selects.
3. At a challenge node, squeeze the node's number of units, decode them to the challenge, and
   continue at the node's only child.
4. At a leaf, run `verifier.decide` on the path and the view.

The DSFS prover does the same with the IP prover's messages, and the NARG proof is the salt and the
shape path. The proofs of CO25 need one property of the fixed-round schedule: **the absorbed units
determine the schedule.** CO25's reduction reads the adversary's permutation queries backwards,
recovers the statement, salt and prior messages behind each squeeze, and queries the keyed challenge
oracle at that key. In a tree protocol the next operation and its length are still functions of the
units absorbed so far: the walk starts at the root, each message node parses one encoding off the
absorbed units and moves to the child it selects, and each challenge node has a fixed length. Two
walks whose absorbed units agree up to some point are at the same node there and perform the same
next operation. Squeezed units never select the next operation, because challenges never select the
shape.

There is no fundamental obstacle. The generalization needs per-node codecs, a uniform bound on the
honest verifier's sponge cost, and error terms with suprema in place of maxima and sums over rounds.

### Codecs per node

```lean
/-- An encoding of prover messages of type `X` as sponge units, with a parser that reads one
encoding off the front of a list of units. -/
structure MessageCodec (SpongeUnit X : Type) where
  encode : X → List SpongeUnit
  parse : List SpongeUnit → Option (X × List SpongeUnit)
  parse_encode : ∀ message rest, parse (encode message ++ rest) = some (message, rest)

/-- A decoder from a fixed number of sponge units to challenges of type `C`, with its bias: the
statistical distance between the decoded uniform units and the uniform challenge. -/
structure ChallengeCodec (SpongeUnit C : Type) where
  length : ℕ
  decode : Vector SpongeUnit length → C
  decode_surjective : Function.Surjective decode
  bias : ℝ≥0
  decode_isBiased : tvDist (decode <$> $ᵗ (Vector SpongeUnit length)) ($ᵗ C) ≤ bias

/-- A codec for every node of a protocol, by recursion on the protocol. -/
def SpongeCodec (SpongeUnit : Type) : Protocol → Type
  | .pure _ => PUnit
  | .message X rest =>
      MessageCodec SpongeUnit X × ((message : X) → SpongeCodec SpongeUnit (rest message))
  | .liftBind (.challenge C) rest => ChallengeCodec SpongeUnit C × SpongeCodec SpongeUnit (rest ())
```

`parse_encode` makes each encoding injective and prefix-free, which is what unique parsing needs.
A fixed-length injective encoder, as in #1552's round-indexed `Codec`, is the main instance. A
variable-length prefix-free code is needed in one case: two consecutive messages merged into one
node, where the second message's length depends on the first (see "Alternation").

A codec gives, for each path, the honest verifier's number of rate blocks
`codec.blocks saltLength path` (the salt's blocks plus the blocks of every node on the path) and the
sum of decoder biases `codec.pathBias path` over the challenge nodes on the path. `codec.maxBias` is
the largest bias over all challenge nodes. For a round list every path has the same nodes, so these
are CO25's total block count, the sum of the biases over rounds, and their maximum.

### Theorems

```lean
/-- Soundness of DSFS for a plain protocol. -/
theorem dsfs_soundness (codec : SpongeCodec SpongeUnit protocol)
    (hAlternating : codec.Alternating)
    (maxBlocks : ℕ) (hBlocks : ∀ path, codec.blocks saltLength path ≤ maxBlocks)
    (verifier : Verifier worldSpec protocol StmtIn StmtOut)
    (language : Set StmtIn) (queryBound : ℕ) (srError : ℝ≥0∞)
    (hStateRestoration : (verifier.salted saltLength).srSoundness world language
      (budget := .challengeQueries queryBound) srError) :
    (verifier.dsfs codec saltLength).adaptiveSoundness (world.extend idealSponge) language
      (budget := .spongeQueries queryBound)
      (srError + spongeError SpongeUnit capacity (queryBound + maxBlocks + 1)
        + queryBound * codec.maxBias + ⨆ path, codec.pathBias path)

/-- Knowledge soundness, with the extractor translated from the SR extractor. -/
theorem dsfs_knowledgeSoundness …
    (extractor : SRExtractor worldSpec StmtIn (protocol.salted saltLength) WitIn)
    (hStateRestoration : ∀ queryBound, (verifier.salted saltLength).srKnowledgeSoundness world
      relation extractor (budget := .challengeQueries queryBound) (srError queryBound)) :
    ∀ queryBound, (verifier.dsfs codec saltLength).adaptiveKnowledgeSoundness
      (world.extend idealSponge) relation (extractor.dsfs codec saltLength)
      (budget := .spongeQueries queryBound) (srError queryBound + …)

/-- Zero knowledge, from HVZK of the IP. -/
theorem dsfs_zeroKnowledge (codec : SpongeCodec SpongeUnit protocol)
    (hAlternating : codec.Alternating)
    (maxBlocks : ℕ) (hBlocks : ∀ path, codec.blocks saltLength path ≤ maxBlocks)
    (prover : Prover plainSig unifSpec protocol ProverOut)
    (simulator : HVZKSimulator verifier)
    (hHVZK : prover.hvzk verifier relation simulator hvzkError) :
    (prover.dsfs codec saltLength).nargZeroKnowledge idealSpongeProgrammable relation
      (simulator.dsfs codec saltLength)
      (fun queryBound => hvzkError + saltError saltLength queryBound maxBlocks
        + ⨆ path, codec.pathBias path)
```

Here:

- `protocol.salted saltLength` and `verifier.salted saltLength` add the salt as the first prover
  message; the verifier ignores it.
- `world.extend idealSponge` is the world oracle extended by the sponge oracles.
- `verifier.dsfs codec saltLength :
  NARG.Verifier (worldSpec + forwardSpongeSpec StmtIn SpongeUnit) StmtIn (Path (protocol.salted saltLength)) …`
  is the tree walk above.
- `.spongeQueries queryBound` counts `h`, `p` and `p⁻¹` queries and ignores world queries.
  `.challengeQueries queryBound` counts keyed challenge queries.
- `spongeError` is CO25's capacity term, quadratic in `queryBound + maxBlocks + 1`. The last two
  terms of the soundness error are CO25's decoder terms with suprema in place of the maximum and the
  sum over rounds.
- `saltError` is CO25's term for the first hybrid of the zero-knowledge proof. In the fixed-round
  case it depends on the salt length and the query bound. Whether the tree version also needs
  `maxBlocks` is checked when the proof is ported; the sketch includes it.

**Fixed-round corollaries.** For `rounds : RoundSpec n` with a round-indexed codec, the codec on
`rounds.protocol` has `codec.blocks saltLength path = rounds.totalRateBlocks saltLength` on every
path, `codec.maxBias = ⨆ i, decodingBias i` and `codec.pathBias path = ∑ i, decodingBias i`. With
`maxBlocks := rounds.totalRateBlocks saltLength`, each theorem above specializes to CO25's
statement. `dsfs_soundness_rounds`, `dsfs_knowledgeSoundness_rounds` and
`dsfs_zeroKnowledge_rounds` state these corollaries.

The DSFS verifier is defined directly, not as `verifier.fiatShamir` with the keyed oracle simulated
by a stateless hash: the sponge absorbs incrementally, and its number of permutation queries enters
the error. A lemma states that its challenges are a function of the key `(stmt, node)` of the salted
protocol, which is what the key lemma uses.

### Conditions and why each is needed

- **Per-node codecs with unique parsing.** Without `parse_encode`, two different message prefixes
  could absorb the same units, and the reduction could not recover the key behind a squeeze.
- **A uniform bound `maxBlocks`.** CO25's capacity term counts the honest verifier's permutation
  queries along the path the adversary outputs, and the adversary chooses that path. If the block
  counts are unbounded over paths, this proof gives no bound. A protocol with unbounded paths can
  still get a bound by restricting the verifier to paths within a budget.
- **Alternation.** CO25 assumes that rounds alternate. `codec.Alternating` says that along every
  path no two consecutive moves are of the same kind and every length is positive. A normalization
  lemma brings any protocol into this form: it merges consecutive messages into one node with a
  dependent pair (whose concatenated encoding is prefix-free, though not of fixed length) and
  consecutive challenges into one node with a product (whose decoder's bias is at most the sum of the
  biases). It drops moves whose type has one element. Normalization preserves completeness and HVZK.
  It transfers SR soundness with the budget multiplied by the longest run of consecutive challenges,
  because one query to a merged node answers several queries of the original. If the ported
  key-lemma proof turns out not to need alternation, the hypothesis is dropped.
- **Finite key domains are not needed.** An eager table of challenges needs a finite set of keys.
  The proofs use the lazy cached oracle, and an eager table only for the finitely many keys a run
  queries, through an eager-to-lazy equivalence.

### What breaks and how it is repaired

Everything in the fixed-round development that is indexed by round has to change. Each piece has a
tree counterpart:

| Indexed by round | Tree counterpart | Repair |
|---|---|---|
| construction by recursion on `Fin n`, branching on `dir i` | recursion on the protocol | rewrite; short |
| codecs indexed by `MessageIdx` and `ChallengeIdx` | `SpongeCodec` by recursion on the protocol | rewrite; the round codec is an instance |
| block count as a sum over rounds | `codec.blocks saltLength path` and the bound `maxBlocks` | restate |
| decoder bias as a maximum and a sum over rounds | `codec.maxBias` and `⨆ path, codec.pathBias path` | restate |
| challenge keys as the encoded messages before round `i` | `ChallengeNode`, the prior messages, and their encoding | reindex |
| alternation as a condition on adjacent round indices | `codec.Alternating` and normalization | new lemma |
| schedule positions computed from the round index | a sponge schedule, a function from absorbed units to the next operation | reindex or reprove |
| zero-knowledge views built round by round | built by recursion on the path | rewrite |

Two choices keep the repair small.

**State the key lemma over sponge schedules.** The DSFS game and the canonical Fiat–Shamir game
depend on the protocol only through its sponge schedule: the next operation (absorb, squeeze or
finish) and its length, as a function of the units absorbed so far. The key lemma is stated for an
arbitrary schedule with unique parsing and a bound on the total blocks. A fixed-round protocol gives
a schedule that ignores the absorbed units. A tree protocol with a codec gives the schedule of the
tree walk.

```lean
/-- The next operation of a sponge schedule. -/
inductive SpongeOp
  | absorb (length : ℕ)
  | squeeze (length : ℕ)
  | finish

/-- A sponge schedule: the next operation, given the units absorbed so far. -/
structure SpongeSchedule (SpongeUnit : Type) where
  next : List SpongeUnit → SpongeOp
```

**Split the decoders off.** Replacing each challenge type of a protocol by
`Vector SpongeUnit length`, with the verifier applying the node's decoder, does not change `Path`
or `ChallengeNode`, since challenges do not branch. A separate lemma bounds what this costs:

```lean
theorem srSoundness_decodeChallenges (codec : SpongeCodec SpongeUnit protocol)
    (hStateRestoration : verifier.srSoundness world language (.challengeQueries queryBound) srError) :
    (verifier.decodeChallenges codec).srSoundness world language (.challengeQueries queryBound)
      (srError + queryBound * codec.maxBias + ⨆ path, codec.pathBias path)
```

The proof samples each cached challenge and then a uniform preimage under the decoder, as CO25's
reduction does with its `ψ⁻¹` sampler (Section 5.8). Each of the at most `queryBound` adversary
queries and each completion query on the output path costs that node's bias. The lemma holds for
every plain protocol. The key lemma is then proved for codecs whose challenge decoders are the
identity, with bias zero. This organizes CO25's argument differently, since CO25 handles the
decoders inside its reduction, and it gives the same error terms.

**Linearizing to fixed rounds does not work in general.** Padding every message at a depth to the
longest one, or tagging it with its node, changes what the sponge absorbs, so the result is a
different construction from the spongefish walk. A tree whose nodes at each depth have the same
operation and length on every path is a round list in disguise, and the fixed-round theorems apply
to it directly.

**Port cost.** The construction, codecs, block counts and zero-knowledge views are rewrites of short
definitions. The key lemma is the open cost. Before stage 7 starts, an audit of the existing
key-lemma proof classifies each use of round indexing: uses that compute positions in the sponge
schedule are reindexed against `SpongeSchedule.next`, and uses that need round structure are
reproved. The statements above do not wait on the audit.

### Outside the layer

A protocol whose shape depends on a challenge cannot be written as a plain `Protocol`. It has a
plain version in which the prover echoes the challenge as a message that selects the shape, and the
verifier rejects a wrong echo. That version has the same completeness and soundness, and DSFS
applies to it at the cost of absorbing the echo. Keying challenges by earlier challenges as well as
messages would be a change to the layer, not to DSFS.

## Mapping of the legacy CO25 definitions

| Legacy definition | New home |
|---|---|
| `AdaptiveGame.run`, `runWithExtractor` (`Security/Game.lean`) | `experiment` with stateful slots; adaptive models |
| `normalizePrivateCoins`, `publicQuerySelector` (`Security/PrivateCoins.lean`) | the coin slot; lemmas port unchanged |
| `NonInteractiveArgument`, `NARG.Prover`, `NARG.Verifier`, `NARG.Extractor` | `Protocol.narg` and abbreviations |
| `adaptiveNARGSoundness*`, `adaptiveNARGKnowledgeSoundness*` | adaptive notions on `Protocol.narg` |
| `InteractiveProver`, `InteractiveVerifier`, `InteractiveProtocol` | `Prover`, `Verifier`, `Proof` |
| `AdaptiveProver`, `adaptiveSoundness*`, `adaptiveKnowledgeSoundness*` | `AdaptiveProver` and adaptive notions |
| `Prover.StateRestoration.*`, `Extractor.StateRestoration`, `srSoundness*` | `SRProver`, `SRExtractor`, `srGame` |
| `srVerifierMessageOracle (StmtIn × Salt)` | `keyedChallengeSpec StmtIn protocol` on the salted protocol |
| `honestVerifierView`, `HonestVerifierSimulator`, `honestVerifierZeroKnowledge*` | HVZK |
| `NARGZKAdversary`, `NARGZKSimulator`, `adaptiveNARGZeroKnowledge*` | NARG zero knowledge with `ProgrammableOracle` |
| `Prover.fiatShamir`, `Verifier.fiatShamir`, `fiatShamir_*completeness*` | `Verifier.fiatShamir`, `fiatShamir_completeness` |
| `Codec pSpec U` (#1552) | `SpongeCodec SpongeUnit rounds.protocol`, as the round-indexed instance |

Each legacy definition stays until its replacement and a bridge lemma land. The legacy files then
go with the rest of the legacy layer.

## Stacked PRs

1. **Oracle slots.** `StatefulOracle`, the coin slot first, `experiment` over three slots,
   `fresh` and `cached`, `experiment_cached_eq_fresh`, role inclusions, and the old `experiment`
   as a special case. Existing notions keep their statements.
2. **Adversary classes and budgets.** `AdaptiveProver`, adaptive models, `QueryBudget`, adaptive
   soundness and knowledge soundness as the definitions, the fixed-statement notions as
   abbreviations with their equality lemmas, and the coin slot in `Extractor.StraightLine`.
3. **State restoration.** `keyedChallengeSpec`, `keyByStatement`, `complete`, `SRProver`,
   `SRExtractor`, `srGame`, the SR notions, and the equivalence with
   `StateRestoration.verificationGame` that carries the existing round-by-round bound over.
4. **NARGs and Fiat–Shamir.** `Protocol.narg`, the NARG abbreviations, `Verifier.fiatShamir`,
   `Prover.fiatShamir`, completeness, and `fiatShamir_soundness_iff_sr`.
5. **Round-list view.** `RoundSpec`, `RoundSpec.protocol`, and the path and challenge-node
   equivalences.
6. **Zero knowledge.** HVZK, `ProgrammableOracle`, NARG zero knowledge.
7. **DSFS**, in several PRs:
   1. the sponge, `SpongeCodec`, normalization, the tree construction and its completeness;
   2. `srSoundness_decodeChallenges`;
   3. `SpongeSchedule` and the key lemma over schedules;
   4. the soundness and knowledge-soundness theorems for plain protocols, and the fixed-round
      corollaries (which need PR 5);
   5. the zero-knowledge theorem and its fixed-round corollary.
8. **Retirement.** Bridge lemmas from each legacy CO25 definition to its new home, then deprecation.

PRs 1–4 are independent of DSFS and useful on their own. PRs 5 and 6 can start in parallel with
2–4. Stage 7 depends on 1–4 and 6, and only its corollaries depend on 5.

## Decisions

1. **Coins first.** Programs run over `(unifSpec + worldSpec) + challengeOracleSpec`, as #1491
   merged and its review agreed, and as VCVio orders private coins beside a shared oracle.
2. **Adaptive notions are the definitions.** Soundness, knowledge soundness, SR notions and NARG
   zero knowledge are defined over adaptive models. Fixed-statement soundness and knowledge
   soundness are abbreviations for the restriction to constant choices. Completeness,
   round-by-round soundness and HVZK stay per statement, as their definitions quantify over each
   statement.
3. **Zero knowledge is in the plan.** PR 6 runs in parallel with PRs 2–4, and the DSFS
   zero-knowledge theorem is stage 7.5. PR 6 also checks that the slot design of PR 1 supports a
   programmable world.
4. **DSFS covers every plain protocol.** The construction walks the protocol tree, codecs are given
   per node, and the theorems take a uniform block bound and suprema of the decoder biases. The
   key lemma is stated over sponge schedules, and the decoder bias is split off into
   `srSoundness_decodeChallenges`. CO25's fixed-round theorems are corollaries.
