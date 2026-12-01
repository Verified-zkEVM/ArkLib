# Fiat–Shamir security on the interaction layer

This note proposes the oracle model, security notions and Fiat–Shamir definitions that
`ArkLib/Interactive/` needs before it can host the duplex-sponge Fiat–Shamir (DSFS) theorems of
[CO25](../../kb/papers/CO25.md) ([ePrint 2025/536](https://eprint.iacr.org/2025/536)). It also
restates those theorems over the new layer and orders the work into stacked PRs. Nothing here is
implemented yet. The Lean in this note is a sketch: names and signatures show the intended shape and
have not been compiled.

The proposal in brief:

1. An experiment runs a program against three oracle slots: the **world** oracle (the public
   oracle every party may query, for example an ideal permutation), a **coin** oracle
   (`unifSpec`), and the **challenge** oracle. Each slot has a handler with its own state.
2. **Interactive proofs (IP) and state restoration (SR) differ in two places only:** the challenge
   handler (fresh samples or a cached random oracle) and whether the prover may query the challenge
   oracle.
3. **Challenges are keyed by the input statement and the challenge node** whenever one oracle
   serves several statements, as in the SR and Fiat–Shamir games. The keying is a reindexing
   handler in those games. `challengeSpec`, `Verifier.run` and every existing proof stay as they
   are.
4. **Adaptive and query-bounded adversary classes** are added beside the fixed-statement classical
   model. A NARG is a one-message protocol, so NARG soundness is adaptive soundness of that
   protocol.
5. **Fiat–Shamir** compiles a plain protocol into a NARG whose proof is the shape path of a run.
   Its adaptive soundness in the random-oracle world is SR soundness of the source verifier.
6. DSFS is a fixed-round construction. The port keeps its round indexing through a round-list view
   of `Protocol` and restates the final theorems over the new notions.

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
| `rounds : RoundSpec n` | a fixed-round protocol with `n` rounds, indexed by `Fin n` |
| `SpongeUnit` | the alphabet of the duplex sponge: its state is a vector of `SpongeUnit` |
| `saltLength : ℕ` | the length of the salt, in elements of `SpongeUnit` |
| `spongeSpec StmtIn SpongeUnit` | the sponge oracles: the hash `h` of the input statement, the permutation `p` and its inverse `p⁻¹` |
| `forwardSpongeSpec StmtIn SpongeUnit` | `h` and `p` only, for the honest verifier |
| `idealSponge` | the handler for `spongeSpec` with a random function `h` and a random permutation `p` |
| `srError`, `hvzkError` | the SR soundness error and the HVZK error of the source IP |

## What DSFS needs from the layer

CO25 proves three results about a duplex-sponge Fiat–Shamir transformation of a public-coin IP with
a fixed number of alternating rounds:

- **Soundness.** If the IP is SR-sound with error `srError` against provers making `queryBound`
  challenge queries, then the DSFS NARG is adaptively sound against provers making `queryBound`
  sponge queries, with error `srError + η*`. Here `η*` (`ηStarTotal`) depends on `queryBound`, on
  the number of rate blocks the honest verifier absorbs and squeezes, on the sponge capacity, and
  on the bias of the challenge decoders.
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
| Fixed-length codecs for messages and challenges, indexed by round | DSFS construction and `η*` |

The construction follows the [spongefish](https://github.com/arkworks-rs/spongefish) duplex-sponge
interface: the prover absorbs the encoded messages and squeezes the encoded challenges, starting
from a state that absorbs the input statement and a salt.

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
| world (`worldSpec`) | each role through its own inclusion | a stateful handler chosen by the game | logged; a budget selects which queries count |
| coins (`unifSpec`) | prover, extractor, simulator, adversary | the canonical uniform handler | neither logged nor counted |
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

/-- Run `program` with its world, coin and challenge queries answered. -/
def experiment (world : StatefulOracle worldSpec) (challenges : StatefulOracle challengeOracleSpec)
    (program : OracleComp ((worldSpec + unifSpec) + challengeOracleSpec) Result) : ProbComp Result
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
(`proverSpec ⊂ₒ worldSpec + unifSpec`, `verifierSpec ⊂ₒ worldSpec`), and the default inclusion is
the identity. `Verifier.run` does not change: the game lifts the prover with `Prover.simulate` and
the verifier's decision with `liftComp` before running. DSFS uses this for the honest verifier,
whose spec has the hash and the forward permutation only.

Forward-only access is not a security requirement: the adversary has the inverse permutation
either way. It matters in one place of the proof, the bound that counts the honest verifier's own
permutation queries. A notion that never inspects the verifier's queries can give the verifier
the full world spec.

### Coins

`unifSpec` is a dedicated slot with the canonical handler. Budgets and logs exclude it by
construction, so no notion needs a selector to filter coin queries out. A custom private sampler
reaches the coin slot by `simulateQ`. The legacy `normalizePrivateCoins` lemmas port unchanged.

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
  choose : OracleComp (worldSpec + unifSpec) (StmtIn × State)
  prover : StmtIn → State → Prover plainSig (worldSpec + unifSpec) protocol ProverOut

/-- A state-restoration prover: it queries the world, its coins and the keyed challenge oracle,
then outputs an input statement, the prover messages of a full run, and an output. -/
abbrev SRProver (worldSpec : OracleSpec ι) (StmtIn : Type) (protocol : Protocol)
    (ProverOut : StmtIn → Path protocol → Type) :=
  OracleComp ((worldSpec + unifSpec) + keyedChallengeSpec StmtIn protocol)
    ((stmt : StmtIn) × (path : Path protocol) × ProverOut stmt path)
```

An `AdaptiveModel Outcome` has `Adv : Type` and `outcome : Adv → Measure (StmtIn × Outcome)`. Each
notion is stated once over an adaptive model, and the fixed-statement form is the restriction to
adversaries whose `choose` returns a constant. A bridge lemma relates the two, as the legacy
`soundness_iff_adaptiveSoundness_fixed` does.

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
    OracleComp ((worldSpec + unifSpec) + keyedChallengeSpec StmtIn protocol)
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
    (verifierLog : QueryLog worldSpec) → OptionT (OracleComp (worldSpec + unifSpec)) (WitIn stmt)
```

`Security/Extractor.lean`'s `Extractor.StraightLine` gains the coin slot in the same PR.

### Security notions

| Notion | Challenge mode | Input statement | Exists today |
|---|---|---|---|
| completeness | fresh | fixed | yes |
| soundness, knowledge soundness | fresh | fixed | yes |
| adaptive soundness, adaptive knowledge soundness | fresh | adaptive | no |
| round-by-round soundness and knowledge soundness | fresh | fixed | yes |
| SR soundness, SR knowledge soundness | cached, keyed | adaptive | round lists only |
| HVZK | fresh | fixed | no |
| NARG soundness, knowledge soundness | none (no challenges) | adaptive | legacy only |
| NARG zero knowledge | none, programmable world | adaptive | legacy only |

Every notion takes a world oracle and a budget, and has a fixed-statement corollary.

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
def Protocol.narg (ProofType : Type) : Protocol := .liftBind (.message ProofType) fun _ => .pure ()

abbrev NARG.Verifier (worldSpec : OracleSpec ι) (StmtIn ProofType StmtOut : Type) :=
  Verifier worldSpec (Protocol.narg ProofType) StmtIn (fun _ => StmtOut)
```

It has no challenge nodes, so the fresh and cached modes coincide and an adaptive prover is an
`OracleComp (worldSpec + unifSpec) (StmtIn × ProofType)`. NARG soundness is adaptive soundness of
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

def Prover.fiatShamir (prover : Prover plainSig (worldSpec + unifSpec) protocol ProverOut)
    (stmt : StmtIn) :
    OracleComp ((worldSpec + unifSpec) + keyedChallengeSpec StmtIn protocol)
      ((path : Path protocol) × …)
```

Two theorems follow:

- `fiatShamir_completeness`: from completeness of the IP and `experiment_cached_eq_fresh`.
- `fiatShamir_soundness_iff_sr`: adaptive soundness of `verifier.fiatShamir` in the world
  `worldSpec + keyedChallengeSpec StmtIn protocol` with the cached handler equals SR soundness of
  `verifier` with the same budget. The NARG game for `verifier.fiatShamir` unfolds to `srGame`, so
  this is nearly definitional. The same holds for knowledge soundness.

These replace the legacy `NARG/FiatShamir/Canonical` construction and its completeness theorems.

### The round-list view

CO25 defines DSFS round by round: the prover absorbs message `i` and squeezes challenge `i`, and
the codecs, block counts and error terms are indexed by round. The port keeps that indexing. A
round-list view gives a fixed-round protocol the same API as legacy `ProtocolSpec n`:

- `RoundSpec n` with `dir`, `Message i`, `Challenge i`, `MessagesUpTo i` and `ChallengeIdx`;
- `RoundSpec.protocol : RoundSpec n → Protocol`, which is `Legacy.protocol` today;
- `Path rounds.protocol ≃ rounds.Messages`, from `Legacy.transcriptEquiv`;
- `ChallengeNode plainSig rounds.protocol ≃ (i : rounds.ChallengeIdx) × rounds.MessagesUpTo i`, so
  that `keyedChallengeSpec StmtIn rounds.protocol` is the legacy `srVerifierMessageOracle StmtIn`
  up to reindexing.

The second equivalence is new. With it, a proof that recurses on `Fin n` keeps doing so, and only
the statements that mention the IP's types change. `StateRestoration.Round` is the oracle-message
counterpart. The two can share this view later.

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

  A distinguisher has two stages over `worldSpec + unifSpec`. The first stage picks an input
  statement and witness in the relation. In the real game it gets an honest proof. In the simulated
  game the simulator returns a proof and a program, the game installs the program, and only the
  second stage sees the programmed world. This matches CO25's definition and the legacy
  `adaptiveNARGZKRealExp` and `adaptiveNARGZKSimExp`. DSFS programs the inverse permutation only.

## DSFS theorems over the new layer

The sketches use the DSFS names from the notation table.

```lean
/-- Soundness. -/
theorem dsfs_soundness [Codec rounds SpongeUnit] [SaltCodec SpongeUnit saltLength Salt]
    (hNondegenerate : rounds.Nondegenerate)
    (verifier : Verifier worldSpec rounds.protocol StmtIn StmtOut)
    (language : Set StmtIn) (queryBound : ℕ) (srError : ℝ≥0∞)
    (hStateRestoration : verifier.salted.srSoundness world language
      (budget := .challengeQueries queryBound) srError) :
    (verifier.dsfs saltLength).adaptiveSoundness (world.extend idealSponge) language
      (budget := .spongeQueries queryBound)
      (srError + ηStarTotal SpongeUnit queryBound (rounds.totalRateBlocks saltLength)
        codec.decodingBias)

/-- Knowledge soundness, with the extractor translated from the SR extractor. -/
theorem dsfs_knowledgeSoundness …
    (extractor : SRExtractor worldSpec StmtIn rounds.salted.protocol WitIn)
    (hStateRestoration : ∀ queryBound, verifier.salted.srKnowledgeSoundness world relation
      extractor (budget := .challengeQueries queryBound) (srError queryBound)) :
    ∀ queryBound, (verifier.dsfs saltLength).adaptiveKnowledgeSoundness
      (world.extend idealSponge) relation (extractor.dsfs saltLength)
      (budget := .spongeQueries queryBound) (srError queryBound + ηStarTotal …)

/-- Zero knowledge, from HVZK of the IP. -/
theorem dsfs_zeroKnowledge (prover : Prover plainSig unifSpec rounds.protocol ProverOut)
    (simulator : HVZKSimulator …) (hNondegenerate : rounds.Nondegenerate)
    (hHVZK : prover.hvzk verifier relation simulator hvzkError) :
    (prover.dsfs saltLength).nargZeroKnowledge idealSpongeProgrammable relation
      (simulator.dsfs saltLength)
      (fun queryBound => hvzkError + hyb01Error saltLength queryBound + ∑ i, codec.decodingBias i)
```

Here:

- `verifier.salted` is the IP with the salt as first prover message; the verifier ignores the
  salt.
- `world.extend idealSponge` is the world oracle extended by the sponge oracles.
- `verifier.dsfs saltLength :
  NARG.Verifier (worldSpec + forwardSpongeSpec StmtIn SpongeUnit) StmtIn (Salt × rounds.Messages) StmtOut`
  absorbs the input statement and the salt. For each round it absorbs the encoded message, then
  squeezes and decodes the challenge. Last, it runs `verifier.decide`.
- `.spongeQueries queryBound` counts `h`, `p` and `p⁻¹` queries and ignores world queries.
  `.challengeQueries queryBound` counts keyed challenge queries.
- `ηStarTotal`, `totalRateBlocks` and `decodingBias` keep their CO25 meaning.

The DSFS verifier is defined directly, not as `verifier.fiatShamir` with the keyed oracle simulated
by a stateless hash: the sponge absorbs incrementally, and its number of permutation queries enters
`ηStarTotal`. A lemma states that its challenges are a function of the key
`(stmt, salt, prior messages)`, which is what the key lemma uses.

The key lemma compares two games over the same adversary: the DSFS NARG game with `idealSponge`,
and the canonical salted Fiat–Shamir game with the cached keyed oracle, after a translation of the
adversary's sponge queries into keyed queries. It bounds their statistical distance by `η*` for
adversaries within separate budgets for `h`, `p` and `p⁻¹`. Over the new layer the two games are
`experiment` instances, and the bound's proof keeps its round indexing through the round-list view.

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

Each legacy definition stays until its replacement and a bridge lemma land. The legacy files then
go with the rest of the legacy layer.

## Stacked PRs

1. **Oracle slots.** `StatefulOracle`, the coin slot, `experiment` over three slots,
   `fresh` and `cached`, `experiment_cached_eq_fresh`, role inclusions, and the old `experiment`
   as a special case. Existing notions keep their statements.
2. **Adversary classes and budgets.** `AdaptiveProver`, adaptive models, `QueryBudget`, adaptive
   soundness and knowledge soundness, the coin slot in `Extractor.StraightLine`, and the
   fixed-statement bridges.
3. **State restoration.** `keyedChallengeSpec`, `keyByStatement`, `complete`, `SRProver`,
   `SRExtractor`, `srGame`, the SR notions, and the equivalence with
   `StateRestoration.verificationGame` that carries the existing round-by-round bound over.
4. **NARGs and Fiat–Shamir.** `Protocol.narg`, the NARG abbreviations, `Verifier.fiatShamir`,
   `Prover.fiatShamir`, completeness, and `fiatShamir_soundness_iff_sr`.
5. **Round-list view.** `RoundSpec`, `RoundSpec.protocol`, and the path and challenge-node
   equivalences.
6. **Zero knowledge.** HVZK, `ProgrammableOracle`, NARG zero knowledge.
7. **DSFS.** The sponge, codecs and construction; the key lemma; the soundness and knowledge
   soundness theorems; then the zero-knowledge theorem. This stage depends on 1–6 and comes in
   several PRs.
8. **Retirement.** Bridge lemmas from each legacy CO25 definition to its new home, then deprecation.

PRs 1–4 are independent of DSFS and useful on their own. PR 5 can start in parallel with 2–4.

## Open decisions

1. **Slot order.** The legacy CO25 definitions on `main` put coins first
   (`unifSpec + worldSpec`). The DSFS development this port starts from puts them last
   (`worldSpec + unifSpec`). This note uses coins last because the DSFS proofs pattern-match on
   that order and the coins-first definitions have no users.
2. **Adaptive scope.** This note states every notion once over adaptive models, with
   fixed-statement corollaries. The alternative is adaptive notions for NARGs and SR only.
3. **Zero-knowledge timing.** PR 6 can wait until the soundness port is done, since the DSFS
   zero-knowledge theorem is independent of the soundness theorems.
4. **Tree protocols.** DSFS stays a fixed-round construction. Fiat–Shamir and SR in PRs 3–4 cover
   every plain protocol; a duplex-sponge transformation for protocols whose shape depends on prover
   messages is not planned.
