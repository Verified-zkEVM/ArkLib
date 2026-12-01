# Fiat–Shamir security on the interaction layer

This note proposes the oracle model, security notions and Fiat–Shamir definitions that
`ArkLib/Interactive/` needs before it can host the duplex-sponge Fiat–Shamir (DSFS) theorems of
[CO25](../../kb/papers/CO25.md) ([ePrint 2025/536](https://eprint.iacr.org/2025/536)). It also
restates those theorems over the new layer and orders the work into stacked PRs. Nothing here is
implemented yet. The Lean in this note is a sketch: names and signatures show the intended shape and
have not been compiled.

The proposal in brief:

1. An experiment runs a program against three oracle slots: the **world** oracle (for example an
   ideal permutation), a **coin** oracle (`unifSpec`), and the **challenge** oracle. Each slot has
   a handler with its own state.
2. **Interactive proofs (IP) and state restoration (SR) differ in two places only:** the challenge
   handler (fresh samples or a cached random oracle) and whether the prover may query the challenge
   oracle.
3. **Challenges are keyed by the statement and the challenge node** whenever one oracle serves
   several statements, as in the SR and Fiat–Shamir games. The keying is a reindexing handler in
   those games. `challengeSpec`, `Verifier.run` and every existing proof stay as they are.
4. **Adaptive and query-bounded adversary classes** are added beside the fixed-statement classical
   model. A NARG is a one-message protocol, so NARG soundness is adaptive soundness of that
   protocol.
5. **Fiat–Shamir** compiles a plain protocol into a NARG whose proof is the shape path of a run.
   Its adaptive soundness in the random-oracle world is SR soundness of the source verifier.
6. DSFS is a fixed-round construction. The port keeps its round indexing through a round-list view
   of `Protocol` and restates the final theorems over the new notions.

## What DSFS needs from the layer

CO25 proves three results about a duplex-sponge Fiat–Shamir transformation of a public-coin IP with
a fixed number of alternating rounds:

- **Soundness.** If the IP is SR-sound with error `ε_sr` against provers making `t` queries, then
  the DSFS NARG is adaptively sound against provers making `t` sponge queries, with error
  `ε_sr + η*`. Here `η*` depends on `t`, the number of rate blocks the honest verifier absorbs and
  squeezes, the sponge capacity, and the bias of the challenge decoders.
- **Knowledge soundness.** The same statement for SR knowledge soundness, with a straight-line
  extractor that reads the adversary's query log.
- **Zero knowledge.** If the IP is honest-verifier zero knowledge (HVZK), then the DSFS NARG is
  adaptively zero knowledge, with a simulator that programs the ideal permutation.

The proofs pass through a key lemma: the DSFS game and a canonical salted Fiat–Shamir game with a
random oracle are close in statistical distance.

These results need the following from the host framework:

| Need | Used by |
|---|---|
| A world oracle with state: the ideal permutation and its inverse, plus a hash for the statement | every game |
| Different access per role: the prover gets `h`, `p` and `p⁻¹`, the honest verifier only `h` and `p` | DSFS verifier, its query count |
| Private coins for provers, extractors and simulators, never counted and never programmed | every game |
| A challenge oracle keyed by statement, salt and prior messages, answered by a cached random oracle | SR premise, canonical FS |
| Adaptive statement choice, by provers and by the ZK distinguisher | NARG soundness and ZK |
| Query budgets that count chosen world queries and ignore coins | every bound |
| Straight-line extraction from query logs, with coins | knowledge soundness |
| HVZK for the IP and NARG zero knowledge with a programmable world oracle | zero knowledge |
| Fixed-length codecs for messages and challenges, indexed by round | DSFS construction and `η*` |

The construction follows the [spongefish](https://github.com/arkworks-rs/spongefish) duplex-sponge
interface: the prover absorbs the encoded messages and squeezes the encoded challenges, starting
from a state that absorbs the statement and a salt.

## What the layer has today

`ArkLib/Interactive/` on `main` provides:

- `Protocol`, `Path`, `ChallengeNode` and `challengeSpec` ([Protocol.lean](../../../ArkLib/Interactive/Protocol.lean)).
  Branches are the directions of the polynomial functor: a prover message branches on its value
  and a challenge has one branch. A challenge node therefore records the prior prover messages and
  no challenge value. For a plain protocol, a shape path `Path s` is exactly the list of prover
  messages of a run.
- `Prover plainSig ambient s Out` and `Verifier ambient s StmtIn StmtOut`, both over one oracle
  spec `ambient`. `Verifier.run` returns an `OracleComp (ambient + challengeSpec plainSig s)`
  ([Execution.lean](../../../ArkLib/Interactive/Execution.lean)).
- `experiment init impl challengeQueryImpl program`, with a stateful ambient handler and a
  stateless challenge handler, and `AdversaryModel S Obs`, whose adversaries are indexed by the
  input statement ([Security/Model.lean](../../../ArkLib/Interactive/Security/Model.lean)).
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
| world `W` | each role through its own inclusion | a stateful handler chosen by the game | logged; a budget selects which queries count |
| coins `unifSpec` | prover, extractor, simulator, adversary | the canonical uniform handler | neither logged nor counted |
| challenges | sampler always; the prover in SR and Fiat–Shamir games | fresh (IP) or cached (SR, Fiat–Shamir) | counted in SR budgets only |

### Stateful oracles and the experiment

```lean
/-- An oracle with its own state: the initial state's distribution and a handler. -/
structure StatefulOracle {ι : Type} (spec : OracleSpec ι) where
  State : Type
  init : ProbComp State
  impl : QueryImpl spec (StateT State ProbComp)

/-- Fresh challenges: each query gets a new uniform sample. No state. -/
def StatefulOracle.fresh (spec : OracleSpec ι) [∀ i, SampleableType (spec i)] :
    StatefulOracle spec

/-- Cached challenges: the lazy random oracle. -/
def StatefulOracle.cached (spec : OracleSpec ι) [DecidableEq ι] [∀ i, SampleableType (spec i)] :
    StatefulOracle spec

/-- Run `program` with its world, coin and challenge queries answered. -/
def experiment (world : StatefulOracle W) (chal : StatefulOracle C)
    (program : OracleComp ((W + unifSpec) + C) α) : ProbComp α
```

Today's `experiment init impl challengeQueryImpl` becomes the case `chal := fresh` with a program
that makes no coin queries. The existing notions keep their meaning. The first PR keeps the old
name as a definition in terms of the new one and proves the two equal.

**Cached equals fresh on an honest run.** `Verifier.run` queries each challenge node of the run at
most once, because the nodes along one path are distinct. Under that condition the cached handler
gives the same distribution as the fresh one:

```lean
theorem experiment_cached_eq_fresh (V : Verifier W s S T) (stmt : S) (P : Prover …) :
    experiment world (.cached _) (V.run stmt P) = experiment world (.fresh _) (V.run stmt P)
```

This lemma carries completeness from the IP to its Fiat–Shamir compilation.

### Role access

Provers and verifiers keep their own spec. A game lifts each into the world through an inclusion
(`pSpec ⊂ₒ W + unifSpec`, `vSpec ⊂ₒ W`), and the default inclusion is the identity. `Verifier.run`
does not change: the game lifts `P` with `Prover.simulate` and `V.decide` with `liftComp` before
running. DSFS uses this for the honest verifier, whose spec has the hash and the forward
permutation only.

Forward-only access is not a security requirement: the adversary has the inverse permutation
either way. It matters in one place of the proof, the bound that counts the honest verifier's own
permutation queries. A notion that never inspects the verifier's queries can give the verifier
the full world spec.

### Coins

`unifSpec` is a dedicated slot with the canonical handler. Budgets and logs exclude it by
construction, so no notion needs a selector to filter coin queries out. A custom private sampler
reaches the coin slot by `simulateQ`. The legacy `normalizePrivateCoins` lemmas port unchanged.

### Statement-keyed challenges

When one challenge oracle serves several statements, a challenge must depend on the statement:
otherwise a prover could reuse the challenges of one statement for another (weak Fiat–Shamir). The
keyed spec has one query per statement and challenge node:

```lean
/-- The challenge oracle keyed by statement: one query per statement and challenge node. -/
def keyedChallengeSpec (S : Type) (s : Protocol) : OracleSpec (S × ChallengeNode plainSig s) :=
  fun k => challengeSpec plainSig s k.2

/-- Answer the challenge queries of a run on `stmt` from the keyed oracle. -/
def keyAt (stmt : S) :
    QueryImpl (challengeSpec plainSig s) (OracleComp (keyedChallengeSpec S s)) :=
  fun c => query (stmt, c)
```

The statement stays the verifier's input. It is not sent as a first message, which would change
its type from an input to a protocol move. A game keys a run on `stmt` by simulating
`V.run stmt P` through `keyAt stmt`. In IP mode with fresh challenges, keying changes nothing,
since every query gets a new sample anyway. Keying therefore lives in the SR and Fiat–Shamir games
only, and `challengeSpec`, the sampler, `Verifier.run` and the composition lemmas stay as they are.

The salt is the first prover message. A challenge node of the salted protocol records the salt with
the other prior messages, so the key `(stmt, c)` contains the statement, the salt and the messages,
as in CO25's salted SR game.

### Adversary classes

`AdversaryModel S Obs` indexes adversaries by a fixed input statement. Two more classes are
needed:

```lean
/-- An adaptive prover: it picks the statement after querying the world, then interacts. -/
structure AdaptiveProver (W : OracleSpec ι) (S : Type) (s : Protocol) (Out) where
  Aux : Type
  choose : OracleComp (W + unifSpec) (S × Aux)
  prover : S → Aux → Prover plainSig (W + unifSpec) s Out

/-- A state-restoration prover: it queries the world, its coins and the keyed challenge oracle,
then outputs a statement, the prover messages of a full run, and an output. -/
abbrev SRProver (W : OracleSpec ι) (S : Type) (s : Protocol) (Out : S → Path s → Type) :=
  OracleComp ((W + unifSpec) + keyedChallengeSpec S s) ((stmt : S) × (p : Path s) × Out stmt p)
```

An `AdaptiveModel Obs` has `Adv : Type` and `outcome : Adv → Measure (S × Obs)`. Each notion is
stated once over an adaptive model, and the fixed-statement form is the restriction to adversaries
whose `choose` returns a constant. A bridge lemma relates the two, as the legacy
`soundness_iff_adaptiveSoundness_fixed` does.

A **query budget** is a selector on world queries (and, for SR, on keyed challenge queries) and a
bound. `QueryBudget.admits A` says that every run of `A` makes at most the bound of selected
queries. Every notion takes a budget. The unbounded notion is the budget that selects nothing.

### State restoration as a native game

```lean
/-- Complete the prover messages `p` to the plain view of a run, querying the keyed oracle at each
challenge node on `p`. -/
def complete (stmt : S) : (p : Path s) → OracleComp (keyedChallengeSpec S s) (PlainView s p)

/-- The SR game: run the adversary, complete its messages with the same oracle, and decide. -/
def srGame (V : Verifier W s S T) (A : SRProver W S s Out) :
    OracleComp ((W + unifSpec) + keyedChallengeSpec S s) ((stmt : S) × (p : Path s) × Option (T p))
```

SR soundness runs `srGame` in `experiment world (.cached _)`. The existing round-list game
`StateRestoration.verificationGame` becomes the fixed-round instance: a lemma shows that its
select-then-complete adversary and a native `SRProver` have the same advantage, up to the `k`
extra queries that completion makes for a protocol with `k` challenge rounds. The existing
`stateRestoration_knowledge_soundness` bound then transfers to the native notion.

Knowledge soundness uses a straight-line extractor with coins, which reads the statement, the
completed view, the adversary's output, the adversary's query log and the verifier's query log:

```lean
structure SRExtractor (W) (S) (s) (WitIn) where
  extract : (stmt : S) → (p : Path s) → PlainView s p → QueryLog (W + keyedChallengeSpec S s) →
    QueryLog W → OptionT (OracleComp (W + unifSpec)) (WitIn stmt)
```

`Security/Extractor.lean`'s `Extractor.StraightLine` gains the coin slot in the same PR.

### Security notions

| Notion | Challenge mode | Statement | Exists today |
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
in polynomial time or make at most `t` oracle queries. In this layer the type is the syntax (an
honest prover and a verifier that accepts or rejects) and the adversary class is a parameter of
the notion. One `Proof` value is therefore an interactive proof under `Verifier.soundness` with the
classical model, and an interactive argument under soundness with a `QueryBudget`. Naming the type
`Argument` would put a security property into the syntax, and the same value would need two names.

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
def Protocol.narg (π : Type) : Protocol := .liftBind (.message π) fun _ => .pure ()
abbrev NARG.Verifier (W) (S π : Type) (T : Type) := Verifier W (Protocol.narg π) S (fun _ => T)
```

It has no challenge nodes, so the fresh and cached modes coincide and an adaptive prover is an
`OracleComp (W + unifSpec) (S × π)`. NARG soundness is adaptive soundness of this protocol, and
NARG knowledge soundness is its adaptive knowledge soundness. The legacy `NARG.Prover`,
`NARG.Verifier` and `NARG.Extractor` become abbreviations.

### Fiat–Shamir

Fiat–Shamir compiles a verifier of a plain protocol into a NARG verifier in the world extended by
the keyed oracle. The proof is the shape path of a run, which is the list of prover messages:

```lean
def Verifier.fiatShamir (V : Verifier W s S T) :
    Verifier (W + keyedChallengeSpec S s) (Protocol.narg (Path s)) S (fun ⟨p, _⟩ => T p)
-- decide stmt p := do let v ← complete stmt p; V.decide stmt p v

def Prover.fiatShamir (P : Prover plainSig (W + unifSpec) s Out) (stmt : S) :
    OracleComp ((W + unifSpec) + keyedChallengeSpec S s) ((p : Path s) × …)
```

Two theorems follow:

- `fiatShamir_completeness`: from completeness of the IP and `experiment_cached_eq_fresh`.
- `fiatShamir_soundness_iff_sr`: adaptive soundness of `V.fiatShamir` in the world
  `W + keyedChallengeSpec S s` with the cached handler equals SR soundness of `V` with the same
  budget. The NARG game for `V.fiatShamir` unfolds to `srGame`, so this is nearly definitional.
  The same holds for knowledge soundness.

These replace the legacy `NARG/FiatShamir/Canonical` construction and its completeness theorems.

### The round-list view

CO25 defines DSFS round by round: the prover absorbs message `i` and squeezes challenge `i`, and
the codecs, block counts and error terms are indexed by round. The port keeps that indexing. A
round-list view gives a fixed-round protocol the same API as legacy `ProtocolSpec n`:

- `RoundSpec n` with `dir`, `Message i`, `Challenge i`, `MessagesUpTo i`, `ChallengeIdx`;
- `RoundSpec.protocol : RoundSpec n → Protocol`, which is `Legacy.protocol` today;
- `Path (r.protocol) ≃ r.Messages`, from `Legacy.transcriptEquiv`;
- `ChallengeNode plainSig r.protocol ≃ (i : r.ChallengeIdx) × r.MessagesUpTo i`, so that
  `keyedChallengeSpec S r.protocol` is the legacy `srVerifierMessageOracle S` up to reindexing.

The second equivalence is new. With it, a proof that recurses on `Fin n` keeps doing so, and only
the statements that mention the IP's types change. `StateRestoration.Round` is the oracle-message
counterpart. The two can share this view later.

### Zero knowledge

- **HVZK.** The honest view is the plain view of `V.run stmt P` with fresh challenges, which
  `publicCoinSampler` already produces. A simulator is `(stmt : S) → ProbComp ((p : Path s) × PlainView s p)`.
  HVZK bounds the statistical distance between the two views by `ε stmt` on every statement in
  the relation.
- **NARG zero knowledge.** The world gets a programming interface:

  ```lean
  structure ProgrammableOracle (spec : OracleSpec ι) extends StatefulOracle spec where
    Program : Type
    install : Program → State → State
  ```

  A distinguisher has two stages over `W + unifSpec`. The first stage picks a statement and witness
  in the relation. In the real game it gets an honest proof. In the simulated game the simulator
  returns a proof and a program, the game installs the program, and only the second stage sees the
  programmed world. This matches CO25's definition and the legacy `adaptiveNARGZKRealExp` and
  `adaptiveNARGZKSimExp`. DSFS programs the inverse permutation only.

## DSFS theorems over the new layer

The sketches use the round-list view `r : RoundSpec n`, the sponge world `DS S U` (hash `h`,
permutation `p`, inverse `p⁻¹`) with its ideal handler `idealSponge`, the forward part `DSfwd S U`,
and a salt of `δ` elements of the sponge alphabet `U`.

```lean
/-- Soundness. -/
theorem dsfs_soundness [Codec r U] [SaltCodec U δ Salt] (hnd : r.Nondegenerate)
    (V : Verifier W r.protocol S T) (lang : Set S) (t : ℕ) (ε_sr : ℝ≥0∞)
    (hsr : V.salted.srSoundness world lang (budget := .challenges t) ε_sr) :
    (V.dsfs δ).adaptiveSoundness (world ⊕ idealSponge) lang (budget := .sponge t)
      (ε_sr + ηStarTotal U t (r.totalRateBlocks δ) codec.decodingBias)

/-- Knowledge soundness, with the extractor translated from the SR extractor. -/
theorem dsfs_knowledgeSoundness … (E : SRExtractor W S r.salted.protocol WitIn)
    (hE : ∀ t, V.salted.srKnowledgeSoundness world rel E (budget := .challenges t) (ε_sr t)) :
    ∀ t, (V.dsfs δ).adaptiveKnowledgeSoundness (world ⊕ idealSponge) rel (E.dsfs δ)
      (budget := .sponge t) (ε_sr t + ηStarTotal …)

/-- Zero knowledge, from HVZK of the IP. -/
theorem dsfs_zeroKnowledge (P : Prover plainSig unifSpec r.protocol Out) (sim : HVZKSimulator …)
    (hzk : P.hvzk V rel sim ε_ip) (hnd : r.Nondegenerate) :
    (P.dsfs δ).nargZeroKnowledge idealSpongeProgrammable rel (sim.dsfs δ)
      (fun t => ε_ip + hyb01Error δ t + ∑ i, codec.decodingBias i)
```

Here:

- `V.salted` is the IP with the salt as first message; the verifier ignores the salt.
- `V.dsfs δ : NARG.Verifier (W + DSfwd S U) S (Salt × r.Messages) T` absorbs the statement and
  the salt, then for each round absorbs the encoded message and squeezes and decodes the challenge,
  then runs `V.decide`.
- `.sponge t` counts `h`, `p` and `p⁻¹` queries and ignores `W`. `.challenges t` counts keyed
  challenge queries.
- `ηStarTotal`, `totalRateBlocks` and `decodingBias` keep their CO25 meaning.

The DSFS verifier is defined directly, not as `V.fiatShamir` with the keyed oracle simulated by a
stateless hash: the sponge absorbs incrementally, and its number of permutation queries enters
`ηStarTotal`. A lemma states that its challenges are a function of the key `(stmt, salt, prefix)`,
which is what the key lemma uses.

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
| `srVerifierMessageOracle (StmtIn × Salt)` | `keyedChallengeSpec S s` on the salted protocol |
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
3. **State restoration.** `keyedChallengeSpec`, `keyAt`, `complete`, `SRProver`, `SRExtractor`,
   `srGame`, the SR notions, and the equivalence with `StateRestoration.verificationGame` that
   carries the existing round-by-round bound over.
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

1. **Slot order.** The legacy CO25 definitions on `main` put coins first (`unifSpec + W`). The
   DSFS development this port starts from puts them last (`W + unifSpec`). This note uses coins
   last because the DSFS proofs pattern-match on that order and the coins-first definitions have
   no users.
2. **Adaptive scope.** This note states every notion once over adaptive models, with
   fixed-statement corollaries. The alternative is adaptive notions for NARGs and SR only.
3. **Zero-knowledge timing.** PR 6 can wait until the soundness port is done, since the DSFS
   zero-knowledge theorem is independent of the soundness theorems.
4. **Tree protocols.** DSFS stays a fixed-round construction. Fiat–Shamir and SR in PRs 3–4 cover
   every plain protocol; a duplex-sponge transformation for protocols whose shape depends on prover
   messages is not planned.
