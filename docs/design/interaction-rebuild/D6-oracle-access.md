# D6. Oracle families along a completed path, the oracle map, and routing

**Status:** Proposed: awaiting maintainer approval.
**Implemented by:** ArkLib PR A (commit 3, oracle family, append law and oracle map; commit 4,
routing in composed decisions) and ArkLib PR D (virtual outputs and routing support beyond A's
core, logged execution).

## Decision

A passive verifier (record D4) queries only after the interaction, when every oracle message is
present. Oracle access is therefore static: three pieces of data over a *completed* path, and
nothing that grows during a run.

**1. Oracles along a completed path.** For an oracle signature, the oracle messages along a run
form a family indexed by the path of the protocol spec:

```lean
-- intended, not existing
def OracleMessageIndex (s : FreeM OraclePoly PUnit) : Path s → Type          -- oracle nodes on the path
def oracleMessageSpec (s) (p : Path s) : OracleSpec (OracleMessageIndex s p)          -- their interfaces
def oracleMessageImpl (s) (tr : OracleTranscript s) :
    QueryImpl (oracleMessageSpec s tr.path) Id       -- answers from `tr`'s oracle messages

theorem oracleMessageFamily_append (p₁ : Path s₁) (p₂ : Path (s₂ p₁)) :
    oracleMessageSpec (s₁.append s₂) (Path.append p₁ p₂) ≃ₒ oracleMessageSpec s₁ p₁ + oracleMessageSpec (s₂ p₁) p₂
theorem oracleMessageImpl_append : oracleMessageImpl (append tr₁ tr₂) ≅ oracleMessageImpl tr₁ + oracleMessageImpl tr₂
```

The index set depends on the path, because public messages select the suffix, but only through
the path of the protocol spec, which the verifier reads from its view `v` as `v.path` (record D3). An oracle
verifier has no ambient oracle ([implementation notes, entry 29](IMPLEMENTATION-NOTES.md#29-oracle-reductions-have-no-ambient-oracle)).
Its decision is typed
`StmtIn → (v : ViewTranscript s) → OptionT (OracleComp ([OStmtIn]ₒ + oracleMessageSpec s v.path)) StmtOut`.
In a run `v` is `toView s tr`, whose path equals `tr.path` only by a proof; the run answers its
queries from `viewMessages s tr`, the oracle messages of `tr` at the view's path (records D3 and
D4). Since the decision queries nothing outside the path bundle, answering those queries yields a
pure value (`OracleVerifier.verifyWith`). Round-by-round state functions and extractors read prefix
oracle messages as transcript data, not through queries (record D7).

**2. The output interface is one oracle map.** The output oracle statements of a reduction are
given by a single structure from the inputs to the outputs:

```lean
-- intended, not existing
structure OracleMap (In : ιᵢ → Type) [∀ i, OracleInterface (In i)]
    (Out : ιₒ → Type) [∀ j, OracleInterface (Out j)] where
  f    : (∀ i, In i) → (∀ j, Out j)                         -- concrete output data
  impl : QueryImpl [Out]ₒ (OracleComp [In]ₒ)                -- query-by-query simulation
  law  : ∀ x q, simulateQ (answers x) (impl q) = pure (answer (f x) q)

-- the output interface of an oracle reduction on tree `s`
outputMap : StmtIn → (v : ViewTranscript s) → OracleMap (OStmtIn + oracleMessageSpec s v.path) OStmtOut
```

The output map may read the input statement and the verifier view (challenges and public
messages). Its source, the input oracle statements and the oracle messages on `v.path`, depends on
the path of the protocol spec `v.path`. Its target does not: the output statement type `StmtOut` and the output
family `OStmtOut` are the same at every path (see the open points below). Neither `verify` nor
`outputMap.impl` takes an ambient oracle spec: both query only the input oracle statements and the
oracle messages on `v.path` ([implementation notes, entry 29](IMPLEMENTATION-NOTES.md#29-oracle-reductions-have-no-ambient-oracle)).

- An *embedding* (every output is an input oracle or an oracle message, renamed) is a smart
  constructor that ignores the statement and the view: `impl` asks one renamed query and `f`
  reindexes.
- Oracle maps compose: `(g ∘ h).f = g.f ∘ h.f` and `(g ∘ h).impl = QueryImpl.compose g.impl
  h.impl`, with the law following from the two laws.

A public message can still change the claim, as in the frozen layer's
`SourceRoutingDependentExample`, through a tag. The statement pairs the message with a value of
the type it selects, and one oracle holding tagged data covers the interfaces of every branch. The
test `ArkLibTest/Interactive/Oracle/DependentRouting.lean` ports the frozen example this way, with
the Boolean sent by the prover because a passive verifier sends no messages.

**3. Routing.** In a composed decision (record D5) the suffix's queries to its input oracles go
through the prefix's output map, and its queries to its own oracle messages map into the larger
family given by `oracleMessageFamily_append`. Both are `QueryImpl.compose` with the prefix map's `impl` and
a reindexing. The routing law states that the composed decision equals the prefix decision
followed by the suffix decision on the routed oracles, and that routing through `impl` agrees with
answering from `f` applied to the materialized prefix data.

**Accepted restriction.** A suffix's *protocol spec* depends only on the public path and the input
statement, never on a value the prefix verifier obtains by an oracle query. No ArkLib protocol
needs more.

## Why

The current interaction layer gives the verifier access that grows during the run. Its local
syntax `localSyntax` (`ArkLib/Interactive/Oracle/Execution.lean:94`) types every node's
computation against accumulated access, and an oracle node extends it with
`Access.extend data.2.2 data.2.1` (line 105), defined with `extendImpl` in
`Oracle/Access.lean:44,49`. This machinery, with its decorations, world segments and phased
execution, exists only because that verifier queries mid-run. A passive verifier needs none of it.

The legacy layer has the three static pieces but in a two-case form. `OracleVerifier.outputOracle`
is `OracleOutputEmbedding … ⊕ OracleOutputSimulation …` (`OracleReduction/Basic.lean:342–344`),
and every consumer case-splits: `materializeOutputOracle` (line 360) and `simulateOutputQuery`
(line 390). The embedding is a special case of the simulation, `OracleOutputSimulation`
(line 271), whose fields `materializeOutput`, `simulateOutputQuery` and `simulateOutputQuery_eq`
correspond to `f`, `impl` and `law` above.

Two differences from the legacy simulation are deliberate.

- *The map reads the statement and the view.* Legacy `materializeOutput` and
  `simulateOutputQuery` both take `pSpec.Challenges`. Folded oracles need this: a folded output
  answers at a point `x` by querying a message oracle and combining the answers with a challenge
  `α`, so neither its data nor its simulation is a function of the oracles alone. Public messages
  and the input statement are already values the verifier holds, so reading them grants nothing
  new.
- *No ambient oracle in `OracleVerifier`.* Legacy `simulateOutputQuery` is typed in
  `OracleComp (oSpec + ([OStmtIn]ₒ + [pSpec.Message]ₒ))`, but its law equates the simulation with
  `pure` of the materialized answer, meaning a lawful simulation never uses `oSpec`. Excluding
  `oSpec` from both `verify` and `outputMap.impl` states this in the type and removes ambient
  oracles from every composition of oracle maps and oracle verifiers. Legacy composition routes by
  hand: `firstQueryImpl`, `secondQueryImpl` and
  `appendOutputSimulation` (`Composition/Sequential/Append/Basic.lean:491, 537, 601`), used by
  `OracleVerifier.append` (line 619).

## Alternatives considered

- **The legacy sum `Embedding ⊕ Simulation`.** Two cases for one concept; every consumer and every
  composition lemma splits on it.
- **An output map that sees only the oracles** (no statement, no view). Cannot express folded
  oracles, which need the challenges.
- **`impl` with access to `oSpec`**, as legacy types it. The law already forbids lawful use of
  `oSpec`; keeping it in the type complicates composition for no expressible map.
- **Behavior only, without `f`** (the current interaction layer's `VirtualOracle`,
  `Oracle/Virtual.lean:66`, which has only `query : QueryImpl Out.spec (OracleComp srcSpec)`, and
  `SourceCtx`, `Oracle/Source.lean:39`). Output relations then become extensional statements about
  handlers, the next honest prover has no concrete data to work on, and the legacy
  materialization (record D8) must be reconstructed. The redundancy of `f` beside `impl` is the
  price of keeping concrete data, and the law ties them.
- **Per-node access** (`Access`, `extendImpl`, access decorations, world segments, phased
  execution). Unneeded once verifiers are passive.

## Consequences

- The legacy embedding (PR B) maps both `outputOracle` cases into one oracle map: the embedding
  case through the smart constructor, the simulation case field by field, reading the challenges
  from the view. Every legacy virtual output in the tree already queries only input and message
  oracles: Sumcheck (`ProofSystem/Sumcheck/Spec/SingleRound.lean`), BatchedFri
  (`ProofSystem/BatchedFri/Spec/SingleRound.lean:203`), BinaryBasefold
  (`ProofSystem/Binius/BinaryBasefold/ReductionLogic.lean:220`) and ToyProblem
  (`outputSimulation` in the since-deleted `ProofSystem/ToyProblem/Spec/SimplifiedIOR.lean`; the
  native counterpart is `ToyProblem.SimplifiedIOR.combinedWord`). Because `OracleVerifier` has no ambient
  oracle, the legacy oracle embedding specializes the legacy spec `oSpec` to `[]ₒ`; narrowing
  `simulateOutputQuery` (`dropAmbient`, `OracleMap.ofLegacySimulation`) therefore needs no
  `Inhabited` instance on `oSpec.Range`.
- Under this choice `f` supplies the legacy materialization directly (record D8).
- Per-node access has no replacement. PR D restates each test of mid-run access growth for passive
  verifiers (for example, "a decision cannot name an oracle outside its path" becomes a typing
  fact) or records it as retired with its mechanism, in D's migration list.
- The current layer's `appendExported` (`Oracle/SourceRouting.lean:441`) is reference material for
  routing; tree-independent mathematics is reused only through neutral owners.

**Acceptance tests (in A).** Routing through an embedding and through a virtual output both agree
with materialized data; the decision reaches oracle messages only by queries, answered from the
same run; `oracleMessageFamily_append` on a composed oracle protocol.

**Dependencies.** The composition law needs a VCVio lemma relating `simulateQ` and
`QueryImpl.compose`. Its availability at the pinned VCVio revision is unverified.

## Open points

- **Open: where `OracleInterface` instances live** (record D1), which fixes how `oracleMessageSpec` reads
  interfaces from positions or from `Γ`.
- **Plain outputs, not open.** The output statement type and the output oracle bundle are plain:
  `StmtOut : Type` and `outputs : OracleBundle` (`OracleVerifier` in
  `ArkLib/Interactive/Oracle/Verifier.lean`; the plain `Verifier` in
  `ArkLib/Interactive/Verifier.lean` takes a plain output statement type too). The decision
  returns a `StmtOut` and the output map targets `outputs`. In an append the suffix protocol may
  depend on the prefix path, and the composite's output types are the suffix's, the same at every
  path. Security definitions take output languages `Set StmtOut` and output relations
  `Relation StmtOut`. A caller whose outputs form an indexed family of oracles passes
  `OracleBundle.ofIndexed A O` (this record first named `OracleFamily` and
  `OracleBundle.ofFamily`, which consolidation PR 5 deleted). A public message changes the claim
  through a tag (Decision, item 2). An earlier version of this record indexed both types by the
  path of the protocol spec.
- **Security through the plain verifier, not open.** Non-adaptive soundness, non-adaptive knowledge
  soundness, round-by-round soundness and round-by-round knowledge soundness of an oracle verifier
  are the plain notions of `OracleVerifier.toPlain` (`ArkLib/Interactive/Oracle/ToPlain.lean`),
  which lives over the empty ambient spec `[]ₒ`. `OracleVerifier.validAcceptance` reads
  `V.decisionOn` directly as a value (`validAcceptance_iff_verifyWith`,
  `toPlain_validAcceptance_iff`). The `Using`/`With` oracle soundness and acceptance forms were
  removed when the ambient oracle was dropped from `OracleVerifier`.
  `OracleProtocolSpec.toPlain` sends each oracle message as a public message whose value does not
  select the rest of the protocol, and the plain verifier answers its oracle queries from the
  input data and the transcript. The static oracle access of this record is unchanged: `verify`
  still queries only the path bundle, and query complexity and zero knowledge keep their oracle
  statements.
  [Implementation notes, entries 28 and 29](IMPLEMENTATION-NOTES.md#28-oracle-security-through-toplain)
  give the definitions and rationale.
