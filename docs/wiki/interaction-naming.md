# Typed interaction names

The typed interaction API names describe the mathematical data and its interpretation. The
naming conventions in the first section still apply. Most later sections name declarations of the
old generic interaction layer: its source layer in `Oracle/Source.lean`, its named contexts and
models in `Oracle/Resource.lean`, and the rest of `ArkLib/Interactive/Oracle/`. That layer has
been deleted, and these sections stay as a record of its names. The interaction core under
`ArkLib/Interactive/` replaces it, and the
[migration list](../design/interaction-layer/migration-list.md) maps each deleted module to its
core counterpart.

## Public names and explanations

Write theorem names, docstrings, and PR descriptions for a general cryptographic audience.
Prefer prover, verifier, transcript, oracle, private memory, soundness, completeness, and sequential
composition. Define a less familiar term where the distinction first matters.

A public theorem's docstring should first state its mathematical conclusion and assumptions.
Then explain implementation details and restrictions. For example, say "the prover's remaining
strategy, including its private memory" before referring to a continuation. Say "interpret
the output oracles using this execution's inputs and messages" when explaining closing.

Names such as `execute_append` or `nonAdaptiveSoundness_append` are good choices when the
namespace and statement identify the operation. Supporting lemmas may name the exact upstream
operation, such as `appendFlat` or `splitPrefix`. Do not rename existing public APIs just to
shorten their names; preserve useful distinctions and compatibility. Prefer sensible namespace
placement and local qualified names to repeated `_root_` qualifiers when possible.

Review wording together with the theorem: identify the quantified prover, what is random, the
winning event, which intermediate inputs need a bound, and whether effects may be reordered.
Plain language must preserve these conditions.

## Sources and their morphisms

`SourceCtx Query Env` is a reader-valued `OracleContext`. It specifies a response type for each
query and interprets each environment as a deterministic handler. Fixing an environment forgets
its representation and exposes its answers. Different environments may yield the same handler.

A `SourceHom S T` sends queries forward, pulls responses back through a polynomial lens, and pulls
environments back through `pullEnv : T.Env → S.Env` (schematically; the carriers are parameters).
Its commuting equation says that routing a query gives the same answer as interpreting it in the
pulled environment. `SourceEquiv` additionally provides inverse morphisms, including inverse
environment maps; equality of observable answers alone does not establish it.

| Operation | Queries | Responses | Environments |
| --- | --- | --- | --- |
| `S.sum T` | Either an `S` query or a `T` query | Response of the selected source | A pair |
| `S.tensor T` | A pair of queries | A pair of responses | A pair |
| `SourceCtx.sigma S` | An index and a query of that component | Response of that component | A dependent family |

`sum` is signature addition. `tensor` uses `PFunctor.tensor`: the polynomial tensor, whose response
directions form a product. It differs from the categorical product of polynomials, whose response
directions form a sum. `sigma` is indexed signature addition. These operations describe query
interfaces, without imposing disjointness of oracle names or a scheduling interpretation.

`SourceHom.sigmaMap` maps indexed sources componentwise; `sigmaInj` includes one component.
`SourceHom.congrFamily` retains its name because it transports within a family along an equality
of indices. For morphisms, `g.comp f` means first `f`, then `g`.

## Names, models, and views

`OracleModel` interprets a family indexed by stable names. It assigns source interpretations,
admissible `Realization` types, owner and origin metadata, and a language of `PropertySymbol`s.
`satisfies` interprets each property symbol as a predicate on realizations. `promised` selects the
symbols whose predicates hold for every admissible realization, as certified by
`satisfies_promises`. A `Guarantee` is a selected symbol together with evidence that it is promised.
These are ideal promises; cryptographic enforcement remains a separate compilation obligation.

`NamedContext` represents a subcontext through `name : Index ↪ Id`. It names distinct entries;
it neither stores their realizations nor allocates them. A `NamedContext.Inclusion S T` preserves
each name. Injectivity of the naming maps makes such an inclusion unique when it exists, even
though the two contexts may use different index types.

`NamedContext.View S` is an arbitrary indexed family of references into `S`, given by `toIndex`.
A view may omit entries or reference an entry repeatedly. Its interpreted source uses the original
context's realization family, so aliases observe the same realization. `share` combines views of
one context. `disjointUnion` combines contexts, or views over contexts, only with evidence that the
underlying names do not overlap. `disjointUnionSourceEquiv` relates this construction to `sum` of
the interpreted sources.

## Virtual interfaces and substitution

`OracleBundle.ofIndexed A O` bundles an indexed family of realization types with an interface at
each index. Its `answer` interprets the bundle's `Data` as answers, and `OracleBundle.Behavior`
admits all deterministic handlers, including ones no data represents. Neither injectivity nor
surjectivity of the interpretation is assumed. `OracleMap.reindex` copies interface types and
allows independently supplied values at repeated indices. It does not create a shared-realization
view.

`VirtualOracle srcSpec Out` supplies a program over `srcSpec` for every output query. Its `eval`
returns output behavior, without constructing output realizations. `substSource` replaces each
source query with a program over another signature. `mapSource` specializes this to a coherent
`SourceHom`; `sumWeaken` includes the source signature in a larger sum. `a.subst b` substitutes
`a`'s programs into the downstream oracle `b`; `substWithSuffix` also retains a separate suffix
signature for downstream queries. These operations use VCVio's existing interpreter.

`SemEquiv` compares answers under every deterministic source handler. It does not assert equal
query traces, equal cost, or equivalence under stateful handlers. In particular, an unused repeated
query can change a trace without changing deterministic answers. This semantic relation is the
one used for the exported identity and associativity laws.

## Claims and relations

`ClaimWith` pairs a public statement with an explicit representation of its oracle component.
`OpenClaim` carries query programs awaiting a handler; `ClosedClaim` carries observable behavior;
`ConcreteClaim` carries realizations interpreted by the declared interfaces. Closing an open claim
uses `closeWith`; interpreting a concrete claim uses `toClosed`. Neither operation checks relation
membership or proves that its inputs came from a protocol execution.

`ConcreteClaim.closesTo` says exactly that `toClosed` equals the specified closed claim. Hidden
representation tags and different programs can disappear under interpretation. In particular,
concrete realizations need not be honest, and an open claim need not be accepted.

A relation between statements of type `S` and witnesses of type `W` is a set `Set (S × W)`.
Its language `R.language` (`Set.language`) existentially quantifies the witness. A relation whose
witness type varies with the statement takes the tagged witness type `(s : S) × W s` and requires
the tag to equal the statement. A family of relations indexed by a public context is a function
`(ctx : Ctx) → Set (T ctx × W ctx)`.

## Verifier strategies and fragments

`Verifier.Fragment` is the existing restricted strategy type with a chosen family of leaf values.
Queries still run at the protocol nodes, using their declared access. Returning a leaf value does
not execute a terminal action. `Verifier.Strategy` is the completed-protocol specialization whose
leaf value is the final query program; `executeStrategies` runs that program once.

Both forms use the same recursive interpreter, `toCounterpartWith`. `toCounterpartValue` returns
a fragment's value directly; `toCounterpart` leaves the translated final query program for the
executor to run. The interpreter receives concrete messages and maintains the handler. Verifier
authoring receives only the declared query interface.

`Verifier.appendFragment` joins a value-returning prefix to a suffix selected by a pure function of
the public prefix path and returned value. The path determines the suffix tree, roles, and oracle
interfaces; the value selects its strategy within that tree. `Verifier.append` specializes the
suffix to a completed verifier. Neither operation executes a pending action at the join.

## Execution data and closing

`CoreRun` stores a concrete path, initial behavior, private output, and the terminal open claim.
`executeCore` packages these from the existing executor. The public carrier also admits algebraic
normal forms; an executor equation, interpreted support, or a runtime generation witness supplies
provenance when a theorem needs it. Constructor visibility is an API discipline, not that witness.

`TerminalClaim` is the optional-claim convention at a completed branch: `some` carries a claim and
`none` denotes verifier rejection. It does not represent failure of the ambient computation to
return. `CoreRun.closed` interprets only with its stored input behavior and path messages, accepting
no separate handler. `closed_eq_concrete_iff` characterizes agreement with a concrete claim by
statement and observable-answer equality, without asserting honesty or relation membership.

## Ordered execution interfaces

`ExecutionInterface` names a stage boundary by its public statement type, exported oracle
`Index` and `Realization` types, `oracles`, and separate private state. A `ClosedStage` selects its
protocol and reduction from the current public statement, derives its witness from the private
state, and computes the next private state from the actual execution path and accepted output.
`OrderedExecution` runs these stages in order and stops on rejection.

The invariant theorems require preservation at every stage. Their probabilistic forms require
almost-sure acceptance and invariant preservation; the measure bridge additionally assumes
discrete measurable spaces on the stage states and `OracleSpec.AnswerMeasure` answer measures,
whose answers carry the discrete σ-algebra and need no measurable-space assumption. These
interfaces and theorems do not by themselves assert execution provenance,
noninterference of values captured when constructing a stage, or a security composition theorem.

`TypeTree.sourceAfter` is one source context for the final accumulated access signature. Its
environment contains the initial handler and the messages along that branch. It does not choose
messages for unvisited branches or assert that arbitrary structural paths are inhabited.

## Sumcheck oracle roles

This section and the next two describe the deleted Sumcheck interaction layer. The Sumcheck core
that replaced it was removed in turn; the Sumcheck in
`ArkLib/ProofSystem/Sumcheck/` is now the interaction-layer Sumcheck.

The single-round verifier checks the sent polynomial and evaluates it for the next target. Its
`outputOracle` instead retains the input oracle. This distinction allows a dishonest message to
pass the local sum check while the closed output relation fails; it is essential for soundness.
`degreeModel` interprets the degree guarantee already carried by the refined message type, and
`honestClaim` gives the corresponding concrete claim. `projectionOracle` answers univariate round
queries by the existing multivariate projection program.

`honestRun` is an algebraic normal form; `executeCore_honest` proves the actual executor returns it
under the input sum premise. Sampled perfect completeness additionally requires a lossless
challenge program. These completeness theorems do not establish adversarial soundness.

In the one-round soundness API, `committedRun` is the normal form for a message fixed before the
challenge. `executeCommitted_eq` relates it to actual execution. Here commitment means choosing
the message first, not using a cryptographic commitment scheme. `executeCommitted_soundness`
bounds accepted true outputs for a false input sum under a fresh uniform finite-field challenge;
`executeRandomCommitment_soundness` also permits randomized, possibly failing message selection
before that challenge. Neither theorem states multi-round or knowledge soundness.

`legacy_input_iff` and `legacy_output_iff` give both directions of relation correspondence for
arbitrary concrete claims. `legacy_verifier_correspondence` identifies single-round scalar outputs
for arbitrary sent polynomials and fixed challenges, including rejection: both verifiers take the
sent polynomial at the challenge as the next target and keep the input polynomial as the output
oracle. It does not relate the legacy-layer and interaction-layer security games.

The legacy round-by-round knowledge-soundness statements in `Sumcheck/Spec/` require
`[IsDomain R]` on top of `[Fintype R]`; without it the error `deg / |R|` fails over rings with zero
divisors. A finite commutative semiring with `IsDomain` is a finite field or the Boolean semiring,
and two degree-`deg` polynomials that differ somewhere agree on at most `deg` points in both cases.
Verifier execution and completeness keep the commutative-semiring generality.

## Consecutive multivariate rounds

`Spec.polynomialFamily` declares the persistent multivariate evaluation interface.
Its `outputOracle` retains the supplied input behavior, while each round's newly sent univariate
polynomial supplies the sum check and next target. The two-round executor passes the first actual
closed claim to the second and skips the second after rejection. Sampled equations preserve the
first-then-second challenge order. Completeness transports the multivariate relation through both
rounds; it does not compose the one-round soundness error.

## Arbitrary multivariate rounds

`MultivariateRound.roundStages` packages any finite interval of multivariate Sumcheck rounds as an
`OrderedExecution`. Each challenge program receives the current public round statement; the
accepted closed claim, including its oracle behavior, becomes the next stage's input. Rejection
stops later challenge programs. `executeRoundsSampled` removes only the unit private state from the
ordered executor's result.

The honest-execution theorem transports one fixed polynomial relation through every selected
round. Its evaluation corollary additionally requires the interval to finish all variables. The
perfect-completeness theorem permits history-dependent challenge programs but assumes zero failure
probability for every round and public history; the measure and uniform theorems specialize that
assumption. These results do not establish arbitrary-round soundness, extraction, transcript
privacy, or independence for the general sampled challenges.
## Source logs and persistent world execution

`LoggedResult.sourceLog` and `LoggedRun.sourceLog` record answered source/access queries in order.
`Verifier.loggedLiftAccessImpl` lifts access interpretation and appends an entry after a source
query returns. Ambient queries remain in the open program and do not become source-log entries.
Earlier local source queries are routed into the final access signature; duplicates remain present.
The source log records verifier execution, not subsequent mathematical closing queries.

`executeLogged` pairs that log with the actual core result. Its erasure theorem is equality of open
programs, preserving order without assuming a commutative world. `executeWithRuntime` initializes
one persistent world and returns the logged run, final world state, and world-interface query log.
The source log and world log observe different interfaces. Neither a returned record nor a log
alone establishes generation; support or the runtime's `GeneratedBy` relation supplies provenance.

## Returned outcomes and missing mass

`Terminal Claim Fault` is the sum of acceptance carrying a claim, ordinary rejection, and an
explicit returned fault. Its `map` transforms accepted claims; `bind` continues only after
acceptance. The name refers to a returned protocol outcome, not a categorical terminal object.
`TerminalOutcome` specializes this sum to path-indexed open claims, while the earlier
`TerminalClaim` alias retains its separate optional-claim convention.

`TerminalRun.closed` interprets accepted claims using the recorded path and input behavior while
preserving rejection and the exact fault. `Terminal.ofOption` maps an absent optional claim to
rejection. In contrast, `decodeRuntime` assigns an absent runtime result a caller-selected fault.
These two meanings of absence are deliberately different.

`Terminal.observe` completes the successful-output measure and applies that explicit decoder.
Acceptance and rejection keep their original mass. The chosen fault receives its returned mass
plus missing execution mass, which may represent failure or nontermination. This is a measure
construction, not an executable recovery procedure or a fault-budget theorem.

## Concrete prefixes and available contexts

`ExecutionPrefix` pairs a structural cursor with exactly the concrete oracle messages already
sent. It is a concrete partial traversal carrying the same data as an `ExecutionPath` up to its cursor;
it need not admit a completion and does not prove support under a strategy. Its `Extends` witness retains public choices and hidden messages;
forgetting to `Cursor.Extends` retains only structural agreement.

`availableContext` names input oracles and oracle-send occurrences crossed before the cursor.
It does not allocate realizations. `contextInclusion` preserves those names under structural
extension, and `available_length_le` bounds an available occurrence by the stopping position.
Availability alone carries no strategy, probability, cryptographic promise, or runtime witness.

Prefix `comp` follows PolyFun cursor composition: first the left prefix, then its continuation.
It preserves concrete message order, and `plug` completes the prefix with a residual execution path.
These operations neither reorder effects nor select messages for unvisited branches.


## Phases, closing, and query profiles

`WorldSegments` partitions the ordered world-interface log by actual local actions.
`WorldPhase` labels each region with its party and concrete execution-prefix boundary, from
which `availableContext` derives the names available there. `contextInclusion` preserves these
names at the final boundary. Setup is a separate initial phase; repeated queries remain present.

`PhasedRun` retains the same execution's input behavior, concrete path, participant outputs,
source log, and world segments. Its optional `closed` and explicit-outcome `terminalClosed`
interpret accepted claims with that stored behavior and path. Rejection and exact returned faults
are preserved. The branch-indexed `closedResult` and `terminalClosedResult` expose this output
without losing its dependent branch type. Their executor equations agree with `executeCore`
and `executeTerminal` as open computations; they do not replay the verifier or substitute an
unrelated handler. Runtime execution additionally returns the persistent world's final state.

`queryProfile` counts world-interface queries under one supplied classification, and
`queryProfiles_sum` proves that the phase counts add to the whole log's count. The classifier is
not yet linked to `availableContext`; these equations establish neither permitted access nor a
cost bound. Handler-internal work is outside this surface log. Runtime `GeneratedBy` or support
hypotheses remain necessary when a theorem asserts that a record came from execution.

## Oracle protocols as plain protocols

`OracleProtocolSpec.toPlain` sends each oracle message as a public message of the same type whose
value does not select the rest of the protocol. `toPlainTranscript` and `ofPlainTranscript` are
the two directions of `transcriptEquiv`. `focalToPlain` and `focalOfPlain` translate prover
strategies, and `classicalProverToPlain` and `classicalProverOfPlain` translate classical provers
over `unifSpec`. `OracleVerifier.toPlain` is the plain verifier over the empty ambient spec `[]ₒ`
that makes the oracle verifier's decision on a statement paired with its input oracle data;
`decisionOn` is that decision on one full transcript. A challenge node is a receiver position of
the protocol tree, identified by the branches that lead to it
([Round-by-round security names](#round-by-round-security-names)). `ChallengeNode.erase` and
`eraseNode` give the node of the oracle protocol that a plain node comes from: they forget the
values of earlier oracle messages. `plainDraw`, `plainDrawImpl`, and `routeChallenges` draw or
route a plain challenge at its erased node. `prefixToPlain` and `prefixOfPlain` match oracle
and plain prefixes. `sampleAt_prefixToPlain` identifies the draws at matching challenge nodes.
`OracleProtocolSpec.ofPlainOutcome` reads a plain outcome as an oracle outcome, and
`Extractor.OutputDecoder.toPlain` and `Extractor.OracleStraightLine.toPlain` read an oracle
decoder or extractor on plain transcripts. Non-adaptive soundness, non-adaptive knowledge
soundness, and the round-by-round notions of an oracle verifier are defined through
`OracleVerifier.toPlain`. `OracleVerifier.validAcceptance` reads `V.decisionOn` directly as a value
(`validAcceptance_iff_verifyWith`), and `toPlain_validAcceptance_iff` equates it to
`Verifier.validAcceptanceWithImpl` for `V.toPlain` over the empty oracle specification with
a nonempty state type. Lemmas that state the oracle notions directly end in
`_iff` (`nonAdaptiveSoundness_iff`, `rbrSoundnessUsing_iff`,
`nonAdaptiveKnowledgeSoundness_iff`).
Lemmas that compare the conditions on the two protocols end in `_toPlain_iff`
(`OracleProtocolSpec.rbrSoundnessUsing_toPlain_iff`).
[Implementation notes, entries 28 and 29](../design/interaction-rebuild/IMPLEMENTATION-NOTES.md#28-oracle-security-through-toplain)
list the definitions and `_iff` lemmas.

## Adaptive and non-adaptive security names

An unqualified soundness or knowledge-soundness name is the adaptive notion: the prover chooses the
statement during its run. The two notions bound different bad events. Soundness bounds the
probability that the chosen statement is outside the input language and the verifier accepts with
an output in the output language. Knowledge soundness bounds, for the given class of adaptive
provers, the probability that the verifier accepts, the decoded output pair is in the output
relation, and the extractor finds no witness for the chosen statement in the input relation. This
event can occur on a true statement as well. A notion that fixes the statement before the prover
runs carries the prefix `nonAdaptive`, which draws attention to the restriction. Adversary models
and extraction interfaces always carry a qualifier.

| Kind | Adaptive | Non-adaptive |
| --- | --- | --- |
| Adversary model | `Verifier.adaptiveModel`, `adaptiveModelOn` | `Verifier.nonAdaptiveModel`, `OracleVerifier.nonAdaptiveModel` |
| Extraction interface | `Verifier.adaptiveStraightLine`, `adaptiveStraightLineOn` | `nonAdaptiveStraightLine`, `nonAdaptiveTranscriptOnly`, `OracleVerifier.nonAdaptiveStraightLine` |
| Soundness | `Verifier.soundness` | `Verifier.nonAdaptiveSoundness`, `nonAdaptiveSoundnessWithRun`, `nonAdaptiveSoundnessWithHandler`, `OracleVerifier.nonAdaptiveSoundness` |
| Knowledge soundness | `Verifier.knowledgeSoundness` | `Verifier.nonAdaptiveKnowledgeSoundness`, `OracleVerifier.nonAdaptiveKnowledgeSoundness` |

- **The caller can supply an extractor.** The adaptive form is
  `Verifier.knowledgeSoundnessWithExtractor`. Both `Verifier` and `OracleVerifier` offer
  `nonAdaptiveKnowledgeSoundnessWithExtractor` for a fixed statement and
  `nonAdaptiveKnowledgeSoundnessWithResources` for a measured extractor.
- **A theorem name follows its statement.** A theorem that states or assumes a non-adaptive notion
  carries `nonAdaptive` in its name, as in `Fri.fri_nonAdaptiveSoundness`,
  `Verifier.nonAdaptiveSoundness_of_rbrSoundnessUsing` and
  `Verifier.append_nonAdaptiveSoundness_of_standalone`. An equivalence between an adaptive and a
  non-adaptive statement names both sides, as in
  `Verifier.knowledgeSoundness_ofProverStrategy_iff_nonAdaptiveKnowledgeSoundness`.
- **Adaptive implies non-adaptive, under sufficient conditions.** Both implications keep the
  error `ε`, and their non-adaptive side pairs the world oracle with fresh uniform challenges.
  `Verifier.nonAdaptiveSoundness_of_soundness` and
  `Verifier.nonAdaptiveKnowledgeSoundness_of_knowledgeSoundness` use the same ambient oracle
  specification on both sides. The knowledge implication assumes security against every
  adaptive prover and a decoder that does not depend on the statement.
  Security against a smaller class of provers also suffices.
  `Verifier.knowledgeSoundness_ofProverStrategy_iff_nonAdaptiveKnowledgeSoundness` gives the
  non-adaptive knowledge notion from the adaptive one for tagged pure choosers, and
  `Verifier.soundness_adaptiveModelOn_ofProverStrategy_iff_nonAdaptiveModel` does the same for
  soundness at a fixed prover output type. ArkLib proves no implication from a non-adaptive
  notion to an adaptive one for the full class of adaptive provers.
- **The textbook definition is non-adaptive.** Chiesa–Yogev Definition 13.1.2 fixes the statement
  before the prover runs, so it corresponds to `Verifier.nonAdaptiveSoundness`.
- **Oracle verifiers have no adaptive notions yet.** ArkLib has no adaptive model for oracle
  verifiers, so `OracleVerifier.soundness` and `OracleVerifier.knowledgeSoundness` are not defined.
- **Names outside this rule.** `NARG.Verifier.soundness` and `NARG.Verifier.knowledgeSoundness` are
  adaptive and keep their names. The legacy layer under `ArkLib/OracleReduction/` keeps its own
  `Verifier.soundness`. Completeness and the round-by-round notions keep their names.
  `classicalProverToPlain` and `classicalProverOfPlain` translate provers with private coins over
  `unifSpec`. Their prefix does not refer to the non-adaptive model.

## Security-notion suffixes

A suffix on a security notion names the component that the caller supplies. Each suffix has one
meaning.

| Suffix | The caller supplies | Examples |
| --- | --- | --- |
| None | Uniform challenges by default | `Reduction.completeness`, `OracleReduction.completeness` |
| `Using` | A draw for each challenge node | `OracleVerifier.nonAdaptiveSoundnessUsing` |
| `WithOracle` | A stateful oracle for the experiment | `Reduction.completenessWithOracle` |
| `WithImpl` | An ambient query implementation | `Verifier.validAcceptanceWithImpl` |
| `WithExtractor` | A named extractor | `Verifier.nonAdaptiveKnowledgeSoundnessWithExtractor`, `Verifier.srKnowledgeSoundnessWithExtractor`, `NARG.Verifier.knowledgeSoundnessWithExtractor` |
| `WithResources` | A named extractor, the measured program that it runs and a cost budget | `Verifier.nonAdaptiveKnowledgeSoundnessWithResources`, `Verifier.srKnowledgeSoundnessWithResources` |
| `WithSimulator` | A named simulator | `Reduction.hvzkWithSimulator`, `NARG.zeroKnowledgeWithSimulator` |
| `WithHandler` | A handler for ambient and challenge queries during the full interaction | `Verifier.nonAdaptiveSoundnessWithHandler` |
| `WithHandler` | A handler that answers only ambient queries when the verifier checks a completed transcript | `Verifier.validAcceptanceWithHandler` |
| `WithRun` | A map that runs the verifier's computation in a monad with a probability semantics | `Verifier.nonAdaptiveSoundnessWithRun`, `Verifier.validAcceptanceWithRun` |

### Choosing challenges for plain reductions and verifiers

A plain reduction or verifier takes `world : StatefulOracle unifSpec ambient` for ambient
queries. The verifier must use the same specification `ambient`. If it uses a smaller
specification, lift it first, as in `(V.liftWorld embedding).soundness world L M ε`.
The execution and extraction interfaces also support explicit embeddings.

Completeness, non-adaptive security and round-by-round security use
`challengeQueryImpl plainRoles protocol` for fresh uniform challenges by default. Append
`Using` to the full name to supply a draw after `world`. For completeness and non-adaptive
security, the resulting experiment runs over `world.prod (.ofStateless draw)`. To share state
between ambient and challenge queries, use `WithOracle` with a single stateful oracle on
`ambient + challengeSpec plainRoles protocol`. Only the default forms need a
`SampleableType` instance at every challenge node.

```lean
R.completeness world I O ε
V.nonAdaptiveSoundness world L M ε
V.nonAdaptiveSoundnessUsing world draw L M ε
V.nonAdaptiveSoundnessWithOracle oracle L M ε
V.nonAdaptiveKnowledgeSoundnessWithResourcesUsing world draw I O D E ε program budget
V.rbrSoundnessUsing world draw L M err
```

Round-by-round notions require `[Nonempty world.State]`. The transcript fixes the challenges
at a leaf. There, `V.validAcceptance world stmt tr M` means that from some state in
`world.State`, the verifier accepts an output in `M` with positive probability. The state
need not occur under `world.init`. The underlying predicate
`V.validAcceptanceWithImpl impl stmt tr M` takes a handler without requiring an initializer.
Use it with `impl := world.impl` for `Verifier.validAcceptance_iff_support` and
`Verifier.validAcceptance_iff_validAcceptanceWithRun`.

Adaptive security, state restoration and honest-verifier zero knowledge use uniform challenges.
In `V.knowledgeSoundness world I O prover D ε`, the prover family follows the two relations.
State restoration takes the query-counting predicate immediately after the world, as in
`V.srSoundness world counts L M Q ε`. The game caches challenges by statement and node.
For honest-verifier zero knowledge, use `R.hvzk world I error` or supply a simulator in
`R.hvzkWithSimulator world I simulator error`.

### Choosing challenges for oracle reductions and verifiers

`OracleReduction.completeness` and the non-adaptive and round-by-round notions on
`OracleVerifier` draw fresh uniform challenges by default. The sampler is
`challengeQueryImpl oracleRoles protocol`. Only the default forms require a `SampleableType`
instance for every challenge node.

Append `Using` to the full name to pass a draw immediately after the reduction or verifier.
For completeness and non-adaptive security, append `WithOracle` to pass a stateful oracle in
the same position. For example, the following soundness statements use input language `L`,
output language `M` and error `ε`.

```lean
V.nonAdaptiveSoundness L M ε
V.nonAdaptiveSoundnessUsing draw L M ε
V.nonAdaptiveSoundnessWithOracle oracle L M ε
```

Round-by-round soundness takes a node error function `err`, as in
`V.rbrSoundnessUsing draw L M err`. The fixed and measured extractor forms follow the same
argument order. For example, `V.nonAdaptiveKnowledgeSoundnessWithResourcesUsing draw I O D E ε
program budget` takes the decoder `D` and extractor `E` after both relations `I` and `O` and before
the error `ε`. The projection, monotonicity and cost lemmas in
`OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources` and
`Verifier.nonAdaptiveKnowledgeSoundnessWithResources` apply to all three challenge sources. Use
the qualified theorem name for `mono` or `mapCost` when Lean cannot resolve field notation.

Operations such as `completeWith`, `verifyWith`, `runWithCoins` and `extractWith` are outside
the naming rule for security notions.

## Round-by-round security names

A **challenge node** is a receiver position of the protocol tree, identified by its branch path:
the branches that the earlier moves select. `ChallengeNode roles protocol` is the type of
challenge nodes. For `plainRoles` and `oracleRoles`, only a public prover message selects a
branch, so a challenge node is its round together with the earlier public prover messages, and
earlier challenge values and oracle messages do not select it. Under another role assignment a
receiver move may also select a branch, and the path then records the branch that the challenge
selects, which may depend on only part of the challenge. In prose, write
"challenge node", not "round", since two branches can reach the same round at different nodes.

The suffix distinguishes a supplied node draw from the uniform draw.

| Form | Challenge draw | Error | Definitions |
| --- | --- | --- | --- |
| Headline, no suffix | Uniform: `challengeQueryImpl`, from `SampleableType` instances | One error per challenge node | `rbrSoundness`, `rbrKnowledgeSoundness` |
| `Using` | Any draw `QueryImpl (challengeSpec roles protocol) ProbComp`, one per challenge node | One error per challenge node | `rbrSoundnessUsing`, `rbrKnowledgeSoundnessUsing` |

Each form exists in the `Interactive`, `Verifier` and `OracleVerifier` namespaces. The headline
is the form to compare with the literature, which also draws fresh uniform challenges.
`rbrKnowledgeSoundness` is a variant of BCFW25 Definition 4.2: the module docstring of
`RoundByRound/KnowledgeSoundness.lean` maps the paper's conditions to the Lean fields and lists
every difference under "Differences from the papers". Canetti et al. 2019 Definition 5.3 and
Chiesa–Yogev Definition 31.1.2 define round-by-round soundness, the analogue without witnesses,
which `rbrSoundness` states with errors indexed by challenge nodes. `rbrSoundness_iff_using` and
`rbrKnowledgeSoundness_iff_using` unfold a headline to its `Using` form with the draw
`challengeQueryImpl`. For a script of the `protocol` notation, the
instance `Choreo.HasUniformChallenges.sampleableOracle` supplies the `SampleableType` instances,
and `Choreo.rbrSoundness_iff_uniformDraw` and `Choreo.rbrKnowledgeSoundness_iff_uniformDraw`
state the headline with the uniform sampler `⟨uniformDraw p⟩`.

- **A theorem name follows its statement.** A theorem about the uniform draw takes the plain
  name. A theorem about a supplied node draw takes `Using`. For example,
  `Choreo.rbrSoundnessUsing_bind` composes arbitrary node draws, and
  `Choreo.rbrSoundness_repeatUp` composes uniform samplers.
  `rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded` characterizes knowledge soundness
  for a supplied draw. Implications with a supplied draw also take `Using`, as in
  `OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundnessUsing`.
- **`_uniform` on an implication bounds the errors.** A theorem such as
  `Verifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_uniform` assumes that every node error is at most one
  bound `e` and concludes with error `k • e`. The suffix says nothing about the draw. The Choreo
  implications `Choreo.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness` and
  `Choreo.nonAdaptiveKnowledgeSoundnessWithResources_of_locallyBounded` give the same `k • e` bound
  for the uniform draw, without the suffix.
- **Knowledge state functions.** `KnowledgeStateFunction.BoundedAt` bounds the probability of a
  bad challenge for one statement. `LocallyBounded` requires this for every statement. Both
  take a draw and an error per challenge node.
- **Proof systems state the headline.** The headline security theorem of a proof system states
  `rbrSoundness` or `rbrKnowledgeSoundness` when its challenges are uniform. If a proof draws them
  with a hand-written sampler, it proves that the sampler is the uniform one, as
  `Sumcheck.uniformDraw_roundProtocolSpec` does, or moves the statement with
  `Interactive.rbrKnowledgeSoundnessUsing_of_prEvent_eq`. Internal lemmas may keep the `Using`
  form.

The legacy layer under `ArkLib/OracleReduction/` keeps its own `Verifier.rbrSoundness` and
`Verifier.rbrKnowledgeSoundness`, which index the error by round.

## Other interaction names

`RoleDecoration.toExplicitRoles` fills the implicit sender role at oracle nodes while retaining
the oracle tree. `toTypeTreeRoles` also projects to the ordinary type tree. The distinction is
between explicit role information and a change of tree representation.

`Verifier.liftAccessImpl` lifts pure access answers into the verifier's computation monad and
combines them with ambient queries. The plain reduction API uses `Tree` for its type-tree
parameter and `r₁.then r₂` for sequential composition. `Reduction.execute_then` describes execution
in that order. Node contexts such as `RoleContext` retain their names: these are indexed
assignments over nodes, following PolyFun's context convention.

## Migrating callers

Update source operations before replacing other identifiers. The old `tensor` and new `tensor`
have different query types, so a compatibility alias cannot preserve both meanings. Replace old
`tensor` uses by `sum` first, then old `parallel` uses by `tensor`. Keep upstream `PFunctor.tensor`
unchanged. For named contexts and their views, replace old `tensor` uses by `disjointUnion`.

| Previous API | Current API |
| --- | --- |
| `SourceCtx.tensor`, `tensor_handler_inl/inr` | `SourceCtx.sum`, `sum_handler_inl/inr` |
| `SourceCtx.parallel`, `parallel_handler` | `SourceCtx.tensor`, `tensor_handler` |
| `SourceCtx.family`, `family_handler` | `SourceCtx.sigma`, `sigma_handler` |
| `SourceHom.familyMap`, `inFamily` | `SourceHom.sigmaMap`, `sigmaInj` |
| `SourceHom.onEnv` | `SourceHom.pullEnv` |
| `ResourceCatalog` | `OracleModel` |
| Catalog `Object`, `Descriptor` parameters | Model `Realization`, `PropertySymbol` parameters |
| Catalog `meaning`, `required`, `valid` | Model `satisfies`, `promised`, `satisfies_promises` |
| `ResourceCatalog.realizes` | `OracleModel.satisfies_guarantee` |
| `ResourceSchema` | `NamedContext` |
| `SchemaHom` | `NamedContext.Inclusion` |
| `ResourceView` | `NamedContext.View` |
| Context `Slot`, view `Handle` | `Index` |
| Context/view `key`, inclusion `key_eq` | `name`, `name_eq` |
| View `resolve` | `toIndex` |
| Context/view `tensor` | `disjointUnion` |
| `tensorSourceEquiv` | `disjointUnionSourceEquiv` |
| `RoleDecoration.toRuntimeRoles` | `RoleDecoration.toExplicitRoles` |
| `Verifier.readImpl` | `Verifier.liftAccessImpl` |
| `Interactive.Reduction.comp`, `execute_comp` | `Interactive.Reduction.then`, `execute_then` |
| `OracleFamily.ι`, `Obj`, `oracle` | `Index`, `Realization`, `interface` |
| `OracleFamily.answerData`, `asSource` | `behaviorOfRealizations`, `asBehaviorSource` |
| `VirtualOracle.mapSource` (program argument) | `VirtualOracle.substSource` |
| `VirtualOracle.rebase` (`SourceHom` argument) | `VirtualOracle.mapSource` |
| `VirtualOracle.tensorWeaken`, `substWith` | `sumWeaken`, `substWithSuffix` |
| `OracleClaim`, `DataClaim` | `OpenClaim`, `ConcreteClaim` |
| `TypeTree.sourcesAfter`, `sourcesAfter_handler` | `sourceAfter`, `sourceAfter_handler` |
| `CoreRun.closed_eq_data_iff` | `CoreRun.closed_eq_concrete_iff` |
| Single-round `degreeCatalog`, `honestData` | `degreeModel`, `honestClaim` |
| Single-round `outputView`, `projectionView` | `outputOracle`, `projectionOracle` |
| Multivariate-round `family`, `outputView` | `polynomialFamily`, `outputOracle` |
| `executeSampled_measure_complete` | `executeSampled_measureCompleteness` |
| `executeRoundsSampled_perfect_completeness` | `executeRoundsSampled_perfectCompleteness` |
| `executeRoundsSampled_measure_complete` | `executeRoundsSampled_measureCompleteness` |
| `executeRounds_uniform_measure_complete` | `executeRounds_uniform_measureCompleteness` |
| Soundness `*_measure_soundness` | `*_measureSoundness` |
| `TypeTree.FullPrefix` | `TypeTree.ExecutionPrefix` |
| Prefix `resources`, `resourceInclusion` | `availableContext`, `contextInclusion` |
| Prefix `no_future` | `available_length_le` |
| Phase `profile`, `profile_sum` | `queryProfile`, `queryProfile_sum` |
| `PhasedRun.profiles_sum` | `PhasedRun.queryProfiles_sum` |
| Logged `deltaTrace` | `sourceLog` |
| `Verifier.loggedReadImpl`, `loggedReadImpl_erase` | `loggedLiftAccessImpl`, `loggedLiftAccessImpl_erase` |
| `ProverOutputRealizes`, `proverOutputRealizes_iff` | `ConcreteClaim.closesTo`, `closesTo_iff` |
| `ClaimSchema`, `ClaimSchema.oracle` | Removed; a relation takes a statement type |
| `Problem`, `StatementProblem` | `Set (S × W)` |
| `PathProblem s T` | `(path : Path s) → Set (T path × W path)` |
| `Problem.toPathProblem` | Removed; pass the plain relation to verifier security, or `fun _ => R` where a caller still needs a constant family |
| Promise-free subtype `Relation`, `Relation.ofPredicate` | `Set (S × W)` |
| Claim `rebase`, `closeWith_rebase` | `mapSource`, `closeWith_mapSource` |
| Claim `substWith`, `closeWith_substWith` | `substWithSuffix`, `closeWith_substWithSuffix` |
| `ExecutionInterface.Idx`, `ExecutionInterface.Obj` | `ExecutionInterface.Index`, `ExecutionInterface.Realization` |
| `ExecutionInterface.Out` | `ExecutionInterface.oracles` |
| Unfolding `OracleVerifier.validAcceptance` | `OracleVerifier.validAcceptance_iff_verify` |
| Unfolding `nonAdaptiveSoundnessWithOracle` | `nonAdaptiveSoundness_iff_nonAdaptiveModel` |
| Unfolding `OracleVerifier.rbrSoundnessUsing` | `OracleVerifier.rbrSoundnessUsing_iff` |
| Unfolding `OracleVerifier.rbrKnowledgeSoundnessUsing` | `OracleVerifier.rbrKnowledgeSoundnessUsing_iff` |
| `rbrSoundness` with a draw argument | `rbrSoundnessUsing`; `rbrSoundness` with no draw is now uniform |
| `rbrKnowledgeSoundnessOfNodes` | `rbrKnowledgeSoundnessUsing` |
| `KnowledgeStateFunction.BoundedAtOfNodes`, `LocallyBoundedOfNodes` | `BoundedAt`, `LocallyBounded` |
| Choreo combinators `rbrSoundness_bind`, `rbrSoundness_repeatUp`, and their knowledge forms | `rbrSoundnessUsing_bind`, `rbrSoundnessUsing_repeatUp`, and so on |
| Choreo combinators `rbrSoundness_repeatUp_uniform`, and the other `_uniform` combinators | `rbrSoundness_repeatUp`, and so on |
| Unfolding `nonAdaptiveKnowledgeSoundnessWithOracle` | `nonAdaptiveKnowledgeSoundness_iff` |
| Unfolding the stateful named-extractor form | `nonAdaptiveKnowledgeSoundnessWithExtractor_iff` |
| Fixed-statement models and interfaces with `classical` | Use the prefix `nonAdaptive` |
| Knowledge notions with `classical` | Use `nonAdaptive` and match the challenge source below |
| Theorems about the `classical` resource notion | Theorems in `nonAdaptiveKnowledgeSoundnessWithResources` for both verifier types |
| `Verifier.soundness` (statement fixed) | `nonAdaptiveSoundnessWithOracle` for any joint oracle |
| `Verifier.soundnessUsing` | `Verifier.nonAdaptiveSoundnessWithRun` |
| `Verifier.soundnessWith` | `Verifier.nonAdaptiveSoundnessWithHandler` |
| `OracleVerifier.soundness` (statement fixed) | `nonAdaptiveSoundnessWithOracle` for any oracle |
| `Verifier.adaptiveKnowledgeSoundness`, `adaptiveKnowledgeSoundnessWith` | `Verifier.knowledgeSoundness`, `knowledgeSoundnessWithExtractor` |
| Theorems about a fixed-statement notion, such as `fri_soundness` and `soundness_of_rbrSoundnessUsing` | `fri_nonAdaptiveSoundness`, `nonAdaptiveSoundness_of_rbrSoundnessUsing`, and so on |
| `Verifier.append_soundness_of_standalone`, `_of_evalDistEq`, `_of_pure`, `_of_stateless` | `Verifier.append_nonAdaptiveSoundness_of_standalone` and the same suffixes |
| `Legacy.knowledgeSoundnessWith_iff`, `knowledgeSoundness_iff`, and their `_of_legacy` forms | `Legacy.nonAdaptiveKnowledgeSoundnessWithExtractor_iff`, and so on |
| `Legacy.oracleKnowledgeSoundnessWith_iff`, `oracleKnowledgeSoundness_iff`, and their `_of_legacy` forms | `Legacy.oracleNonAdaptiveKnowledgeSoundnessWithExtractor_iff`, and so on |
| `Legacy.knowledgeSoundness_cast` | `Legacy.nonAdaptiveKnowledgeSoundness_cast` |
| `Verifier.soundness_adaptiveModelOn_ofProverStrategy_iff` | `Verifier.soundness_adaptiveModelOn_ofProverStrategy_iff_nonAdaptiveModel` |
| `Verifier.knowledgeSoundness_adaptiveStraightLineOn_ofProverStrategy_iff` | `Verifier.knowledgeSoundness_ofProverStrategy_iff_nonAdaptiveKnowledgeSoundness` |
| `Verifier.nonAdaptiveSoundnessWith`, `validAcceptanceWith` (a query handler) | `Verifier.nonAdaptiveSoundnessWithHandler`, `validAcceptanceWithHandler` |
| `Verifier.nonAdaptiveSoundnessUsing`, `validAcceptanceUsing` (a run map) | `Verifier.nonAdaptiveSoundnessWithRun`, `validAcceptanceWithRun` |
| Plain verifier with a named extractor | Add `WithExtractor` before any challenge suffix |
| `Reduction.hvzkWith`, `NARG.zeroKnowledgeWith`, and the theorems named after them | `Reduction.hvzkWithSimulator`, `NARG.zeroKnowledgeWithSimulator`, and so on |

**Oracle reductions and verifiers.** Start with `OracleReduction.completeness`,
`OracleVerifier.nonAdaptiveSoundness` for a fixed statement, or
`OracleVerifier.nonAdaptiveKnowledgeSoundness`. For a named extractor, replace
`nonAdaptiveKnowledgeSoundnessWith` with `nonAdaptiveKnowledgeSoundnessWithExtractor`. For a
measured program, use `nonAdaptiveKnowledgeSoundnessWithResources`. Then preserve the challenge
source when choosing the full name.

- For an arbitrary stateful oracle, append `WithOracle` and keep the oracle argument, as in
  `V.nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle oracle I O D E ε`.
- For `.ofStateless draw`, append `Using` and pass `draw` directly, as in
  `V.nonAdaptiveSoundnessUsing draw L M ε`.
- Drop the argument only for the uniform draw, as in `R.completeness I O ε`.

The following equivalences in `OracleVerifier` have the `WithOracle` form on the left.

- `nonAdaptiveSoundness_iff` and `nonAdaptiveSoundness_iff_nonAdaptiveModel` start with
  `nonAdaptiveSoundnessWithOracle`.
- `nonAdaptiveKnowledgeSoundness_iff` starts with `nonAdaptiveKnowledgeSoundnessWithOracle`.
- `nonAdaptiveKnowledgeSoundnessWithExtractor_iff` starts with
  `nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle`.

**Plain reductions and verifiers.** For completeness and fixed-statement security, preserve
the challenge source. Start with `Reduction.completeness`, `Verifier.nonAdaptiveSoundness` or
`Verifier.nonAdaptiveKnowledgeSoundness`. For a named extractor, replace
`nonAdaptiveKnowledgeSoundnessWith` with `nonAdaptiveKnowledgeSoundnessWithExtractor`.
For a measured extractor, use `nonAdaptiveKnowledgeSoundnessWithResources`. Then choose the
full name and arguments for the experiment.

- For an arbitrary joint oracle on `ambient + challengeSpec plainRoles protocol`, append
  `WithOracle` and pass the oracle intact, as in `V.nonAdaptiveSoundnessWithOracle oracle L M ε`.
- For `world.prod (.ofStateless draw)`, append `Using` and pass `world draw`, as in
  `V.nonAdaptiveKnowledgeSoundnessWithExtractorUsing world draw I O D E ε`.
- Only for fresh uniform challenges, use the default form with the ambient oracle alone,
  as in `R.completeness world I O ε` or `V.nonAdaptiveSoundness world L M ε`.

If `e` embeds the verifier's oracle specification into `ambient`, apply `Verifier.liftWorld`
first. For example, with a joint oracle, write
`(V.liftWorld e).nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle oracle I O D E ε`.
Omit the trailing embedding and the proofs of lawfulness and injectivity from the public call.

Import `ArkLib.Interactive.Security.Soundness` for fixed-statement soundness. If the prover
chooses the statement, import `ArkLib.Interactive.Security.Adaptive` and use
`V.soundness world L M ε`.

**Related extractor names.** Apply these substitutions to the notions and their theorems.

- In `Verifier`, replace `srKnowledgeSoundnessWith` with `srKnowledgeSoundnessWithExtractor`.
- In `AdversaryModel`, the adaptive `Verifier` API and `NARG.Verifier`, replace
  `knowledgeSoundnessWith` with `knowledgeSoundnessWithExtractor`.
- Replace `proofKnowledgeSoundnessWith` with `proofKnowledgeSoundnessWithExtractor`.
- In the `nonAdaptiveKnowledgeSoundnessWithResources` namespace of both `Verifier` and
  `OracleVerifier`, replace `nonAdaptiveKnowledgeSoundnessWith` with
  `nonAdaptiveKnowledgeSoundnessWithExtractor`. The existential theorem
  `nonAdaptiveKnowledgeSoundness` keeps its name. Callers migrating from the older
  `classicalKnowledgeSoundnessWithResources` namespace replace its `knowledgeSoundnessWith` with
  `nonAdaptiveKnowledgeSoundnessWithExtractor` and its `knowledgeSoundness` with
  `nonAdaptiveKnowledgeSoundness`.

For virtual oracles, rename old `mapSource` uses to `substSource` before renaming `rebase` to
`mapSource`. Apply the same substitutions to associated theorem names and explicit `Tree` named arguments
(previously `Context`) in the plain reduction API. The legacy `Reduction` API outside
`Interaction` is unchanged. File and import paths remain unchanged.

After migration, run `lake build` and `lake test`. The deleted source examples
(`ArkLibTest/Interactive/Oracle/SourceExample.lean`) distinguished query sums from paired queries,
and the deleted context examples (`ArkLibTest/Interactive/Oracle/ResourceExample.lean`) exercised
disjointness, aliasing, dependent interpretation, and promise preservation. Their core ports are
`ArkLibTest/Interactive/Oracle/OracleMaps.lean` and
`ArkLibTest/Interactive/Oracle/BundleFamilies.lean`.
