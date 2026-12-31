# Fiat-Shamir protocol interfaces and salt parameters

## Construction scope

ArkLib implements the basic random-oracle Fiat–Shamir transform and the CO25 overwrite-duplex
transform. This page describes their protocol interfaces, byte serialization, and completeness
results. The implementation correspondence for the overwrite duplex is separate from its
ideal-model security analysis. The
[interaction-layer duplex-sponge compiler](#interaction-layer-duplex-sponge-compiler)
supports general protocol trees.

Use **verifier message** in prose. Existing Lean identifiers such as `pSpec.Challenge` and
`receiveChallenge` retain their names.

## Application interface

`ArkLib/OracleReduction/InteractiveProof/IP.lean` defines `InteractiveProver`, `InteractiveVerifier`, and
`InteractiveProtocol`. The prover initializes its state and runs the rounds. The verifier
consumes the original statement and full transcript and returns a Boolean decision.
`InteractiveProtocol oSpec` takes the shared oracle specification and gives both algorithms
access to private uniform draws. `InteractiveProtocol.Core` takes the full oracle specification
for exact execution laws and compilers with supplied samplers.
`NonInteractiveArgument/NARG.lean` defines the honest argument's function fields:

- `prover : Statement → Witness → OracleComp oSpec NARGString`
- `verifier : Statement → NARGString → OracleComp oSpec Bool`

For applications, use `InteractiveProtocol.compileFiatShamirUniform` from
`Canonical/Construction.lean` or `InteractiveProtocol.duplexSpongeFiatShamirUniform` from
`DuplexSponge/Construction.lean`. Both return a `NonInteractiveArgument.Randomized`. The
`InteractiveProver` and `InteractiveVerifier` namespaces expose the individual algorithms
for generating a NARG string and deciding acceptance.

The established reduction-based constructors and security proofs remain available.
`InteractiveProver.toReductionProver` adds a dummy terminal `(true, ())` output for that proof
interface; NARG-string generation does not execute it. `InteractiveVerifier.toReductionVerifier`
embeds the Boolean computation without adding queries, retaining rejection as `some false`.
`InteractiveProtocol.Core.toReduction` bundles these views. Its completeness equivalence is
`InteractiveProtocol.Core.toReduction_completeness_iff`. In the reverse direction,
`Prover.toInteractiveProver` forgets terminal output and `Verifier.toInteractiveVerifier` maps
an aborting Boolean verifier's abort to rejection.

`InteractiveProtocol.Core.run` delegates to the established round executor, preserving query order.
`InteractiveProtocol.Core.toReduction_verdict` identifies the compatibility execution with `some`
applied to this Boolean computation.
The DSFS generator delegates to the full-walk runner, which executes all verifier message handlers
and routes honest permutation queries to the forward slot.

The exact computation laws `InteractiveProver.compileFiatShamir_eq_sendMessage` and
`InteractiveVerifier.compileFiatShamir_eq_verify`, and their DSFS counterparts
`InteractiveProver.duplexSpongeFiatShamir_sendMessage` and
`InteractiveVerifier.duplexSpongeFiatShamir_verify`, identify the application algorithms with
the compatibility compilers, including their oracle effects. The canonical Fiat–Shamir
security theorems use these compatibility views. The duplex-sponge results here establish perfect
and quantitative completeness for the structured and serialized arguments.

### Canonical byte NARG strings

`DSFSTypedNARGString pSpec U δ` is the proof payload, pairing the salt with the
prover messages before byte serialization. `DSFSNARGString` is its public byte representation,
`ByteArray`. Verifier messages are reconstructed and are not included in either representation.
The public `InteractiveProtocol.duplexSpongeFiatShamirBytesUniform` compiler takes a
`Serializer (DSFSTypedNARGString pSpec U δ)` and draws the salt from private coins.
Its prover serializes the payload. Its verifier parses the whole input and rejects failure
before issuing any oracle query. `InteractiveProtocol.duplexSpongeFiatShamirUniform` provides
the same argument over the structured proof type.
`Serializer` supplies byte serialization and parsing with correctness laws. `Codec` supplies
protocol-message encoding into sponge units and decoding of sponge output into verifier messages.
These are separate interfaces; an existing `Serde` instance without correctness laws is not
sufficient for serialization.

`NonInteractiveArgument/Serialization/Serializer.lean` formally requires and proves:

- `deserialize (serialize value) = some value` (round-trip correctness).
- Successful parsing implies `serialize value = input` (canonical acceptance).
- Encodings are prefix-free. Consequently, appending any nonempty suffix to a complete encoding
  yields `none`, even if the suffix could otherwise make an encoding of a different value.

The first two laws imply injectivity and rejection of every byte array outside the encoding's
image. All validity conditions must live in the payload type: use a subgroup type for subgroup
membership, or a subtype for a canonical range. `Serializer.subtype` checks a decidable
predicate during parsing; it does not silently assume that an arbitrary curve-point type has
subgroup membership. `vector`, `ofFixedSize`, and `ofEquiv` supply executable construction helpers.

**Implementation guidance:** lengths and counts read from bytes are untrusted.
Check them against remaining input and resource limits before indexing, allocation, iteration,
or arithmetic that could overflow. The abstract serializer laws do not prove memory/time bounds or
check ordering. Fixed-length formats can avoid transmitted counts entirely.

`NonInteractiveArgument/Serialization.lean` proves exact verifier correspondence on valid encodings, rejection
of malformed and trailing-byte inputs, and preservation of honest execution and completeness.
`NonInteractiveArgument/Serialization/Legacy.lean` transports adaptive soundness and knowledge soundness to
byte inputs, preserving query budgets, query logs, and extractor oracle permissions.
`NonInteractiveArgument/Serialization/Security.lean` exposes these transfers for decision-facing arguments;
malformed inputs reject without queries. The security transfers assume the proof payload type is nonempty. Serialization-induced ambiguity is excluded;
this does not assert general cryptographic non-malleability.

## Salt parameters

The salt-bearing transformations are `fiatShamirSalted` and `duplexSpongeFiatShamir`.
The unsalted entry point `Reduction.fiatShamir` uses the shared Canonical FS compiler with a
pure unit sampler. Its oracle keys and proofs carry no salt field.
`Canonical/Completeness.lean` exposes the
stateful unsalted completeness results and the single-salt statements, with shared proofs
in `Canonical/Completeness/Shared.lean`. `DuplexSponge/Completeness.lean` exposes DSFS
completeness. Fork callers that previously passed a salt
length to `fiatShamir` now use `fiatShamirSalted`, with unchanged argument order and wire format.
At the `InteractiveProtocol` API, `compileFiatShamirUniform` and
`duplexSpongeFiatShamirUniform` produce a proof with payload `(salt, proverMessages)`.
Their byte counterparts accept a `Serializer` and reject malformed inputs before querying
an oracle. Both compilers take `InteractiveProtocol oSpec StmtIn WitIn pSpec`. A core
protocol over `oSpec` coerces to this type by embedding its queries into the shared slot.
The result is a `NonInteractiveArgument.Randomized`. Both completeness predicates take the
shared oracle handler and supply uniform private coins internally. The compiler routes the
salt and the protocol's private draws through the leading slot in
`unifSpec + (oSpec + fsSpec)`, where `fsSpec` is the canonical
verifier message oracle or the duplex-sponge oracle. The salted completeness theorems use the
caller's `SampleableType` instance for the salt.

`fiatShamirSalted_completeness` preserves arbitrary completeness error with shared lazy uniform
round functions and an initially empty cache. When the statement, salt, and prover-message types
have decidable equality, `ProtocolSpec.instDecidableEqSRChallengeDomain` supplies equality of the
cache keys.
`fiatShamirSalted_perfectCompleteness` takes a
fixed verifier-message function `f`, which is shared by the prover and verifier.
Both use the original initial ambient-state distribution and handler. The byte theorems
infer the salt length from the serializer and preserve the guarantee for the typed payload.
`ProtocolSpec.MessagesUpTo.completeMessages` converts an early prefix containing every prover
message; upstream `MessagesUpTo.toMessages` converts the complete round prefix.

The generic salt-bearing compilers also accept a supplied ambient-only sampler.
It runs once per NARG string and produces a salt of type `Vector U saltLength`.
Canonical FS includes it in each random-oracle key; DSFS absorbs it once before the rounds.

`FiatShamirNARGString pSpec U saltLength` packages salt metadata alongside `pSpec.Messages`.
This is transport packaging, not a change to the application statement, relation, witness, or
interactive message family. An empty salt contributes no encoded symbols. Length zero is the
same construction, obtained by parameter instantiation; it has no separate compiler or public
security theorem family. Use `pure #v[]` when the zero-length sampler should make no queries.

The canonical compatibility entry points (CO25 Construction 3.17) live in
`FiatShamir/Canonical/Construction.lean`, with namespace `CanonicalFS`.
`Canonical/Security/Soundness.lean` exposes soundness and knowledge soundness. Their proofs and
helpers live in `Canonical/Security/Proofs/`.
Its generic abstract-salt
`compileFiatShamir` accepts an abstract salt type as part of the verifier message oracle key.
The state-restoration API takes the original verifier, input language or relation, and a separate
salt type. An SR prover returns `((x, τ), messages)`; its moves query the existing
`srVerifierMessageOracle (StmtIn × Salt) pSpec` interface. The product here is query context, not the
IP statement space. Transcript reconstruction uses `(x, τ)`, verification receives only `x`,
and an SR extractor receives `x` and `τ` as separate arguments. The canonical FS
premises therefore use the original language and relation directly. No salted-verifier wrapper
is needed. The named SR prover types accept a private sampling interface explicitly; the standard
security predicates instantiate it with `unifSpec`. False-acceptance and extraction-failure
probabilities, query counts, and final security bounds are preserved by the FS/SR execution proofs.

The `IP` namespace in `InteractiveProof/StateRestorationSoundness.lean` specializes these games
to Boolean acceptance with no ambient IP oracles. `NonInteractiveArgument/NARG.lean` defines
the corresponding NARG security games. `OracleReduction/Salt.lean` remains a separate
transformation that inserts salts into protocol messages; the SR game here uses one salt in
every verifier-message query.

The sampler has type `OracleComp oSpec (Vector U saltLength)` and cannot inspect the statement,
witness-bearing prover state, or public FS oracle. Canonical perfect-completeness, soundness and
knowledge-soundness entry points have explicit salt-length parameters. DSFS runs all protocol
rounds by default and retains the forward-only honest verifier interface. The optimized prover
is available separately.

`FiatShamir/Codec.lean` owns the message codec.
`ArkLib/Security/DuplexSponge/Sponge.lean` owns the ideal-oracle sponge state and operations, and
`ArkLib/Security/DuplexSponge/Oracle.lean` owns the ideal hash and permutation oracles.
`DuplexSponge/Construction.lean` owns the legacy DSFS prover and verifier compilers.
`DuplexSponge/Completeness.lean` exposes perfect and quantitative completeness for the proof
payload and its byte serialization. The quantitative theorems take a
`Codec.DecoderBias` for the chosen codec and `NondegenerateRounds` for the protocol schedule.
The additional error is the finite-capacity loss plus the sum of per-round decoder biases.
The compiled prover draws a uniform salt from private coins and derives verifier messages by
squeezing the sponge and decoding its output. The proof compares those messages with independent
uniform draws from the finite nonempty verifier-message spaces of the interactive protocol.
The canonical and duplex-sponge theorems use `IP` for the
interactive protocol, `init : ProbComp σ` for the initial ambient state distribution, and
`impl : QueryImpl oSpec (StateT σ ProbComp)` for the ambient handler. Reserve `P` for a prover
and `R` for a reduction. Both DSFS results use `DuplexSpongeOracleFamily.sampleWithState init` to
pair the ambient state with one sampled sponge realization and
`DuplexSpongeOracleFamily.withStatefulOracle impl` to interpret their shared oracles.
The default full-walk prover executes every verifier message handler, including trailing ones;
neither headline completeness theorem requires `IP.PreservesTerminalState impl`.
`DuplexSponge/Optimized.lean` exposes the optimized construction and its conditional completeness
results in `DuplexSpongeFS.Optimized`. Its construction is in `Optimized/Construction.lean`;
the conditional proofs are in `Optimized/Completeness.lean`. Optimized-only proof support uses
`DuplexSpongeFS.Optimized.ProofExecution` and `DuplexSpongeFS.Optimized.Completeness`;
`DuplexSpongeFS.ProofExecution` and `DuplexSpongeFS.CompletenessError` own the shared reference
execution and error bounds.
The `duplexSpongeFiatShamirOptimized` and `duplexSpongeFiatShamirUniformOptimized` entry points stop
after the last prover message. Both provers run `Prover.processRoundDSFSWith`, which takes the rule
for absorbing prover messages as an argument. Their completeness results require `IP.PreservesTerminalState impl`,
discharged by `of_lastIsProverMessage` or `of_unit` when applicable.
`DuplexSpongeFS.payload_perfectCompleteness_fixed` works with a supplied salt and oracle
realization, including over an infinite statement type.

`DuplexSponge/Completeness/ReferenceExecution.lean` runs the full reference protocol.
`Optimized/Completeness.lean` equates the optimized and full-walk message laws under
`IP.PreservesTerminalState impl` and derives the optimized results from the full-walk ones.
`Perfect.lean` establishes support
inclusion for the reference run, and `Execution.lean` tracks the ambient state
for both variants. `Completeness/FullWalk.lean` identifies the default prover with that reference
execution and proves its perfect and quantitative completeness.
`ArkLib/Security/DuplexSponge/QueryBounds.lean` proves the duplex query-count and rate-block
lemmas. `TaggedExecution.lean` and
`IIDExecution.lean` compare real and independent squeezing, `Capacity.lean` bounds
the rate-block collision loss, and `Bounds.lean` combines that loss with decoder bias.
Serialization preserves the acceptance probability.

The public-coin view is `Reduction.honestVerifierView impl prover stmt wit`; HVZK uses
`Reduction.honestVerifierZeroKnowledge impl prover relation error`. Verifier messages are
independent uniform samples from the protocol's finite nonempty message spaces. The OR round
runner reveals each message only at its turn, and returns the statement and full transcript.
The final verifier check is neither an argument nor executed; acceptance is not a condition
of the view. In blueprint notation use `View_IP(P, x, w)`, with the protocol and ambient-oracle
handler specified in context. This specializes CO25 Definition 7.2 to its public-coin case;
it does not model general private-state verifier strategies. DSFS uses only private uniform
coins for the IP prover. Do not add unused verifier parameters to the view or its downstream
security statements merely to reproduce the paper's general notation.

Use `oSpec` for the ambient/shared oracle interface. Standard security games provide a separate
`unifSpec` for private prover coins; custom samplers remain inside reduction helpers. See
[the private-sampling lemmas](../../ArkLib/Security/PrivateCoins.lean) for routing and transcript rules. Instantiating `oSpec`
with `unifSpec` does not make the
interface prover-only: the usual handler supplies fresh coins per call, without exposing
one party's sampled coins to the other. In the SR game, the verifier-message oracle is a
separate interface. The generic SR initialization and stateful handler do not by themselves
ensure uniform sampling or repeatable answers.

After changing this surface, run `./scripts/validate.sh --axioms`. Do not introduce new axiom or
admission debt; native-compiler trust is never allowlisted.

## Interaction-layer duplex-sponge compiler

`Interactive.DuplexSponge.Reduction.duplexSpongeFiatShamir`, in
`ArkLib/Interactive/FiatShamir/DuplexSponge/Compiler.lean`, compiles a reduction over
`ProtocolSpec` into a salted one-message `NARG.Reduction`. It accepts prover-message-dependent
branches and preserves the source `StmtOut` and `WitOut`.

The honest prover absorbs the salt, then runs the selected branch to completion. At a prover
message it absorbs the encoded message and follows the subtree selected by its value. At a
verifier message it obtains the source continuation, squeezes and decodes a message, and applies
that continuation. `Codec.lean` assigns fixed-length encodings and decodings to individual
nodes, so they may depend on the preceding prover messages. The parser inverts each prover-message
encoding and rejects words outside its image. The proof is `(salt, path)`. The source prover's
output statement and witness stay local to the prover.

The prover in [CO25, Construction 4.3] omits the final absorb and squeeze. The interaction-layer
compiler absorbs every prover message and squeezes every verifier message. Trailing handlers and
the terminal computation can update the ambient oracle state that the verifier later uses.

`Runner.lean` reconstructs the transcript from the proof. The compiled verifier uses that
transcript to call the source verifier's `verify`. The forward verifier uses the hash and
the forward permutation. The full verifier embeds those calls into the oracle interface
available to the adversary, which also includes the inverse permutation. Both protocol layers
use the sponge and oracle specifications in `ArkLib/Security/DuplexSponge/`.

### Completeness and the ambient oracle

The compiled one-message protocol has no challenge nodes. Its ambient oracle includes the
cache or sponge that supplies the source protocol's challenges. For canonical Fiat–Shamir,
`Interactive.Reduction.fiatShamir_completeness` takes `R.completeness world I O ε` to
`R.fiatShamir.completeness (world.prod (.cached _)) I O ε`. The cache starts empty and
stores one answer per statement and challenge node.

For a fixed salt and sponge family `f`, the following theorems in `Interactive.DuplexSponge`
use the same stateful ambient oracle `world` in both experiments.

- `Reduction.duplexSpongeFiatShamir_completeness_fixed` preserves the source error when the
  source uses the same sponge-derived verifier messages. Its premise for each statement uses
  `R.completenessWithOracle (fixedChallengeWorld world f codec stmt salt)`. The compiled
  reduction takes `fixedSpongeWorld world f` as its ambient oracle.
- `Reduction.duplexSpongeFiatShamir_perfectCompleteness_fixed` transfers perfect completeness
  from fresh uniform verifier messages.

`Interactive.DuplexSponge.Reduction.duplexSpongeFiatShamir_perfectCompleteness` transfers
perfect completeness from `R.completeness world I O 0` to the compiled reduction over
`world.prod (randomSpongeOracle StmtIn U)`. The sponge draws the hash and permutation once
and answers every sponge query from that draw. The salt comes from a private-coin sampler.
The quantitative bound for a source with nonzero error under fresh uniform verifier messages
is available only in the legacy layer.

### Zero-knowledge simulator and first hybrid

`Interactive.DuplexSponge.zkSimulator` in `Simulator.lean` implements the simulator of
[CO25, Construction 7.5]. It takes an honest-verifier simulator, a salt sampler, and a
`ChallengeSampler` for decoder fibers. From a successful view, it replays the actual protocol
branch, absorbs the encoded prover messages, and samples a decoder preimage for each verifier
message. It requires each positive-length verifier squeeze to begin at an exhausted squeeze
cursor (`squeezePos = Fin.last R`) and returns `none` if a misaligned squeeze occurs (for
example, consecutive short challenges at `R ≥ 2`). Otherwise it returns the proof and the
forward permutation program, including the edges for terminal verifier messages, and propagates
a failed source simulation as `none`. `programmedRealization` installs the edges in order by
swapping outputs so the installed map stays a permutation.

The programmable world is used by `Interactive.NARG.zkSimExp`. The corresponding real
experiment runs the honest prover's terminal computation before the distinguisher's second
stage. The two stages of the distinguisher share one world. The query bound counts the
forward and inverse permutation slots.

`FirstHybridBound.zkRealExp_tv_programmedHonestGame_le_bound` bounds the real experiment
against the programmed honest game. With a uniform salt, the bound is
`Q / |U|^(min δ R) + H (2Q + H) / |U|^C`, where `Q` bounds the chooser's permutation
queries and `H` bounds the honest prover's. `Codec.HasHonestBudget` bounds the rate blocks
along every protocol branch. `HonestBudget.runProverFromStartTagged_bound` adds
`⌈δ / R⌉` for the salt. The lazy permutation trace in
`ArkLib/Security/PermutationProgramming/PermutationTrace.lean` reuses
`Conditioning.lean`'s `OracleComp.RandomPermutation.Trace`.

### Adaptive zero knowledge

`Interactive.DuplexSponge.Reduction.duplexSpongeFiatShamir_zeroKnowledgeWithSimulator` in
`ZeroKnowledge.lean` adapts [CO25, Theorem 7.1] to a single-proof adaptive game;
`duplexSpongeFiatShamir_zeroKnowledgeWithSimulator_of_chooserBound` exposes the chooser-only query
bound without constraining the distinguisher's second stage, and
`duplexSpongeFiatShamir_zeroKnowledge` packages the single `Q`-independent simulator as
`NARG.zeroKnowledge` (matching [CO25, Definition 7.4]). The theorem uses a stateless ambient handler
(`StatefulOracle.ofStateless ambImpl`, which excludes stateful or programmable random-oracle IOPs
such as BCS/WHIR/leanVM and multi-proof adaptive signing queries), an honest-verifier simulator, a
uniform salt, and uniform decoder preimages. The codec must satisfy `NondegenerateRounds` along
every branch and give a `Codec.PathBias` allowance for each verifier-message position reached on
that branch (which `Codec.PathBias.ofCloseToUniform` constructs from nodewise
`Deserialize.CloseToUniform` L1 bounds by halving to total variation). The total error adds the
honest-verifier error and the total decoder bias to the first-hybrid bound capped at one.

The first hybrid also admits a full-salt estimate
`min 1 (Q / |U|^δ + (Q + H)² / |U|^C)`.
`Reduction.duplexSpongeFiatShamir_zeroKnowledgeWithSimulator_fullSalt` (and its existential form
`duplexSpongeFiatShamir_zeroKnowledge_fullSalt`) takes its minimum with the
first-block estimate. For a protocol starting with a prover message and an empty salt,
`Reduction.duplexSpongeFiatShamir_zeroKnowledgeWithSimulator_firstMessageBound` (and
`duplexSpongeFiatShamir_zeroKnowledge_firstMessageBound`) uses
`min 1 (Q * μ + (Q + H)² / |U|^C)` when every first-message value has probability at most
`μ` on each related input. Both estimates use the full encoded prefix, including across
rate-block boundaries.

`SecondHybrid.programmedHonestGame_tv_zkSimExp_le` gives the same second-hybrid bound for
these results. It first resamples encodings in the decoder fibers, then changes the decoded
verifier messages to uniform ones and applies the source honest-verifier guarantee. The source
view includes the verifier log. The compiled simulator reads the transcript and propagates
failure of the source simulator.

### Soundness and knowledge soundness

`Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamir_soundness`, in
`DuplexSponge/Soundness.lean`, is adapted from [CO25, Theorem 6.1].
`Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWithExtractor` and its
`_of_sr` corollary, in `DuplexSponge/KnowledgeSoundness.lean`, are adapted from the straight-line
case of [CO25, Theorem 6.2] (with no extractor running-time bound). Knowledge soundness also needs
every verifier message to have positive encoded length. The proof uses a static codec
(`Interactive.DuplexSponge.StaticCodec`) with rate-aligned verifier messages and a per-position
decoder bias. The compiler itself takes a general protocol tree. The premise concerns the salted
verifier `Interactive.DuplexSponge.prependSaltVerifier V δ`, which receives one salt as its first
message, so the salt enters every verifier-message key. The source state-restoration games allow a
salt at every round. The salted premise accounts for a prover searching over salts. One budget `Q`
counts hash, forward, inverse, and `ambientCounts`-selected ambient queries
(`Interactive.DuplexSponge.publicQueryCountsWith`). Private coins and uncounted ambient queries are
outside this budget.
The error is `ε + (Q + L)² / |U|^C + Q * bias.max + bias.total`, where
`L = StaticCodec.verifierQueryCount` bounds the verifier's sponge queries.
`Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamir_soundness_of_rbrSoundness` derives the
premise from round-by-round soundness of `V` without the salt
(`Interactive.DuplexSponge.srSoundness_prependSaltVerifier`). Then `ε` is
`Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles _ path, ε c`, at most
`(Q + k) * e` for node errors at most `e` and at most `k` challenges on each path.

The protocol-independent trace index, BackTrack scan, LookAhead scan and pending rate cache live
in `ArkLib/Security/DuplexSponge/{Trace,Backtrack,Lookahead,RateOnlyCache}.lean`.
`DuplexSponge/Soundness/Backtrack.lean` replays the recovered salt and prover-message encodings
against the interaction tree using `Codec.parse` and `Codec.parse_encode`.
`Soundness/BacktrackChain.lean` proves recovery of the recorded permutation chain on collision-free
sampled tables. `BacktrackReplay.lean` proves that replay recovers the salt, prover messages and
verifier-message key. `StaticCodec.parseSqueezeKey_eq_some_iff` now follows from those algorithms,
under the existing alignment assumption, and feeds the direct-verifier coupling.

`Soundness/D2SQuery.lean` implements the rate-only query wrapper. `Soundness/D2SAlgo.lean`
connects it to a memoized sampler that draws a uniform encoding of each keyed Fiat–Shamir reply.
`Interactive.DuplexSponge.d2sProver` runs the DSFS adversary through this wrapper, preserves its
output, and makes at most `Q` counted queries (`d2sProver_isQueryBound_withAmbient`).
Until a capacity collision, the fresh-block simulator is dominated by the lazy game, bounding any
lazy-game event by the simulator game or a collision (`LazyDomination.lean`). Replacing the fresh
blocks by blocks of cached uniform words preserves the output and the table
(`WordIntertwining.lean`). With at most `q` sponge queries, the probability of a capacity collision
is at most `q² / |U|^C` (`prEvent_playWordGame_not_collisionFree_le`).

The soundness proof composes four steps in `DuplexSponge/Soundness/`.

- The ideal sponge game is bounded by the sampled history game and the capacity-collision term
  `(Q + L)² / |U|^C` (`prEvent_idealProgram_le_historyGame`).
- On collision-free runs, completed word histories reproduce the verification view. The D2S
  wrapper followed by the direct verifier bounds the event in the history game
  (`prEvent_historySoundness_le_nativeWordDirect`).
- Replacing uniform encoded words with uniform verifier messages followed by uniform decoder preimages
  costs `Q * bias.max + bias.total` (`prEvent_nativeWordDirect_word_le_challenge`).
- The resulting game has the law of the salted Fiat–Shamir soundness game against `d2sProver`
  (`playNativeWordGame_challenge_eq_fiatShamir`).

The Section 5 main lemma in `DuplexSponge/KeyLemma.lean` compares the full observation:
the statement, salted proof, adversary output, verdict and ordered public logs. Its four hybrids
translate the ideal sponge log, change the word sampler, reindex the salted Fiat–Shamir oracle
and remove the verifier-side wrapper. With `N = Q + L`, this route gives
`2 * N² / |U|^C + N * bias.max`. Switching to the direct verifier before changing the
sampler gives `2 * N² / |U|^C + Q * bias.max + bias.total` for the same endpoints.

The knowledge-soundness proof applies the same collision and decoder-bias bounds to the extraction
outcome. `Interactive.DuplexSponge.d2sExtractor` runs D2STrace on the tagged prover and verifier
logs (`Soundness/TraceTransform.lean`). BackTrack recovers verifier-message keys and LookAhead
completes the corresponding encoded words using recorded rate blocks and private coins. The
translator preserves query order and repeated occurrences. The extractor runs the salted
Fiat–Shamir extractor on the translated logs with their keyed replies cached, without issuing
sponge queries.

The prover and extractor use `Codec.parse`. The prover remains noncomputable due to classical
key equality and finite decoder-fiber enumeration via `uniformElement` / `preimageSample`. The
public theorems bound query counts.
`ArkLibTest/Interactive/DuplexSpongeBacktrack.lean` tests partial-block parsing, inverse-query
decoys, conflicting predecessors, multi-block squeezing and rate-cache consumption. It also runs
`d2sExtractor` and checks the translated logs, keyed replies, ambient query and absence of sponge
queries.

`ArkLibTest/Interactive/DuplexSpongeFiatShamirSoundness.lean` instantiates both public theorems on a
byte protocol with one message and one two-byte verifier message (rate `2`). Both `soundness` and
`soundness_withAmbient` start from unsalted round-by-round certificates. The latter counts every
ambient query. The knowledge-soundness examples use salted round-by-round certificates.
All four examples obtain the error bound `3201/32768` at query budget one. The test also runs
the codec, the salted verifier and the DSFS verifier.
The module docstrings of `DuplexSponge/Soundness.lean` and
`DuplexSponge/KnowledgeSoundness.lean` and the blueprint remarks
`rem:dsfs_interaction_soundness_comparison` and
`rem:dsfs_interaction_knowledge_soundness_comparison` list the differences from [CO25].
