# Fiat-Shamir protocol interfaces and salt parameters

## Construction scope

ArkLib implements the basic random-oracle Fiat–Shamir transform and the CO25 overwrite-duplex
transform. This page describes their protocol interfaces, byte serialization, and completeness
results. The implementation correspondence for the overwrite duplex is separate from its
ideal-model security analysis. Both are in the legacy layer, except the interaction-layer
duplex-sponge compiler described [below](#interaction-layer-duplex-sponge-compiler).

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
The DSFS generator likewise delegates to the existing message algorithm, retaining its optimized
termination and permutation query routing.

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
challenge oracle or the duplex-sponge oracle. The salted completeness theorems use the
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
`compileFiatShamir` accepts an abstract salt type as part of the challenge-oracle key.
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
knowledge-soundness entry points have explicit salt-length parameters. DSFS preserves terminal-work omission and the forward-only
honest verifier interface.

`FiatShamir/Codec.lean` owns the message codec.
`ArkLib/Security/DuplexSponge/Sponge.lean` owns the ideal-oracle sponge state and operations,
`ArkLib/Security/DuplexSponge/Oracle.lean` owns the ideal hash and permutation oracles, and
`DuplexSponge/Construction.lean` owns the DSFS prover and verifier compilers.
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
`DuplexSpongeOracleFamily.withStatefulOracle impl` to interpret their shared oracles. The premise `IP.PreservesTerminalState impl` requires that challenge handlers
in rounds omitted by the compiled prover preserve the ambient state.
`DuplexSpongeFS.payload_perfectCompleteness_fixed` works with a supplied salt and oracle
realization, including over an infinite statement type.

`DuplexSponge/Completeness/ReferenceExecution.lean` runs the full reference protocol.
`MessageLaw.lean` compares proof distributions, `Perfect.lean` establishes support
inclusion for the reference run, and `Execution.lean` tracks the ambient state
and proves the compiled argument perfectly complete. `QueryBounds.lean` owns the
duplex query-count and rate-block lemmas. `TaggedExecution.lean` and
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

`ArkLib/Interactive/FiatShamir/DuplexSponge/` compiles an interaction-layer reduction into a
salted one-message `NARG.Reduction` over the ambient oracles plus the duplex-sponge oracle.

- It uses the sponge and oracles of `ArkLib/Security/DuplexSponge/` (`Sponge.lean`,
  `Oracle.lean`: `OracleSpec.duplexSpongeOracle`, `OracleSpec.duplexSpongeForwardOracle`, and
  `OracleSpec.DuplexSpongeOracleFamily`), which the legacy construction also imports, so both
  layers share one oracle interface.
- `Codec.lean` defines `Interactive.DuplexSponge.Codec`: fixed-length injective encodings of
  prover messages and surjective decodings of verifier challenges, indexed by node occurrence
  in the interaction tree, so the codec may depend on earlier prover messages.
- `StaticProtocol.lean` defines `Interactive.DuplexSponge.StaticProtocol`, a schedule whose
  move types do not depend on prover messages. It may start or end with either party. The
  honest prover stops after the last prover message, as in [CO25, Construction 4.3]. Over a
  general `Protocol` a message's continuation may depend on its value, so when it sends a
  message the prover cannot tell whether a challenge follows; stopping early there would mean
  buffering absorbs until the next squeeze, which reorders oracle queries.
  `Interactive.Reduction.fiatShamir` instead walks the whole protocol.
- `Runner.lean` completes a path with the sponge: it absorbs each prover message and decodes
  each challenge in protocol order (`Interactive.DuplexSponge.completeFromStart`).
- `Compiler.lean` defines `Interactive.DuplexSponge.Reduction.duplexSpongeFiatShamir`. The
  proof is a salt and the prover's interaction path. The verifier
  `Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamirForward` queries only the hash and
  the forward permutation; `Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamir` lifts
  it to the full oracle interface that adversaries see. Unlike `Interactive.Reduction.fiatShamir`,
  the compiled prover returns `()` and drops the source prover's output.

The definitions are computable. `ArkLibTest/Interactive/DuplexSpongeFiatShamir.lean` runs the
compiled prover and verifier on a one-unit rate. No interaction-layer completeness statement
exists for this compiler yet; perfect completeness is proved for the legacy construction only.

### Zero-knowledge simulator and first hybrid

`Interactive.DuplexSponge.zkSimulator`, in `DuplexSponge/Simulator.lean`, is the simulator of
[CO25, Construction 7.5]. It samples a uniform salt and an honest-verifier view, draws an
encoding of each challenge from a `Interactive.DuplexSponge.ChallengeSampler`, replays the view
through the sponge, and returns the proof and the permutation edges to program. Installation
(`Interactive.DuplexSponge.programmedRealization`) always succeeds and overwrites conflicting
entries. The simulator is executable: `ArkLibTest/Interactive/DuplexSpongeFiatShamir.lean` runs it
on a prover that masks its witness with a private byte, and checks that the compiled verifier
accepts the simulated proof when the programmed edges answer its forward queries and rejects it
without them.

`Interactive.DuplexSponge.FirstHybridBound.zkRealExp_tv_programmedHonestGame_le_bound` bounds the
real zero-knowledge game, `Interactive.NARG.zeroKnowledgeWith` for the compiled reduction, against
the programmed honest game, in which challenge squeezes return fresh uniform states that are
installed into the permutation. The bound is the salt-guessing and capacity-collision term
`Q / |U|^(min δ R) + H (2Q + H) / |U|^C` for `Q` chooser permutation queries and `H` honest
permutation calls. When every encoded length depends only on its position,
`Interactive.DuplexSponge.HonestBudget.runProverFromStartTagged_bound` bounds the honest calls by
`⌈δ / R⌉` plus the rate blocks of all moves. The proof is in `DuplexSponge/ZeroKnowledge/`; the
generic lazy permutation trace it uses is
`ArkLib/Security/PermutationProgramming/PermutationTrace.lean`.

### Adaptive zero knowledge

`Interactive.DuplexSponge.Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith`, in
`DuplexSponge/ZeroKnowledge.lean`, is adapted from [CO25, Theorem 7.1]. It states
`Interactive.NARG.zeroKnowledgeWith` for the compiled reduction with a uniform salt and the
simulator `zkSimulator`, when the ambient world is stateless, the reduction is honest-verifier zero
knowledge (`Interactive.Reduction.hvzkWith`), the codec has a per-position decoder bias
(`Interactive.DuplexSponge.Codec.PositionBias`), the challenge sampler draws uniform decoder
preimages, the schedule alternates with positive message lengths
(`Interactive.DuplexSponge.NondegenerateRounds`), and every encoded length depends only on its
position. The error is the first-hybrid term capped at one, with `H` the honest permutation
budget, plus the honest-verifier error and the sum of the decoder biases. Only the chooser's
permutation queries are counted; hash queries, ambient queries and private coins are not. The
second hybrid, `Interactive.DuplexSponge.SecondHybrid.programmedHonestGame_tv_zkSimExp_le`, bounds
the programmed honest game against the simulated game. The blueprint remark
`rem:dsfs_interaction_zk_comparison` lists the differences from [CO25, Theorem 7.1].

### Soundness and knowledge soundness

`Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamir_soundness`, in
`DuplexSponge/Soundness.lean`, is adapted from [CO25, Theorem 6.1].
`Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith` and its `_of_sr`
corollary, in `DuplexSponge/KnowledgeSoundness.lean`, are adapted from [CO25, Theorem 6.2];
knowledge soundness also needs every challenge to have positive encoded length. The codec is a
static codec (`Interactive.DuplexSponge.StaticCodec`) with rate-aligned challenges and a
per-position decoder bias. The premise concerns the salted verifier
`Interactive.DuplexSponge.prependSaltVerifier V δ`, which receives one salt as its first message,
so the salt enters every challenge key; the source's state-restoration games instead allow a salt
at every round. An unsalted premise on `V` would not suffice, since a DSFS prover can grind the
salt. One budget `Q` counts hash, forward and inverse queries
(`Interactive.DuplexSponge.publicQueryCounts`); ambient queries and private coins are not counted.
The error is `ε + (Q + L)² / |U|^C + Q * bias.max + bias.total`, where
`L = StaticCodec.verifierQueryCount` bounds the verifier's sponge queries.

The proof composes hybrids in `DuplexSponge/Soundness/`:

- the ideal world, which samples the hash function and the permutation eagerly, has the output law
  of the lazy ideal sponge for every program
  (`Interactive.DuplexSponge.experiment_idealWorldWith_evalDistEq_lazy`);
- the D2S simulator with fresh uniform blocks dominates the lazy sponge until a capacity collision
  in its table (`LazyDomination.lean`);
- fresh simulator blocks and blocks read from cached uniform challenge words give the same output
  and table (`WordIntertwining.lean`), so the ideal world is bounded by the challenge-word game
  (`Interactive.DuplexSponge.prEvent_soundnessProgram_le_playWordGame`);
- a capacity collision in that game has probability at most `q² / |U|^C` for `q` sponge queries
  (`Interactive.DuplexSponge.prEvent_playWordGame_not_collisionFree_le`);
- for a static codec (`Interactive.DuplexSponge.StaticCodec`) whose challenges are rate-aligned
  (`StaticCodec.ChallengesAligned`), an honest squeeze input determines its squeeze key outside a
  collision (`HonestParse.lean`), so the verifier's sponge view equals the view of the direct
  verifier, which reads its challenges from the word cache (`VerifierCoupling.lean`,
  `Interactive.DuplexSponge.prEvent_soundnessProgram_le_wordDirect`);
- replacing decoded uniform words by uniform challenges costs the decoder bias
  `Q * bias.max + bias.total` (`DecoderBiasHop.lean`);
- the last game is the salted Fiat–Shamir soundness game against the translated prover, which runs
  the adversary against its own simulator and makes at most `Q` keyed queries
  (`TranslatedProver.lean`).

`DuplexSponge/KnowledgeSoundness/` runs the same hybrids on the extraction program with the
extractor `Interactive.DuplexSponge.dsfsExtractor`, which replays the simulator on the query logs
and runs the salted Fiat–Shamir extractor without sponge queries.

The translated prover and the extractor are noncomputable: they parse squeeze keys by classical
unique choice, because the codec records only that its encoders are injective and has no decidable
left inverse. `ArkLibTest/Interactive/DuplexSpongeFiatShamirSoundness.lean` instantiates both
theorems on a byte protocol with one message and one two-byte challenge (rate `2`), proving the
state-restoration premises by round-by-round soundness and round-by-round knowledge soundness, and
concludes the error `3201/32768` at one sponge query for each; it also runs the codec, the salted
verifier and the DSFS verifier. The module docstrings of `DuplexSponge/Soundness.lean` and
`DuplexSponge/KnowledgeSoundness.lean` and the blueprint remarks
`rem:dsfs_interaction_soundness_comparison` and
`rem:dsfs_interaction_knowledge_soundness_comparison` list the differences from [CO25].
