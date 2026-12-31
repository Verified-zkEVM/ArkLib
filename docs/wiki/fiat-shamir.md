# Fiat-Shamir protocol interfaces and salt parameters

ArkLib provides two compilers for interaction trees. Both produce a one-message
[`Interactive.NARG.Reduction`](../../ArkLib/Interactive/NonInteractive/Basic.lean).
The canonical compiler queries a random oracle. The
[duplex-sponge compiler](#interaction-layer-duplex-sponge-compiler) derives challenges
from an overwrite duplex sponge.

## Canonical Fiat–Shamir

[`Interactive.Reduction.fiatShamir`](../../ArkLib/Interactive/FiatShamir/Compiler.lean)
sends the prover-message path as the proof. The prover and verifier query the same oracle
with the statement and challenge node, which identifies the preceding prover messages.
The verifier reconstructs the transcript and runs the source verifier.

With an initially empty cache, `Verifier.fiatShamir_soundness_iff_sr` and
`Verifier.fiatShamir_knowledgeSoundnessWithExtractor_iff_sr` relate the compiled argument
to the state-restoration game at the same query budget and error.
[`MeasuredKnowledgeSoundness.lean`](../../ArkLib/Interactive/FiatShamir/MeasuredKnowledgeSoundness.lean)
also bounds the cost of reading the challenges from the verifier's log and running the
state-restoration extractor.

To include salts in the oracle keys, apply Fiat–Shamir to `V.ignoreSalt S` on the salted
protocol `p.salt S`. The verifier ignores the salt messages when it checks the transcript.
[`Salt.lean`](../../ArkLib/Interactive/FiatShamir/Salt.lean) derives soundness and knowledge
soundness from round-by-round guarantees on the original verifier.

## Byte serialization

The compilers return structured proofs. The separate `NonInteractiveArgument` interface
supports byte serialization. A `Serializer` encodes and parses a whole proof. The duplex
sponge's `Codec` encodes individual messages and decodes challenges.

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
available to the adversary, which also includes the inverse permutation. The compiler
uses the sponge and oracle specifications in `ArkLib/Security/DuplexSponge/`.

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
ArkLib does not yet prove a random-sponge completeness bound when the source has nonzero
error under fresh uniform verifier messages
([#1851](https://github.com/Verified-zkEVM/ArkLib/issues/1851)).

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
