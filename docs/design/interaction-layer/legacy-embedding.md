# Embedding the legacy layer into the interaction layer

> On 2026-12-31 ArkLib deleted the legacy bridge (`ArkLib/Interactive/Legacy/`) and the legacy
> modules that only the bridge used. This record still cites some of them.

The modules under `ArkLib/Interactive/Legacy/` embed legacy protocol specifications,
provers, verifiers and oracle verifiers into the interaction layer. They also relate the two
executions and transfer completeness, soundness, knowledge soundness and their round-by-round
forms between the layers. Nothing here changes the legacy layer. The embedding reads legacy definitions and reuses their meaning.

## Modules

| Module | Contents |
|---|---|
| `Protocol` | `protocol pSpec`, the plain tree of a legacy specification, and `oracleProtocol pSpec`, its oracle tree. Also `transcriptEquiv`, which identifies runtime paths with legacy full transcripts. |
| `Prover` | `embedProver`, which turns a legacy prover into a focal strategy slot for slot. Also `legacySampler`, the public-coin sampler indexed by legacy challenge rounds. |
| `Verifier` | `embedVerifier` and `embedReduction`. The verifier decides on the decoded transcript. |
| `OracleReduction` | `embedOracleProver` and `embedOracleVerifier` on the oracle tree, for both legacy oracle-output representations (specialized to legacy spec `[]ₒ`). `OracleMap.ofLegacySimulation` turns a legacy output-oracle simulation into an oracle map without needing an `Inhabited` instance on response types. |
| `Execution` | The common outcome, the execution correspondence and its logged form. |
| `OracleExecution` | The execution correspondence on the oracle tree: transport of oracle-tree strategies to the plain tree, the transcript read off a run, and `oracleFinalize`. |
| `Security` | The completeness, soundness and knowledge-soundness transfers, the legacy transcript prefix of a full prefix, and the round-by-round transfers. |
| `OracleSecurity` | The completeness, soundness and round-by-round transfers for the embedded oracle verifier on the oracle tree. |
| `OracleKnowledge` | The straight-line knowledge-soundness transfers for the embedded oracle verifier on the oracle tree, with the logged form of the oracle execution correspondence. Transport of completeness and knowledge soundness along an equality of protocol trees. |
| `LiftContext` | Embedding a prover, verifier or reduction commutes with lifting its context. |
| `SpecAppend` | Message-query routing and challenge indices for the two halves of an appended specification. |
| `OracleAppend` | The oracle tree of an appended legacy specification: chains of message and challenge nodes, transcript decoding, message-query routing, and the uniform challenge oracle of the parts. |
| `PureSlots` | Pure challenge slots of legacy provers are preserved by appending, the identity, context lifting and sequential composition. |
| `SRKeys` | The correspondence between legacy challenge keys and salted challenge nodes. |
| `SRTable` | Equality in distribution of lazy sampling and eager uniform tables with no ambient oracles. |
| `SRRoute` | Translation of keyed queries to legacy moves in challenge-log order. |
| `SRCompletion` | Reconstruction of a path and a transcript from prover messages and a fixed challenge table. |
| `SRLegacyRun` | Execution of the legacy state-restoration game with a fixed challenge table. |
| `SRNativeRun` | Execution of the salted interaction-layer game with a fixed challenge table. |
| `SRPlainExtractor` | Conversion between reduction and interactive-proof extractors with no ambient oracles. |
| `SRBridge` | Translation of a single-salt prover to the legacy game with the same move budget. |
| `SRInverse` | Translation of a legacy prover to the keyed game. |
| `SRTransfer` | Transfer of state-restoration soundness and knowledge soundness from the legacy game under the uniform-table hypotheses. |
| `SRReverse` | Transfer of both guarantees back to the legacy game under the same hypotheses. |

## The common outcome

An interaction-layer run of a plain tree produces an `Outcome`: the runtime path, the
prover's output and the verdict `Option T`. A legacy run produces a value of `OptionT`, where
rejection is missing mass. The two are compared through

```lean
finalize : Outcome plainRoles (protocol pSpec) (fun _ => StmtOut × WitOut) StmtOut →
  LegacyResult pSpec StmtOut WitOut
-- LegacyResult = Option ((FullTranscript pSpec × StmtOut × WitOut) × StmtOut)
```

`finalize` decodes the transcript of an accepted run and maps a rejected run to `none`. Each
security transfer compares the legacy probability of an event with the interaction-layer measure
of the event "accepted, and the legacy event holds". Rejection is never treated as missing mass.

Challenges are routed through `challengeReindex`, which answers the challenge node of each
interaction-layer round with the legacy challenge oracle of the same round. Its probabilistic
form is `plainChallengeImpl chImpl`.

## Execution correspondence

- `finalize_observeWith_counterpartFirst` is a program equality. In the counterpart-first
  schedule, the finalized interaction-layer run of an embedded reduction is the legacy run after
  reindexing. It holds for every legacy prover.
- `simulateQ_finalize_runOutcome` gives the same program equality in the default schedule. It
  assumes `PureChallengeSlots`: every `receiveChallenge` is `pure`.
- `experiment_finalize_runOutcome_evalDistEq` and `evalDist_experiment_finalize_runOutcome` hold for
  every prover. They state the equality in distribution and as measures, under any measurable
  structure. The proof moves challenge draws past the prover's effects, which works because
  `plainChallengeImpl` is stateless.
- `runEq_ambientLogged_prover` is the logged form of the prover phase. `ambientLogged` logs a
  program's queries and keeps the shared-oracle entries. `run_ambientLogged` shows that this log
  is the one that `logImpl impl` keeps in the experiment state. The logged prover-sampler run of
  an embedded prover therefore has the distribution of the legacy logged prover run, jointly with
  its shared-oracle log and the final state, from every state. The proof reuses the
  challenge-moving argument with `logImpl impl` as the shared implementation.

## Security transfers

Legacy relations and languages are sets, and the interaction-layer notions take sets, so the
bridge passes them unchanged. The embedded games take the ambient oracle `world` and the draw
`draw := plainChallengeImpl (_root_.ProtocolSpec.challengeQueryImpl (pSpec := pSpec))`.
The completeness and non-adaptive experiments run over `world.prod (.ofStateless draw)`.

**Completeness** (`completeness_iff`). For a legacy reduction `R`, the following are equivalent:

- `(embedReduction R).completenessUsing world draw relIn relOut ε`
- `R.completeness world.init world.impl relIn relOut ε`

The interaction-layer completeness takes the prover's output statement and witness directly,
and requires the verifier's statement to equal the prover's. This matches the legacy event
`(stmtOut, witOut) ∈ relOut ∧ prvStmtOut = stmtOut`.

**Soundness** (`nonAdaptiveSoundness_iff`). For a legacy verifier `V`, the following are equivalent:

- `(embedVerifier V).nonAdaptiveSoundnessUsing world draw langIn langOut ε`
- Legacy soundness for `V` lifted into the shared-oracle and private-coin interface, with
  `world.init`, `world.withImports.impl`, the original languages and error `ε`.

Each direction translates every adversary of one layer into the other.

- A legacy prover becomes an interaction-layer prover through `embedProver`.
- An interaction-layer prover with any output family first has its outputs replaced by a fixed
  statement `t₀` and the trivial witness (PolyFun's `Strategy.mapOutput`). It then becomes the legacy prover
  `translate`, whose state is the remaining strategy and whose output is the strategy's output.
  `embedProver_translate` shows that embedding the translation gives back the strategy. If
  `StmtOut` is empty, nothing is accepted and the bound holds trivially.

Neither transfer needs `PureChallengeSlots`, because both use the distributional correspondence.

**Knowledge soundness** (`nonAdaptiveKnowledgeSoundnessWithExtractor_iff`,
`nonAdaptiveKnowledgeSoundness_iff`). For a legacy verifier `V` and a legacy straight-line extractor
`E`, the following are equivalent:

- `(embedVerifier V).nonAdaptiveKnowledgeSoundnessWithExtractorUsing world draw
  relIn relOut knowledgeOutputDecoder (liftExtractor E) ε`
- Legacy knowledge soundness for the lifted verifier and `combinedExtractor E`, with
  `world.init`, `world.withImports.impl`, the original relations and error `ε`.

The non-adaptive definitions put the measurable structure `⊤` on the whole extraction product
`StmtIn × Outcome × Option WitIn`. The prover's output family is `fun _ => StmtOut × WitOut`.
The judgement from `knowledgeOutputDecoder` checks the verifier's statement with the prover's
output witness, as the legacy bad event does, and the extractor reads that witness.
`liftExtractor E` runs `E` on the decoded transcript and passes it the decoded output witness of
type `WitOut`, and `lowerExtractor` is its inverse, so the existential notions are also
equivalent.

Both layers' games end with the same phase, `knowledgeTail`: the logged verifier run, then the
extractor after acceptance. `legacy_exec_run` and `extractionGame_embed` are the program
equalities that split each game into its logged prover phase and `knowledgeTail`.
`prEvent_legacy_knowledge` combines them with `runEq_ambientLogged_prover`. It shows that the
legacy probability of the bad event equals the interaction-layer measure of the bad set.
Interaction-layer adversaries are translated with `translate`, which keeps their outputs.

Neither transfer needs a hypothesis on the extractor. Different schedules interleave
challenge entries and shared-oracle entries in a run's log differently. An extractor that read
the interleaving could tell the two executions apart, and a transfer would need it to be
`ChallengeMoveInvariant`. Both layers, however, give the extractor only the shared-oracle part
`QueryLog.fst` of the prover's log. Every such function is invariant
(`challengeMoveInvariant_comp_fst`, `challengeMoveInvariant_extractor`).

### Round-by-round soundness and knowledge soundness

The interaction layer states round-by-round notions over full prefixes `(sp, hist)`: a cursor
spine `sp` into `protocol pSpec` with the runtime moves `hist : PartialTranscriptAt plainRoles sp`. The
legacy layer states them over transcript prefixes `Transcript j pSpec`.

`legacyPrefix sp hist : (j : Fin (n + 1)) × Transcript j pSpec` is the legacy transcript prefix
that a full prefix decodes to. Its lemmas carry the correspondence:

- `legacyPrefix_root`: the empty full prefix is round `0` with the empty transcript.
- `legacyPrefix_complete`: a terminal full prefix is round `n` with the decoded transcript.
- `prefixFrom_step`: a full prefix ending at a node is at some round `j < n` with that node's
  move type. One move `x` extends the legacy transcript to `tr.concat (plainMoveEquiv _ _ x)`.
  At a challenge node, `challengeRound 0 n _` sends the node's challenge to the legacy
  challenge index `⟨j, _⟩`. The draw `sampleAt` at the node under
  `plainChallengeImpl challengeQueryImpl` is the legacy draw `$ᵗ pSpec.Challenge ⟨j, _⟩`,
  transported along the move type (`sampleAt_plainChallengeImpl`).

Both round-by-round transfers take `world := StatefulOracle.mk σ init impl` with
`[Nonempty σ]` and the draw above. On the interaction side, the terminal condition uses
`impl` at every possible state, independently of `init`. At node `c`, both transfers use the
legacy error of that node's round, `ε (challengeRound 0 n (Nat.zero_add n) c)`.

**Round-by-round soundness** (`embedVerifier_rbrSoundnessUsing`, `rbrSoundness_of_embedVerifier`,
`rbrSoundness_iff`). For a legacy verifier `V` and `ε : pSpec.ChallengeIdx → ℝ≥0`:

- `V.rbrSoundness init impl langIn langOut ε` and
  `hcert : ∀ S : V.StateFunction init impl langIn langOut, StateTerminalCertificate S` give
  `(embedVerifier V).rbrSoundnessUsing world draw langIn langOut
  (fun c => ε (challengeRound 0 n _ c))`.
- The converse holds for every `init`, without a certificate.

`embedStateFunction S hS` sends a legacy state function `S` with an all-state terminal
certificate `hS` to the state at the legacy prefix.
`legacyStateFunction` sends an interaction-layer state function to the legacy state "every full
prefix with this legacy prefix is in the state". Each per-prefix bound is the other layer's bound
at the corresponding prefix: the event is the image of the legacy event under the reindexed
challenge draw.

**Round-by-round knowledge soundness** (`embedVerifier_rbrKnowledgeSoundnessUsing`,
`rbrKnowledgeSoundness_of_embedVerifier`, `rbrKnowledgeSoundness_iff`). The interaction-layer
verifier and the legacy verifier use the same sets of pairs, `relIn : Set (StmtIn × WitIn)`
and `relOut : Set (StmtOut × WitOut)`.

- `V.rbrKnowledgeSoundness init impl relIn relOut ε` and a `KnowledgeTerminalCertificate` for
  every legacy knowledge state function give
  `(embedVerifier V).rbrKnowledgeSoundnessUsing world draw relIn relOut
  (fun c => ε (challengeRound 0 n _ c))`. The function `embedKnowledgeStateFunction` uses
  `WitMid (legacyPrefix sp hist).1` as the witness at a full prefix and reindexes the legacy
  extractor `E` to give the interaction-layer extraction functions.
- With `[Nonempty WitIn]`, the converse holds for every `init`. It does not transport extractors
  (departure 16).

**All-state terminal certificates** (`Security.lean`). The terminal obligation of an
interaction-layer state function quantifies over every ambient state; the legacy one is stated
for a fresh `init` state (departure 15). The certificates restate the legacy terminal field for
every ambient state:

- `StateTerminalCertificate S`: on a full transcript where `S` is false, legacy `verify` accepts
  into no output in `langOut` from any ambient state.
- `KnowledgeTerminalCertificate K`: if legacy `verify` can accept an output related to `wo` from
  some ambient state, then `K` holds at the full transcript of the witness extracted from `wo`.

Each certificate holds for every state function in three cases:

| Constructor | Hypothesis | `init` |
| --- | --- | --- |
| `of_support_init` | `∀ st, st ∈ support init` | full support |
| `of_stateIndependent` | the legacy verdict is the same from every ambient state | any |
| `of_guarded` | a `Verifier.GuardedForm` of the legacy verifier | any |

`Layout.rbrSoundnessUsing_of_legacyWith` and `Layout.rbrKnowledgeSoundnessUsing_of_legacyWith` take one
certified state function, or one certified extractor and knowledge state function, with its
bound. The existential transfers take a certificate for every state function. The test
`ArkLibTest/Interactive/Legacy/Security.lean` instantiates them for a guarded verifier with
`σ = Bool` and `init := pure false`, which does not produce the state `true`.

## Oracle reductions

The oracle tree `oracleProtocol pSpec` records each prover message as an oracle: the verifier's
view holds the challenges only, and the decision reads messages and input oracle statements
through the oracle families. The results below are stated on that tree, for
`embedOracleVerifier V` and `embedOracleProver P`. They are not consequences of the plain
transfers applied to `V.toVerifier`; the plain transfers are an ingredient of their proofs.

### Execution correspondence

The oracle tree and the plain tree have the same rounds, owners and runtime moves.
`toPlainFrom` sends an oracle-tree strategy of either participant to the plain tree, and
`toOraclePath` sends a plain runtime path back. The runner commutes with the transport
(`runWith_toPlainFrom`), as do `Generic.ProverStrategy.simulate` and the sampler. The transport of
the embedded oracle prover is the embedded plain prover (`toPlainFrom_embedOracleProver`).

On the runtime path `tr` of an actual run:

- `viewChallenges_toView`: the challenges in the verifier's view are
  `(oracleDecode pSpec tr).challenges`.
- `pathMessages_oracleMessages`: the data of the message oracles are
  `(oracleDecode pSpec tr).messages`.
- `embedOracleVerifier_verifyWith`: the decision, answered from the input data and the path's
  oracle messages, equals `emptyValue` of legacy `verify` on the decoded challenges under
  `simOracle2 []ₒ oStmt (oracleDecode pSpec tr).messages`. Because `OracleVerifier` has no ambient
  oracle, this is a value equation.
- `embedOracleVerifier_outputMap_f`: the output data are
  `V.materializeOutput (oracleDecode pSpec tr).challenges oStmt (oracleDecode pSpec tr).messages`.

The common result is

```lean
oracleFinalize : Outcome oracleRoles (oracleProtocol pSpec)
    (fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) (StmtOut × (∀ i, OStmtOut i)) →
  LegacyResult pSpec (StmtOut × (∀ i, OStmtOut i)) WitOut
```

It keeps the prover's output statement, output oracle data and witness, and the verifier's output
statement and output oracle data, as legacy `OracleReduction.run` does. The verifier's output
data come from its output map, so both legacy output-oracle representations are covered.

- `oracleFinalize_observeWith_counterpartFirst` is the program equality for every legacy oracle
  reduction `R`: the finalized counterpart-first oracle outcome of
  `embedOracleVerifier R.verifier` against `embedOracleProver R.prover stmt oStmt wit` is
  `(R.run stmt oStmt wit).run`.
- `simulateQ_oracleFinalize_run` gives the same equality for the default run
  `(embedOracleVerifier R.verifier).run`, after `oracleChallengeReindex`, under
  `PureChallengeSlots R.prover`.
- `experiment_oracleFinalize_run_evalDistEq` and `evalDist_experiment_oracleFinalize_run` state
  the equality in distribution and as measures, under `oracleChallengeImpl chImpl`, for every
  reduction.
- `oracleObserveWith_embed`, `simulateQ_embedOracleVerifier_run` and
  `experiment_embedOracleVerifier_run` compare an oracle run against any oracle-tree prover with
  the plain run of `embedVerifier V.toVerifier` against the transported prover. The oracle
  outcome is the plain outcome with its path read back by `toOracleOutcome`.

### Security transfers

The oracle notions use `OracleVerifier.nonAdaptiveModel` with
`oracleChallengeImpl challengeQueryImpl`. Statements are pairs `(stmt, oStmt)`; legacy oracle
notions are defined through `V.toVerifier`.

- `oracleCompleteness_iff`: completeness of the embedded oracle reduction for the honest-output
  judgement is legacy `R.completeness`.
- `oracleNonAdaptiveSoundness_iff`: non-adaptive soundness of `embedOracleVerifier V` against every
  oracle-tree prover is legacy `V.soundness`. An oracle-tree prover is transported to the plain
  tree; a legacy prover embeds as `embedOracleProver`.
- `oracleAcceptanceAgrees`: the oracle verifier's `validAcceptance` agrees with legacy `verify`
  on the decoded transcript. The generic round-by-round transfers of `Layout` then give
  `embedOracleVerifier_rbrSoundnessUsing`, `rbrSoundness_of_embedOracleVerifier`,
  `embedOracleVerifier_rbrKnowledgeSoundnessUsing` and
  `rbrKnowledgeSoundness_of_embedOracleVerifier`, with the certificate hypotheses of the plain
  transfers, for the state functions of `V.toVerifier`.

### Straight-line knowledge soundness

`OracleKnowledge` states the straight-line transfers for `embedOracleVerifier V` (with the legacy
spec specialized to `[]ₒ`). Its proofs restate non-adaptive knowledge soundness of the oracle
verifier with `OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_iff` in the non-adaptive
straight-line oracle interface `OracleVerifier.nonAdaptiveStraightLine`, with the judgement
`(knowledgeOutputDecoderOn (oracleProtocol pSpec)).judgement`: the verifier's output statement and
output oracle data, with the prover's output witness. Because `OracleVerifier` has no ambient
oracle, the oracle extractor takes no world-query logs (`liftOracleExtractor` passes empty logs and
answers coins through `coinsOfPlain`).

- `runEq_ambientLogged_oracleProver`: for every starting state, the decoded logged prover-sampler
  run on the oracle tree agrees in distribution with the decoded logged run of the transported
  prover on the plain tree, including the transcript, prover output, shared-oracle log and final
  shared state. With `runEq_ambientLogged_prover` it reaches the legacy logged prover run.
- `oracleExtractionGame_embed`: the challenge-only experiment of the oracle extraction game against
  `adv.simulate coinsOfPlain` agrees in distribution with the legacy experiment of the logged run
  followed by `knowledgeTail` for `V.toVerifier` (both shared-oracle logs are empty at `[]ₒ`). The
  proof uses `embedOracleVerifier_verifyWith` and `queryLog_emptySpec0_eq_nil`.
- `liftOracleExtractor` decodes the oracle transcript with `oracleDecode`; `lowerOracleExtractor`
  reads a legacy transcript back with `(oracleTranscriptEquiv pSpec).symm`.
- `oracleNonAdaptiveKnowledgeSoundnessWithExtractor_iff`: a legacy straight-line extractor `E`
  certifies knowledge soundness of `embedOracleVerifier V` exactly when it certifies legacy
  `V.knowledgeSoundnessWith`, with the same relations and error. A rejected run yields no witness
  and an explicit extraction failure stays in the bad event, in both layers.
  `oracleNonAdaptiveKnowledgeSoundness_iff` is the existential form.

The outcome-marginal obligation is the core's `OracleVerifier.nonAdaptiveStraightLine_marginal`.

### Output-oracle simulations

`OracleMap.ofLegacySimulation S challenges p` is the oracle map of a legacy
`OracleOutputSimulation`. Its data map is the legacy materialization and its queries follow
`S.simulateOutputQuery`. `simulateQ_ofLegacySimulation_impl` states that answering a query from
realized data is answering `simulateOutputQuery` under `simOracle2`. `legacyOutputMap V` is the
oracle map of `V`'s output semantics read as a simulation.

## Departures

These entries continue the numbered departures of
[`IMPLEMENTATION-NOTES.md`](../interaction-rebuild/IMPLEMENTATION-NOTES.md) for the security
transfers of this embedding. They state each hypothesis or choice beyond the legacy statement.
[`departures.md`](departures.md) indexes all entries, and records the oracle correspondence gap
and its resolution.

### 14. The knowledge transfer needs no extractor-invariance premise

The plan for the legacy embedding expected the knowledge-soundness transfer to assume that the
extractor is invariant when challenge queries move relative to shared-oracle queries in the
prover's log. Two executions of the same run under different schedules interleave the two kinds of
entries differently, and the transfer moves challenge draws past the prover's effects. The code
states this property as `ChallengeMoveInvariant` (`Legacy/Execution.lean`). It does not assume it,
because both layers hand the extractor only `QueryLog.fst` of the prover's log: legacy
`knowledgeSoundnessWith` passes `proveQueryLog.fst`, and the core's `Verifier.runWithLog` passes
`proveLog.fst` (see `runWithLog_fst`). Every function of that projection is invariant
(`challengeMoveInvariant_comp_fst`, `challengeMoveInvariant_extractor`). The proof keeps the
shared-oracle log in the experiment state (`logImpl`), so the challenge-moving argument of the
unlogged correspondence applies unchanged (`runEq_ambientLogged_prover`).

`nonAdaptiveKnowledgeSoundnessWithExtractor_iff` and `nonAdaptiveKnowledgeSoundness_iff` therefore
have the legacy statement's hypotheses only. They fix an instantiation of the core notion: the
prover's output family is `fun _ => StmtOut × WitOut`, the judgement is
`(knowledgeOutputDecoder).judgement` (the verifier's statement with the prover's output witness),
the extractor reads that witness, and the non-adaptive definitions put the measurable structure
`⊤` on the whole extraction product. The access budget is `0`, which the non-adaptive straight-line
interface meets. The qualification of entry 6 does not arise, because
`nonAdaptiveStraightLine_marginal` gives marginal preservation for every extractor.

### 15. Round-by-round transfers into the interaction layer assume all-state terminal certificates

`embedVerifier_rbrSoundnessUsing`, `embedVerifier_rbrKnowledgeSoundnessUsing`, `rbrSoundness_iff`,
`rbrKnowledgeSoundness_iff`, their oracle forms and the `Layout` transfers assume an all-state
terminal certificate (`StateTerminalCertificate`, `KnowledgeTerminalCertificate`). The terminal
obligation of an interaction-layer state function, `fullTranscript`, refutes `validAcceptance`. That
predicate holds when the verifier can accept *from some ambient state*. The legacy terminal
obligation, `toFun_full`, bounds the acceptance probability from a fresh state drawn by `init`.
A legacy state function therefore says nothing about states that `init` cannot produce, and the
full-transcript condition needs them covered. The certificate is the legacy terminal field restated for
every ambient state; the core terminal obligation is unchanged.

The certificate holds when `init` can produce every ambient state (`of_support_init`), when the
legacy verdict does not depend on the ambient state (`of_stateIndependent`), and for every
guarded verifier (`of_guarded`). The last two hold for any `init`, such as `init := pure false`
on `Bool`.

The transfers out of the interaction layer need no certificate: an interaction-layer leaf
obligation covers every ambient state, hence every state that `init` draws.

### 16. Round-by-round knowledge soundness out of the interaction layer goes through induced languages

`rbrKnowledgeSoundness_of_embedVerifier` and `rbrKnowledgeSoundness_iff` assume
`[Nonempty WitIn]`, and the converse direction does not transport the extractor. Interaction-layer
witnesses are indexed by full prefixes. Protocols live in `Type 1`, so a legacy intermediate
witness family `WitMid : Fin (n + 1) → Type` cannot quantify over the spines that decode to a
round. The proof therefore discards the witnesses. `languageStateFunction` sends a knowledge
state function to a state function for the induced languages `relIn.language` and
`relOut.language`, whose round-by-round soundness transfers by `rbrSoundness_of_embedVerifier`.
The legacy `Verifier.rbrSoundness_implies_rbrKnowledgeSoundness` then gives round-by-round
knowledge soundness with a classically chosen extractor. That lemma needs `Nonempty WitIn`.

Neither layer constrains its round-by-round extractor beyond the state-function obligations, so
the existential notions are still equivalent. A statement that names a particular
interaction-layer extractor is not transported back.
