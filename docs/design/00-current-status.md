# Current status

**Last reviewed:** 2027-01-01 for [legacy protocol coverage](#legacy-oracle-reduction-layer)
and [measured extraction for FRI and WHIR](#interaction-layer-security), 2026-11-04 for the
rest of this page.

**Scope:** the supported dependency baseline, what the interaction
layer (`ArkLib/Interactive/`) provides on `main`, and the legacy-layer results that
bear on it. The
[README](../../README.md#two-layers) gives an overview of the two layers,
[Limitations of the legacy layer](legacy-layer-limitations.md) explains why the
interaction layer replaces it, and the [roadmap](../../ROADMAP.md#priority-replace-the-legacy-layer)
holds the migration plan. Protocol-level status for readers
outside the framework is on the public [roadmap](../../ROADMAP.md); remaining interaction-layer
design work is in the [design roadmap](05-roadmap.md).

The interaction core, its logged execution and oracle composition have landed; the
[ArkLib tables](#arklib) list them. On top of them the interaction layer now has these generic
results:

- round-by-round soundness on execution prefixes, and the theorem that it implies soundness;
- round-by-round knowledge soundness through knowledge state functions, backward extraction along
  transcripts, and its composition across a deterministic middle claim;
- the theorem that round-by-round knowledge soundness implies straight-line knowledge soundness,
  with the backward extraction maps as the extractor;
- state-restoration soundness and knowledge soundness on arbitrary protocol trees, from
  round-by-round soundness and knowledge soundness, with per-node errors;
- measured extraction stages: operation-count budgets for the named backward witness maps, and
  the measured forms of the straight-line, state-restoration and Fiat–Shamir knowledge theorems,
  which bound the operation counts of their extractors;
- the Sumcheck with soundness, completeness, round-by-round soundness, and a computable
  verifier and honest provers.

The knowledge, state-restoration and measured-extraction results are generic definitions and
theorems. Sum-check, checked Sum-check, the zero-check reduction and the zero-check are
round-by-round knowledge sound with witness `Unit`, which follows from their round-by-round
soundness (`Sumcheck.Summand.sumcheck_rbrKnowledgeSoundness`,
`Sumcheck.Summand.zeroCheckReduction_rbrKnowledgeSoundness` in
`Sumcheck/ZeroCheck.lean`, and the checked and zero-check forms in
`Sumcheck/Checked.lean`). FRI is round-by-round knowledge sound with a computable
extractor (`Fri.fri_rbrKnowledgeSoundness`), and batched FRI is round-by-round knowledge
sound with an extractor that decodes the input words noncomputably
(`Fri.batchedFri_rbrKnowledgeSoundness`). The interaction-layer Sumcheck used to
instantiate the knowledge notions by transfer from the legacy layer; a PR of 2026-12-10 removed
those transfers with the rest of the old interaction-layer Sumcheck. FRI also has a measured
knowledge state function (`Fri.friMeasuredKnowledgeStateFunction`), whose composed
extraction program fits the budget `extractCostBound n s d d`, and the verifier of `fri` is
straight-line knowledge sound with that extractor and budget
(`Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources`).
The round-by-round theorems imply non-adaptive knowledge soundness. A test applies
`Choreo.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness` to two rounds of Sum-check.
`Spartan.spartan_nonAdaptiveKnowledgeSoundness` applies
`OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness_le` to the whole protocol.
`Spartan.spartan_nonAdaptiveKnowledgeSoundnessWithExtractor` also identifies the extractor.

Like FRI, WHIR has measured straight-line knowledge soundness. WHIR also instantiates the
[measured state-restoration and Fiat–Shamir knowledge theorems](#interaction-layer-security).
The interaction layer has no rewinding extractor yet. Its state-restoration game adds no salt
of its own. A protocol can include salts in prover messages. No dedicated theorem covers a game
with a separate prover-chosen salt field per round.

A rework of the interaction layer's interfaces is proposed and not yet merged. Records
[D10](interaction-rebuild/D10-relations-on-data.md),
[D11](interaction-rebuild/D11-plain-interfaces-and-one-transcript.md) and
[D12](interaction-rebuild/D12-resources-and-rewinding.md) make relations plain sets and make
statement, witness and output types plain. The verifier decides on one transcript, oracle
security is stated through `toPlain`, and adversary and extraction models gain resources. D12 also
designs the rewinding extractor. The first rework PR, #1698 (renames), has merged; the other
rework PRs are planned, in the [order of work](interaction-rebuild/README.md#interface-rework). The
tables below describe `main`.

No declaration under `ArkLib/` depends on `sorryAx`; `lake exe axiomsweep --check` enforces this.

## Supported baseline

The exact dependency revisions are in [`lake-manifest.json`](../../lake-manifest.json) and the
toolchain in [`lean-toolchain`](../../lean-toolchain); the supported Lean version is `v4.37.0`.

| Repository | Role |
|---|---|
| VCVio | direct ArkLib dependency |
| CompPoly | direct ArkLib dependency (computable polynomials) |
| PolyFun | transitive dependency; revision selected and tested by VCVio |

ArkLib does not override PolyFun independently. A later PolyFun update reaches ArkLib only after
VCVio advances and validates its pin. ArkLib's PMF probability surface is retired; new observation
boundaries use VCVio measure semantics.

## Capability status

### PolyFun

| Capability | Status | Primary evidence |
|---|---|---|
| Failure-to-return mass boundary | available | `evalDistWithFailure` in `PolyFun.Control.Monad.Measure.WithFailure`, which keeps missing runtime mass separate from rejection |
| Typed interaction trees and complete paths | available | `Interaction.TypeTree`, `TypeTree.Path`, append and path execution |
| Node contexts, schemas, and decorations | available | `TypeTree.Node.Context`, `TypeTree.Node.Schema`, decoration maps and context morphisms |
| Syntax, shapes, strategies, and executions | available | `SyntaxOver`, `ShapeOver`, `StrategyOver`, `InteractionOver` |
| Two-party execution and composition | available | roles, focal/counterpart strategies, dependent composition, factorization |
| Partial syntactic paths | available | `PFunctor.FreeM.Cursor`, cursor composition and terminal-path bridges |
| Restriction along a cursor | available | displayed-algebra child projections and decoration restriction |
| Cursor decomposition through append | available | `Cursor.AppendView`, split/join, residual and restriction laws |
| Finite dependent chains | available | `TypeTree.Chain.then`, path split/join, strategy composition, reassociation |
| Generic causal trace transducer | **missing** | no `Transducer` module at the supported pin |
| Operational `DynSystem.Prefix` concatenation | client-gated | add only if an operational-machine client cannot use ordinary monadic sequencing |

The cursor and `TypeTree.Chain` work was merged in PolyFun PRs
[#43](https://github.com/Verified-zkEVM/PolyFun/pull/43),
[#58](https://github.com/Verified-zkEVM/PolyFun/pull/58),
[#59](https://github.com/Verified-zkEVM/PolyFun/pull/59),
[#64](https://github.com/Verified-zkEVM/PolyFun/pull/64), and
[#66](https://github.com/Verified-zkEVM/PolyFun/pull/66).

One compositional boundary remains load-bearing. Pure suffix construction factors under a lawful
monad. General effectful suffix construction requires `LawfulCommMonad`; ordinary `StateT` does not
satisfy that requirement. ArkLib states stateful sequential results using explicit state threading
and history-dependent suffix theorems (#891's split theorem preserves effect order without a
commutativity assumption). It must not restore the legacy unrestricted composition claim.

### VCVio

| Capability | Status | Reuse in ArkLib |
|---|---|---|
| Handler construction and composition | available | build source interpreters and substitution from `QueryImpl` and handler laws |
| Tracing, logging, caching, and cost instrumentation | available | reuse `withTrace*`, `withLogging`, and existing erasure/failure bridges |
| Query and resource accounting | available | reuse query bounds, `ResourceProfile`, `QueryCost`, and charge functions `spec.Domain → ω` |
| Stateless weighted handler substitution | available | `WorstCaseCostBound.simulateQ` in `VCVio.OracleComp.QueryTracking.CostModel.Simulation`; transfers bounds through stateless handlers with per-query completed-run budgets; availability and termination are separate |
| Named measured programs and composition | available | `MeasuredProgram`, `BudgetedProgram`, and `MeasuredProgram.comp` in PolyFun's `PolyFun.PFunctor.Free.Cost.Measured`, with the oracle-cost lemmas in `VCVio.OracleComp.QueryTracking.MeasuredProgram`. Both instruction traces run and weighted budgets add. Views, answers and pure work remain uncharged |
| Cost-aware reductions | available, cost-only | reuse `SecurityGame.ReductionWithCost`; add no parallel cost hierarchy |
| Closed probability semantics | available | VCVio's native `Measure`/kernel semantics; ArkLib's PMF surface is retired (#913) |
| Probabilistic responders and wired machines | available | reuse `ProbResponder`, oracle strategies, and machine runs |
| Strict oracle-PPT certificates | available | reuse ranked resources and `HandlerCertificate` |
| Shared-ROM Merkle extraction | available | adapt the primitive theorem; do not restate its game in ArkLib |
| Runner-produced resumable execution artifact | available | `StatefulOracle`, `StatefulOracle.RunResult`, `run`, `resume`, `GeneratedBy` in `VCVio.OracleComp.StatefulOracle.Basic`; used by `executeWithRuntime` |
| Certified query-trace transducer specialization | **missing** | waits on the generic PolyFun transducer |
| General conditioning/dynamic-programming facade | not needed so far | see below the table |
| Error-bearing and cost-bearing reduction package | incomplete | `ReductionWithCost` handles cost; later clients still need explicit additive/substitution error transport |

The interaction-layer state-restoration proofs use the cached `randomOracle`, `IsQueryBoundP` and
worst-case cost bounds directly, without a general conditioning facade. Add a facade only for a
client that needs it.

A core verdict is an `Option`: `none` is rejection. An oracle verifier queries only its input and
message oracles, with no ambient oracle, so its decision is a pure `Option` value
(`OracleVerifier.verifyWith`). The core keeps missing runtime mass separate from rejection.
PolyFun supplies the failure-to-return mass observed by ArkLib.

These gaps are integration boundaries, not permission to introduce ArkLib-private probability,
trace, or cost semantics. The first client should either add the smallest upstream API or provide a
temporary adapter with an upstream issue and a deletion test.

### ArkLib

The interaction layer is the interaction core under `ArkLib/Interactive/` (namespace
`Interaction`), with acceptance clients under `ArkLibTest/Interactive/`. Its Sumcheck
client lives under `ArkLib/ProofSystem/Sumcheck/`, with acceptance clients under
`ArkLibTest/ProofSystem/Sumcheck/`. Naming follows
[`docs/wiki/interaction-naming.md`](../wiki/interaction-naming.md).

The old generic implementation has been retired. At commit `8472a86f` it consisted of
`ArkLib/Interactive/Oracle/`, `Interactive/Reduction.lean` and
`Interactive/CompositionSoundness.lean`, beside the core's former `Core/` directory. Some of those
paths now hold core modules. The
[migration list](interaction-layer/migration-list.md) maps every deleted module and test to its
core counterpart or records why it was retired.

| Area | Modules under `Interactive/` | Landed in |
|---|---|---|
| Signatures, protocol trees, transcripts and outcomes | `Signature`, `ProtocolSpec`, `Transcript` | #1473, #1564 |
| Provers, passive verifiers and plain execution | `Reduction`, `Execution`, `OracleVerifier` | #1473 |
| Sequential composition | `Composition` | #1473 |
| Finite heterogeneous stage chains | `StageChain` | #1477 |
| Logged execution, queries by move, routing and sent oracle messages | `Oracle/LoggedExecution`, `Oracle/QueriesByMove`, `Oracle/QueriesByMoveLemmas`, `Oracle/Routing`, `Oracle/SentOracles` | #1475, #1567 |
| Weighted cost of routed programs | `Oracle/Cost` | #1476 |
| Completeness, soundness, round-by-round security and extraction interfaces | `Security/Model`, `Security/Completeness`, `Security/Soundness`, `Security/Extractor`, `Security/KnowledgeSoundness`, `Security/RoundByRound/Prefix`, `Security/RoundByRound/Soundness`, `Security/RoundByRound/KnowledgeSoundness` | #1473 |
| Composition soundness | `Security/Composition/Soundness` | #1485 |
| Reduction composition and its completeness | `Composition/Reduction`, `Security/Composition/Completeness` | this branch |
| Composed stage chains and chain completeness | `Oracle/Accepts`, `StageChain/Composed`, `Security/Composition/ChainCompleteness` | this branch |
| Round-by-round soundness implies soundness | `Security/Implications/RoundByRound` | #1486 |
| Round-by-round knowledge soundness implies straight-line knowledge soundness | `Security/Implications/KnowledgeSoundness`, `Choreo/Extraction` | this branch |
| Knowledge composition and measured extraction | `Security/Composition/RoundByRoundKnowledge`, `Security/Composition/KnowledgeStateFunction`, `Security/RoundByRound/MeasuredExtraction` | #1482 |
| Measured composition of state functions | `Security/Composition/MeasuredStages`, `Choreo/MeasuredKnowledge` | this branch |
| State restoration on protocol trees | `Security/StateRestoration/*` | #1647, #1648 |
| Measured state restoration and Fiat–Shamir | `Security/StateRestoration/Measured`, `Security/StateRestoration/MeasuredOfRoundByRound`, `NonInteractive/MeasuredSecurity`, `FiatShamir/MeasuredKnowledgeSoundness` | this branch |
| Agreeing oracle verifiers | `Security/Agreement` | #1484, #1717 |
| Context lifting and security transfers | `LiftContext`, `Oracle/LiftContext` | this branch |
| Step-by-step inductive RBR soundness certificates | `Security/RoundByRound/Tree` (`RBRSoundnessTree`) | #1715 |
| Mode-indexed choreographies, projections, erasure, and sequential composition | `Choreo/Context`, `Choreo/Basic`, `Choreo/Projection`, `Choreo/Erase`, `Choreo/Composition` | #1716, #1717 |
| Stage-chain RBR soundness and knowledge composition | `Security/Composition/RoundByRoundSoundness` (`StageChain.RbrSoundnessStages`, `StageChain.RbrKnowledgeStages`) | #1718 |
| Bad events at challenge lines ([D16](interaction-rebuild/D16-security-alongside-scripts.md)) | `Security/RoundByRound/BadEvents`, `Security/Implications/BadEvents` | #1735 |

For run laws, see [context lifting along lenses](interaction-layer/lift-context.md).

Oracle bundles, their constructors and the oracle maps between them are in
[`ArkLib/Relation/OracleBundle.lean`](../../ArkLib/Relation/OracleBundle.lean), beside
`OracleInterface`, because they depend on no protocol tree.

FRI on the interaction layer is written as `Choreo` scripts in `ArkLib/ProofSystem/Fri/`
([D17](interaction-rebuild/D17-fri.md)). The whole protocol is one `protocol` block, `fri`, that
repeats the fold rounds and then runs the final fold and the query round. `fri_completeness`
(#1737) proves perfect completeness on codewords for every challenge oracle. `fri_rbrSoundness`
and `fri_nonAdaptiveSoundness` (#1737) prove round-by-round soundness and soundness for inputs outside the
strict `δ`-neighborhood of the initial code, with uniform challenges. Each round is proved
secure on its own, and the proofs compose them as the block composes the rounds. The round-by-round
error is `foldingError i` at the challenge of fold `i` and `ENNReal.ofReal (1 - min θ δ) ^ l` at
the query vector. The soundness error of a whole run is
`∑ i, foldingError i + ENNReal.ofReal (1 - min θ δ) ^ l`. `fri_closeCompleteness` proves
completeness for input words that are `δ`-close to a polynomial of degree less than
`2 ^ (∑ j, s j) * d`, with error `completenessError s δ l = 1 - (1 - min 1 (2 ^ s 0 * δ)) ^ l`:
each of the `l` query positions hits a corrupted fiber of the first fold with probability at most
`2 ^ s 0 * δ`. `fri_rbrKnowledgeSoundness` proves round-by-round knowledge soundness with the same
errors
([D17, section 8](interaction-rebuild/D17-fri.md#8-round-by-round-knowledge-soundness)). Its
input relation holds at a polynomial of degree less than `2 ^ (∑ j, s j) * d` whose evaluation is
`δ`-close to the input word. Its computable extractor, `extractPolynomial`, interpolates the input
word on the first positions at which every fold check passes, following the recovery argument of
GMW25, Corollary 5.6. Its recovery lemma states agreement on the passing positions, without the
corollary's binding. The extractor,
scan and interpolation together, is also a measured program over the arithmetic instruction set
with a per-kind instruction budget (`Fri.extractBudgetedProgram`,
[D17, section 8.6](interaction-rebuild/D17-fri.md#86-what-is-not-proved)). The measured state
function `Fri.friMeasuredKnowledgeStateFunction` pairs a named state function for `fri`
with a guarded leaf with its stage programs, and carries that program as its only charged stage
(
[D17, section 8.7](interaction-rebuild/D17-fri.md#87-the-measured-state-function)). Its stage
programs compute its extraction, and along every transcript they cost at most
`extractCostBound n s d d` for each kind of instruction. The verifier of `fri` is straight-line
knowledge sound with this extractor and budget, and with the path sums of `Fri.friRbrError` as
its error (`Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources`). The error is at most the error of
`Fri.fri_nonAdaptiveSoundness` (`Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources_le`). A state-restoration
knowledge theorem for `fri` with this extractor and budget is intended, not existing. Choreo
provides a measured state-restoration theorem for a named extractor
(`Choreo.toPlain_srKnowledgeSoundnessWithResources`). WHIR applies it. FRI still needs to
establish its hypotheses for `Fri.friMeasuredKnowledgeStateFunction`.

Batched FRI on the interaction layer is in `ArkLib/ProofSystem/Fri/Batched/`
([D17, section 9](interaction-rebuild/D17-fri.md#9-batched-fri), #1737). The block `batchedFri`
runs the batching round and then `fri`. The batching round sends a seed `x`, and FRI runs on the
virtual combined word `∑ i, G x i • f i` for a generator `G`. `batchedFri_completeness` proves
perfect completeness for input words that are evaluations of polynomials of degree less than
`foldingDegree s d 0`. `batchedFri_rbrSoundness` and `batchedFri_nonAdaptiveSoundness` prove round-by-round
soundness and soundness for input tuples that are not jointly `δ`-close to the initial code `C`.
The soundness error is
`caError G C δ δ + ∑ j, foldingError j + ENNReal.ofReal (1 - min θ δ) ^ l`.
`batchedFri_nonAdaptiveSoundness_of_caError_le` replaces `caError G C δ δ` with any upper bound.
`batchRound_closePerfectlyComplete` proves that the batching round takes input words jointly
`δ`-close to the code to FRI's relation on close inputs, at every radius. The round theorems of
`Fri/Batched/Generators.lean` bound the probability that the combined word lands within relative
distance `δ` of the code (the closed language of `closeFoldRel`), and the file instantiates them
and the whole-protocol theorem for the affine-space, powers and multilinear generators, with the correlated-agreement bounds of BCIKS20 and the multilinear bounds in the
unique-decoding and Johnson regimes.
`batchedFri_rbrKnowledgeSoundness` proves round-by-round knowledge soundness with the same errors
([D17, section 9.4](interaction-rebuild/D17-fri.md#94-knowledge-soundness)). Its input relation
`batchedProximityRelation` holds at polynomials of degree less than `2 ^ (∑ j, s j) * d` whose
evaluations are jointly `δ`-close to the input words, and its language is the soundness language.
At the batching round the extractor ignores the polynomial that FRI's extractor returns for the
combined word and decodes the input words with `Classical.epsilon`. A computable decoder for
the input words is intended, not existing.

Binary Basefold on the interaction layer is in `ArkLib/ProofSystem/Binius/BinaryBasefold/`
([D18](interaction-rebuild/D18-binary-basefold.md)). The block `basefold` runs `k` blocks of `ϑ`
Sum-check rounds, each ending in a commitment, then the last block, the final check
`s' = eq̃(r, r') · c` and the query phase. `basefold_perfectlyComplete` and
`basefold_completeness` prove perfect completeness from a true claim `s = t(r)` on the commitment
`encode β t`, for `L` of characteristic `2` with `Wⱼ(βⱼ) ≠ 0`. `commitBlock_rbrSoundness` proves
round-by-round soundness of one block, with error `2 / |L|` at each challenge, for languages that
tie the first committed word to at most one multilinear. `basefold_rbrKnowledgeSoundness` proves
round-by-round knowledge soundness of `basefold`, with the uniform sampler, from the claim
`s = t(r)` and a committed word close to the encoding of `t`. It assumes `β₀ = 1`, as [DP24]
does, and `ℓ + R < d` for a basis of length `d`, which omits the paper's endpoint `ℓ + R = d`.
With `ℓ = ϑ(k + 1)`, its errors sum
along a run to at most `ℓ · 2 / |L| + ∑_{b ≤ k} ϑ · 2 ^ (ℓ + R - ϑ(b + 1)) / |L|` plus the query
error `(1/2 + 1/(2 · 2^R))^γ` (D18, section 7). No module of the block imports the legacy
Basefold specification or the legacy layer.

Spartan for R1CS on the interaction layer is written as `Choreo` scripts in
`ArkLib/ProofSystem/Spartan/` ([D19](interaction-rebuild/D19-spartan.md), #1760). The
whole protocol is one `protocol` block, `Spartan.spartan`, with seven lines: the prover sends its
witness as an oracle (`Choreo.attachWitness`), then the zero-check round, the first Sum-check, the
row values, the batching challenge, the second Sum-check and the final check run in order.
`eval_spartan` lists the verifier's checks for a full transcript in the paper's order.
`r1csRelation` is the set of pairs `((x, M), w)` where `w` satisfies the instance encoded by
the public input `x` and the matrix tables `M`. For this relation, `spartan_perfectlyComplete`
proves perfect completeness and `spartan_rbrKnowledgeSoundness` proves round-by-round knowledge
soundness.
`spartan_extractAlong` certifies the extractor: its knowledge state function returns
`spartanExtract tr`, the witness table of the oracle message, along every full transcript `tr`.
`spartan_rbrKnowledgeSoundness` forgets this extractor. `spartan_rbrSoundness` and
`spartan_nonAdaptiveSoundness` prove round-by-round soundness and soundness for instances with no satisfying
witness, with error `(4 ℓ_m + 2 ℓ_n + 1) / |R|` over a finite field with uniform challenges
(`sum_spartanError_le`).
`spartan_nonAdaptiveKnowledgeSoundness` gives the same error bound with the unit decoder.
It bounds the probability that the verifier accepts but extraction fails to produce a
satisfying witness. `spartan_nonAdaptiveKnowledgeSoundnessWithExtractor` allows any output
decoder and names the extractor `spartanStraightLineExtractor`. On acceptance, if the decoder
returns a witness, the extractor ignores it and returns `spartanExtract tr`. The proof applies
`OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundness_le` to the
state function of `spartan_extractAlong` with its output witness pulled back to the decoder's
witness type.

The proofs compose the theorems of the stages, and no result transfers
from the legacy layer. ArkLib deleted the legacy Spartan reductions on the
`ArkLib.OracleReduction` layer, with the legacy Sum-check modules that only they used. Their last
version is at commit
[`2799d53bc6`](https://github.com/Verified-zkEVM/ArkLib/tree/2799d53bc6c119c3f3749283495fe8c396c39be3/ArkLib/ProofSystem/Spartan/).

Sumcheck on the interaction layer is the Sumcheck in
[`ArkLib/ProofSystem/Sumcheck/`](../../ArkLib/ProofSystem/Sumcheck/), which
record [D14](interaction-rebuild/D14-sumcheck-summands.md) describes. The frozen Sumcheck
interaction layer under `ArkLib/ProofSystem/Sumcheck/Interaction/` was deleted first; its last
version is at commit
[`7cd7828303`](https://github.com/Verified-zkEVM/ArkLib/tree/7cd7828303ca4077dcad586709e604a062d9b57e/ArkLib/ProofSystem/Sumcheck/Interaction/).
A PR of 2026-12-10 then removed the Sumcheck core that had replaced it (`indexedVerifier`,
`intervalVerifier`, the compatibility `verifier`, `Sumcheck.Computable` and the legacy
transfers). [`interaction-layer/sumcheck.md`](interaction-layer/sumcheck.md) records what that
core contained and lists the modules under `ArkLib/ProofSystem/Sumcheck/` that stay.

| Result | Evidence | Landed in |
|---|---|---|
| Sumcheck at CompPoly carriers: one `Choreo` round per variable and the `k`-round chain, with perfect completeness and, over a finite integral domain `R` with uniform challenges, RBR soundness and soundness with error `k * deg` over the size of `R`; the chain outputs its final claim for a downstream check | since #1731, the theorems of the next row over `oracleSummand` | #1719 |
| Sumcheck over any summand (`Summand`: public statement, oracles and the law `poly_fix`), with the same completeness and soundness theorems for every summand; each round sends its polynomial in the clear; plain Sumcheck is `oracleSummand` ([D14](interaction-rebuild/D14-sumcheck-summands.md)) | `Summand.round` in `Sumcheck/` (#1731); the loop `Summand.sumcheck` with `Summand.sumcheck_completeness`, `Summand.sumcheck_rbrSoundness`, `Summand.sumcheck_nonAdaptiveSoundness` and `Summand.sumcheck_rbrKnowledgeSoundness` in `Sumcheck/Loop.lean` (this branch, which replaces the stage chain `Summand.chain` of #1731) | #1731, this branch |
| Sum-check with its final check and the zero-check as `Choreo` protocol blocks: `Summand.checkedSumcheck` runs the loop and then `FinalEval.finalCheck`; `Summand.zeroCheck` runs `zeroCheckReduction` (`drawEqPoint`, which draws `τ`, then the loop over `G.eqWeighted`) and then the final check. The two blocks and `zeroCheckReduction` are perfectly complete and round-by-round sound, sound and round-by-round knowledge sound, with the errors composed by `Choreo.rbrSoundnessUsing_bind` and `Choreo.rbrKnowledgeSoundnessUsing_bind` | `Summand.checkedSumcheck_completeness`, `checkedSumcheck_rbrSoundness`, `checkedSumcheck_nonAdaptiveSoundness`, `checkedSumcheck_rbrKnowledgeSoundness`, and the same four for `zeroCheck`, in `Sumcheck/Checked.lean`; the same four for `zeroCheckReduction` in `Sumcheck/ZeroCheck.lean` | this branch |
| Summand combinators: the product `Summand.mul` of two summands with independent oracles, and the summand `c · eq(τ, ·) · G` of zero-checks and Spartan's first Sumcheck (`Summand.eqWeighted`) for the Boolean domain, with the computable `eq` polynomial, its correspondence with `MvPolynomial.eqPolynomial`, its value, its degree bound `1` and its first variable fixed; both get the security theorems of `Summand` ([D14](interaction-rebuild/D14-sumcheck-summands.md) section 6, items 1 and 5) | `Summand.mul`, `Summand.mem_mul_language`, `Summand.eqWeighted`, `Summand.mem_eqWeighted_language`, `Summand.IsFixInvariant.eqWeighted` in `Sumcheck/Summand.lean`; `CMvPolynomial.eqPolynomial`, `CMvPolynomial.fromCMvPolynomial_eqPolynomial`, `CMvPolynomial.eval_eqPolynomial`, `CMvPolynomial.degreeOf_eqPolynomial_le`, `CMvPolynomial.partialEvalFirst_eqPolynomial` in `ToCompPoly/Multivariate/Eq.lean`; `ArkLibTest/ProofSystem/Sumcheck/Combinators.lean` | this branch |

`Summand.sumcheck D k` reduces a claim with `k` variables left to a claim with none. It is a
`protocol` block whose body is one `repeat downward` line over `Summand.round`. Each round sends
the round polynomial and draws a challenge, and the verifier checks that the polynomial sums to
the current target over the domain `D`. The loop's output is the final claim about virtual
oracles over the input oracles; `checkedSumcheck` checks it with `FinalEval.finalCheck`. The
claims carry no witness. From a false input claim, `sumcheck_nonAdaptiveSoundness` bounds by
`k * (deg / |R|)` the probability that the verifier outputs a true final claim, for every prover
and uniform challenges, over a finite integral domain. `sumcheck_completeness` holds for every
challenge oracle, stateful or stateless (`StatefulOracle`), and every type of prover state.
`oracleVerifier_sumcheck` states that the verifier does not depend on the prover state, and
`output_sumcheck_eq_of_verifyWith_eq_some` gives the accepted final claim.

`sumcheck-runtime` runs the honest prover of the two-round loop at `oracleSummand` over `ZMod 17`
against its verifier, with challenge handlers that answer fixed values and log them. It checks
Horner evaluation, the honest quadratic run and its final claim, the rejection of a false initial
claim, and the rejection of a cheating first message and of a changed second message.
[`interaction-layer/sumcheck.md`](interaction-layer/sumcheck.md#current-status) lists the checks.

The legacy Sum-check had a computable honest prover (`Impl/Projection` from #1243 and
`Impl/OracleProver`). The legacy Spartan was its only client, and both modules are deleted with
it. `Impl/IndexedProjection` keeps the CompPoly enumeration of round polynomials that the
Sumcheck uses. Optimized multilinear algorithms remain separate work.

**Composition.** `Composition.lean` appends provers, samplers and passive verifiers. The composed
decision runs after the whole interaction: it is the prefix decision followed by the suffix
decision on routed data. `OracleVerifier.run_append` in `Oracle/Routing.lean` splits a run of an
appended oracle verifier against an arbitrary prover into the two interactions and the two
decisions. The statement is an equality of open oracle programs that preserves the order of
prover and challenge queries exactly. `StageChain` composes a finite chain of passive oracle
verifiers whose statement types and oracle bundles may change at every stage. `StageChain.Composed`
bundles a chain with its compatibility evidence and the statement each stage accepts, and builds
chains by `cons`, `lift`, `iterate`, `ofFinThen`, `iterateDownFree`, and `append` and
`appendFree`, which run one composed chain after another.
`Security/Composition/ChainCompleteness.lean` proves a chain complete from the completeness of
each stage, by induction with `OracleReduction.append_completeness`. `StageChain.Provers` holds
only the stage provers, so the provers of a chain, an appended chain or an iterated chain run
whenever the stage provers do, and `StageChain.Provers.Complete ε` states completeness with the
error `ε`. The `append` forms of `StageChain.Provers`, `StageChain.RbrSoundnessStages` and
`StageChain.RbrKnowledgeStages` give completeness, soundness and round-by-round (knowledge)
soundness of an appended chain from those of its parts.

Every oracle verifier in the core is passive: its only moves before the final decision are
challenge draws, and every bundle query happens in the final decision. The old layer allowed
verifier queries during the interaction. The [migration list](interaction-layer/migration-list.md)
records which of its results needed this premise and which mechanisms were retired.

`Security/Composition/Soundness.lean` splits an arbitrary strategy on an appended interaction at the
seam into its prefix and the actual suffix strategy that the prefix returns, with its private
memory and effects. The uniform bounds (`Verifier.append_soundness`,
`OracleVerifier.append_soundness_ae`) are `ε₁ + ε₂`: `ε₁` bounds reaching an intermediate
statement in the middle language, and `ε₂` bounds the resumed run from almost every other
boundary. The weighted bounds integrate the suffix error over the actual boundary distribution.
The runtime results transport a bound on the resumed success to a persistent `StatefulOracle`.
These bounds concern unconditioned successful-output mass; they need neither losslessness nor
commuting effects.

**Logged execution and cost.** `OracleVerifier.runWithLog` in `Security/Extractor.lean` records
every bundle query of the decision, and forgetting the decision log gives `OracleVerifier.run`.
`Oracle/QueriesByMove.lean` records the queries of a run move by move, and
`Oracle/QueriesByMoveLemmas.lean` proves that erasing the entries gives the aggregate log.
`OracleMap.worstCaseCost_simulateQ` in `Oracle/Cost.lean` transfers a weighted cost bound through
an oracle map with VCVio's `WorstCaseCostBound.simulateQ`. The full-log runner and the cost lemma
keep their indices in `Type`; ArkLib accepts both restrictions as upstream limits, which the
[migration list](interaction-layer/migration-list.md#unresolved-rows-and-options) records.

The deleted Sumcheck interaction layer applied the old composition theorem in
[`Sumcheck/Interaction/Composition`](https://github.com/Verified-zkEVM/ArkLib/blob/7cd7828303ca4077dcad586709e604a062d9b57e/ArkLib/ProofSystem/Sumcheck/Interaction/Composition.lean).
The Sumcheck does not use it. It composes its rounds as a stage chain, and its soundness
proofs go through round-by-round soundness.

### Interaction-layer security

The security modules live under `ArkLib/Interactive/Security/`, with acceptance clients
under `ArkLibTest/Interactive/Security/`. The disposition records in
[`interaction-layer/`](interaction-layer/migration-list.md) map every result of the deleted
old-layer security modules to these modules.

| Result | Modules and principal declarations | Landed in |
|---|---|---|
| Completeness, soundness and round-by-round definitions | `Completeness`, `Soundness`, `RoundByRound` (`rbrSoundness`, `KnowledgeStateFunction`, `rbrKnowledgeSoundness`) | #1473 |
| Round-by-round soundness implies soundness | `Implications/RoundByRound` (`prEvent_run_state_le_of_local`, `Verifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_uniform`, `OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_uniform`) | #1486 |
| Round-by-round knowledge soundness implies straight-line knowledge soundness | `Implications/KnowledgeSoundness` (`Verifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing`, `OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing`, their `WithExtractor` and `_uniform` forms, `KnowledgeStateFunction.straightLineExtractor`, `KnowledgeStateFunction.oracleStraightLineExtractor`); the acceptance client is `ArkLibTest/Interactive/Choreo/Extraction.lean` | this branch |
| Composition soundness | `CompositionSoundness` (`Verifier.append_soundness`, `OracleVerifier.append_soundness_ae`, weighted and runtime forms) | #1485 |
| Knowledge composition | `Composition/RoundByRoundKnowledge` (`rbrKnowledgeSoundnessUsing_append`, `Verifier.rbrKnowledgeSoundnessUsing_append`, `KnowledgeStateFunction.LocallyBounded.append`) and `Composition/RoundByRoundSoundness` (`OracleVerifier.rbrKnowledgeSoundnessUsing_append`) | #1482 |
| Measured extraction stages | `MeasuredExtraction` (`KnowledgeStateFunction.MeasuredStages`, `MeasuredStages.programAlong`, `MeasuredKnowledgeStateFunction`) | #1482 |
| Measured straight-line extraction | `MeasuredKnowledgeSoundness` (`Verifier.nonAdaptiveKnowledgeSoundnessWithResources`, `OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources`); `Implications/MeasuredKnowledgeSoundness` (`MeasuredKnowledgeStateFunction.straightLineProgram`, `Verifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing`, `OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing`, their `_uniform` forms); `Choreo.nonAdaptiveKnowledgeSoundnessWithResources_of_locallyBounded` | this branch |
| State-restoration soundness and knowledge soundness | see below the table | #1647, #1648 |
| Measured state-restoration and Fiat–Shamir extraction | `StateRestoration/Measured` (`Verifier.srKnowledgeSoundnessWithResources`, `srGame_countedQueries_le`); `StateRestoration/MeasuredOfRoundByRound` (`MeasuredKnowledgeStateFunction.srProgram`, `Verifier.srKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness` and its `_uniform` form); `FiatShamir/MeasuredKnowledgeSoundness` (`FiatShamir.extractorProgram`, `Verifier.fiatShamir_knowledgeSoundnessWithResources_of_sr`, `Verifier.fiatShamir_knowledgeSoundnessWithResources_of_rbrKnowledgeSoundness`) | this branch |
| Agreeing oracle verifiers | `Agreement` | #1484 |

**Challenge sampling.** Completeness, non-adaptive security and round-by-round security draw
fresh uniform challenges by default. Their `Using` forms take a draw before the languages or
relations. For a plain verifier, the soundness implication takes
`V.rbrSoundnessUsing world draw L M err` to `V.nonAdaptiveSoundnessUsing world draw L M ε`.
The round-by-round premise requires `[Nonempty world.State]`. The conclusion runs the game
over `world.prod (.ofStateless draw)`. Oracle verifiers take the same arguments except for
`world`, since they have no ambient queries.

Completeness and non-adaptive security also have `WithOracle` forms. A plain verifier or
reduction takes one stateful oracle for both ambient and challenge queries. An oracle verifier
or reduction takes one for challenges alone. Both `Summand.sumcheck_completeness` and
`Fri.fri_completeness` prove `OracleReduction.completenessWithOracle` for every such oracle.

The state-restoration row covers `StateRestoration/Notions` (`Verifier.srSoundness`,
`Verifier.srKnowledgeSoundness`) and `StateRestoration/OfRoundByRound`
(`Verifier.srSoundness_of_rbrSoundness`, `Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness`
and their `_uniform` forms).

**Round-by-round soundness.** A false statement can be accepted only if some challenge node on the
run's path turns the round-by-round state from false to true. `Implications` bounds soundness by
the supremum, over paths of the protocol spec, of the sum of the node errors along the path. The bounds apply to
any lawful monad with distribution semantics, and the run may lose mass in a subprobability monad.
`Sumcheck.Summand.sumcheck_nonAdaptiveSoundness` applies `Choreo.nonAdaptiveSoundness_of_rbrSoundnessUsing_le`.

**Knowledge state functions.** A `KnowledgeStateFunction` assigns a witness type to each
partial transcript and a backward map to each move. The map takes a witness after the move
to a witness before it. The leaf and step maps are total, and the root map can return `none`.
The definition places no computational restriction on these maps.

The generic forms in `Interactive` allow the input witness type to depend on the statement
and the output witness type to depend on the statement and transcript. Verifiers and scripts
use fixed witness types and relations `inputRelation : Set (StmtIn × WitIn)` and
`outputRelation : Set (StmtOut × WitOut)`. For an oracle verifier, each statement includes
its oracle data. A valid output witness `w` requires acceptance with some statement `t`
such that `(t, w) ∈ outputRelation`. Sequential stages share one relation `midRelation` at
their boundary. A language `L` gives the relation `L.unitRelation` with witness type `Unit`.

`rbrKnowledgeSoundnessUsing` requires a state function that bounds the probability of a bad
challenge at every receiver prefix. The challenge node determines the draw and the error.
The set of bad challenges can depend on the full partial transcript.
`rbrKnowledgeSoundness` uses fresh uniform challenges.
`KnowledgeStateFunction.LocallyBounded.append` combines the bounds of two stages and preserves
each node's draw and error.

**Straight-line extraction.** `Security/Implications/KnowledgeSoundness.lean` proves that
round-by-round knowledge soundness implies non-adaptive straight-line knowledge soundness
(`Verifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing`,
`OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing`, and their
`WithExtractor` forms for a given state function). As in
`Verifier.nonAdaptiveSoundness_of_rbrSoundnessUsing`, the error is the supremum over protocol
paths of the sum of the node errors along each path. For oracle verifiers, the `_le` forms
accept a bound on every path sum for either a supplied draw or uniform challenges. The extractor
(`KnowledgeStateFunction.straightLineExtractor`, `oracleStraightLineExtractor`) runs the backward
maps along the transcript from the witness that the output decoder returns for the accepted
statement. The state function and the knowledge game use the same output relation and witness
type. The extractor uses no rewinding, coins or queries. It is computable when the backward
maps are. The existential round-by-round hypothesis alone supplies no executable state function.
The non-adaptive game assigns the straight-line extractor cost `0`. The measured form below
bounds its operation counts given programs for the stages.

**State restoration.** The game (`srGame`, `Security/StateRestoration/Game.lean`) runs on any
plain protocol spec. The security notions take the ambient `world` and the query-counting
predicate `counts` before the languages or relations. The model and the extraction experiment
both use `world.prod (.cached _)`. A key is an input statement and a challenge node, which fixes the
position and the preceding prover messages but no challenge (`keyedChallengeSpec`). One cached
random oracle answers every key. The adversary queries private coins, the world and the keyed
oracle in any order, then selects an input, a path of prover messages and an output. Completion
queries the same oracle at each challenge node of the path, and the verifier runs on the
completed view. `Verifier.srSoundness_of_rbrSoundness` and
`Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness` bound the error by `Q` times the
supremum of the node errors plus the supremum over paths of the sum of the node errors along the
path, when the budget `Q` counts every keyed query. Their `_uniform` forms give `(Q + k) * e` for
node errors at most `e` and at most `k` challenges per path. The knowledge extractor
(`KnowledgeStateFunction.srExtractor`) runs the backward maps along the completed transcript
from the witness that the game supplies. The game checks the same output relation as the state
function. The game adds no salt of its own. A protocol can carry salt in
its prover messages, and the salt is then part of every later key. The game is an unsalted tree
variant of the salted games that the [paper page](../kb/papers/ChiesaYogev2024.md) compares it
with. Those games give each round a separate salt field that the prover chooses. No theorem proves
that the game specializes to them. The former game with a separate prover-chosen salt field per
round has no dedicated theorem now. An oracle verifier enters it through
its plain form `OracleVerifier.toPlain`, whose accepted output carries the data of the output
oracles (see **Scripts** below). The fixed-round game with salted keys (the former
`StateRestoration/Game.lean`, `KnowledgeSoundness.lean` and `Budget.lean`) was removed on
2026-12-12. The [disposition record](interaction-layer/state-restoration-disposition.md) lists its
results.

**Measured extraction.** `KnowledgeStateFunction.MeasuredStages` names a budgeted program for every
extraction stage. `MeasuredStages.programAlong` composes those programs along a completed
transcript and returns the extractor's witness; its budget is the sum of the stage budgets.
`Security/Composition/MeasuredStages` composes stage programs along
`KnowledgeStateFunction.append`, and `Choreo/MeasuredKnowledge` does so for the named state
functions of `bindPath`, `bind`, `repeatUp` and bad events. At an append seam the composed step
charges the prefix step, the prefix leaf and the suffix root. On a fixed transcript `tr₁ ++ tr₂`,
`MeasuredStages.appendProgramAlong` runs the suffix program along `tr₂` and, when it returns a
witness, the prefix program along `tr₁`, and its budget is the sum of the two budgets.
`Security/StateRestoration/Measured.lean` states state-restoration knowledge soundness with one
extractor for every query budget that returns the run of a named measured program, with a cost
bound in the number of counted prover queries and the statement
(`Verifier.srKnowledgeSoundnessWithResources`). `MeasuredOfRoundByRound` proves it for
`KnowledgeStateFunction.srExtractor`, and `FiatShamir/MeasuredKnowledgeSoundness.lean` carries it
to the Fiat–Shamir extractor, charging one read per challenge entry of the verifier log. The
[resource contract](03a-extractor-efficiency.md#state-restoration-resource-contract) states what
these programs charge, and
[D23](interaction-rebuild/D23-resource-indexed-security.md) records the design.
`Security/MeasuredKnowledgeSoundness.lean` states non-adaptive knowledge soundness together with a
cost bound (`Verifier.nonAdaptiveKnowledgeSoundnessWithResources`). The extractor returns the run of
a named measured program for each input statement and transcript. Every execution path of that
program costs at most a budget. `Implications/MeasuredKnowledgeSoundness.lean` proves
`Verifier.nonAdaptiveKnowledgeSoundnessWithResourcesUsing` for the straight-line extractor
of a `MeasuredKnowledgeStateFunction` locally bounded under the supplied draw.
The extractor runs `MeasuredStages.programAlong` directly on the output witness. Its budget
is the leaf bound plus the step bound once per move and the root bound.
The classical and measured theorems give the same error. The budget excludes the choice
of program from the statement and transcript, the verifier's run and the output decoder `D`.
The [accounting boundary](03a-extractor-efficiency.md#proof-and-accounting-boundary) applies to all
these certificates. The [roadmap](05-roadmap.md#native-resource-composition) lists the
remaining work on clients and resource bounds.

**Scripts.** `ArkLib/Interactive/Choreo/FiatShamir.lean` connects the Choreo knowledge API to
state restoration and Fiat–Shamir. A script states round-by-round knowledge soundness of its
oracle verifier with the uniform sampler `Choreo.uniformDraw p`.
`Choreo.toPlain_rbrKnowledgeSoundness` turns that statement into round-by-round knowledge
soundness of the plain verifier `V.toPlain` over every world for the empty spec, with the sampler
`challengeQueryImpl plainRoles p.toPlain`. `Choreo.srKnowledgeSoundness_of_rbrKnowledgeSoundness`
and `Choreo.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness` then give state-restoration
and Fiat–Shamir knowledge soundness of `V.toPlain` with error `(Q + k) * e`, where `e` bounds the
node errors and `k` bounds the challenges on a path. Both theorems use the oracle verifier's
input and output relations. Every keyed challenge query must count toward the budget
(`hcounts`). The Fiat–Shamir game runs over `world.prod (.cached _)`, the product of the ambient
world and the cache of the keyed challenge oracle, and the theorem builds that cache itself.
`ArkLibTest/Interactive/Choreo/FiatShamir.lean` applies both corollaries to a toy `protocol`
block, and the Fiat–Shamir corollary to two rounds of Sum-check over `ZMod 17`, with error
`1 / 17` at each challenge. WHIR uses the versions with a specified extractor in
`ArkLib/ProofSystem/Whir/Protocol/MeasuredKnowledge.lean`.
`Choreo.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness`
(`ArkLib/Interactive/Choreo/Extraction.lean`) turns the same round-by-round statement into
non-adaptive straight-line knowledge soundness of the oracle verifier itself, with every challenge
drawn by `Choreo.uniformDraw p` and error `k • e`. `ArkLibTest/Interactive/Choreo/Extraction.lean`
applies it to the toy block and to two rounds of Sum-check over `ZMod 17`, with error `2 / 17`,
and runs the extractor of the toy block's first step on concrete transcripts.
`Choreo.nonAdaptiveKnowledgeSoundnessWithResources_of_locallyBounded` adds the cost bound for a
measured state function, and the test instantiates it for the first step with named stage
programs.

FRI and WHIR both have measured straight-line extractors
(`Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources` and
`Whir.whir_nonAdaptiveKnowledgeSoundnessWithResources`). WHIR also applies the script theorems
in `Choreo/MeasuredFiatShamir.lean` to bound the cost of state restoration
(`whir_srKnowledgeSoundnessWithResources`) and Fiat–Shamir extraction
(`whir_fiatShamir_knowledgeSoundnessWithResources`).

**Open.** There is no interaction-layer rewinding extractor and no BCS bridge from state
restoration. Fiat–Shamir knowledge soundness follows from round-by-round knowledge soundness
through state restoration (`Verifier.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness` in
`ArkLib/Interactive/FiatShamir/KnowledgeSoundness.lean`). Record
[D12](interaction-rebuild/D12-resources-and-rewinding.md#5-rewinding-design-note) proposes the
rewinding design. The former state-restoration game with a separate prover-chosen salt field per
round has no dedicated theorem now. Probability bounds use small moves
only, an upstream limit of VCVio's `ProbComp` that the module docstring of
`Security/RoundByRound/Prefix.lean` records. The [design roadmap](05-roadmap.md) lists this work.

## Legacy oracle-reduction layer

`ArkLib/OracleReduction/` uses `ProtocolSpec n`. The Binary Basefold block has both legacy and
interaction-layer versions. FRI-Binius, ring switching and Hachi still use the legacy layer.
ArkLib has deleted the legacy FRI and batched FRI specifications. FRI and batched FRI exist only
on the interaction layer. The public [roadmap](../../ROADMAP.md) lists the security results for
each protocol. The following legacy results matter for interaction-layer design.

- **One round-by-round notion.** `Verifier.rbrSoundness` and `Verifier.rbrKnowledgeSoundness`
  in `Security/RoundByRound.lean` bound the bad event at every fixed transcript prefix. The
  prover-averaged and one-shot variants were removed (#1413, #1421).
- **Unbounded and measured extraction.** The interaction layer proves that unbounded
  non-adaptive straight-line knowledge soundness coincides with relation soundness for plain
  and oracle verifiers (`Interactive/Security/UnboundedExtraction.lean`). The proof does not
  cover the adaptive notion. In the legacy layer, `Security/Resources.lean` adds
  `Verifier.knowledgeSoundnessWithResources`. The interaction layer certifies operation counts
  for FRI's named extractor (`Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources_le`).
- **Guarded composition and bridges.** `Append/Security.lean` proves ordinary soundness and
  knowledge soundness under a guarded first verifier and suffix bounds valid from every
  deterministic shared oracle state, with pure extractors for knowledge soundness.
  `Append/GuardedRoundByRound.lean` and `Sequential/GuardedRoundByRound.lean` compose
  round-by-round knowledge soundness for binary and finite chains. `Security/GuardedBridges.lean`
  and `Security/GuardedSoundness.lean` derive ordinary knowledge soundness and soundness from
  round-by-round guarantees of a guarded verifier, with the sum of the per-challenge errors.
- **End-to-end protocols.** The legacy proofs for Binary Basefold and FRI-Binius use these
  guarded interfaces to derive ordinary knowledge soundness.
  The public [roadmap](../../ROADMAP.md) lists their security theorems.
- **Retired.** On 2026-12-31 ArkLib deleted the bridge between the two layers and the legacy
  single-salt game. The interaction layer proves state-restoration security directly from
  round-by-round security.

ArkLib has deleted the legacy Sumcheck specification. The removed `Sumcheck.LegacyEquivalence`
related the removed compatibility verifier to the legacy Sumcheck verifier.

The preserved `archive/oracle-reduction-v2-pre-split` branch contains the earlier interaction-layer
prototype and protocol ports (FRI, Spartan, Fiat–Shamir, BCS, boundary transport, security
notions). It is a source bank, not a merge base. Its code uses pre-`TypeTree` PolyFun names and
older VCVio semantics, so each port is rewritten and re-audited on a fresh ArkLib base.
Plonk and Spartan exist only on the interaction layer. Plonk is the `protocol` block `Plonk.plonk`
of design record D20, and the legacy Plonk reductions are deleted. The clean Plonk mathematics in
the subfolders of `ProofSystem/Plonk/` remains. The legacy Spartan is
deleted (see above). The ABF26 §6 toy problem (Constructions 6.2 and 6.9) is written with the
`protocol` notation in `ProofSystem/ToyProblem/Protocol.lean`, with perfect completeness,
round-by-round knowledge soundness and knowledge soundness on the interaction layer. Its legacy
specification is deleted. The derived output oracle of Construction 6.9 is the oracle map
`ToyProblem.SimplifiedIOR.combinedWord`.

## Where the remaining work is specified

The [roadmap](05-roadmap.md) owns the implementation sequence. The
[core design](02-oracle-reduction-core.md#5-composition) explains oracle-interface and execution
constraints; the [security design](03-adversarial-oracle-execution.md#4-games-and-ordinary-soundness-composition) explains the intended
probability and persistent-world theorems. These are plans beyond the proved results listed here.

Supported execution closes a claim with resources from the same run. The general `closeWith`
helper accepts a handler; its type alone does not establish execution provenance. Security
statements therefore use the actual runner distribution, rather than arbitrary constructed records.
