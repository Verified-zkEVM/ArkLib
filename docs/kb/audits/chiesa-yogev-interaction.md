# Chiesa-Yogev and the interaction framework: comparison and research notes

The long-term target is the Chiesa-Yogev textbook in ArkLib's own language and generality.
For a covered textbook result, we should recover its experiment, quantifiers, information
access and parameter bounds as a proved specialization. A stronger abstraction is useful only
if that recovery is explicit. A different experiment should be named and compared as such.

These are working research notes, not an adopted replacement architecture or a novelty claim.
They preserve promising directions alongside objections and unresolved alternatives. The
[design roadmap](../../design/05-roadmap.md) owns the execution plan; this page owns the
literature comparison.

The [broader literature map](interaction-literature-map.md) adds ARC, WARP, FICS/FACS,
functional-query compilers, duplex-sponge FS, and later IOR work. In particular, the library's
backward witness transport has WARP/ABF antecedents. Differences from CY below are comparisons
to one source, not evidence that the native target should be reduced to CY's model.

## Evidence and scope

Checked on October 2, 2026, America/New_York, against:

- ArkLib `ace55c3e29da1fc55a321378ada55ea4f7ed8790`.
- VCVio main `f5119c64ebb055d69c143704e12eba6df7dc386c`, while ArkLib actually pins
  `d7089e46d69e07640fa23b5ae6b1b966f1d4b949`.
- ArkLib's PolyFun pin `3710d71b28404a151b8d1f0ce080ea448778dec0` and Lean 4.34.0.
- [CY version 1.2, March 25, 2026][cy], official TeX at
  `305fa3d9d19ee6dba135de64b3156d1760df8426`; see [source metadata][metadata].

The statements about ArkLib code were rechecked against `main` on November 25, 2026. Where
`main` differs from `ace55c3e29`, the text says so and links the earlier statement at a pinned
commit.

The observations below come from source inspection. Statements described as proved have proof
bodies in the inspected source; this research comparison is not a new transitive axiom audit.
Proposed theorems and counterexamples below have not been formalized by this investigation.
The archived pre-split oracle-reduction audit is historical: its missing-runtime and missing-log
claims must not be copied into a description of current native code.

## Where progress stands

On `main`, the interaction layer under `ArkLib/Interactive/` has its execution core, logged
execution, oracle composition and generic security results. The security results are
round-by-round soundness and the theorem that it implies soundness, knowledge state functions and
their composition, state-restoration knowledge soundness, and measured extraction stages. See
[current status](../../design/00-current-status.md#interaction-layer-security) and the
[execution design](../../design/03-adversarial-oracle-execution.md).

The relative Sum-check (`Sumcheck.Relative.Summand.sumcheck`) has a soundness theorem for every
prover under fresh uniform challenges. From a false claim with `k` variables left,
`sumcheck_nonAdaptiveSoundness` bounds the probability of a true final claim by
`k * deg / |R|`. The verifier sees the summand through public statements and oracles.
The final claim concerns virtual oracles. `checkedSumcheck` adds the final verifier query.
`sumcheck_rbrSoundness` gives error `deg / |R|` at every challenge. `sumcheck_completeness`
proves `OracleReduction.completenessWithOracle` with zero error for every challenge oracle,
including stateful ones. `scripts/SumcheckRuntime.lean` runs the loop
over `ZMod 17`; running it is not an efficiency claim. The claims carry no witness. These theorems
therefore do not extract a hidden polynomial.

A PR of 2026-12-10 removed the earlier interaction-layer Sum-check core (`indexedVerifier`, its
computable instance and its knowledge transfers from the legacy layer), which this paragraph
described before.

Sources: [loop][sumcheck-loop], [round][sumcheck-round],
[summands][sumcheck-summand].

What remains open is the use of the generic results. No protocol under `ArkLib/ProofSystem/`
instantiates the interaction-layer knowledge or state-restoration certificates. There is no
interaction-layer rewinding extractor, and no Fiat–Shamir or BCS bridge from state restoration.
At `ace55c3e29`, these security results did not yet exist and this paragraph named them as the
missing layer.

> **Update, December 12, 2026.** This section predates the Fiat–Shamir bridge and the removal of
> the fixed-round state-restoration game.
> `Verifier.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness` in
> `ArkLib/Interactive/FiatShamir/KnowledgeSoundness.lean` now gives Fiat–Shamir knowledge
> soundness from round-by-round knowledge soundness through state restoration. The interaction
> layer has one state-restoration game, the unsalted tree game `srGame`, and the table below
> still names the removed fixed-round result. The
> [current status](../../design/00-current-status.md#interaction-layer-security) describes both.

## Whole-book direction, without a false coverage claim

| Book component | Current foothold | Still required or not yet audited |
|---|---|---|
| Random oracles and basic cryptography | VCVio oracle programs, cached worlds, logs, query and collision bounds | Match each source experiment and resource convention; no whole-chapter audit yet |
| Sigma protocols, IPs and Fiat-Shamir | Protocol and ROM infrastructure; legacy FS constructions | Exact transform, backtracking, malformed-query simulation and security correspondence |
| Commitments and online Merkle extraction | VCVio deterministic binding and strong raw-digest extraction results | Encoded payload, salt/configuration, event and resource transport |
| PCPs, Kilian and Micali | General proof-system and commitment ingredients | Source-specific constructions and theorem inventory not audited here |
| IOPs, interactive BCS and BCS | Native oracle reductions, output interfaces, compiler design, and native state-restoration knowledge soundness for fixed-round protocols | Source-exact SR games, interactive lowering, hash-chain compiler and composed security |
| Special soundness and RBR | Legacy transcript-tree algebra and fixed-prefix conditions; native round-by-round soundness and knowledge state functions, with the relative Sum-check's `sumcheck_rbrSoundness` | Source specialization, tree finding and probability/time bounds |
| Knowledge and zero knowledge | Several legacy extraction notions, modern runtime/log semantics, and native knowledge composition with measured extraction stages | Observation/timing correspondence, efficient extractors, verifier views and simulation |
| Preprocessing, commit-and-open, witness indistinguishability | Potentially reusable general interfaces | Coverage deliberately unassessed; retain as targets |

This is a navigation map, not an exhaustive theorem matrix. A later coverage inventory should
record each source label and version, the native statement, its specialization theorem, exact
losses, implementation status and axiom status. Optional clear messages already appear in the
book, and its general oracle distributions can correlate functions: neither feature alone is
an original generalization by ArkLib.

## Differences that determine the mathematics

### 1. Reductions produce claims, rather than only decisions

ArkLib's reduction can return an output statement, a witness family and a virtual oracle
interface derived from earlier messages. CY's relevant proof-system security experiment
eventually asks whether a verifier accepts. A connection must specify the closing verifier,
the realized original input, the output relation and the information that the closer may query.
It cannot identify validity of an output relation with an actual verifier check for free.

This is a useful place for a conceptual contribution: prove how security and access guarantees
compose through intermediate claims, then recover terminal proof systems as special cases.
Whether every compiler stage materializes an oracle or preserves a virtual view remains open.
See [claims and closing](../../design/02-oracle-reduction-core.md).

### 2. Ideal refined messages versus arbitrary strings

Native message types can require a degree bound or another algebraic promise. A malicious
native strategy must inhabit that type. In the book's string IOP, a malicious prover supplies
arbitrary strings of the prescribed length. Merkle-committing an arbitrary vector does not
establish a degree or codeword promise.

Possible bridges include coefficient encodings with their actual evaluation/query costs,
low-degree or commitment-backed enforcement, and an explicitly relaxed relation with decoding
and query-agreement guarantees. Proximity alone does not supply exact codeword membership.
Keep the adopted ideal model; make its realization obligation explicit. No concrete backend
choice is settled here. See [compiler guarantees](../../design/04-oracle-elimination-compiler.md)
and [CY's IOP definition][cy-iop].

Ideal bounded-degree messages are also an established model, for example in Marlin's AHP.
The issue is the exact compiler bridge to strings/commitments, not the legitimacy of that
algebraic abstraction; see the broader map's functional-query discussion.

### 3. Dependent schedules, early rejection and public coins

The native [protocol][native-protocol] is a tree in which a public move may choose the
continuation, including future message types. At `ace55c3e29`, this was the
[type tree][type-tree] of the old layer. The book's [public-coin IOP][cy-public-coin] uses fixed
rounds and independently uniform verifier messages; queries can be postponed because they do not
determine these messages.

The Sumcheck interaction layer at [`7cd7828303`][sumcheck-frozen-protocol], deleted by #1571,
queried its round message before returning an optional challenge, with `none` closing the
interaction. The Sumcheck core that replaced it had a fixed shape instead: each round sent a
polynomial and drew a challenge, and the passive verifier decided after the last round. A failed
sum check left a `none` state that the verifier carried to rejection, so every challenge was still
drawn. The relative Sum-check on `main` keeps the fixed shape: each round of
`Sumcheck.Relative.Summand.sumcheck` sends a message and draws a challenge, whatever the earlier
checks decided.

One possible route is a certified fixed-schedule specialization for compiler theorems. Another
is a theorem for bounded dependent schedules with a proved fixed-round corollary. Neither is
adopted globally here. Ordinary native RBR can first treat a rejecting branch as a terminal
failure without normalizing the whole protocol. Recovering the book's exact syntax may still
need padding or normalization. Delaying rejection can execute extra prover/oracle effects:
acceptance preservation does not imply equality of complete traces or final world states.

Well-founded execution does not give a uniform round bound. A public natural number can select
a chain of that length: every path terminates, while path lengths are unbounded. A bound such
as `(B + r) * error` needs a uniform challenge rank or a separately charged completion budget.

### 4. Ordinary RBR is local at adversarially selected prefixes

In [CY's RBR experiment][cy-rbr], the adversary supplies previous prover strings **and previous
verifier challenges**. Only the selected next challenge is sampled freshly. The state starts
at zero, stays zero on prover moves, and a complete zero-state transcript must reject. The
bound is conditioned on the pre-challenge state being zero.

At `ace55c3e29`, the legacy [round-by-round module][legacy-rbr] contained two different
conditions:

- `rbrSoundness`, near line 357, averaged the bad-edge conjunction over `prover.runToRound`.
- `rbrSoundnessWorstCase`, near line 523, fixed a prefix; the implication to the averaged
  condition was proved near line 592.

On `main`, the fixed-prefix notions have the default names `rbrSoundness` and
`rbrKnowledgeSoundness` (#1413), and the averaged and one-shot variants are deleted (#1421). See
the [current module][legacy-rbr-main]. The comparison below still explains why the averaged
condition was not a substitute.

For a fixed stateless prefix with preceding state zero, the latter conjunction has CY's local
meaning. Recovering the randomized-prefix formulation requires a mixture/conditioning lemma,
with an explicit convention or positive-mass hypothesis for conditioning on a null event.
An ordinary execution average cannot replace the local bound used after adversarial restoration.

**Candidate separating example.** Take an always-false instance, two independent uniform bit
challenges, `Unit` prover messages, and acceptance exactly when both bits are zero. Let the
state remain zero at every proper prefix, then equal acceptance. The averaged error vector
`(0, 1/4)` holds, hence so does uniform averaged error `1/4`. Any local certificate with uniform
error below `1/2` must stay zero after every first challenge: a single true outcome already has
mass `1/2`. The intervening prover move preserves zero. At the prefix with first bit zero,
terminal acceptance on second bit zero then forces a local error of at least `1/2`. Marking
all-zero challenge prefixes achieves local error `1/2`. This separates even the existential
uniform-error notions, rather than just certificates using the same state function. It is a
mathematical proposal awaiting a finite Lean proof.

The protocol is the two-round instance of CY's
[`claim:tightness-of-soundness-to-rbr-soundness`][cy-rbr-tightness], not a new lower-bound
construction. The added comparison here is to ArkLib's execution-averaged condition. Also,
the book proves a converse with worse parameters: for positive fixed round count `r`, ordinary
soundness error `delta` gives an RBR state with error at most `delta^(1/r)`
([`claim:soundness-to-rbr-soundness`][cy-soundness-rbr]). Thus the issue is preserving the
desired quantitative bound and experiment, not claiming that no ordinary-to-RBR implication
exists. That converse remains a useful later coverage target; its state need not be efficient.

At `ace55c3e29`, the legacy initial-state law identified state truth with input-language
membership (an iff). On `main`, `toFun_empty` is one-way: a true initial state implies
membership (#1373). Restricting ordinary security to false inputs resolves the initial
discrepancy with CY. It does not resolve the all-input knowledge definition. Also, the legacy
terminal law still executes a verifier from fresh initialization; a native effectful theorem
must refer to the actual retained runtime state. The runtime results of
[`CompositionSoundness`][runtime-soundness] (`Verifier.append_soundness_runtime`,
`OracleVerifier.append_soundness_runtime`) follow the latter discipline. For a plain verifier,
`V.validAcceptance world stmt tr M` holds if the verifier can accept an output in `M` with
positive probability from some state in `world.State`. The verifier uses `world.impl`, and the
state need not lie in the support of `world.init`. The leaf obligations therefore cover every
state that the run may retain.

The pinned VCVio already provides [`RoundByRound.GameFamily`][vc-rbr] with context-dependent
sampling, `IsBounded` and an event-probability characterization. The interaction layer's
[round-by-round module][native-rbr] does not use it. It draws each challenge from a draw indexed
by challenge nodes: `sampleAt` queries the draw at the node `spineChallenge` of the prefix. It
bounds the local event at every fixed prefix.

One state-law subtlety remains. The native `StateFunction.emptyTranscript` law requires only that a true
root state implies the language, so the state may be true at the root
for a true input; CY requires zero for every input. A proposed positive-round construction resets
the scalar state before the first challenge and thereafter uses the closed relation, with abort
false. Local soundness is only required on false original inputs. Zero-round false-input
security needs its separate terminal case; do not assert a zero-initial all-input certificate
for an immediately accepting zero-round protocol.

### 5. Knowledge notions differ in observation, timing and bad event

[CY RBR knowledge][cy-rbr-knowledge] quantifies over every instance and arbitrary authored
prefix. After the selected fresh challenge, the adversary supplies an arbitrary adaptive tail
of prover strings. A single polynomial-time extractor receives the instance and all prover
strings, without a separate verifier-challenge input. The bad event is an invalid extracted
witness together with a state transition to one, conditioned on preceding state zero.

This restriction concerns this particular RBR definition. Other book extractors can receive
transcripts, logs or black-box prover access; do not erase those distinctions.

The legacy edge-local extractor instead transports a later witness backward using a transcript
prefix that contains challenges. Its fixed-prefix bad event existentially quantifies an
intermediate witness inside the event. At `ace55c3e29`, a one-shot variant had another timing
contract; #1421 deleted it. These are different notions, not automatically a hierarchy with CY at
the bottom. The interaction layer's `KnowledgeStateFunction` has the same backward transport and
existential bad event, with carriers that may read the whole prefix.
WARP gives a closely matching local witness-transport notion and proves an offline SR
extraction theorem. At `ace55c3e29`, the legacy code compared its laws to ABF26 A.5. On `main`,
the interaction layer's module compares its notion to BCFW25 Definitions 4.1–4.2 and ABF26
Appendix A.1.
The [source crosswalk](interaction-literature-map.md#arc-warp-and-the-librarys-actual-knowledge-notion)
records the genuine lineage and remaining generalizations.

Two important consequences:

1. In a dependent tree, a pair `path` together with `messages at path` exposes the public path.
   Naming it "prover messages" does not erase verifier randomness. A CY specialization needs
   an explicit observation and a proof that extraction factors through it. Even then, prover
   strings may themselves depend on challenges, which CY permits.
2. The complement of an existential bad-witness edge gives transport for **every** later
   witness. This can support offline backward extraction, including witnesses chosen after a
   suffix, when observation and effects are compatible. Prefix-available extraction is one
   sufficient route, not a necessary requirement for every knowledge-composition theorem.
   Plain terminal knowledge soundness alone supplies neither route.

Keep observation, execution privileges, witness transport and algorithmic cost explicit while
testing bridges. Do not force them into one universal extractor interface before the examples
show which identifications are sound. A noncomputable choice of an existing witness is not an
efficient extractor.

### 6. SR is an adaptive consistent-query game

In [CY's IOP state-restoration game][cy-sr], response-function inputs encode the instance and
salt/proof prefixes. Repeating a move returns the same challenge. The adversary has a move
budget, and final verification reconstructs all rounds from its output.

The [RBR-to-SR theorem][cy-rbr-sr] loses a factor `B + r`. Its proof needs:

1. Appending the final output's at most `r` reconstruction moves to the actual chronological
   adversarial trace.
2. Identical responses to duplicate moves.
3. Fresh independent randomness at the first occurrence of an unanswered move, after the
   complete prior adaptive history, so the arbitrary-prefix bound applies.

Neither independent suffix replay nor an ordinary union bound over an honestly sampled run
establishes this experiment. The [legacy SR definitions][legacy-sr], last present at
`2f713ebb6d` and removed by #1409, had these gaps. The soundness declaration lacked a
move-budget parameter and assumed a distribution of response functions; it did not itself
certify the required independent random-function law. Its knowledge extractor type admitted
logs, but the game passed empty default logs. On `main`, state restoration exists only in the
interaction layer; the [state-restoration correspondence](interaction-state-restoration-correspondence.md)
compares it with WARP.

> **Update, December 12, 2026.** The previous sentence predates the legacy single-salt game in
> `ArkLib/OracleReduction/InteractiveProof/StateRestorationSoundness.lean` and the Fiat–Shamir
> bridge from the interaction layer's state-restoration game. The interaction layer's
> fixed-round game was also removed on that date.

### 7. The compiler needs causal extraction and actual promise transport

The book's [modular BCS construction][cy-bcs] applies hash-chain Fiat-Shamir to interactive BCS.
In the [interactive SR reduction][cy-ibcs-sr], a root is extracted using the Merkle log available
**before that move**, with persistent extraction state; salts absorb the root and old salt.
The proof bounds extraction calls by `Q_FS + 1` per configuration. This requires chronological
interleaving, not just two complete, separately filtered logs.

VCVio has substantial reusable support:

- Persistent runtime and query logging, with run/resume composition and query accounting.
- [Tagged leaf/node hashing][vc-hashing] and [deterministic encoded-leaf binding][vc-binding].
- [Stateful raw-digest extraction checkpoints][vc-stateful] and
  [`anyCheckpointDisagreement_rom_bound_of_prefixQueryBound`][vc-strong], covering accepted
  opening disagreement, repeated roots and terminal checkpoint evolution in a shared cached ROM.

The searched sources do not yet provide a complete encoded/salted payload online-extraction
adapter with the book's configuration law and resource accounting. Raw digest extraction and
encoded-leaf binding are ingredients, not that adapter. The numerical theorem must be transported
to the actual compiler events and budgets, with honest-verifier overhead charged explicitly.
Introduce generic causal trace machinery only when this or another concrete client requires it.

### 8. Hash-chain entropy and knowledge costs are real obligations

[CY's hash-chain construction][cy-hash-chain] pads short randomness so chain responses contain
at least the security parameter's number of bits. An arbitrary sampleable challenge type does
not justify the same collision bound. A separate digest plus decoded challenge, or a padded
challenge carrier, needs a distribution law and any decoding loss. The choice remains open.

Backtracking must recover a unique chain or fail, and malformed/unbacktrackable queries need
their own consistent simulation. VCVio's typed `ReplayFork` and sigma-signature game-hop chain
are useful but are not this multiround hash-chain theorem.

For [BCS knowledge extraction][cy-bcs-knowledge], the inner extractor is invoked at transformed
failure and time arguments: schematically `delta' = delta + error_MT + error_chain` and
`t' = t + time_MT + time_chain`, plus the outer adapter's time. A cost-only reduction structure
does not prove this joint substitution or an expected-time guarantee. Named computable
algorithms, oracle query counts and implementation running time must remain distinct claims.

## What to preserve from the old oracle-reduction layer

The table describes the legacy layer at `ace55c3e29`, with links pinned there. The last column
records what changed on `main`.

| Component | Evidence in the legacy source | Disposition | Change on `main` |
|---|---|---|---|
| Transcript trees, structure predicates and witness fibers | [Basic][legacy-trees]; split/glue and `TreeBased.append` in [Composition][legacy-tree-composition] | Preserve algebra and prove a native correspondence; current arity is indexed by round, not arbitrary dependent path | No change to this assessment found |
| Named coordinate/scalar extraction and backward composition | [Composition][legacy-cwss-composition], especially the right certificate establishing intermediate-language membership before the left runs | Reuse algorithms and proof structure; distinguish supplied-tree extraction from efficient tree finding | No change to this assessment found |
| Committed scalar extraction-or-collision | [CommittedScalar][legacy-committed-scalar] and the non-`Unit` [ring-switching Lift client][lift] | Strong concrete target for a small native bridge | No change to this assessment found |
| Guarded rejection and honest composition | [Guarded][legacy-guarded] and [GuardedCompleteness][legacy-guarded-complete] | Retain rejection and actual-state seam hypotheses, replace old operational interfaces selectively | Guarded round-by-round knowledge composition (#1295) and bridges from guarded round-by-round guarantees to ordinary soundness (#1349) are proved |
| Fixed-prefix ordinary RBR append | [Append/RoundByRound][legacy-rbr-append], with pure first verifier | Useful proof skeleton; do not drop purity or inherit fresh-state terminal assumptions | No change to this assessment found |
| Salt construction and output-query simulation | [Salt][legacy-salt] | Keep concrete syntax/simulation lemmas; whole-execution and SR security transport remain obligations | No change to this assessment found |
| General knowledge composition and RBR implications | [Append/Security][legacy-security-append] and [Implications][legacy-implications] contain admissions | Desired conclusions to restate and prove, not established infrastructure | Neither file contains `sorry`. #1360 proved soundness and knowledge soundness of append; the state-restoration implications left with #1409 |
| Rewinding and SR operational interfaces | [Rewinding][legacy-rewinding] lacks an implemented runner; [SR][legacy-sr] discards actual logs in its knowledge game | Preserve intended capabilities in notes, replace deficient game contracts | Rewinding still has no runner; its docstring says execution is not yet formalized. #1409 removed legacy SR |
| BCS, slow FS and sponge security | [BCS][legacy-bcs] has a message rename with larger transforms commented; [FS][legacy-fs] has admitted completeness and unfinished security | No proved shortcut to the book's compiler | #1426 removed the commented BCS transforms; BCS keeps only the message rename. #1362 proved FS completeness; FS security is still not stated |

On `main`, the `RoundByRound.ofRelation` extractor chooses an input witness by classical choice
and makes no time claim. It should not be used to satisfy compiler knowledge obligations. At
`ace55c3e29`, functional commitment `extractability` also ended in a `False` placeholder; #1422
replaced it with a real experiment (`extractabilityExperiment`).

A promising small reuse experiment is to encode a native committed-scalar fork bundle as a
legacy extraction tree, read leaf witnesses from actual opening messages, define a direct
native algorithm and prove equality with the legacy algorithm. The `Lift` relation gives a
real polynomial-vector witness. Success would establish reuse of algebra; it would not prove
CY-compatible challenge erasure, black-box tree finding or a polynomial-time extractor.

## Questions to keep open

| Question | Candidate directions, not an exhaustive choice list | Evidence needed to resolve it |
|---|---|---|
| Which protocols admit a textbook compiler theorem? | Certified fixed-round fragment; bounded dependent schedule; a bridge between them | A real ordinary-security client and an exact source specialization |
| What may an extractor observe? | Explicit observation maps; protocol-specific encodings; indexed families with proved erasure | Same-observation examples and factorization theorems, including a non-`Unit` witness |
| How should knowledge compose? | Uniform local witness transport; supplied-tree extraction; prefix-available extraction; combinations | Exact access/effect hypotheses and a positive theorem or separating example |
| How are ideal algebraic guarantees realized? | Coefficients, local tests, commitment capabilities, relaxed relations | Claim/query transport and explicit enforcement or decoding error |
| What SR model handles dependent effects? | Typed arbitrary-prefix moves with runtime certificates; source fragment plus proved embedding | Consistent repeats, fresh-query law, actual histories and final completion budget |
| How are challenge and chain randomness related? | Separate digest/decoder; padding; another distribution-preserving encoding | Exact entropy/collision bound and sampling correspondence |
| How much complexity theory is required? | Concrete counters first; compositional time semantics; explicit external cost hypotheses | A compiler or extractor whose claimed bound cannot be discharged by query counts alone |
| What is the eventual theorem inventory? | Whole-book label-by-label coverage with native specializations | Separate audit of currently unassessed chapters, without removing them from scope |

Unanswered rows are research obligations. They are not permanent exclusions, and the candidate
directions are not constraints on future solutions. The first investigation should settle a
few precise bridges and expose failures while preserving these alternatives.

Potential conceptual contributions are the dependent reduction/closing theory, compositional
observation and witness transport, and compiler guarantees that carry semantic oracle promises
through concrete backends. Establishing novelty requires a wider literature comparison than
this book audit; the current notes do not establish priority.

## Source caveats to revisit

The [RBR-to-SR proof display][cy-mixture] conditions on `Y = 0` but multiplies by `Pr[Y = 1]`;
the surrounding decomposition appears to require conditioning on `Y = 1`. Also the printed
[knowledge RBR-to-SR theorem][cy-knowledge-sr] says public-coin IP although the surrounding
section discusses IOPs. Record and justify any correction or extension rather than silently
claiming literal agreement. Nearby informal language about the state bit is less reliable
than the formal empty/prover/full-transcript clauses.

[metadata]: ../sources/ChiesaYogev2024/metadata.yml
[cy]: https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.tex
[cy-iop]: https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.tex#L16640
[cy-public-coin]: https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.tex#L16682
[cy-rbr]: https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.tex#L23545
[cy-rbr-knowledge]: https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.tex#L23794
[cy-rbr-tightness]: https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.tex#L23735
[cy-soundness-rbr]: https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.tex#L23662
[cy-sr]: https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.tex#L16854
[cy-rbr-sr]: https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.tex#L23953
[cy-bcs]: https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.tex#L17990
[cy-ibcs-sr]: https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.tex#L18046
[cy-hash-chain]: https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.tex#L10503
[cy-bcs-knowledge]: https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.tex#L18533
[cy-mixture]: https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.tex#L24122
[cy-knowledge-sr]: https://github.com/hash-based-snargs-book/hash-based-snargs-book/blob/305fa3d9d19ee6dba135de64b3156d1760df8426/snargs-book.tex#L24162
[type-tree]: https://github.com/Verified-zkEVM/ArkLib/blob/ace55c3e29da1fc55a321378ada55ea4f7ed8790/ArkLib/Interaction/Oracle/TypeTree.lean
[native-protocol]: ../../../ArkLib/Interactive/ProtocolSpec.lean
[native-rbr]: ../../../ArkLib/Interactive/Security/RoundByRound/Soundness.lean
[runtime-soundness]: ../../../ArkLib/Interactive/Security/Composition/Soundness.lean
[sumcheck-loop]: ../../../ArkLib/ProofSystem/Sumcheck/Loop.lean
[sumcheck-round]: ../../../ArkLib/ProofSystem/Sumcheck/Round.lean
[sumcheck-summand]: ../../../ArkLib/ProofSystem/Sumcheck/Summand.lean
[sumcheck-frozen-protocol]: https://github.com/Verified-zkEVM/ArkLib/blob/7cd7828303ca4077dcad586709e604a062d9b57e/ArkLib/ProofSystem/Sumcheck/Interaction/Protocol.lean
[legacy-rbr]: https://github.com/Verified-zkEVM/ArkLib/blob/ace55c3e29da1fc55a321378ada55ea4f7ed8790/ArkLib/OracleReduction/Security/RoundByRound.lean
[legacy-rbr-main]: ../../../ArkLib/OracleReduction/Security/RoundByRound.lean
[legacy-sr]: https://github.com/Verified-zkEVM/ArkLib/blob/2f713ebb6d8ba14c6395def8b959a04b46e2c3a5/ArkLib/OracleReduction/Security/StateRestoration.lean
[legacy-trees]: https://github.com/Verified-zkEVM/ArkLib/blob/ace55c3e29da1fc55a321378ada55ea4f7ed8790/ArkLib/OracleReduction/Security/TranscriptTree/Basic.lean
[legacy-tree-composition]: https://github.com/Verified-zkEVM/ArkLib/blob/ace55c3e29da1fc55a321378ada55ea4f7ed8790/ArkLib/OracleReduction/Security/TranscriptTree/Composition.lean
[legacy-cwss-composition]: https://github.com/Verified-zkEVM/ArkLib/blob/ace55c3e29da1fc55a321378ada55ea4f7ed8790/ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Composition.lean
[legacy-committed-scalar]: https://github.com/Verified-zkEVM/ArkLib/blob/ace55c3e29da1fc55a321378ada55ea4f7ed8790/ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/CommittedScalar.lean
[lift]: https://github.com/Verified-zkEVM/ArkLib/blob/ace55c3e29da1fc55a321378ada55ea4f7ed8790/ArkLib/ProofSystem/RingSwitching/Lift/Reduction.lean
[legacy-guarded]: https://github.com/Verified-zkEVM/ArkLib/blob/ace55c3e29da1fc55a321378ada55ea4f7ed8790/ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Guarded.lean
[legacy-guarded-complete]: https://github.com/Verified-zkEVM/ArkLib/blob/ace55c3e29da1fc55a321378ada55ea4f7ed8790/ArkLib/OracleReduction/Composition/Sequential/GuardedCompleteness.lean
[legacy-rbr-append]: https://github.com/Verified-zkEVM/ArkLib/blob/ace55c3e29da1fc55a321378ada55ea4f7ed8790/ArkLib/OracleReduction/Composition/Sequential/Append/RoundByRound.lean
[legacy-salt]: https://github.com/Verified-zkEVM/ArkLib/blob/ace55c3e29da1fc55a321378ada55ea4f7ed8790/ArkLib/OracleReduction/Salt.lean
[legacy-security-append]: https://github.com/Verified-zkEVM/ArkLib/blob/ace55c3e29da1fc55a321378ada55ea4f7ed8790/ArkLib/OracleReduction/Composition/Sequential/Append/Security.lean
[legacy-implications]: https://github.com/Verified-zkEVM/ArkLib/blob/ace55c3e29da1fc55a321378ada55ea4f7ed8790/ArkLib/OracleReduction/Security/Implications.lean
[legacy-rewinding]: https://github.com/Verified-zkEVM/ArkLib/blob/ace55c3e29da1fc55a321378ada55ea4f7ed8790/ArkLib/OracleReduction/Security/Rewinding.lean
[legacy-bcs]: https://github.com/Verified-zkEVM/ArkLib/blob/ace55c3e29da1fc55a321378ada55ea4f7ed8790/ArkLib/OracleReduction/BCS/Basic.lean
[legacy-fs]: https://github.com/Verified-zkEVM/ArkLib/blob/ace55c3e29da1fc55a321378ada55ea4f7ed8790/ArkLib/OracleReduction/FiatShamir/Basic.lean
[vc-hashing]: https://github.com/Verified-zkEVM/VCVio/blob/f5119c64ebb055d69c143704e12eba6df7dc386c/VCVio/CryptoFoundations/MerkleTree/Hashing/Defs.lean
[vc-binding]: https://github.com/Verified-zkEVM/VCVio/blob/f5119c64ebb055d69c143704e12eba6df7dc386c/VCVio/CryptoFoundations/MerkleTree/Hashing/Binding.lean
[vc-stateful]: https://github.com/Verified-zkEVM/VCVio/blob/f5119c64ebb055d69c143704e12eba6df7dc386c/VCVio/CryptoFoundations/MerkleTree/MultiExtractability/Stateful.lean
[vc-strong]: https://github.com/Verified-zkEVM/VCVio/blob/f5119c64ebb055d69c143704e12eba6df7dc386c/VCVio/CryptoFoundations/MerkleTree/MultiExtractability/StrongBound.lean
[vc-rbr]: https://github.com/Verified-zkEVM/VCVio/blob/d7089e46d69e07640fa23b5ae6b1b966f1d4b949/VCVio/CryptoFoundations/RoundByRound.lean#L60
