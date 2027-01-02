# Extractor efficiency and knowledge soundness

**Implemented measured contracts.** ArkLib states knowledge soundness together with a resource
certificate for the same named extractor. Keep three claims distinct: its probability of
extraction failure, its measured operation counts, and its running time in an explicit
computational model. FRI already supplies the first two. Completing the third requires charging
the computation between its measured instructions, as well as declaring how inputs and witnesses
are represented. The executable Toy IOP extractor needs both resource layers.

This chapter owns the near-term contracts: the unbounded games (E1), the measured-operation
contract (E2), the obligations of each soundness notion that names an extractor, and the FRI/Toy
requirements. The [execution-backend chapter](03b-extractor-execution.md) owns complete
execution bounds (E3, E3a) and security-parameter families (E7). The
[security chapter](03-adversarial-oracle-execution.md#6-extractors-and-knowledge-composition)
owns extractor access, causality, and knowledge composition. The
[roadmap](05-roadmap.md#extractor-efficiency-repair) owns implementation order and acceptance checks.
The unbounded games (E1) and measured-operation contract (E2) are implemented. Complete execution
bounds (E3) and the execution backend remain proposed.


## Existing guarantees and the repair

[`Verifier.knowledgeSoundnessWith`](../../ArkLib/OracleReduction/Security/Basic.lean)
fixes an extractor before quantifying over arbitrary malicious provers and their arbitrary private
input types. Its bad event is that the output statement-witness pair satisfies `relOut` while the
extractor returns no valid input witness. An extractor's `none` counts as failure. The
existential `knowledgeSoundness` and its typeclass `IsKnowledgeSound` impose no computational
restriction. Naming the extractor preserves the connection to a separate cost proof; it does
not itself prove efficiency.

The `Extractor.Straightline` type permits ambient oracle queries and `none` through `OptionT
(OracleComp oSpec)`. It runs once after the execution without rewinding the prover; narrower oracle
access is an additional contract. FRI and the executable Toy extractors use the empty ambient
specification; their retained input words remain separate read-only resources. Straightline access
to those words does not provide rewinding access to the prover.

The academic targets also separate error and time. GMW25 Corollary 5.6 gives deterministic
polynomial-time recovery from a safe FRI prefix with sufficiently many accepting positions,
by interpolation on those positions.
ABF26 Definition A.3 specifies an extraction time in its IOR game, while Definition A.5 specifies
per-round extraction times. Its knowledge-state function may be inefficient. These are distinct
targets: an efficient terminal extractor alone establishes neither round-by-round extraction nor
security of a Fiat–Shamir compilation. See the repository's
[GMW25 provenance](../kb/sources/GMW25/metadata.yml) and
[ABF26 provenance](../kb/sources/ABF26/metadata.yml) for the manuscript versions.

### The precise limitation of unbounded extraction

For any relation, classical choice defines a pure optional selector `chooseWitness x` which
returns a valid witness whenever one exists and `none` otherwise. For this selector the bad
event is exactly

```text
no w satisfies relIn(x, w)  AND  relOut(stmtOut, witOut).
```

The interaction layer proves the non-adaptive equivalence in
[`Interactive/Security/UnboundedExtraction.lean`](../../ArkLib/Interactive/Security/UnboundedExtraction.lean):
`Verifier.nonAdaptiveKnowledgeSoundness_iff_relationSoundness`, with an oracle-verifier form and a
form for transcript-only extractors. The plain theorem uses
`V.nonAdaptiveKnowledgeSoundnessWithOracle oracle I O D ε` for any joint oracle on ambient
and challenge queries. For a verifier over a smaller specification, apply it to
`V.liftWorld embedding`. The transcript-only theorem takes the embedding and its evidence
directly. These equivalences concern the existence of a non-adaptive extractor. They do not
cover adaptive, state-restoration or non-interactive extraction.
A theorem for a named extractor still constrains what it returns. The test file
[`ArkLibTest/Interactive/Security/UnboundedExtraction.lean`](../../ArkLibTest/Interactive/Security/UnboundedExtraction.lean)
derives the whole measured contract at budget `0` from relation soundness, for the classical
selector and a program without operations. It also gives a game in which that selector succeeds and
another named extractor fails.

The legacy `Verifier.soundness` tests membership in an output *language* and quantifies over
arbitrary output witness types. The knowledge game fixes `WitOut` and tests `relOut` on the
witness the prover supplies. Language soundness therefore implies relation soundness.
A converse needs the relevant witness-supply and execution assumptions: an output statement may
have a witness that the prover cannot supply at the required time. The trivial output relation of
an IOP is an appropriate first specialization.

`knowledgeSoundnessWith` retains the extractor's identity in the probability statement.
`knowledgeSoundnessWithResources` additionally names its measured program and instruction budget.
The executable Toy extraction theorem identifies its algorithm but has no operation-count or
complete-execution certificate.

## Extraction obligations across soundness notions

Every security notion that names an extractor makes a structural claim and, for an
efficient-extraction claim, a separate cost claim. ArkLib's extractor types are Lean functions or
`OracleComp` computations without a cost bound, so each existential notion below currently states
only its structural claim. The collapse above concerns the terminal straightline game. Each other
notion needs its own statement of what its unbounded form means, with its actual quantifiers.

| Notion | Extractor in ArkLib | Content without a cost bound | Additional obligation for efficient extraction |
|---|---|---|---|
| Terminal | `Extractor.Straightline` | Classical witness choice | Complete execution cost |
| Round-by-round | Backward maps | Local bounds on bad challenges | Stage and composition costs |
| Special soundness and CWSS | `Extractor.TreeBased`, from the statement, a transcript tree and its leaf witnesses | Each structured accepting tree with valid leaf witnesses yields an input witness, or exhibits an escape event; with a classical selector, the input statement lies in the language of the input relation | Tree processing; a knowledge corollary also bounds obtaining the tree and producing any escape |
| State-restoration knowledge soundness | `SRExtractor` | One extractor per budget; below | One extractor for every budget, realized by a measured program within a cost bound (`srKnowledgeSoundnessWithResources`); below |

For terminal knowledge soundness, bound the named extractor in its declared access model.
For round-by-round knowledge soundness, the backward maps belong to `Extractor.RoundByRound`
in the legacy layer and `KnowledgeStateFunction` in the interaction layer. Bound each stage
on its available prefix, intermediate witness sizes and the cost of composing the stages.

**Round-by-round knowledge soundness.** Neither layer requires efficient extraction in its
unmeasured round-by-round knowledge soundness predicate.
`Interactive.MeasuredKnowledgeStateFunction` adds an operation-count budget for each stage,
under the scope limits stated in `Interactive/Security/RoundByRound/MeasuredExtraction.lean`.
`MeasuredStages.programAlong` composes these named programs along a completed transcript.
`programAlong_budget_le` bounds their sum by the leaf bound, the step bound once per move and the
root bound under `BudgetAtMost`;
a per-stage bound alone supplies no uniform total on an unbounded-depth tree.

The legacy round-by-round extractor must return an earlier witness even on rejected or
irrelevant data. If the input-witness type is empty, such an extractor exists only when
`StmtIn × FullTranscript pSpec × WitOut` is empty (`Extractor.RoundByRound.exists_nonempty_iff`).
The [open-problems audit](../kb/audits/open-problems-list-decoding-and-correlated-agreement.md)
compares this with ABF26's single carrier. An option-valued legacy round extractor is a possible
redesign.

Per-round measured programs supply declared operation counts for named stage extractors. They
supply extraction-time evidence only after the E3 execution and uniformity obligations are proved.
ABF26 Definition A.5 bounds per-round extraction times, while its knowledge-state function may be
inefficient. The terminal `Proof.knowledgeSoundness`/`Proof.soundness` specialization of the
unbounded characterization is a separate follow-up; no equivalence for it is claimed here.

**State-restoration knowledge soundness.** At a fixed budget, `Verifier.srKnowledgeSoundness`
asks for one `SRExtractor` that works for every prover within the budget. Its extraction
experiment must preserve the joint distribution of the statement and the outcome. The probability
of the following event must be at most the error: the verifier accepts an output, the output and
the decoded witness lie in the output relation, and extraction fails. The extractor receives the
statement, the path, the completed view, the decoded output witness and both public query logs.
It may draw coins and query the world and the keyed challenge oracle. The definition permits a
different extractor at each budget and imposes no cost bound.

`Verifier.srKnowledgeSoundnessWithExtractor_of_rbrKnowledgeSoundness` certifies the same
query-free extractor `F.srExtractor` at every budget given a locally bounded knowledge state
function `F` and the counting premise `hcounts`. The game and `F` share `outputRelation` and
the fixed witness type `DecodedWit`. The payload reader supplies the witness `out`, and
`KnowledgeStateFunction.srExtractor` runs `F.extractAlong stmt view.val out` on the completed
transcript.

Efficient extraction also needs the cost of extraction together with replay and simulation of the
restoration oracle. `Verifier.srKnowledgeSoundnessWithResources` supplies the first part as an
operation count: one extractor for every budget, the run of a named measured program, with a cost
bound that may depend on the number of counted prover queries and on the statement. It bounds
neither replay nor running time. The
[resource contract](#state-restoration-resource-contract) states what it charges. The former
fixed-round wrapper, which it replaces, is recorded there as historical.

**Special and coordinate-wise special soundness.** FMN24 requires polynomial-time extraction from a
tree and derives a knowledge extractor with an expected number of prover executions;
[FMN24](../kb/papers/FMN24.md) records the source numbering and the
[zero-check audit](../kb/audits/noz26-zero-check-lemma10.md) its consequences. Polynomial time in
the size of a supplied tree need not be polynomial in the original instance: the tree's size is the
product of its per-round arities, which is exponential in the number of challenge rounds once every
arity is at least two. An escape disjunct supports a reduction to a computational assumption only
together with an efficient algorithm producing the escape; the event alone is existential. ArkLib
has no theorem deriving knowledge soundness from special soundness or CWSS by tree extraction. That
theorem is where the cost of obtaining the tree must be bounded.

Completing these structural contracts, especially for the interaction-layer knowledge games, precedes the
complete-execution work below; see the roadmap.

## The measured-operation contract

`knowledgeSoundnessWithResources` in `ArkLib/OracleReduction/Security/Resources.lean` packages
the existing game for a named `E` with a named `MeasuredProgram` `P` and budget `B : Kind → ℕ`.
The program contains its view, instructions, deterministic answers and charges; these are not
separate arguments to the security contract.
For an uncharged `view` from the extractor's inputs `x` to the program's view `v`, the current
obligations are schematically

```text
knowledgeSoundnessWith(init, impl, relIn, relOut, verifier, E, κ)
(E x).run = pure (P.run x)                    for every x
P.CostAtMost B                   (all views, all permitted response paths).
```

`P.run` constructs `P.view x` and answers each operation with `answer`. The legacy contract takes
one budget at fixed parameters, uniformly over its views; a representation-size-dependent budget
is not part of that API. The former native state-restoration wrapper, now
[historical](#state-restoration-resource-contract), instead allowed a family
`messageBound challengeBound : Input → Kind → ℕ`. Those stated separate bounds for each
statement and role, with no growth-rate or uniform implementation claim. A dependent
specification can certify responses, as FRI's does. Representation choices, the view, answers,
charges and budget remain inspectable through the named program. Its output equality connects it
to the same `E` as the game theorem; it is not a backend execution-cost bound or a uniform-code
proof.

The legacy measured contract has the following API scope:

- **Deterministic answers.** Each answer `answer v o` has type `spec v o`. `queryImpl v` gives
  the same answers as a `QueryImpl (spec v) Id`.
  `RealizesExtractor` identifies the extractor's monadic run with `pure` of the measured result;
  ambient `oSpec` queries are outside this contract.
- **Uniform budget.** One budget bounds every view at fixed protocol parameters. The legacy
  contract takes neither an input-size function nor a per-view budget.
- **Certificate operations.** `Verifier.knowledgeSoundnessWithResources.mono` raises the budget.
  The resource API has no dedicated certificate-transport theorem for proved program equalities.

A budget allowed to depend freely on each input or view can be defined as the program's own
worst-case cost there whenever that cost is finite. Such a bound can be vacuous as an independent
complexity guarantee. The legacy budget is one value per parameter set covering every view; a
parameter-indexed budget defined as the program's supremum cost there likewise proves only
finiteness. FRI's bound has content because `extractCostBound` is an explicit closed form.
Native statement-indexed budgets remain legitimate
operation-count bounds. To derive a size-based efficiency claim, specify the input-size measure
and budget envelope independently of the program's measured cost and prove the required growth
bound; an input index alone supplies neither.

The legacy contracts use `Kind → ℕ` with pointwise addition and order for any `Kind`, including
`ℕ`. They bound each coordinate separately. In the interaction layer,
`MeasuredKnowledgeStateFunction` requires `[Finite Kind]`, which lets us sum the counts over
all kinds to derive a scalar total. The generic measured predicates also accept other cost types.
Scalar counts can use `Unit → ℕ`. Empty `Kind` records no resources, and
zero charges still record no work. Generic measured stages and VCVio's weighted algebra allow
other additive valuations, including signed, maximum or saturating models; those are not raw
operation counts.

Pricing retains the raw count profile. Finite kinds allow finite sums; more general weighted APIs
need finite support or a proved summability argument. Transporting additive bounds needs
a justified monotone additive valuation, or an explicitly proved alternative bound. A maximum or
saturation may be a useful derived statistic, with that interpretation stated. Neither natural
counts nor positivity proves accounting adequacy: zero charges, free views and omitted pure work
remain possible.

Use VCVio's existing `WorstCaseCostBound` or `AddWriterT.PathwiseCostAtMost` after the actual
interpreter. Prefer the former when the structural instruction specification captures all allowed
responses; use the latter when an interpreted environment is essential, with an explicit bridge.
Do not introduce a third cost-bound predicate. An adapter from FRI's deterministic
`profileArithmetic` should prove equality to the chosen VCVio instrumentation before transporting
its bounds.

Retain finite coordinate vectors such as FRI's `ArithmeticCostKind → ℕ`; VCVio's charge functions
`spec.Domain → ω` already support them, since `ω` may be a vector type. `ResourceProfile ℕ Capability` is useful when separating intrinsic work from calls to
external capabilities. It need not replace every existing vector. If capabilities are substituted,
use `ResourceProfile.instantiate` and prove the bound for the actual handler programs. Its
algebraic substitution identity alone does not price a handler or establish its semantics.

### Proof and accounting boundary

This is the authoritative accounting boundary for the current E2 certificates. Each named
program's bound covers **all views and all completed instruction paths permitted by its
specification**, not just views reached in a successful game or the path that the answers select.
Only declared instruction charges are counted. The **common E2 exclusions** are:

- constructing and evaluating input views, and evaluating answers beyond their declared charges;
- uninstrumented pure Lean computation, including control flow, allocation, copying, storage and
  index/address arithmetic between charged instructions;
- representation, input-decoding and field bit costs beyond the declared interface charges.

Existence of some budgeted program is not evidence: `BudgetedProgram.ofFun f` realizes every `f`
with budget zero. Only a named program with a reviewed instruction set and charges is evidence.

Knowledge and relation predicates are logical security specifications. The count certificates
also give no bound on constructing, evaluating or deciding them. A complete execution certificate
must charge such work when its actual algorithm performs it; it need not decide a predicate
merely because the security game mentions it.

| Certificate | Proven connection and bound | Additional exclusions beyond the common E2 boundary |
|---|---|---|
| Legacy `knowledgeSoundnessWithResources` | The named game extractor equals the deterministic measured run, with its finite natural-vector budget. No protocol instantiates it since the legacy FRI specification was deleted | Retained-history/challenge reconstruction from the statement/transcript, and other input preparation performed in the view |
| Native FRI straight-line extraction (`Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources`) | The straight-line extractor returns the run of the guarded program `friStraightLineProgram`. When the final polynomial has at most `d` coefficients the program runs `extractBudgetedProgram` with budget `extractCostBound n s d d` for each arithmetic instruction kind; otherwise it returns `0` and charges nothing | The arithmetic instruction set charges field operations, coefficient, node and value reads and metadata ticks only. Reads of the committed words, domain points, challenges and final polynomial, the guard's size read, the squarings that compute projected query points, and setup and cache operations are uncharged |
| Native measured stages and `programAlong` | see the note below the table | see there |
| Former state-restoration resource theorem | historical; see the contract below | see there |
| Native straight-line extraction | Stage bounds for the actual transcript | See below |
| Native `nonAdaptiveKnowledgeSoundnessWithUniformResources` | The same game theorem plus one fixed program that realizes the extractor and meets one budget across all inputs | Implementing read operations, the output decoder and the verifier run |
| Native state restoration | Stage bounds uniform over paths | See below |
| Native Fiat–Shamir `knowledgeSoundnessWithResources` from round-by-round knowledge | The NARG probability theorem at every query budget for `E.toNARG`, the identity between it and the run of `FiatShamir.extractorProgram`, and `k • readCost` for the challenge reads plus the state-restoration budget | The native stage exclusions, the decoder `D`, the search for each log entry and the game's run |

**Native straight-line extraction.**
`Verifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing`
proves `V.nonAdaptiveKnowledgeSoundnessWithResourcesUsing world draw I O D E ε program budget`
for the same draw as the local bound. It certifies the probability bound for the named
extractor and identifies its run with `MeasuredStages.programAlong`. On transcript `tr`,
the cost bound is
`leafBound + (completeSpine plainRoles tr).length • stepBound + rootBound`.
The budget excludes the work listed below for native stages, the game's output decoder `D` and
the verifier's run.

**Native state restoration.**
`Verifier.srKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness` certifies the probability
bound at every query budget for `M.srExtractor` and identifies its run with `M.srProgram`.
The budget excludes the work listed below for native stages, the payload reader, completion of
the view and the game's run.

**Native measured stages and `programAlong`.** Each selected stage map is realized. Backward path
composition returns `KnowledgeStateFunction.extractAlong` and sums the stage budgets. Beyond the
common E2 boundary, these native stage exclusions apply: choosing or constructing programs from
prefixes or paths, intermediate witness sizes, carrier conversions, acquiring the path and replay.

These are selected-operation certificates, not polynomial-time bounds. In particular,
`pure (f input)` has zero query cost independently of the computation of `f`; positive query
charges do not account for that work. E3 instead requires the complete execution/access/termination
contract in the [execution chapter](03b-extractor-execution.md#the-complete-execution-contract).
It accounts for all implementing work in that model's declared units. Bit-machine and physical
claims still require evidence at those layers.

FRI's theorem in `ArkLib/ProofSystem/Fri/MeasuredKnowledgeSoundness.lean` combines the named
extractor's knowledge game with concrete operation counts under the boundary above. This result
is independent of the proposed execution backend and family-level claims.

### A fixed program at fixed protocol parameters

The native [uniform contract](../../ArkLib/Interactive/Security/UniformKnowledgeSoundness.lean)
fixes the access interface, program and budget before the statement, transcript and decoded
witness are available. A plain extractor can also read both query logs. The contract requires
agreement with the named game extractor on every such input, including rejected transcripts.

The program is uniform across inputs. Challenge sampling is a separate choice.
The headline form uses fresh uniform challenges. As in the measured contract,
`Using` takes a challenge draw and `WithOracle` takes a stateful oracle. For plain
verifiers, the headline and `Using` forms take an ambient oracle `world`.

An [access interface](../../ArkLib/Interactive/Security/ExtractorAccess.lean) determines the
operations, their answer types, the handler and the price list. Only the handler receives the
input. A free operation must return the same answer on all inputs. The program is a PolyFun
`FreeM` tree. Each branch can depend on previous answers. `Access.CostAtMost` uses VCVio's
`WorstCaseCostBound` to bound the `Path.charge` of every completed path, including paths
through inconsistent replies.
The budget is a vector of natural numbers. It gives a separate bound for each kind.
Summing the bounds over a finite set of kinds bounds the number of calls when every
operation has a positive price in one of those kinds. If every operation costs one in the
same kind, for example, the budget in that kind bounds the calls.

`Access.runWithCost` runs the program with VCVio's `QueryImpl.withAddCost` and returns
the result and the cost together. The recorded cost equals the charge of the path selected by
the input (`runWithCost_eq`). If a second input agrees on every operation affordable at that
cost, it selects the same path (`path_eq_of_agree_of_charge_le`). If a single run costs zero,
the program returns the same result on every input (`run_eq_of_zero_cost`).

`Access.postprocess` lets a fixed program pass its result to an existing `MeasuredProgram`.
The local program sees only that result. Its budget adds to the read budget. For an oracle
verifier, `.toMeasured` specializes the combined program to the statement and transcript,
recovering the measured contract at the same error and budget. The plain version works
exactly when the extractor ignores its logs (`measured_iff`). No change of price type
can help when changing a log changes the answer (`RealizedBy.run_eq_empty_logs`).
[An extractor that tests whether a log is empty](../../ArkLibTest/Interactive/Security/UniformKnowledgeSoundness.lean)
shows why.

The measured contract's `mapCost` can report selected costs of that fixed program.
For example, charge for field reads and omit local arithmetic. The projection may
give an input-dependent operation price zero. In that case the projected price list
cannot replace the original one in the access interface.

The interface determines the information content of a read. A single request returning the
witness could cost one in a poorly chosen interface. Review the requests and their answers
together. Uniformity here is across inputs at fixed parameters. E3 still needs a uniform
implementation across parameters, representation sizes and a cost for the work between
requests.

### State-restoration resource contract

**Historical.** This contract described the fixed-round state-restoration game, which was removed
on 2026-12-12. Its last version is pinned at [`Budget.lean` at `3470fb8379`][sr-budget]. There,
`MeasuredKnowledgeStateFunction.stateRestoration_oracle_knowledge_soundness_nonuniform` kept the
original game and extractor. For every input and completed transcript, it also proved:

- for **every** adversary witness, running the composed stage program on the witness converted by
  `readWitness` returned exactly the extracted input witness;
- the composed program cost at most the protocol budget on every execution path. The budget was
  built from the per-statement bounds `rootBound`, `messageBound`, `challengeBound` and
  `leafBound`: at most the leaf bound, plus `k` times the message and challenge bounds, plus the
  root bound.

The theorem did not charge `readWitness`.
`stateRestoration_oracle_knowledge_soundness_nonuniform_withReadOut` also charged a program
`readOutProgram` that realized `readWitness`. `_nonuniform` referred to the round-error schedule.
Statement-indexed bounds asserted neither a growth rate nor one uniform executable implementation.

[sr-budget]: https://github.com/Verified-zkEVM/ArkLib/blob/3470fb8379b9e195829cf3c5fb5d632792a68811/ArkLib/Interactive/Security/StateRestoration/Budget.lean

**Current tree version.** `Security/StateRestoration/Measured.lean` defines the tree version for
`srGame`. An `SRExtractor.Program` gives a measured program at each statement, path and completed
view, on the decoded output witness and both query logs. The predicate
`Verifier.srKnowledgeSoundnessWithResources` asks for three things:

- the extractor `E` meets `srKnowledgeSoundnessWithExtractor` at every query budget `Q`, with error
  `error Q`;
- `E` returns the run of the program on every input (`SRExtractor.RealizedBy`);
- every completed path of the program costs at most `budget n stmt` on an input whose prover log
  has `n` counted queries (`MeasuredProgram.CostWithin`).

The cost type `ω` is a parameter: PolyFun's cost language and a change of cost model
(`MeasuredProgram.mapCost`) instantiate it. `Verifier.srKnowledgeSoundnessWithResources.mapCost`
maps the predicate along a monotone additive map. `srGame_countedQueries_le` shows that the prover
log of every supported outcome of a `Q`-bounded prover has at most `Q` counted queries. With it,
for a budget monotone in the number of counted queries, `charge_le` bounds the cost by
`budget Q stmt` on the game's outcomes.

`Security/StateRestoration/MeasuredOfRoundByRound.lean` proves the predicate from a measured
knowledge state function `M`:
`Verifier.srKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness` names the program
`M.srProgram`. It runs `MeasuredStages.programAlong` on the output witness along the completed
view. The budget is `leafBound + moves • stepBound + rootBound`,
where `moves` bounds the number of moves on every path. The budget does not grow with `Q`,
because the program reads no query log. The error is the one of
`Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness`, and the `_uniform` form bounds it by
`(Q + k) * e`.

`FiatShamir/MeasuredKnowledgeSoundness.lean` carries the predicate through the compiler.
`FiatShamir.extractorProgram` reads the completed view from the verifier log with one read per
challenge node, at `readCost` each, and then runs the state-restoration program.
`Verifier.fiatShamir_knowledgeSoundnessWithResources_of_sr` concludes
`NARG.Verifier.knowledgeSoundnessWithResources`
(`NonInteractive/MeasuredSecurity.lean`) for `E.toNARG` with the same error and the budget
`k • readCost + budget n stmt`, where `k` bounds the challenge nodes on every path. It assumes
that `budget` is monotone in `n` and nonnegative at `n = 0`, and that `0 ≤ readCost`. The answer
to a read is the log's entry, found without charge. The per-entry charge therefore counts reads, not
the search for an entry. The corollary
`Verifier.fiatShamir_knowledgeSoundnessWithResources_of_rbrKnowledgeSoundness` combines both
steps. `NARG.Verifier.knowledgeSoundnessWithResources.mapCost` maps the NARG predicate along a
monotone additive map. [D23](interaction-rebuild/D23-resource-indexed-security.md) records the
design.

**Current straight-line extraction.** For straight-line extraction outside state restoration,
`Security/Implications/MeasuredKnowledgeSoundness.lean` is the current measured result:
`MeasuredKnowledgeStateFunction.straightLineProgram` and
`Verifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing` bound the stage
programs by one common step bound per move. The resource predicates they conclude,
`Verifier.nonAdaptiveKnowledgeSoundnessWithResources` and
`OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources`, are defined in
[`Interactive/Security/MeasuredKnowledgeSoundness.lean`][measured-ks]; the stage programs are in
[`Interactive/Security/RoundByRound/MeasuredExtraction.lean`][measured-stages]. The cost type `ω`
of both predicates is a parameter, as in the state-restoration form. Their `mono` can increase the
error and the budget. Their `mapCost` maps the prices and the budget along a monotone additive map,
and keeps the extractor and the error. The budget bounds a sum of prices, which is a number of
instructions only for suitable prices ([D23](interaction-rebuild/D23-resource-indexed-security.md),
section 5).

[measured-ks]: ../../ArkLib/Interactive/Security/MeasuredKnowledgeSoundness.lean
[measured-stages]: ../../ArkLib/Interactive/Security/RoundByRound/MeasuredExtraction.lean

Native contracts and path composition are implemented on `main` and validated by acceptance
fixtures. FRI is a concrete client: [`Fri/MeasuredKnowledge.lean`][fri-measured] defines
`Fri.friMeasuredStages` and `Fri.friMeasuredKnowledgeStateFunction`, proves that the composed
program computes `extractAlong` (`Fri.run_friMeasuredStages`) and bounds its cost by
`extractCostBound n s d d` (`Fri.programAlong_budget_friMeasuredStages_le`).
[`Fri/MeasuredKnowledgeSoundness.lean`][fri-measured-ks] proves end-to-end measured knowledge
soundness of FRI with that program and budget (`Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources`).
What remains open is to instantiate the measured state-restoration and Fiat–Shamir theorems for
FRI. The
[native composition priorities](05-roadmap.md#native-resource-composition) own the remaining
client and resource-closure obligations.

[fri-measured]: ../../ArkLib/ProofSystem/Fri/MeasuredKnowledge.lean
[fri-measured-ks]: ../../ArkLib/ProofSystem/Fri/MeasuredKnowledgeSoundness.lean

## Complete execution

**Required later.** An unqualified efficient-extraction claim needs a bound on the extractor's
complete execution in a declared model, including the computation between measured instructions.
The measured contract does not supply it. This work (E3) follows the interaction-layer soundness contracts
and their composition, so that terminal, per-round, tree-based and composed extractors share one
interface. No probability theorem waits for it; results proved meanwhile keep their
operation-count label. E3a's algebraic backend in PolyFun is the proposed route. Another execution
model with a reviewed adequacy argument can replace it. A reviewed adequacy argument is distinct
from a proved correspondence to a standard machine, which neither route supplies initially. The
[execution-backend chapter](03b-extractor-execution.md) states the proposed
`knowledgeSoundnessWithin`, the backend requirements, and the security-parameter family corollaries.

## API placement and erasure

A measured program is independent of any game: it contains an input view, a charged instruction
program, deterministic answers, and charges. Each security layer supplies its resource contract
for that layer's extractor shape. PolyFun owns the game-independent programs in
`PolyFun.PFunctor.Free.Cost.Measured`. VCVio supplies the oracle-cost lemmas in
`VCVio.OracleComp.QueryTracking.MeasuredProgram`. The legacy game conjunctions and erasure lemmas
live in `ArkLib/OracleReduction/Security/Resources.lean`. The FRI
certificate lives in `ArkLib/ProofSystem/Fri/MeasuredKnowledgeSoundness.lean`; the Toy decoding
certificate remains proposed. Interaction-layer games consume the same measured programs through
their own adapter: `ArkLib/Interactive/Security/RoundByRound/MeasuredExtraction.lean` defines
`KnowledgeStateFunction.MeasuredStages` and `MeasuredKnowledgeStateFunction`. The
[state-restoration resource contract](#state-restoration-resource-contract) records the former
fixed-round version as historical and its tree version in
`Interactive/Security/StateRestoration/Measured.lean`.
`MeasuredStages.programAlong` in `MeasuredExtraction.lean` returns a budgeted program for the
same `KnowledgeStateFunction.extractAlong` on each completed transcript and output witness. Its
accounting boundary is stated above, rather than being an additional execution-time guarantee.
The former role/depth bounds are historical.

CompPoly owns polynomial algorithms and their generic semantic and size facts. PolyFun owns
measured programs and their composition. VCVio supplies oracle-cost instrumentation. ArkLib
hosts arithmetic instrumentation adapters under `ArkLib/ToCompPoly/Univariate/` and owns the protocol-specific
extraction/game connections. Extract shared cross-library adapters into an appropriate owner when
a demonstrated API need calls for them; their current location is not a permanent ownership rule.
The deeper execution backend proposed for PolyFun remains later work; these operation profiles
do not establish its adequacy or a full running-time bound.

The measured security contract retains `E`, the named `MeasuredProgram` `P`, and `B` as parameters.
The view, answers and charges remain public fields of `P`. The realized
contract of the execution-backend chapter additionally retains `Q`, `bd`, the response contract and
`T`. Its evidence contains the actual implementing code/realization and its semantic and run-bound
proofs. Operational code must be executable; a proof using classical reasoning is compatible with
that requirement, while using classical choice to manufacture the running witness values is not an
implementation.

For the terminal straightline game, the implemented count contract erases to
`knowledgeSoundnessWith`, then to existential `knowledgeSoundness`. A proposed complete-execution
certificate also erases to its named game:

```text
knowledgeSoundnessWithin → knowledgeSoundnessWith → knowledgeSoundness
knowledgeSoundnessWithResources → knowledgeSoundnessWith → knowledgeSoundness.
```

Deriving `knowledgeSoundnessWithResources` from a complete-execution result additionally needs its
own E2 evidence for the same named program: `RealizesExtractor`, the deterministic/no-ambient-query
scope, and the required natural-vector count bound. Supply that certificate independently or prove a
bridge that actually yields those obligations. A forward code-cost simulation or bit bound alone
need not bound field-operation counts. The native and round-by-round games retain their own erasure
lemmas; this diagram is not their terminal characterization.

There is no reverse implication from a measured profile to realized time. A proposed family
certificate supplies its own shared polynomial; it does not imply an arbitrarily chosen concrete
budget. FRI's current resource theorem names its extractor and concrete operation-count budget.
The corresponding Toy resource certificates remain proposed.

### Polynomial algorithm accounting

Cost certificates identify the implemented algorithm as well as its result. CompPoly's raw
`eval`/`eval₂` specifications use a power sum, but their `@[csimp]` equations in
`CompPoly.Univariate.Raw.Proofs`
and the canonical equations in
`CompPoly.Univariate.Basic`
dispatch compiled evaluation to the Horner `Array.foldr` in
`CompPoly.Univariate.Raw.Ops`.
ArkLib's measured [`Arithmetic.evalRaw`](../../ArkLib/ToCompPoly/Univariate/ArithmeticEvaluation.lean)
uses repeated [`Arithmetic.power`](../../ArkLib/ToCompPoly/Univariate/Arithmetic.lean) instead.
No compiler rewrite has been shown to replace that instruction program with Horner. Its profile
therefore certifies that power-sum algorithm. FRI's measured
[`extractProgram`](../../ArkLib/ProofSystem/Fri/ExtractionCost.lean) does not use it: it charges
its own Horner evaluation, and `extractPolynomial` is the result projection of that program. Ordinary
compiled CompPoly evaluation follows the separate Horner dispatch; equality of values does not
transfer either cost profile. Compiled fixtures exercise outputs and recorded counters, not a
proved bound on host runtime.

Compiled calls to CompPoly's `Raw.mulRaw` use `Raw.mulRawFast` through the `@[csimp]` lemma
`mulRaw_eq_mulRawFast`.
[Two equations](../../ArkLib/ToCompPoly/Univariate/ArithmeticConvolutionTrace.lean)
relate this loop and [the measured program](../../ArkLib/ToCompPoly/Univariate/ArithmeticPolynomial.lean)
to the same list of coefficient windows for all input sizes. Window `k` lists the pairs
`(i, j)` of stored indices with `i + j = k`, in increasing order of `i`. An empty left factor
gives an empty product array. With a nonempty left factor of length `m` and an empty right
factor, the product retains `m - 1` zero entries. Flattening the windows gives a
permutation of all pairs of stored indices (`Convolution.flatten_windows_perm`).
Its length supplies the product count in the profile.

- `Arithmetic.mulRawFast_eq_entrySums` unfolds the loop and expresses its result by adding
  each window's products to zero from left to right.
- `Arithmetic.runLog_mulRaw` identifies the complete VCVio query log of `Arithmetic.mulRaw`.
  Each term generates a tick, two indexed reads, a multiplication and an addition to the
  partial sum, even when the product is zero. The log includes the operands and replies.

The [acceptance module](../../ArkLibTest/ToCompPoly/Univariate/Arithmetic.lean) checks the
compiler rewrite and the log for a padded example. The loop equation states an equality of
arrays. Only the measured program has a formal operation trace. These checks give no theorem
about instruction order in generated code. The
[exact profile](../../ArkLib/ToCompPoly/Univariate/ArithmeticConvolutionCost.lean)
counts one addition, one multiplication and two reads per pair of stored coefficients.
Metadata counts a tick per term, a tick per output position and one terminal tick.
Canonical multiplication also charges the final trim.

CompPoly's `Raw.trim` in `CompPoly.Univariate.Raw.Core` uses `lastNonzero` (`findIdxRev?`)
followed by a prefix `extract`. The measured
[`Arithmetic.trimRaw`](../../ArkLib/ToCompPoly/Univariate/ArithmeticPolynomial.lean) recursively
reads, tests and pops trailing coefficients; its
[profile bounds](../../ArkLib/ToCompPoly/Univariate/ArithmeticPolynomialCost.lean) certify that
program. Output equality leaves copying, allocation, indexing and control costs unpriced. These
audits concern the named definitions, with no whole-library machine-time or performance claim.

## FRI integration

The FRI extractor [`extractPolynomial`](../../ArkLib/ProofSystem/Fri/Extraction.lean) scans the
`N = 2^n` positions of the initial domain, keeps the first `D = 2^(∑ j, s j) d` positions at
which every fold check passes, and interpolates the input word on them.
[`extractProgram`](../../ArkLib/ProofSystem/Fri/ExtractionCost.lean) is the same computation as a
measured program over the arithmetic instruction set, and `profileArithmetic_extractProgram_fst`
states that its result is `extractPolynomial`. `profileArithmetic_extractProgram_le` bounds its
charge of each instruction kind by `extractCostBound n s d e` when the final polynomial has at
most `e` coefficients, including runs in which every check fails.
[`fri_nonAdaptiveKnowledgeSoundnessWithResources_le`](../../ArkLib/ProofSystem/Fri/MeasuredKnowledgeSoundness.lean)
packages this program and budget into straight-line knowledge soundness of the verifier of
`fri`, with an error at most that of `fri_nonAdaptiveSoundness`.

Final witness reconstruction runs the
[`interpolateNodal` routine](../../ArkLib/ToCompPoly/Univariate/ArithmeticNodalInterpolation.lean).
It builds one nodal polynomial, then divides it synthetically by each linear factor and evaluates
the quotient at that node by Horner's method. Below four nodes it calls the Lagrange-basis
`interpolate`, which is cheaper there. Both branches return the same value, and its budget
`nodalInterpolationProfileBound` is at most `interpolationProfileBound` in every coordinate.

Write `b_j = 2^(s_j)` and let `M` bound every `b_j`. `extractCostBound_le` shows that the budget
allows at most

```text
N ((k + 1)(8 M^2 + M + 1) + e) + 8 D^2
```

additions, and as many subtractions, multiplications, inversions and equality tests. The bound
charges every position all `k + 1` fold checks and the evaluation of the final polynomial, while
the scan stops at a position's first failing check and after `D` kept positions. Each fold check
is charged `8 M^2` for the interpolation, `M` for the evaluation of the interpolant and one
equality test. The term `8 D^2` budgets the final interpolation by the nodal method. The factor
`8` comes from `nodalInterpolationProfileBound_le_eight_mul_sq`. For a fixed schedule the bound
is therefore linear in `N` and quadratic in `D`. `lake exe fri-extractor-runtime` prints the
budget and the measured charges on small instances.

The budget charges only the declared instructions. View construction, handler work beyond each
instruction's price, and local computation stay outside the budget. Retained domain and word
functions therefore need their own implementation costs. The
[accounting boundary](#proof-and-accounting-boundary) and the
[FRI audit](../kb/audits/fri-soundness.md) give the
full scope.

## Toy IOP integration

Use the executable interleaved-RS
[`transitionExtractor` and `straightlineExtractor`](../../ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean).
The classical choice extractor remains a proof-side result with no efficient-extraction claim.
Preserve the executable theorem's existing `certifiedExtractorError` and the exact post-challenge
agreement-set construction.

Let `N = Fintype.card ι`, interleaving width be `s`, and scalar row dimension be `L = k/s`.
The algorithm computes the maximal agreement set for the combined message `g`, then decodes
both input words, each with `s` scalar rows. The
[current scalar decoder](../../ArkLib/ProofSystem/ToyProblem/ErasureDecoder.lean)
interpolates over the retained node set and performs a re-encoding check. Its cost depends on the
number of retained nodes, up to `N`, not just `L`.

Build a measured decoder using the reusable arithmetic/interpolation layer currently consumed by
FRI. Move generic reusable components into their owning arithmetic layer, keeping FRI-specific
access operations local. Prove output equality on every input, including insufficient-node and
failed re-encoding cases. Replacing interpolation on all retained nodes by interpolation on the
first `L` nodes is a separate optimization; equality on good histories alone does not preserve
the exact extractor theorem on arbitrary inputs.

The executable outputs are Lean functions over finite indices. In particular, row decoding may be
delayed until a returned function is applied. A cost certificate must materialize the finite
witness tables, or charge each subsequent evaluation under an explicit functional-output
contract. Use eager finite tables for the first certificate, with a proved projection to the
existing witness. Merely returning a closure cannot discharge the cost of producing its values.
Likewise, supply an explicit enumeration/index representation for `ι`; `Fintype` and an arbitrary
domain embedding alone provide no runtime bound.

Separate budgets for agreement-set scanning, scalar interpolation, re-encoding, input access,
and assembling the two witnesses. A suitable proof target is a concrete sum of one agreement
budget and `2s` scalar-decoder budgets with node count at most `N`, plus materialization overhead.
Cubic interpolation and the existing power-sum evaluation give a conservative polynomial target;
derive its actual constants and degree from the measured implementation. Do not assert the paper's
`O(enc_C + ecor_C)` performance for a different decoder without matching its cost conventions.

The toy problem runs on the interaction layer. In `Impl/IRS.lean`, the native knowledge-state
functions `rbrKnowledgeStateFunction` and `simplifiedRbrKnowledgeStateFunction` keep the input
witness at every prefix, and the round-by-round extractors `rbrExtractor` and
`simplifiedRbrExtractor` run at the leaf. To use `MeasuredStages.programAlong`, measure the actual
backward maps of these knowledge-state functions. No measured extraction bound exists for this
protocol yet.

Then certify each invoked stage on its actual available prefix and retain the knowledge-state
function as proof-side data. These certificates give per-round operation counts; extraction time
additionally needs E3, including a uniform program taking the prefix as data. The terminal and
per-round certificates must identify their respective public extractors; one does not imply the
other without a timing and composition proof.

## Completion criteria and design review

The repair is complete for a protocol only when its public result names the extractor, bounds
its game error, carries the resource certificate for that same computation, and identifies the
representation and computational model. A result carrying only operation profiles must retain
that description. An algebraic execution result may be published before a bit-machine refinement,
provided its primitive assumptions are explicit.
Its adequacy review is not a theorem connecting it to a standard machine; keep that boundary
visible when describing the result.

Review the implementation against counterexamples that expose weak contracts:

- `pure (chooseWitness x)` has zero instruction cost and a zero-budget certificate through
  `ofFun`; that certificate is not efficiency evidence. A genuinely efficient selector can still be
  certified by actual code.
- A charged query followed by expensive pure computation is not bounded by the query count alone.
- A positive vector charge has zero entries in other coordinates; admissibility uses the intended
  scalar valuation or a full execution-domination theorem, not coordinatewise positivity.
- An unavailable query with no completed run does not establish termination or valid access.
- `none`, timeout, and modeled extraction faults after acceptance count as extraction failure.
- Arbitrarily slow word/domain functions cannot inherit unit-time concrete implementations.
- A returned function whose body performs decoding does not constitute a materialized witness.
- An unrelated lookup-table machine cannot inherit an E2 profile merely from output equality;
  bound the actual named backend code, including its encoded code and data.
- Free per-statement code or prefix-selected programs do not establish a uniform extractor.
- Distinct per-size machines, free embedded tables or code generation do not establish E3.
- A stage budget of one permits arbitrarily large composed cost without a path-depth bound.
- Signed cancellation or a reversed order can bound a weight without bounding operation counts.
- Replacing a budget or backend changes the contract; costs cannot be erased while retaining the
  same efficiency claim. Cost erasure may yield only the existing unbounded game theorem.

Current E2 composition sums declared instruction costs and proves the extractor's output
identity within that declared count model. Its [accounting boundary](#proof-and-accounting-boundary) leaves outer views, prefix-selected
programs and carrier conversions uncharged. To obtain E3 composition, also prove
semantic agreement and execution costs for the named code, program-family uniformity,
intermediate representation sizes and witness availability, charging conversion, copying and
output construction. These are E3 obligations, not additional premises of the existing E2 count
composition theorem. The [native composition priorities](05-roadmap.md#native-resource-composition)
record the further resource-closure work; per-path composition alone does not prove it.
Persistent-world and causal restrictions on knowledge composition still apply.
The [execution chapter](03b-extractor-execution.md#expected-time-rewinding-and-tree-acquisition)
separates expected-time/rewinding composition from these pathwise additive bounds.
