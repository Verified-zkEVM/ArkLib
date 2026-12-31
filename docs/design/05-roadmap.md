# Interaction framework roadmap

**Last reviewed:** 2026-12-08. This page lists the remaining design and implementation work for
ArkLib's interaction layer (`ArkLib/Interactive/`). The
[current-status page](00-current-status.md) records what has landed and the supported dependency
versions. Protocol-level status, including the legacy-layer protocol developments, is on the
public [roadmap](../../ROADMAP.md), which also states the
[migration plan](../../ROADMAP.md#priority-replace-the-legacy-layer): feature parity, ports with
a proved equivalence, then deletion of the legacy layer. The design documents define the model: see the
[oracle-reduction core](02-oracle-reduction-core.md),
[oracle execution and security games](03-adversarial-oracle-execution.md), and
[oracle-elimination compiler](04-oracle-elimination-compiler.md).

**Status terms:** *proposed* means designed but not started; *conditional* means do the work only
when a real client demonstrates the need. Every item on this page is open. The
[current-status inventory](00-current-status.md) lists the landed modules and theorems with their
hypotheses.

## Scope and contracts

Continue from the ordinary paired runner and the interaction-layer results listed in
[current status](00-current-status.md). Preserve the prover's actual continuation, its private
memory, declared oracle access, and the order of effects. Do not add a second executor or a separate
prover-state machine.

The exact tree, access, closing, and effect-order contracts belong to the
[access and execution contract](01c-access-execution-contract.md) and
[oracle-reduction core](02-oracle-reduction-core.md). Persistent state, the adversary's view,
security events, and fault accounting belong to
[oracle execution and security games](03-adversarial-oracle-execution.md). The first verifier
composition result uses a boundary that returns data and has no pending action. If a protocol needs
an effect at that boundary, represent it as a protocol move or prove the local effect-order law.

In the Sumcheck loop (`Summand.sumcheck`), the final equality between the original
polynomial oracle and the claimed value stays in the output oracle relation, and the loop makes no
final verifier query. `Summand.checkedSumcheck` (`Sumcheck/Checked.lean`) runs the loop
and then `FinalEval.finalCheck`, which checks the final claim with queries. The main Sum-check specification of
[chapter 06](06-protocol-definitions.md) ends with a final query and decides the claim itself.

## Interaction-layer protocol clients

[Current status](00-current-status.md#interaction-layer-security) records which protocols use the
interaction layer and which of its certificates still lack a protocol client. A legacy-layer assembly does not
port a protocol.

1. **Efficient Sumcheck and legacy correspondence.** Optimize the Boolean multilinear case using
   CompPoly evaluation tables, with proved message/update algorithms and separately stated costs.
   The computable general prover alone makes no efficiency claim. Relate the Sumcheck
   `(Sumcheck.oracleSummand R deg).chain`
   ([D13](interaction-rebuild/D13-choreo.md), [D14](interaction-rebuild/D14-sumcheck-summands.md))
   to the legacy Sumcheck, so that the complete legacy-layer and interaction-layer security games
   are related; do not treat the interaction-layer result as silently proving the legacy
   declarations. The single-round legacy correspondence and `indexedVerifier`, which earlier
   versions of this item named, were removed with the old interaction-layer Sumcheck.
2. **An interaction-layer knowledge client.** Instantiate `KnowledgeStateFunction` for a protocol
   with a nontrivial witness, for example a committed or hidden polynomial. State the witness
   relation explicitly and prove `OracleVerifier.rbrKnowledgeSoundness` for the actual verifier,
   with fresh uniform challenges and an error per challenge node.
   `OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing`
   (`Security/Implications/KnowledgeSoundness.lean`) gives straight-line knowledge soundness, with
   the state function's backward maps as the extractor. For a supplied draw it takes
   `V.rbrKnowledgeSoundnessUsing draw I O err` to
   `V.nonAdaptiveKnowledgeSoundnessUsing draw I O D ε`. For uniform challenges, state the
   conclusion as `V.nonAdaptiveKnowledgeSoundness I O D ε`.
   State the input and output relations as sets of statement-witness pairs. The output decoder
   returns a witness of the state function's output type. The extractor runs the backward maps
   directly on that witness, and the game checks the same output relation. With stage programs
   (`MeasuredKnowledgeStateFunction`),
   `OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing`
   (`Security/Implications/MeasuredKnowledgeSoundness.lean`) also bounds the operation counts of
   that extractor. The client should name such stage programs.
3. **FRI slice.** Use a derived virtual oracle view and prove a two-way bridge to the established
   legacy presentation. The `Choreo` scripts of FRI ([D17](interaction-rebuild/D17-fri.md)) prove
   codeword completeness in the interaction layer, and their soundness is to be proved there
   directly. Neither result is a correspondence with legacy FRI. A two-way correspondence must
   relate the two before legacy FRI is deleted. It covers each word restricted to its scheduled
   domain, and the final polynomial in the public statement instead of the legacy oracle slot. This
   requirement holds independently of the new soundness proof.
4. **Spartan-like slice.** Use a fresh prover message and prove the corresponding two-way bridge.
5. **Broader migration.** Port further FRI, Spartan, Plonk, BCS and Nova protocols one at a time.
   Keep the legacy security namespace until each migrated protocol has its own proved
   correspondence.

For each slice, record the exact statement, oracle interface, prover information, success event,
and error bound. A protocol's use of the generic API is evidence for that client; it does not
automatically prove every legacy equivalence.

## Protocol definitions

[Protocol definitions, statements and proofs](06-protocol-definitions.md) gives each protocol a
main specification that reads like the paper and is proved directly by rounds, and a small review
surface. These items are proposed and follow the chapter's six steps, in its
[order of work](06-protocol-definitions.md#status-and-plan). They cover how protocols are
written, stated and proved; the migration order of the previous section is separate.

1. **The `stages` notation, with `repeat` and `run`.** Two line forms that repeat a stage with a
   round-dependent statement type and call another protocol, expanding to `Choreo.Stages`
   combinators over `Choreo` scripts. A prototype branch has the notation, the two blocks below
   and their security proofs. Acceptance:
   - The main Sum-check specification is one block, an indexed-domain, passive-verifier
     presentation of Thaler §4.1.
   - Spartan's first stage is one block that runs the Sum-check rounds on its polynomial written
     out.
   - Lemmas proved once for `repeat` and `run` prove each block's completeness and round-by-round
     soundness from one-round lemmas.
   - An `rfl` test compares each block with its scripts composed by the combinators, written
     without the `stages` notation.
   - Generic transcript and acceptance lemmas exist, and each read-back proof uses them.
   - A `repeat` whose round index is bounded, `i : Fin k`, exists for FRI's fold schedule, whose
     fold round `foldRound` in [#1737](https://github.com/Verified-zkEVM/ArkLib/pull/1737) takes
     `i : Fin k`.
2. **Sum-check review surface.** `Sumcheck/Spec.lean`, `Statements.lean` and `Proofs/`, with
   statement pinning (`#guard_msgs`) and an axiom check in `ArkLibTest`, and a CI check that no
   `Spec.lean` imports `Proofs/`. The Sum-check stays as the compositional view, with
   the same layout. Acceptance:
   - `Spec.lean` states the protocol, and `Statements.lean` states its read-back theorems and
     its security theorems.
   - The proofs of completeness, round-by-round soundness and soundness go directly by rounds,
     not by transfer from the Sum-check.
     Knowledge soundness is a corollary for the relation with witness `Unit`, from
     `OracleVerifier.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing`
     (`Security/RoundByRound/KnowledgeOfSoundness.lean`, described in
     [D14, section 5](interaction-rebuild/D14-sumcheck-summands.md#5-knowledge-soundness-follows-from-soundness-for-these-relations)).
   - Each proof in `Statements.lean` is one line that applies a theorem from `Proofs/`.
   - `#guard_msgs` pins every theorem of `Statements.lean`, and the axiom check covers each.
   - The read-back theorems state in plain mathematics what the verifier checks and outputs and
     what the honest prover sends, and the blueprint mirrors them.
3. **Spartan review surface.** The whole protocol in `Spartan/Spec.lean`, with the stages not yet
   built marked, then the remaining stages built against it. Acceptance: as for Sum-check,
   including proofs of the main specification directly by rounds, plus completeness and
   soundness of the whole protocol stated in `Statements.lean`. The prototype's
   first stage proves only a reduction from R1CS to evaluation claims.
4. **FRI and batched FRI review surface.** The fold schedule as one `repeat` block, with the
   bounded round index of item 1. The query phase needs the `verifier runs` line of
   [#1737](https://github.com/Verified-zkEVM/ArkLib/pull/1737), with which its `queryRound` runs
   the query checks as a verifier program. Acceptance: as for Sum-check, plus a theorem that
   states the ordered query paths and checks.
5. **Interaction-layer review surface.** Separate the model (protocol semantics and security
   notions) and the composition statements from their proofs. Acceptance: a reviewer of a
   protocol's statements needs to read only the model files of the interaction layer.
6. **The connection of the two Sum-check views.** A theorem that connects the main and the
   Sum-check. Acceptance: the theorem relates the state at each round boundary of the
   main specification to the state of the Sum-check, as
   [chapter 06](06-protocol-definitions.md#several-views-of-one-protocol) describes, and lives in
   the main specification's `Proofs/`.

## Rewinding and compiled-protocol security

**Rewinding knowledge soundness.** Tracked in
[issue #1410](https://github.com/Verified-zkEVM/ArkLib/issues/1410). The protocol-free rerun
engine and tree finder belong in VCVio. ArkLib supplies a legacy-layer instance, an interaction-layer instance in
which one run executes the strategies against a verifier replaying a challenge script, and the
consumers (special soundness, coordinate-wise special soundness, Hachi). The issue records the
decisions: a fixed private tape, expected and truncated run-count bounds, and public-coin
verifiers only.

Record [D12](interaction-rebuild/D12-resources-and-rewinding.md#5-rewinding-design-note) proposes
the interaction-layer interface. A harness records handles at challenge nodes, and a
`rewindSpec` oracle resumes a handle under a challenge script. The record also fixes the reset
policy for each oracle, the extractor's expected and truncated resume counts, and the bounds to
prove. It is a
design note awaiting approval; the record lists the open questions.

**Interface rework.** Records D10–D12 propose plain relations and plain interfaces, a verifier
that decides on one transcript, oracle security through `toPlain`, resources on adversary and
extraction models, and zero-knowledge interfaces. The
[order of work](interaction-rebuild/README.md#interface-rework) lists the PRs. The first, the
renames in #1698, has merged.

**From state restoration to compiled protocols.** The interaction-layer state-restoration theorem
bounds the restoration game for the interaction-layer verifier. Fiat–Shamir has a bridge through
it: `Verifier.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness`
(`ArkLib/Interactive/FiatShamir/KnowledgeSoundness.lean`) gives knowledge soundness of the
Fiat–Shamir transform of a plain verifier, with a cached keyed challenge oracle, from round-by-round
knowledge soundness. `Choreo.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness`
(`ArkLib/Interactive/Choreo/FiatShamir.lean`) applies it to the oracle verifier of a script with
uniform challenges, and a test applies it to two rounds of Sum-check. Two pieces remain, both
intended, not existing. Concrete protocol clients (FRI, Basefold, Spartan) need a Choreo
round-by-round knowledge theorem and a terminal witness relation and decoder for each protocol.
BCS needs a bridge that states its entropy, salt, replay, budget and loss assumptions. The
[security chapter](03-adversarial-oracle-execution.md#5-state-restoration) specifies the targets.
A causal query-trace interface and a reusable conditioning facade were not needed for the
state-restoration proof; add them upstream only when one of these bridges requires them.

## Extractor efficiency repair

The unbounded-game and measured-operation contracts are implemented. Native stage programs
compose along a typed path with the exact extractor identity and summed instruction budget.
That path fold survives the removal of the fixed-round state-restoration game, as do separate
message and challenge step bounds (`MeasuredStages.ProtocolBudgetAtMost` in
`Security/RoundByRound/MeasuredExtraction.lean`). The per-role sum bound and the game-return
identity of the former [state-restoration resource contract][sr-resources] did not survive. Their
tree version for `srGame` is `Verifier.srKnowledgeSoundnessWithResources`
(`Security/StateRestoration/Measured.lean`), proved from round-by-round knowledge soundness and
carried through Fiat–Shamir ([D23](interaction-rebuild/D23-resource-indexed-security.md)). The
remaining bounds are declared instruction bounds;
the [accounting boundary](03a-extractor-efficiency.md#proof-and-accounting-boundary) separates them
from complete execution and uniform implementation.
The milestone legend is fixed across the efficiency chapters:

| Label | Scope |
|---|---|
| E1 | Unbounded-game characterizations |
| E2 | Selected-operation count contracts and composition |
| E3 / E3a | Complete execution contract / proposed algebraic backend route |
| E4 | Complete FRI execution certificate |
| E5-count / E5-execution | Toy terminal operation profile / complete execution |
| E6-count / E6-execution | Toy round-by-round operation profile / complete execution |
| E7 | Security-parameter family policy and corollaries |

[sr-resources]: 03a-extractor-efficiency.md#state-restoration-resource-contract

### Native resource composition

FRI instantiates a production native measured certificate (below).
`ArkLib/Interactive/Security/Composition/MeasuredStages.lean` proves resource closure under a
change of input statement (the deleted generic layer's `changeInputState`) and under protocol
append. `KnowledgeStateFunction.MeasuredStages.comap` pulls the stage programs back along a change
of input statement, and `MeasuredStages.programAlong_budget_comap` and
`MeasuredStages.BudgetAtMost.comap` show that the pullback keeps the budget and the stage bounds.
For append, `MeasuredStages.appendProgramAlong` is the composed program along `tr₁ ++ tr₂`.
`MeasuredStages.run_appendProgramAlong` shows that it computes extraction for the composite, and
`MeasuredStages.appendProgramAlong_budget` shows that its budget is the sum of the budgets of the
parts. `MeasuredStages.append` gives the stage programs of the composite.
`MeasuredStages.programAlong_budget_append_le`, `MeasuredStages.BudgetAtMost.append` and
`MeasuredStages.ProtocolBudgetAtMost.append` bound them, with `seamBound` reserved once per move
of the prefix transcript. Both constructions keep the named composed extractor and its budget, as
required by the [knowledge-composition interface][knowledge-composition].
Complete execution still needs bounds on intermediate sizes and on the cost of conversions.
FRI is a concrete client: `ArkLib/ProofSystem/Fri/MeasuredKnowledge.lean` defines
`Fri.friMeasuredStages` and `Fri.friMeasuredKnowledgeStateFunction`, proves that the composed
program computes `extractAlong` (`Fri.run_friMeasuredStages`) and bounds its cost by
`extractCostBound n s d d` (`Fri.programAlong_budget_friMeasuredStages_le`). The other native
clients are acceptance fixtures. The measured straight-line theorems
(`Verifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing`, its oracle and
Choreo forms) bound the stage programs by one common step bound per move, and so do the measured
state-restoration and Fiat–Shamir theorems
(`Verifier.srKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness`,
`Verifier.fiatShamir_knowledgeSoundnessWithResources_of_rbrKnowledgeSoundness`). The oracle form
gives FRI's end-to-end measured knowledge soundness
(`Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources`). One piece remains open: measured
state-restoration and Fiat–Shamir knowledge for FRI. FRI's round-by-round knowledge soundness
(`Fri.fri_rbrKnowledgeSoundness`) and its stage programs exist. A measured form of
`Choreo.srKnowledgeSoundness_of_rbrKnowledgeSoundness` can use the plain image of the supplied
oracle state function. `OracleProtocolSpec.rbrKnowledgeSoundnessUsing_toPlain_iff` transfers the
existence of a bounded state function. For a particular extractor, `Choreo/KnowledgeToPlain.lean`
supplies `KnowledgeStateFunction.toPlain`, `locallyBounded_toPlain` and `extractAlong_toPlain`.
`toPlain` needs a leaf map `leaf` with `K.extractAlong x tr w = some (leaf x tr w)` for every
input, transcript and output witness (`hleaf`), rejected transcripts included. Local boundedness
does not give this equation, since the root map may return `none`, so a FRI proof has to show
that its oracle state function extracts on every transcript. With that equation,
`Choreo.toPlain_srKnowledgeSoundnessWithResources` (`Choreo/MeasuredFiatShamir.lean`) gives the
measured transfer. Its other premises are the agreement of the measured and unmeasured oracle state
functions on completed extraction (`agree : M.extractAlong = K.extractAlong`), local boundedness,
the stage budget, the move bound and the keyed-query counting proof. It takes no output-validity
premise: the state functions and the game share one output
relation. The cost proof can then run the
original oracle stage programs at `p.ofPlainTranscript tr`, with no transport of measured stages.
The world and sampler facts are already public
(`OracleVerifier.toPlain_validAcceptance_iff_ofPlainTranscript`,
`Choreo.prEvent_challengeQueryImpl_toPlain`). Legacy tree/escape resource scoping is another
priority; obtaining a tree and producing an escape remain separate from processing it.

[knowledge-composition]: 03-adversarial-oracle-execution.md#6-extractors-and-knowledge-composition

### Operation and execution follow-ups

The following operation-layer and execution-layer follow-ups remain proposed and separately scoped.
The near-term contracts
belong to [the efficiency chapter](03a-extractor-efficiency.md); complete execution and
computational-model decisions belong to [the execution-backend chapter](03b-extractor-execution.md).
Each implementation PR starts from current `main` or its explicit prerequisite branch; keep
dependency upgrades separate.

| Step | Deliverable | Acceptance evidence |
|---|---|---|
| Additional changed-cost/profile transport, when a client needs more than existing APIs | Reuse existing stateless `WorstCaseCostBound.simulateQ` and composition first; add only the missing transport for the actual named program | Preserve the semantics and prove the changed instruction charges/budget; symbolic price substitution alone does not certify a handler implementation |
| Profile valuation/pricing, when a concrete consumer needs it | Preserve raw finite `Kind → ℕ` counts while deriving a chosen scalar/weighted statistic through existing APIs where sufficient | Finite kinds/support or summability for sums; monotone additive valuation or a separately proved bound; maximum/saturation labelled as derived statistics, not raw counts |
| Actual Horner operation profile | Instrument CompPoly's actual Horner fold through existing `Array.foldrM`, following the current adapter placement or a demonstrated shared API need | Output equality on all inputs and a profile for that fold; do not relabel the measured power-sum program's counts |
| E5-count: Toy terminal decoding certificate | Measure an eager Toy decoder and terminal certificate; may ship before E3 | Finite witness tables with projection equality to the named extractor on all inputs, measured agreement, interpolation on the full retained set, re-encoding and materialization, with unchanged `certifiedExtractorError` |
| E6-count: Toy round-by-round certificate | First add a legacy stage-resource contract or port Toy to the native games with a proved correspondence; then measure and compose its actual backward maps | Explicit legacy/native prerequisite, per-stage and depth-bounded composed budgets, exact extractor identities and existing errors, with E2 exclusions stated |
| Legacy tree/CWSS and escape-resource contracts | Fix structured-input/leaf-witness representations and tree-size bounds | Name tree-processing and escape-producing algorithms, separate obtaining the tree, and state costs without a terminal-collapse or efficient-knowledge implication |
| Algebraic execution backend (E3a) | Proposed route, replaceable: build a generic algebraic execution backend for the PolyFun/VCVio quantitative layer | Executable code type with semantics for field operations, indices, control and storage; gate on realizing one real FRI fold-consistency check with proved output agreement and execution bound |
| Complete execution bounds (E3) | Required later: add `knowledgeSoundnessWithin` in a declared execution model | Named backend code with semantic agreement and its execution bound, fixed executable generator, bounded encoded code/constants/setup, statement/prefix uniformity, bounded primitive operands/results, charged pure work, termination/access, and reviewed adequacy; no standard-machine claim |
| Complete FRI extractor certificate (E4) | Certify all local work of FRI's same named extractor | Bound view preparation, scan/control/storage and interpolation, retain early rejection, combine with `knowledge_soundness_with`, and derive a polynomial envelope under the protocol constraints |
| Complete Toy execution certificates (E5-execution/E6-execution) | Realize the named eager decoder and backward extraction in the chosen execution backend | Account for the pure/prefix/carrier work excluded from operation profiles, intermediate witness sizes and the same extractor/error guarantees |
| Security-parameter families (E7) | Deferred: add family corollaries when a consumer fixes parameter growth and negligibility policy; E3 already requires uniform code generation | One packed family realization and polynomial for fixed backend/boundary/contracts, with explicit parameter growth and representation policy |
| Expected-time/rewinding bridge | Follow [#1410 and its existing owner plan](#rewinding-and-compiled-protocol-security) | Failed-attempt cost semantics and contextual expected-cost composition proofs remain missing; generic weighted-writer cost-bound bind laws are pathwise; specialized expected charged-query bind already exists, while total execution/rewinding substitution needs its own proof |

E3a can start as a bounded kernel pilot. Expected-time acquisition is a separate route for
extractors that need rewinding, not a prerequisite for the strict deterministic FRI/Toy target.

Complete execution bounds are required later before ArkLib claims efficient extraction without
qualification. No probability theorem waits for them. The operation-count Toy certificate can
ship independently before E3, with the same qualified instruction-count description as FRI; its
round-by-round operation certificate additionally needs the legacy resource contract or native
port described above.
The algebraic backend is the proposed route for complete execution; another execution model with
a reviewed adequacy argument can replace it. Complete FRI and complete Toy execution certificates
consume E3 and can be developed independently. The backend's real FRI check gates scaling to the
complete extractor. The formal gain over the measured contract is that pure computation is
charged through the backend; primitive adequacy is reviewed, not proved against a standard machine.

Special soundness and CWSS retain their own structured-tree and cost obligations from the
[efficiency chapter](03a-extractor-efficiency.md#extraction-obligations-across-soundness-notions).
Their tree-extractor resource contracts remain proposed work in the legacy layer; native
round-by-round/state-restoration stage accounting does not supply them. Processing a supplied tree,
obtaining that tree, and producing an escape are distinct tasks. A stage or tree-processing profile
alone supplies no efficient knowledge corollary or terminal-collapse characterization.

E7's security-parameter policy waits for a consumer. E3's implementing code, executable
generator, code/data/setup bounds and statement/prefix uniformity do not wait. Family corollaries
use the corresponding concrete certificates and must not infer uniformity merely from parametric
Lean definitions. Update public summaries and protocol audits with each concrete FRI or Toy
certificate, marking whether it supplies operation counts, algebraic execution bounds or bit-time
bounds; those documentation updates do not wait for E7's family policy.

Protocol code stays in ArkLib; generic cost/realization combinators belong upstream. Use the
existing arithmetic layer rather than importing FRI-specific access instructions into Toy.
The generic algebraic code type belongs in PolyFun; a temporary `ArkLib/ToCompPoly` backend
must name its upstream destination and removal condition if upstream landing would delay the work.
Preserve named protocol extractor contracts while adding resource-certified public theorems; update
callers when generic APIs move owners rather than adding compatibility aliases by default. A Caliper
field/kernel pilot and bit-machine refinements are later clients, not
prerequisites for a complete claim relative to the explicit algebraic model.

For each of these steps, run the normal repository validation, the axiom regression gate for axiom-clean
theorems, and the relevant existing compiled extractor clients. Extend acceptance tests with the
failure modes in the efficiency chapter. Runtime fixtures check implementation behavior;
kernel-checked bounds establish the declared
resource claim. Semantic equality alone does not certify the implementation's execution costs.
Update current status only
when results land, and make public summaries match the strongest completed layer.

## Oracle elimination

### Oracle-elimination compiler

Build the compiler only after the ordinary security, runtime, query-trace, and extraction results
needed by its passes exist. Follow the interfaces and pass order in
[04-oracle-elimination-compiler.md](04-oracle-elimination-compiler.md): represent ideal oracle
guarantees, assign backends, plan reads, lower and transport claims, then prove concrete Merkle and
homomorphic adapters. Carry soundness, extraction, privacy, query costs, and running time through
each pass. Do not fill unsupported backend capabilities with placeholder guarantees.

### Merkle adapter

The first Merkle backend adapter adapts VCVio's existing shared-ROM execution and extractability
theorem to ArkLib's declared oracle interface. Its prerequisites have landed: the named-context
and source-routing API (#864), the persistent runtime (#884), terminal outcomes (#886), and the
access and query-budget evidence (#1238). The adapter itself has not started. Do not restate the
VCVio security game in ArkLib. This adapter supplies one backend capability; it does not by
itself prove the full Fiat–Shamir, BCS, or compiler theorem.

## Conditional upstream work

Use upstream PolyFun or VCVio only for a demonstrated client need. VCVio's runtime and
failure-to-return support are already available. The missing generic trace transducer, certified
query-log bridge, reusable conditioning, or error-bearing reduction API should be added at its
owning repository when an ArkLib proof needs that exact capability. Operational
`DynSystem.Prefix` concatenation is needed only if a client cannot use ordinary monadic sequencing.
Any temporary adapter must name the upstream destination, have a deletion condition, and disappear
when the upstream API lands.

If a real protocol needs an effect at an intermediate boundary, first express it at an explicit
interaction node. If that cannot preserve the protocol, prove the local effect-order law or propose
the smallest coherent PolyFun extension. If a suffix tree needs a dependency not represented by
the interaction's public choices, document that client and propose the needed upstream change. Do
not assume global effect commutativity and do not create a second ArkLib executor to work around
either limitation.

## Delivery rules

- Give each implementation PR one main theorem or API as its focus. Include the laws, acceptance
  examples, and documentation needed to use that result.
- Begin the next step while the current PR runs validation or CI, using isolated build outputs.
  Merge in dependency order after validation and independent review. After a dependency merges,
  bring the next PR onto the updated `main` and verify that the change was preserved.
- Reuse a supported upstream API before adding another wrapper or executor. Put reusable additions
  in the library that owns them; remove temporary ArkLib adapters when the upstream API lands.
- Use a real protocol or security theorem to test each foundational API. Keep the legacy namespace
  until each migrated protocol has a proved correspondence.
- Keep dependency bumps separate from theorem changes. Add no new `sorry` and run the repository's
  required validation before commit.
- Update [00-current-status.md](00-current-status.md) when a result lands.

Use names and docstrings that a cryptographer can understand without knowing the internal Lean
representation. State who chooses the prover, what the verifier observes, which event is bounded,
and how the error depends on the assumptions. Have an independent reviewer explain the principal
theorem in those terms and compare it with the intended game. Treat a failed proof as evidence about
the theorem or its assumptions, not as a reason to hide a stronger claim behind a weaker name.
