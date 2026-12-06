# 02 — Oracle Reduction Core: Claims, Closing, and Composition

**Architecture and semantic requirements.** This chapter explains the read-only claim-resource
layer, denoted Δ: what an oracle reduction receives, what it exports, and how those claims close
and compose. The reader is assumed to know protocols, oracles, and soundness. Code snippets are
schematic descriptions unless linked to an implemented declaration.
[Current status](00-current-status.md) records the proved results; the
[roadmap](05-roadmap.md) records implementation targets. Persistent worlds and probability
premises belong to [the execution chapter](03-adversarial-oracle-execution.md).

**The deleted old layer.** The claim layer this chapter describes (`Oracle/Claim`, `Oracle/CoreRun`,
`Oracle/Composition`, `Oracle/Sequential`, `Oracle/SourceRouting` and `Interactive/Reduction.lean`
at commit `8472a86f`) belonged to the old generic interaction layer, which has been deleted. The interaction core under
`ArkLib/Interactive/` replaces it. The core removes open and closed claims: a verdict is a
statement with concrete data, and oracle verifiers are passive, so they query oracles only in the
final decision. `Composition.lean`, `StageChain.lean` and `Oracle/Routing.lean` hold its
composition, and `Security/Composition/Soundness.lean` its composition soundness. The
[migration list](interaction-layer/migration-list.md) maps every deleted module to its core
counterpart or records why it was retired. The requirements below still apply; the old module
names record how the old layer met them.

## 1. What an oracle reduction contains

An oracle reduction transforms claims about oracles into new claims about (possibly derived) oracles. Four layers, four purposes:

| Layer | Object | Records | Consumed by |
|---|---|---|---|
| backing | `SourceCtx` env/handler | what this execution can query | executor, composer, extractor |
| derived view | `VirtualOracle`; `eval` | typed query program; behavior by interpretation | verifier, composer, compiler |
| relation boundary | `ClosedClaim` | statement + output behavior | relations/games |
| representation | `Materialization`, commitments | concrete storage, binding, cost | honest prover, compiler |

Three objects around any oracle, never conflated: **(1)** concrete data (a polynomial), **(2)** arbitrary behavior (answers to all queries), **(3)** a query program deriving answers from other resources. The verifier defines (3); relations consume (2); the honest prover often has (1). The stable point:

> A virtual oracle program is the operational representation; behavior is its mathematical meaning;
> concrete data is an optional witness to that behavior.

A FRI round illustrates why both derived and fresh oracles matter. It exports a virtual fold of
an earlier word and receives a fresh prover word `g`, then checks their agreement by sampling.
An output interface must be able to contain both views. Exporting only existing resource handles
cannot express the derived view; exporting only concrete data hides how later queries are routed.

## 2. Representation-indexed claims

The old claim layer (`Interactive/Oracle/Claim.lean`) used one claim shape
with three representations. Omitting universe and indexing arguments, its structure is:

```lean
structure ClaimWith (Rep : OracleFamily → Type) (Stmt : Type) (Out : OracleFamily) where
  stmt    : Stmt
  oracles : Rep Out

abbrev OpenClaim (srcSpec) Stmt Out := ClaimWith (VirtualOracle srcSpec) Stmt Out  -- open
abbrev ClosedClaim Stmt Out          := ClaimWith OracleFamily.Behavior Stmt Out    -- closed
abbrev ConcreteClaim Stmt Out            := ClaimWith (fun O => ∀ i, O.Realization i) Stmt Out  -- concrete realizations
-- HonestProverOutput = ConcreteClaim × Witness
```

Representation morphisms into behavior: `eval` (open → closed, per handler) and `OracleFamily.behaviorOfRealizations` (realizations → behavior). `ConcreteClaim.closesTo` states that interpreting a concrete claim gives exactly the specified closed claim. This is equality of statements and observable behavior; it does not assert honesty, relation membership, or execution provenance. `stmt` is produced by the verifier's own (possibly query-dependent) terminal computation; scalar outputs computed from oracle queries (sumcheck's `Tᵢ := sᵢ(rᵢ)`, STIR shift values) live in `stmt`, never in the oracle component. `stmt` is *run*-determined, not env-determined — the joint execution artifact (`03` §2) ties them; there is no theorem "`ClosedClaim` is a function of `Env`" and none should be attempted.

Sumcheck gives a concrete distinction between a verifier query and an output relation. Its final
claim retains the original polynomial oracle; the relation says that this oracle evaluated at the
full challenge vector equals the final target. This is an obligation on the closed output, not an
extra final verifier query to the original polynomial.

## 3. Core objects

### 3.1 Families and behavior

```lean
structure OracleFamily (Index : Type u) (Realization : Index → Type v) where
  interface : (i : Index) → OracleInterface.{v, w} (Realization i)

abbrev OracleFamily.Behavior {I : Type u} {Data : I → Type v}
    (Out : OracleFamily.{u, v, w} I Data) := QueryImpl ([Data]ₒ' Out.interface) Id
```

Interfaces are explicit structure data. ArkLib's explicit-instance spec notation `[…]ₒ'` supplies
the chosen interface without assuming that a structure field is a typeclass instance.

An optional structured presentation can provide a type `Sem` and a map `Sem → Behavior`, with
injectivity as an additional assumption. These proposed `SemanticPresentation` and
`FaithfulPresentation` interfaces are conveniences for clients. Relations authored on any such
presentation must be invariant under equality of behavior.

### 3.2 Source contexts

```lean
structure SourceCtx where
  ι    : Type
  spec : OracleSpec ι          -- the *signature* (call it srcSpec when passed alone)
  Env  : Type                  -- what realizes it
  impl : Env → QueryImpl spec Id
```

`SourceCtx` is deliberately extensional. Pure `SourceHom` routes handlers and is the only morphism
needed by semantic substitution. An `OracleModel` assigns realizations, interfaces, provenance,
and interpreted property symbols to stable names. A `NamedContext` selects distinct names from that model; its `Inclusion` preserves
names, while a `View` may alias them. Promised properties hold for every admissible realization.
An inclusion induces a `SourceHom` on interpreted sources. A later `BackendAssignment` is
indexed by the named context. This keeps semantic substitution independent of compiler metadata
without leaving provenance prose-only.

For a reduction at ambient `shared` and branch path `path`, the source context has **three** parts:

```lean
def sourcesAt (shared) (path) : SourceCtx :=
  (setupSources shared).sum ((inputSources shared).sum (messageSources shared path))
```

- **Setup part:** preprocessing/indexer oracles, CRS handles, correlated public parameters. Each setup source is classified in the companion `OracleModel` as public data (in `shared`), read-only Δ behavior (here), or a persistent Γ runtime (`03` §1). Systems without setup take this part empty.
- **Input part:** `InputImpl` — arbitrary deterministic behavior for the input-oracle interfaces. Soundness quantification is unchanged and unweakened.
- **Execution-path part:** the structural hidden-message fiber

```lean
def Oracle.TypeTree.OracleMessagesAt :
    (s : Oracle.TypeTree) → Oracle.TypeTree.BranchPath s → Type
  | .done, _ => PUnit
  | .public _ rest, ⟨x, tail⟩ => OracleMessagesAt (rest x) tail
  | .oracle X cont, ⟨_, tail⟩ => X × OracleMessagesAt (cont ⟨⟩) tail
```

with `answerAt` (taking the `OracleDecoration`) the structural sibling of `answerQuery`. Not "always
inhabited": the correct statement is that **every realized execution path canonically produces
one** — the conversion is the theorem the execution layer exports.

### 3.3 Guarantees travel with oracles (D1 — normative)

Prover-sent oracle message types **may be refined**: sumcheck's round message is `degree ≤ d` polynomials; an IOP proof slot may be typed as a codeword. This is the ideal model working as intended: the verifier can never inspect the underlying object, so the slot's *type is the interface guarantee* — the same way the literature hands the IOP verifier oracles *promised* to satisfy a predicate, with soundness stated against the promise. Consequences:

1. `OracleMessagesAt` stores concrete typed payloads. Malicious execution-path oracle behavior
   ranges over *representable* values of the declared message type. This is faithful to both the
   runtime (the prover physically sends a value) and the textbook (IOP strings are literal strings).
2. Behavior-generality applies where it must: input oracles in games, and closed output claims. A *promise-free* slot is declared by choosing an unrefined message type; the two styles coexist per-slot.
3. **The compiler owes GuaranteeTransport** (`04` §2): each type-level guarantee on an oracle slot becomes, under compilation, an explicit obligation of the commitment scheme's commit/open phases (degree enforcement, proximity testing, well-formedness proofs). A guarantee that no backend can discharge blocks compilation of that slot — by design, loudly.
4. Relations still carry *claim-level* validity, such as proximity; the type carries *slot-level* interface promises. Rule of thumb: if the honest prover establishes it by construction and the ideal verifier consumes it as an interface assumption, it may live in the type; if it is what the protocol *establishes or tests*, it lives in the relation.

### 3.4 Virtual oracles

```lean
structure VirtualOracle (srcSpec : OracleSpec ι) (Out : OracleFamily) where
  query : QueryImpl ([Out.Realization]ₒ' Out.interface) (OracleComp srcSpec)

def VirtualOracle.eval (v) (ρ : QueryImpl srcSpec Id) : Out.Behavior :=
  fun q => simulateQ ρ (v.query q)
```

No stored denotation, no stored coherence: `eval` *is* the denotation; smart constructors ship `eval`-simplification lemmas; coherence is by construction. This is the algebraic-effects reading of the existing `simulate` field — `OracleComp` the free program, handlers the models, `simulateQ` interpretation, substitution handler-composition.

### 3.5 Closing

```lean
def OpenClaim.closeWith (c) (ρ : QueryImpl srcSpec Id) : ClosedClaim Stmt Out :=
  ⟨c.stmt, c.oracles.eval ρ⟩
```

`closeWith` is a semantic helper; it accepts a handler explicitly. Supported games instead use
`CoreRun.closed`, which closes with the input
behavior and messages paired by the same execution. The carrier alone does not certify that a run
occurred: executor equations or support membership supply that provenance.

Closing forgets the presentation while retaining the exported behavior. If a later reduction needs
an earlier resource, the output interface must export it, for example by an identity view. A fused
implementation may use the original sources beneath that interface, provided it proves the routing
and observation laws described below.

## 4. Constructors

Minimal set: `id`/passthrough, `reindex`, `sumWeaken`, `mapSource`, `substSource`, `subst`, and the escape hatch `ofQuery`. Algebraic constructors (`linComb`, `fold`, `quotient` with its validity predicate in the relation) land when a protocol port first needs them, each with its `eval` lemma and, where applicable, a `Materialization`. Boundaries ("lenses", historically): projection direction = a virtual view + `subst`; reverse direction = materialization/witness transport with its own coherence — call them dependent refinement boundaries unless lens laws are actually proved.

## 5. Composition

Composition has two claim-resource boundaries. They require different access rules even when a
fused implementation runs both through the same interaction tree. A third boundary, persistent
world state, is covered in [the execution chapter](03-adversarial-oracle-execution.md).

```mermaid
flowchart LR
    A["One interaction: public path, remaining prover strategy, accumulated access"] --> B["Next fragment"]
    C["Between reductions: exported statement and oracle behavior, private payload"] --> D["Next reduction through the exported interface"]
    E["Persistent runtime: actual residual state and ordered history"] --> F["Next execution from that state"]
```

### 5.1 Continuing one interaction or starting the next reduction

Inside one interaction, a suffix continues from the prefix's public structural path, verifier-local
values, and accumulated oracle access. The prover continues with the actual remaining strategy,
including its private memory. Earlier oracle messages remain available at the declared interfaces;
their representations do not become arguments to verifier authoring code.

Between reductions, the suffix receives the declared exported statement and oracle behavior, plus
any separately carried private prover payload. It queries that exported interface. The prefix's
input resources and sent messages implement the interface, but the suffix verifier cannot inspect
their hidden environment. `ExecutionInterface` and `ClosedStage`
express this boundary for ordered execution of separate reductions. Their sequencing laws do not
establish equality with one flattened interaction tree or a general composition-security theorem.

An exported virtual oracle may derive one answer from several source queries, transform an answer,
or hide a source slot entirely. Consequently, the exported-query log and source-query log need not
be identical. A routing theorem must preserve their specified relationship, including query order,
responses, multiplicity, and any charged expansion cost.

### 5.2 Direct append and suffix shape

Direct append uses the existing interaction tree, prover strategy, and paired runner, rather than
sequencing separate reductions through an `ExecutionInterface`.
The plain `run_appendFlat_splitPrefix`
equation extracts the actual suffix strategy from every whole prover on the appended tree. It
requires only a lawful monad. Selecting the suffix counterpart is a pure function of the prefix
path and counterpart output; effects inside either strategy remain unrestricted.

Plain append permits the suffix tree to depend on the complete prefix path. Oracle append
selects its shape from `BranchPath`, the public structural
path which hides concrete oracle messages. The runtime `ExecutionPath` retains those messages to
interpret resource answers. Verifier-local query results may affect the verifier's strategy within
the selected shape, and query-dependent public moves may select structural branches. A private
computation cannot silently choose a different tree: that choice must be represented in public
branching or supported by a coherent extension of the interaction model.

The append laws in `Oracle/TypeTree` and `Oracle/TypeTree/Decoration` preserve the runtime tree
and its roles under this projection. `Oracle/Access` and `Oracle/RunSources` show that a concrete
appended path accumulates the same access and answers queries identically to its prefix followed
by its suffix. The restricted-verifier composition layer in
`Oracle/Sequential.lean` uses these laws.
`Verifier.appendFragment` joins a prefix returning an ordinary value with a suffix selected from
that value and the public prefix path. `toCounterpartValue_appendFragment` proves that interpreting
this composed verifier gives counterpart append. The suffix interpreter receives the
handler built from the actual prefix messages and the original input handler.

`executeStrategies_append` lifts this to actual execution for every ordinary whole prover,
including arbitrary effects and private memory in its continuations. It equates the combined
open oracle program with: run the prefix; take its returned prover continuation and verifier
value; run the selected suffix using that continuation and the prefix's actual resource handler;
then run the returned final action once. It also preserves the complete concrete path and the
prover's dependent private output. Source handlers are total deterministic read-only handlers.
Ambient queries remain open, with no probability or commutativity assumption. The next subsection
on virtual substitution describes composition through a restricted exported interface.

### 5.3 Effect order and terminal computation

The old verifier interpreter (`Interactive/Oracle/Execution.lean`) returned a pending
terminal computation. `executeStrategies` executed the paired interaction first and then ran that
computation exactly once. Appending a suffix can remove the intermediate terminal leaf, so simply
moving its callback to the beginning of the suffix is not an execution law. For example, a check
performed after the first suffix send can observe a different world state from the same check
performed before that send.

`Verifier.Fragment` uses the existing restricted authoring syntax with an ordinary leaf value.
`Verifier.Strategy` is the completed form, whose leaf is a terminal oracle program. Both use the
same recursive interpreter. `Verifier.append` joins a value-returning prefix fragment with a
completed suffix verifier. There is no pending prefix action to move across the join; only the
suffix carries a final action. Effects at existing protocol nodes and in private prover
continuations remain allowed. A client needing an effectful
boundary can preserve its actual schedule, place the action at an explicit protocol node, or prove
that the particular crossed effects can be interchanged for the claimed observation. A global
commutative-monad assumption is stronger than this local requirement. An explicit barrier that
changes the schedule needs its own execution law; changing only a final callback is insufficient.
The existing paired runner remains the execution semantics.

“No pending effect” is a condition after interpretation. A deterministic read-only Δ query may
normalize to an ordinary value under its pure handler. The common first world-backed target thus
allows read-only claim resources while excluding terminal-view Γ queries. However, logging can
still observe Δ reads: an equation after log erasure does not establish logged execution equality.
General effectful boundaries require a proved ordering argument, rather than an assumption that
all effectful composition is impossible.

### 5.4 Virtual substitution and routing

Handler substitution uses explicit interfaces:

```lean
def SourceCtx.sum (S T : SourceCtx) : SourceCtx          -- alternative queries; paired environments
def OracleFamily.asBehaviorSource (A : OracleFamily) : SourceCtx    -- Env := A.Behavior, impl := id

def VirtualOracle.substWithSuffix
    (v : VirtualOracle S.spec A) (extra : OracleSpec J)
    (w : VirtualOracle (A.spec + extra) B) : VirtualOracle (S.spec + extra) B

-- For extra := T.spec:
-- (v.substWithSuffix T.spec w).eval (QueryImpl.add ρS ρT)
--   = w.eval (QueryImpl.add (v.eval ρS) ρT)
```

Sharing, renaming, and weakening are explicit context morphisms. Duplicating a handle is contraction
along a resource identity; it does not create a fresh source by disjoint union. The implemented
ordinary-substitution laws (`subst_assoc` and identities) use `VirtualOracle.SemEquiv`: the same
answers under every deterministic handler. Suffix substitution exposes the evaluation equation
above. Source presentation changes use `SourceEquiv`, whose inverse environment maps serve a
separate purpose.

The concrete prefix API now supplies names for the queries actually available at that point.
`ExecutionPrefix.queryIndex` returns an index in the existing `availableContext`; `queryName`
reads its name. Initial names identify raw input queries. A received oracle is named by its crossed
send edge, so two arguments to that same oracle share the same resource name. This does not infer
an abstract input-oracle identity from arbitrary raw query tags.

`queryName_comp` keeps every earlier name unchanged when execution continues, using the actual
old-slot inclusions. `queryName_liftAppend` transports those names through the canonical cursor
map when a later protocol is appended. Concrete prefix transport retains the same public choices
and hidden messages. `queryName_ne_future` rules out naming a send edge beyond the current prefix.
These laws concern an actual prefix's access signature; a cursor alone still does not prove that a
particular prover reaches it.

`subst` replaces queries in exported oracle programs.
`SourceRouting.lean` applies this substitution
throughout a restricted verifier: its node queries, final action, and returned claim programs.
When another oracle message arrives, the route preserves that new query slot and continues to
expand queries to the earlier exported interface. Ambient queries retain their original order.

`Verifier.appendExported` uses these routes with the ordinary verifier append. The prefix returns
an `OpenClaim`; the suffix constructor receives its statement and public path, and its source
signature is the exported oracle family. It does not receive the prefix's raw handler or query
programs. The main law, `executeStrategies_appendExported_close`, compares actual execution with
running the suffix under the exported behavior of that same prefix execution. It preserves the
whole prover's actual continuation, complete path, dependent private output, and final closed
claim. Final statement types and oracle families may depend on the public path. The initial
source handler is deterministic and total; ambient effects remain open.

The prefix must return its claim without a pending terminal action. Public branches determine
suffix shapes, including abort branches; returning `none` at a terminal leaf does not by itself
skip a nonempty suffix. The current API uses fixed index types for the intermediate and final
oracle families, while their realization types and interfaces may vary with the public path.
No equality of raw and exported query logs is asserted: one exported query may require several
source queries. This is an execution and closing theorem, with no probability or soundness premise.

`VCVio.OracleComp.QueryTracking.CostModel.Simulation` provides `WorstCaseCostBound.simulateQ` for
stateless `QueryImpl exported (OracleComp base)` routes. The base queries may be interpreted by a
stateful runtime, but the route handler has no extra handler-local `StateT` state. Each exported
query has a charge covering the declared weight of every permitted completed run of its base-query
route. A bound on the exported program then bounds its routed base program. Repeated base queries
contribute their declared weight at each call. Sequential prefix and suffix budgets add under the
same cost model.

Access is a separate obligation. `OracleComp.AllQueriesSatisfy.simulateQ` transports an allowed-query
condition through that same route when every allowed exported query expands only to allowed base
queries. A cheap query may still be unavailable. In particular, a cost bound by itself does not
certify that an oracle message has already been sent.

ArkLib's `Reduction.execute_then` requires a commutative
monad for general effectful suffix construction, while the plain split equation uses pure suffix
selection. Neither law permits reordering arbitrary persistent-world queries.

Compiler proofs need an operational relation preserving typed traces, order, multiplicity, and
cost; extensional virtual-oracle equivalence does not supply it. Reduction-level operational
associativity is not promised. A three-stage client should first use PolyFun's existing
`TypeTree.Chain.then`, path equivalences, and reassociation laws. Extend the upstream interface only
when a concrete client demonstrates a missing law. Shared-prefix products, lock-step repetition,
and batched shared challenges remain separate combinators with their own challenge scopes.

## 6. Core security shape (Δ side; games live in 03)

A relation between statements of type `S` and witnesses of type `W` is a set `R : Set (S × W)`.
Its language `R.language : Set S` (`Set.language`) is the set of statements with a related
witness. A relation whose witness type varies with the statement takes the tagged witness type
`(s : S) × W s` and requires the tag to equal the statement:
`{x | ∃ h : x.2.1 = x.1, R x.1 (h ▸ x.2.2)}`. A family of relations indexed by a context is a
function `(ctx : Ctx) → Set (T ctx × W ctx)`. For closed oracle claims, `T ctx` can be
`ClosedClaim (Stmt ctx) (Out ctx)`. The relation sees the closed claim and its witness.
Execution interprets oracle resources and constructs the claim before applying the relation.

Relations carry no statement promise. For soundness, a promise `A` and language `L` define
the same false inputs as the plain language `L ∪ ¬A`: a statement satisfies `A` and lies
outside `L` exactly when it lies outside that union. The former API applied the promise to
inputs and checked only language membership on outputs. With plain relations, the intermediate
language partitions the runs, and composition charges `ε₁ + ε₂` with no separate `δ`. A proof
ported from the promise API must include the probability of reaching an intermediate statement
outside the promise in its new `ε₁`: a prefix that always reaches such a statement had former
error `0` for reaching `L_mid`, but reaches `L_mid ∪ ¬A_mid` with probability `1`.
Production protocols used the trivial promise throughout.

Soundness reads only languages. Soundness, round-by-round soundness and state-restoration
soundness take `inputLanguage : Set StmtIn` and an output language for each path; callers pass
`R.language`. The definitions state their events with named components, for example
`{(stmt, obs) : StmtIn × Outcome | stmt ∉ inputLanguage ∧ …}`.

Knowledge soundness requires extraction whenever the verifier accepts a valid output, on
every statement. Specify well-formedness of public parameters as a theorem hypothesis or
as a subtype of well-formed statements.

Probabilities are measures on discrete spaces. Completeness requires `DiscreteMeasurableSpace` on
outcomes. The adversary model and the extraction interface take no measurable-space arguments. An
adversary's outcome distribution is a measure under `⊤` on the whole type `StmtIn × Outcome`, and an
extraction distribution is a measure under `⊤` on the whole type `StmtIn × Outcome × Option WitIn`.
The classical, state-restoration, NARG and adaptive models build these distributions with `⊤` inside
their definitions, so their soundness and knowledge-soundness statements have no measurable-space
instance arguments. Every soundness and knowledge bad event is then measurable, and the marginal
equation compares the two distributions on every set of statement–outcome pairs. `⊤` on each factor
would not suffice: the product of two discrete spaces need not be discrete. On a coarser σ-algebra
the outer measure of an event can exceed its probability, and a change to a distribution goes
undetected whenever every measurable set keeps its mass. With the indiscrete statement space, for
example, an extraction experiment that changes the statement from `false` to `true` still matches
the adversary's marginal; the Boolean regression in `ArkLibTest/Interactive/Security.lean` checks
this. The verifier-level round-by-round notions require a nonempty ambient state type, because with
no state the verifier never accepts and every verifier would be sound.

Completeness requires `ConcreteClaim.closesTo` (including statement agreement) and `rel_out` on the closed claim; the old `OutputRealizes` is a derived interpreter lemma; literal data equality only under `Faithful` interfaces. Soundness/KS/RBR games, extractors, outcomes (`accept/reject/fault`), and error accounting are `03`'s subject — they require the execution layer.

## 7. Materialization

The planned representation-refinement interface has the following shape:

```lean
structure Materialization (Src : SourceCtx) (v : VirtualOracle Src.spec Out)
    (ConcreteSrc OutData : Type) where
  forget      : ConcreteSrc → Src.Env
  materialize : ConcreteSrc → OutData
  answerData  : OutData → Out.Behavior
  correct     : ∀ src, answerData (materialize src) = v.eval (Src.impl (forget src))
-- ExecutableMaterialization extends it with cost.
```

Materialization is total in this design and supports concrete representation and later executable
refinement. Security is stated on oracle behavior and closed claims; it does not rely on selecting
a concrete representation of every adversarial behavior.

## 8. Universe and notation discipline

Record D2's [universe policy](interaction-rebuild/D2-ownership-and-universes.md#universe-policy)
supersedes the universe requirements of this section for the interaction core. Data lies in
`Type` and descriptions of data in `Type 1`. Only the adversary universe, the result universe of a
generic monad and generic polynomial code keep universe parameters. The universe sentences below
describe the deleted old layer.

The structural layer is universe-polymorphic: `Oracle.TypeTree.{u} : Type (u + 1)`, and its
branch and execution paths retain that generality. Later query and runtime layers preserve
independent universes until an `OracleInterface` or `OracleSpec` operation forces a concrete
constraint; existing legacy clients commonly use `OracleSpec.{0,0}`, but that is not a
foundation-wide pin. Naming: `srcSpec` for bare signatures, `Src : SourceCtx` for contexts;
`OStatementIn/Out` spellings per the consensus note; declaration-name references, not line
numbers.
