# D13. Mode-indexed choreographies (`Choreo`), `RBRTree`, and relative Sumcheck

**Status:** Proposed (staged across PRs #1715–#1718 and the relative Sumcheck PR).
**Scope:** Adds `ArkLib/Interactive/Security/RoundByRound/Tree.lean` (#1715),
`ArkLib/Interactive/Choreo/` (`Context.lean`, `Basic.lean`, `Projection.lean`, `Erase.lean` in
#1716; `Composition.lean` in #1717),
`ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean` (#1718),
`ArkLib/ProofSystem/Sumcheck/Choreo.lean` (#1719), and
`ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean`.

Every `ArkLib/Interactive/` module keeps Lean 4.36 module structure (`module`, `public import`,
`@[expose] public section`), satisfies the universe rule, and introduces zero new protocol trees or
ad-hoc executors: `Choreo` indexes directly over PolyFun's `FreeM PlainPoly Unit` (`Protocol`) and
`FreeM OraclePoly Unit` (`OracleProtocol`).

## Decision

### 1. One protocol description (`Choreo`) with mode indexing

Instead of writing a prover strategy, a verifier decision, an oracle reduction, and a plain
erasure separately for each protocol, a protocol author writes one mode-indexed choreography
(`ArkLib/Interactive/Choreo/Basic.lean`):

```lean
inductive Mode : Type where | plain | oracle

@[reducible] def Mode.Poly : Mode → PFunctor.{1, 0}
  | .plain => PlainPoly
  | .oracle => OraclePoly

abbrev Mode.Tree (m : Mode) : Type 1 := FreeM m.Poly Unit
```

Both `PlainPoly` and `OraclePoly` live in `PFunctor.{1, 0}` and both `plainRoles` and `oracleRoles`
target `rolePoly0 : PFunctor.{1, 0}`. Consequently, `Mode.Tree .plain` is definitionally
`Protocol`, and `Mode.Tree .oracle` is definitionally `OracleProtocol`, with no universe lift.

- **Binders vs. private state (`Context.lean`, `Basic.lean`).** Every public message, verifier
  challenge, oracle handle (`Handle c o`), and query result (`VProg.ask`) enters scope as an
  ordinary Lean binder. Only the honest prover's private state is tracked as a type index `P → Q`
  (`Choreo m c Out P Q StmtOut p`). Lean's typing enforces that protocol shape never depends on
  challenges or oracle payloads, and that verifier checks (`VProg`, `guard`) never read prover
  state.
- **Linear handle contexts (`LiveCtx`, `PrefixOf`).** Extending a context at `.sendOracleRaw`
  produces `.ext c B`. `PrefixOf` resolves linearly along `.ext` chains without unfolding bundle
  sums. Thus `VProg.ask h q` and `fwd h` operate on first-order `Handle` / `OracleMap` terms usable
  by both `eval` and `OracleVerifier.verify`.
- **Single-source projections (`Basic.lean`, `Projection.lean`).**
  - `Choreo.eval`: pure computable evaluation returning `(checks, stmtOut, outData)`.
  - `Choreo.verifier` (for `PlainChoreo := Choreo .plain (.base .empty) .empty`): projects to
    `Interactive.Verifier ([]ₒ : OracleSpec PEmpty.{1}) p StmtIn StmtOut`.
  - `Choreo.oracleVerifier` and `Choreo.oracleAccepts`: project to `Interactive.OracleVerifier`
    together with its `OracleVerifier.Accepts` certificate.
  - `Choreo.prover`, `Choreo.reduction`, `Choreo.oracleProver`, `Choreo.oracleReduction`,
    `Choreo.toPlainCentralRun`, and `Choreo.toCentral`: unconditional endpoint projection theorems
    (`Choreo.reduction_run_eq_toCentral` matching `toPlainCentralRun`, plus
    `Choreo.reduction_runOutcome_eq_toCentral` and `Choreo.oracleReduction_runOutcome_eq_toCentral`
    matching `toCentral`) prove that running the projected prover against the projected verifier
    matches the centralized execution.

### 2. Definitional erasure to plain protocols (`Choreo.erase`)

`ArkLib/Interactive/Choreo/Erase.lean` erases any oracle-mode choreography
`s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p` into
`Choreo.erase s : (StmtIn × In.Data) → PlainChoreo P Q (StmtOut × Out.Data) p.toPlain` by
threading `d : c.bundle.Data` through the live context. Because `d` updates on the right at each
`sendOracleRaw`, `.sendOracleRaw` erases directly to `.send` on `p.toPlain` with zero casts.
The module proves the commutation square between `(Choreo.oracleVerifier s).toPlain` and
`Choreo.verifier (Choreo.erase s)` (and for provers, against `classicalProverToPlain`).

### 3. Generic `RBRTree` (`Security/RoundByRound/Tree.lean`)

`ArkLib/Interactive/Security/RoundByRound/Tree.lean` (PR #1715) defines a direct recursive proof
witness `RBRTree` over any `{P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)` (covering
both `PlainPoly` and `OraclePoly`):

- `.done`: full-transcript contradiction (`¬ curState → ¬ accepts ⟨⟩`),
- `.proverMove`: sender move preserving `¬ curState`,
- `.challenge`: receiver move bounding
  `¬ curState → 𝒟[rootDraw roles a next draw hrec] {ch | nextState ch} ≤ ε ⟨.inl ⟨⟩, hrec⟩` (a
  prefix already satisfying `curState` imposes no probability bound),

together with smart constructors (`plainMessage`, `plainMessageKeep`, `plainChallenge`, `message`,
`messageKeep`, `oracle`, `oracleKeep`, `oracleChallenge`). `RBRTree.toRbrSoundness`,
`RBRTree.verifier_rbrSoundness`, and `RBRTree.oracleVerifier_rbrSoundness` compile an `RBRTree`
into `Interactive.rbrSoundness`, `Verifier.rbrSoundness`, and `OracleVerifier.rbrSoundness` with
no manual `Cursor.Spine` or `PartialTranscriptAt` induction in protocol proofs.

### 4. Sequential composition and mode lifting (`Composition.lean`)

`ArkLib/Interactive/Choreo/Composition.lean` (PR #1717) defines:

- `Choreo.bindPath` and `Choreo.bind` along `FreeM.append` in both `.plain` and `.oracle` modes,
  with `Choreo.eval_bind`.
- `Choreo.bind_verifier_eq_append`: plain `Choreo.bind` equals `Verifier.append`.
- `OracleVerifier.AcceptAgrees` (`∀ stmt data tr, V.decisionOn (stmt, data) tr = V'.decisionOn (stmt, data) tr`):
  weakens `OracleVerifier.Agrees` so rejecting transcripts need not have identical `outputMap.f`,
  while still transferring `toPlain`, `run`, `validAcceptance`, `soundness`, `completeness`,
  `knowledgeSoundness`, `rbrSoundness`, and `rbrKnowledgeSoundness`.
  - `Choreo.bind_oracleVerifier_acceptAgrees_append`: holds for every `OutputCompatibility`.
  - `Choreo.bind_oracleVerifier_agrees_append`: holds with full `OracleVerifier.Agrees` when
    the suffix `outputMap` ignores the intermediate statement (`OutputCompatibility.ofSuffixStatementFree`).
- `Protocol.toOracle` and `Choreo.toOracleMode`: embed `.plain` choreographies into `.oracle` mode
  at `p.toOracle` so plain and oracle stages compose via `Choreo.bind`.

### 5. `StageChain` round-by-round composition (`RoundByRoundSoundness.lean`)

`ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean` (PR #1718) completes the RBR
layer next to `RoundByRoundKnowledge.lean` and `ChainCompleteness.lean`:

- `StateFunction.extendToLanguage` forces a state function to hold on its input language so its
  local challenge bound holds on every statement (including statements that fall into an
  intermediate language `Lmid tr₁` on a lucky prefix transcript).
- `StateFunction.append` and `BoundedAt.append` prove `rbrSoundness_append` and
  `rbrSoundness_append_of_mid` over any `roles : PFunctor.Lens P rolePoly0`.
- `Verifier.rbrSoundness_append`, `Verifier.rbrSoundness_append_of_pure`,
  `OracleVerifier.rbrSoundness_append`, and `OracleVerifier.rbrKnowledgeSoundnessOfNodes_append`
  lift composition to plain and `Accepts`-equipped oracle verifiers.
- `StageChain.RbrSoundnessStages` and `StageChain.RbrKnowledgeStages` provide `composed`,
  `iterate`, and `ofFinThen` for multi-stage chains (`StageChain.Composed`, whose own `iterate`
  combinator landed earlier in #1633).

### 6. Relative Sumcheck (`ArkLib/ProofSystem/Sumcheck/Choreo.lean`)

In this PR (stacked on PR #1718), using `Choreo` (#1716, #1717), `RBRTree` (#1715), and
`StageChain.Composed` / `StageChain.RbrSoundnessStages.iterate` (#1718), Sumcheck simplifies to a
single relative round:

- `MvPolyFamily.fixFirstVar` binds coordinate `0` of a `(k + 1)`-variable oracle to the
  challenge `r`, leaving a `k`-variable virtual oracle (`MvPolyFamily.slot k`).
- `UnivCarrier` and `MvPolyFamily` decouple the round choreography `sumcheckRoundChoreo` from
  the polynomial representation. Computable `PolyVec R deg` and `EvalFn R k` run directly in
  `#guard_msgs` fixtures (where `boolEvalRoundFn` tests the multilinear case by linearly
  interpolating `{0, 1}` evaluations). Mathlib's degree-bounded carriers `R⦃≤ deg⦄[X]` and
  `R⦃≤ deg⦄[X Fin k]` connect via the executable oracle-interface refinements `polyVecToPolyMap`,
  `polyToPolyVecMap`, and `mvPolyToEvalFnMap`, and carry the security proofs.
  `MvPolyFamily.zeroEndpointMap` and `MvPolyFamily.evalAtZero` adapt the countdown endpoint
  `n - Fin.last n` back to `0` for symbolic-`n` callers.
- Building the `n`-round chain with statement-free `StageChain.Composed.consFree` composition
  (matching `StageChain.Composed.iterate` on `.chain` via `sumcheckIteratedChain_chain_eq`)
  routes each final virtual-oracle query in one underlying query and provides executable
  carrier-generic provers (`sumcheckIteratedProversFor`). Over any commutative semiring `R` with
  decidable equality, `sumcheckIteratedChain_completeness` proves perfect `n`-round completeness
  (`ε = 0` via `StageChain.Provers.completeness`) for every stateless challenge implementation.
  Over any finite `IsDomain` commutative semiring `R` and any challenge sampler whose single-round
  output distribution matches `$ᵗ R` (`IsUniformRoundDraw`), run independently at each challenge
  node via `StatefulOracle.ofStateless ⟨chain.draw⟩`, `sumcheckIteratedChain_rbrSoundness_uniform`
  proves `n`-round RBR soundness (`deg / |R|` per challenge) and `sumcheckIteratedChain_soundness`
  bounds by `n * deg / |R|` the probability that a false input produces both verifier acceptance
  and a true terminal evaluation claim (`(outStmt, outData) ∈ sumcheckLang D 0`, via
  `OracleVerifier.soundness_of_rbrSoundness_uniform`). Generic `comapInputs` and monotonicity
  adapters (`OracleVerifier.Accepts.comapInputs`, `OracleVerifier.comapInputs_rbrSoundness`,
  `OracleReduction.comapInputs_completeness`, `OracleVerifier.rbrSoundness_mono`) sit beside their
  interaction-layer owners.

### 7. Binder-style RBR knowledge certificates (`KnowledgeTree.lean`)

* **Tree and root certificate:** `RBRKnowledgeTree` mirrors `RBRTree` for witness-extracting
  protocols over any `roles : PFunctor.Lens P rolePoly0`. Each node tracks a universe-0 witness
  type `Wit : Type` and predicate `good : Wit → Prop`. Prover-move nodes transform child
  witnesses via `extractMove : ∀ x, WitNext x → Wit` with soundness `hmove`, and challenge nodes
  bound the probability that a sampled challenge yields a valid child witness whose extracted
  parent witness fails `good`. `RBRKnowledgeCert` wraps the root tree together with `extractRoot :
  WitRoot → Option WitIn` establishing `relIn`.
* **Compilation targets:** `RBRKnowledgeCert` compiles via `stateAt` and `extractStepAt` into
  `KnowledgeStateFunction` (`toKnowledgeStateFunction`), and from there into
  `Interactive.rbrKnowledgeSoundness*`, `Verifier.rbrKnowledgeSoundness*`, and
  `OracleVerifier.rbrKnowledgeSoundness*` (in both prefix-draw and node-indexed `*OfNodes` forms,
  with `Plain`/`Oracle` smart constructors).
* **Pairing with `Choreo`:** For oracle protocols such as FRI folding, a `Choreo .oracle`
  protocol uses `.vprog` (`VProg.ask`) and `.guard` to specify verifier checks. Because
  `RBRKnowledgeTree.done` assumes `validOut ⟨⟩ w` from acceptance and requires proving
  `good (extractLeaf w)`, leaf proofs deduce `good` directly from
  `Choreo.oracleVerifier_validAcceptance_iff` without unfolding `OracleVerifier.validAcceptance` or
  `Cursor.Spine` boilerplate.
