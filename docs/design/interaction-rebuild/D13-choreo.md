# D13. Mode-indexed choreographies (`Choreo`), `RBRSoundnessTree`, and relative Sumcheck

**Status:** Proposed: awaiting maintainer approval.
**Implemented by:** PRs #1715–#1718 (building on #1714 and #1722) and PR #1719 (relative Sumcheck
and this design record).
**Scope:** Adds `ArkLib/Interactive/Security/RoundByRound/Tree.lean` (#1715),
`ArkLib/Interactive/Choreo/` (`Context.lean`, `Basic.lean`, `Projection.lean`, `Erase.lean` in
#1716; `Composition.lean` in #1717),
`ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean` (#1718), and
`ArkLib/ProofSystem/Sumcheck/Choreo.lean` (#1719, with this design record).

Every `ArkLib/Interactive/` module keeps Lean 4.36 module structure (`module`, `public import`,
`@[expose] public section`), satisfies the universe rule (`lake exe universe-rule`), and introduces
zero new protocol trees or ad-hoc executors: `Choreo` indexes directly over PolyFun's
`FreeM PlainPoly Unit` (`Protocol`) and `FreeM OraclePoly Unit` (`OracleProtocol`).
Unlike records D0–D12 (which specified work before implementation), this record documents code
that landed in PRs #1715–#1718 and PR #1719; the Lean block below quotes
`ArkLib/Interactive/Choreo/Context.lean`.

## Decision

### 1. One protocol description (`Choreo`) with mode indexing

Instead of writing a prover strategy, a verifier decision, an oracle reduction, and a plain
erasure separately for each protocol, a protocol author writes one mode-indexed choreography
(`ArkLib/Interactive/Choreo/Context.lean` for `Mode` and `Mode.Tree`;
`ArkLib/Interactive/Choreo/Basic.lean` for `Choreo`):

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
  challenge, oracle handle (`OracleHandle c o`), and query result (`VerifierComp.ask`) enters scope
  as an ordinary Lean binder. Only the honest prover's private state is tracked as a type index
  `P → Q` (`Choreo m c Out P Q StmtOut p`). Lean's typing enforces that protocol shape never depends
  on challenges or oracle payloads, and that verifier checks (`VerifierComp`, `guard`,
  `verifierStep`) never read prover state.
- **Linear oracle scopes (`OracleScope`, `PrefixOf`).** Extending an oracle scope at
  `.sendOracleInterface` (or `Choreo.sendOracle`) produces `.extend c B`. `PrefixOf` resolves
  linearly along `.extend` chains without unfolding bundle sums. Thus `VerifierComp.ask h q` and
  `OracleHandle.weaken` operate on first-order `OracleHandle` / `OracleMap` terms usable by both
  `eval` and `OracleVerifier.verify`.
- **Single-source projections (`Basic.lean`, `Projection.lean`).**
  - `Choreo.eval`: pure computable evaluation returning `(checks, stmtOut, outData)`.
  - `Choreo.verifier` (for `PlainChoreo := Choreo .plain (.base .empty) .empty`): projects to
    `Interactive.Verifier ([]ₒ : OracleSpec PEmpty.{1}) p StmtIn StmtOut`.
  - `Choreo.oracleVerifier` and `Choreo.oracleAccepts`: project to `Interactive.OracleVerifier`
    together with its `OracleVerifier.Accepts` certificate.
  - `Choreo.prover`, `Choreo.reduction`, `Choreo.oracleProver`, `Choreo.oracleReduction`,
    `Choreo.plainJointRun`, and `Choreo.jointRun`: prover/reduction projections and joint-execution
    functions. The unconditional endpoint-projection theorems (`Choreo.reduction_run_eq_jointRun`
    matching `plainJointRun`, plus `Choreo.reduction_runOutcome_eq_jointRun` and
    `Choreo.oracleReduction_runOutcome_eq_jointRun` matching `jointRun`) prove that running the
    projected prover against the projected verifier matches joint execution.

### 2. Definitional erasure to plain protocols (`Choreo.erase`)

`ArkLib/Interactive/Choreo/Erase.lean` erases any oracle-mode choreography
`s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p` into
`Choreo.erase s : (StmtIn × In.Data) → PlainChoreo P Q (StmtOut × Out.Data) p.toPlain` by
threading `d : c.bundle.Data` through the oracle scope. Because `d` updates on the right at each
`.sendOracleInterface` (or `Choreo.sendOracle`), `.sendOracleInterface` erases definitionally to
`.send` on `p.toPlain` with zero casts. The module proves `Choreo.toPlain_oracleVerifier_eq_verifier_erase`
(`(Choreo.oracleVerifier s).toPlain = Choreo.verifier (Choreo.erase s)`) and `Choreo.prover_erase`
(relating `Choreo.prover (Choreo.erase s)` to `OracleProtocol.classicalProverToPlain`).

### 3. Generic `RBRSoundnessTree` (`Security/RoundByRound/Tree.lean`)

`ArkLib/Interactive/Security/RoundByRound/Tree.lean` (PR #1715, stated with the `Pr{...}[...]`
notation introduced in PR #1722) defines an inductive step-by-step round-by-round soundness
certificate
`RBRSoundnessTree` over any `{P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)` (covering
both `PlainPoly` and `OraclePoly`):

- `.done`: full-transcript contradiction (`¬ curState → ¬ accepts ⟨⟩`),
- `.proverMove`: sender move preserving `¬ curState`,
- `.challenge`: receiver move bounding
  `¬ curState → Pr{let ch ← rootDraw roles a next draw hrec}[nextState ch] ≤ ε ⟨.inl ⟨⟩, hrec⟩`
  (a prefix already satisfying `curState` imposes no probability bound),

together with smart constructors (`plainMessage`, `plainMessageKeep`, `plainChallenge`, `message`,
`messageKeep`, `oracle`, `oracleKeep`, `oracleChallenge`, plus `Plain.*` and `Oracle.*` aliases).
`RBRSoundnessTree.toRbrSoundness`, `RBRSoundnessTree.verifier_rbrSoundness`, and
`RBRSoundnessTree.oracleVerifier_rbrSoundness` compile an `RBRSoundnessTree` into
`Interactive.rbrSoundness`, `Verifier.rbrSoundness`, and `OracleVerifier.rbrSoundness` with no
manual `Cursor.Spine` or `PartialTranscriptAt` induction in protocol proofs.

### 4. Sequential composition and mode lifting (`Composition.lean`)

`ArkLib/Interactive/Choreo/Composition.lean` (PR #1717) defines:

- `Choreo.bindPath` and `Choreo.bind` along `FreeM.append` in both `.plain` and `.oracle` modes,
  with `Choreo.eval_bindPath` and `Choreo.eval_bind`.
- `Choreo.bindPath_verifier_eq_append` and `Choreo.bind_verifier_eq_append`: plain `Choreo.bindPath`
  and `Choreo.bind` equal `Verifier.append`.
- `OracleVerifier.DecisionAgrees` (`∀ stmt data tr, V.decisionOn (stmt, data) tr = V'.decisionOn (stmt, data) tr`,
  in `ArkLib/Interactive/Security/Agreement.lean`): weakens `OracleVerifier.Agrees` so that
  rejecting transcripts need not have identical `outputMap.f`, while still transferring `toPlain`,
  `run`, `validAcceptance`, `soundness`, `completeness`, `knowledgeSoundness`, `rbrSoundness`, and
  `rbrKnowledgeSoundness`.
  - `Choreo.bindPath_oracleVerifier_decisionAgrees_append` and
    `Choreo.bind_oracleVerifier_decisionAgrees_append`: hold for every `OutputCompatibility`.
  - `Choreo.bindPath_oracleVerifier_agrees_append` and `Choreo.bind_oracleVerifier_agrees_append`:
    hold with full `OracleVerifier.Agrees` when the suffix `outputMap` ignores the intermediate
    statement (`OutputCompatibility.ofSuffixStatementFree`).
- `Protocol.toOracle` (`ArkLib/Interactive/Oracle/ToPlain.lean`) and `Choreo.toOracleMode`: embed
  `.plain` choreographies into `.oracle` mode at `p.toOracle` so that plain and oracle stages
  compose via `Choreo.bind`.

### 5. `StageChain` round-by-round composition (`RoundByRoundSoundness.lean`)

`ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean` (PR #1718, stated with the
`Pr{...}[...]` notation introduced in PR #1722) completes the RBR layer next to
`RoundByRoundKnowledge.lean` and `ChainCompleteness.lean`:

- `StateFunction.extendToLanguage` forces a state function to hold on its input language so that its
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

In PR #1719 (building on #1714–#1718 and #1722), using `Choreo` (#1716, #1717), `RBRSoundnessTree`
(#1715), `StageChain.Composed.consFree` (#1633), and `StageChain.RbrSoundnessStages.iterate`
(#1718), `Sumcheck.Choreo` expresses Sumcheck as one relative round iterated `n` times (in parallel
with `indexedVerifier`):

- `MvPolyFamily.fixFirstVar` binds coordinate `0` of a `(k + 1)`-variable oracle to the
  challenge `r`, leaving a `k`-variable virtual oracle (`MvPolyFamily.slot k`).
- `UniPolyCarrier` and `MvPolyFamily` decouple the round choreography `sumcheckRoundChoreo`
  (whose verifier body uses `verifierSumFin` over `VerifierComp`) from the polynomial
  representation. Computable `PolyVec R deg` and `EvalFn R k` provide self-contained evaluation
  fixtures (`boolEvalRoundFn` tests the multilinear case by linearly interpolating `{0, 1}`
  evaluations) independent of `CompPoly`, and run directly in `#guard_msgs in #eval` checks.
  Mathlib's degree-bounded carriers `R⦃≤ deg⦄[X]` (`mathlibUniPolyCarrier`) and
  `R⦃≤ deg⦄[X Fin k]` (`mvPolyFamily`) connect pointwise via the executable oracle-interface
  refinements `polyVecToPolyMap`, `polyToPolyVecMap`, and `mvPolyToEvalFnMap`.
  `MvPolyFamily.zeroEndpointMap` and `MvPolyFamily.evalAtZero` adapt the countdown endpoint
  `n - Fin.last n` back to `0` for symbolic-`n` callers.
- `sumcheckIteratedChain` builds the `n`-round chain with statement-free
  `StageChain.Composed.consFree` composition (`iterateFree`, matching `StageChain.Composed.iterate`
  on `.chain` via `sumcheckIteratedChain_chain_eq`). Consequently, each query to the final oracle
  makes one query to the input polynomial and none to the round messages. `sumcheckIteratedProversFor`
  builds executable carrier-generic provers for the chain.
- Because `Choreo.oracleVerifier` and `Choreo.oracleAccepts` take the whole `Choreo` script
  (including the prover's `roundFn`), projecting directly through noncomputable `relRoundPoly`
  would block code generation, and no generic `roundFn` transport for `oracleAccepts` exists yet.
  Therefore `ArkLib/ProofSystem/Sumcheck/Choreo.lean` defines `sumcheckRoundRoute`,
  `sumcheckRoundVerifier`, and `sumcheckRoundAccepts` separately from `roundFn`, and proves
  `sumcheckRoundVerifier_eq` (`Choreo.oracleVerifier (sumcheckRoundChoreo ...) = sumcheckRoundVerifier ...`).
- All security theorems cover the Mathlib carriers (`mvPolyFamily` with `mathlibUniPolyCarrier`)
  and use the noncomputable honest round function `relRoundPoly`:
  - Over any commutative semiring `R` with decidable equality, `sumcheckIteratedChain_completeness`
    proves perfect `n`-round completeness (`ε = 0` via `StageChain.Provers.completeness`) for every
    stateless challenge implementation.
  - Over any finite `IsDomain` commutative semiring `R` and any challenge sampler whose single-round
    output distribution matches `$ᵗ R` (`IsUniformRoundDraw`), `sumcheckIteratedChain_rbrSoundness_uniform`
    proves `n`-round RBR soundness (`deg / |R|` per challenge) under `⟨chain.draw⟩`.
  - When `⟨chain.draw⟩` runs independently at each challenge node via
    `StatefulOracle.ofStateless ⟨chain.draw⟩`, `sumcheckIteratedChain_soundness` (from
    `OracleVerifier.soundness_of_rbrSoundness_uniform`) bounds by `n * deg / |R|` the probability
    that a false input produces both verifier acceptance and a true terminal evaluation claim
    `(outStmt, outData) ∈ sumcheckLang D (n - Fin.last n)` (equivalent to
    `(mvPolyFamily R deg).evalAtZero outData = outStmt` by `mem_sumcheckLang_sub_finLast_iff`).

## Alternatives considered

1. **Separate `Choreo` protocol trees.** Defining a dedicated `Choreo` interaction tree with a
   translation pass to `Protocol` / `OracleProtocol` would duplicate transcripts, execution, and
   security definitions. Indexing `Choreo` directly over `Mode.Tree` (`Protocol` and `OracleProtocol`)
   avoids duplicate interaction types.
2. **Prover-dependent `Choreo.oracleVerifier` only vs. a separate executable `sumcheckRoundVerifier`.**
   Using `Choreo.oracleVerifier` directly with `relRoundPoly` makes the verifier depend on a
   noncomputable `roundFn`. Defining `sumcheckRoundVerifier` separately and proving
   `sumcheckRoundVerifier_eq` keeps the verifier executable while preserving soundness against the
   choreography.
3. **Full `OracleVerifier.Agrees` for sequential composition.** Requiring `outputMap.f` agreement on
   rejecting transcripts fails when `Choreo.bind` skips suffix queries after an early `guard`
   failure. Weakening to `OracleVerifier.DecisionAgrees` keeps every security transfer while allowing
   unconditional composition.

## Consequences

- **Endpoint execution and security transfer:** every `Choreo` script compiles to `Interactive`
  provers, verifiers, `Accepts` certificates, and `Choreo.erase` plain reductions, with proved
  equivalence to `Choreo.jointRun` / `Choreo.plainJointRun` and unconditional `DecisionAgrees`
  under `Choreo.bind`.
- **Coexisting Sumcheck formulations:** `Sumcheck.Choreo` lives alongside `indexedVerifier` as a
  parallel relative-round formulation without altering `indexedVerifier` or its existing proofs.
- **Hand-written Sumcheck verifier (`sumcheckRoundVerifier`):** until a verifier-only projection
  exists on `Choreo`, `Sumcheck.Choreo` defines `sumcheckRoundRoute`, `sumcheckRoundVerifier`, and
  `sumcheckRoundAccepts` explicitly and equates the verifier via `sumcheckRoundVerifier_eq`.
- **New carriers vs. existing Sumcheck abstractions:** `UniPolyCarrier` parallels the `(M, eval)`
  pair used by `protocolOn` and `verifierOn`, and `PolyVec` / `EvalFn` run in self-contained
  `#guard_msgs in #eval` fixtures alongside `Sumcheck.Impl.Representation.Message`.
- **Placement of generic helpers:** the four `comapInputs` / `rbrSoundness_mono` adapters sit beside
  their owners in `ArkLib/Interactive/`, whereas several generic helpers (`verifierSumFin`,
  `iterateFree`, `iterateFree_chain_eq`, `proversCastChain*`, `rbrStagesCastChain*`,
  `combineDraw_le*`, `iterate_rbrStages_error_le`, `card_challengeNodesOn_eq_of_eq`,
  `card_challengeNodesOn_eq_pure`) remain in `ArkLib/ProofSystem/Sumcheck/Choreo.lean`.

## Open points

1. **Computable security transfer and `indexedVerifier` equivalence (tracked on the
   [roadmap](../05-roadmap.md)).** Instantiate `UniPolyCarrier` at `Sumcheck.Impl.Representation.Message`
   (or unify `UniPolyCarrier` with `protocolOn` / `verifierOn`), prove protocol-level execution
   correspondence and security transfer to the computable instantiation (reusing `Sumcheck.Computable`
   transfers where applicable), and relate `Sumcheck.Choreo` to `indexedVerifier`.
2. **Verifier-only projection from `Choreo`.** Factor a projection out of `Choreo.oracleVerifier`
   and `Choreo.oracleAccepts` that ignores the prover's `roundFn`, removing the need for a separate
   `sumcheckRoundVerifier` and `sumcheckRoundAccepts`.
3. **Move generic helpers to their `Interactive/` owners.** Move:
   - `verifierSumFin` to `ArkLib/Interactive/Choreo/Context.lean`,
   - `iterateFree` and `iterateFree_chain_eq` to `ArkLib/Interactive/StageChain/Composed.lean`,
   - `proversCastChain*` to `ArkLib/Interactive/Security/Composition/ChainCompleteness.lean`,
   - `rbrStagesCastChain*` and `iterate_rbrStages_error_le` to
     `ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean`,
   - `combineDraw_le*` to `ArkLib/Interactive/Composition.lean`, and
   - `card_challengeNodesOn_eq_of_eq` and `card_challengeNodesOn_eq_pure` to
     `ArkLib/Interactive/Security/Implications/RoundByRound.lean`.
