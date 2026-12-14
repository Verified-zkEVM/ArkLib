# D13. Mode-indexed choreographies (`Choreo`), `RBRSoundnessTree`, and Sumcheck

**Status:** Proposed: awaiting maintainer approval.
**Implemented by:** PRs #1715–#1718 (building on #1714 and #1722), PR #1727 (iteration, error
and verifier-sum helpers) and PR #1719 (Sumcheck and this design record).
**Scope:** Adds `ArkLib/Interactive/Security/RoundByRound/Tree.lean` (#1715),
`ArkLib/Interactive/Choreo/` (`Context.lean`, `Basic.lean`, `Projection.lean`, `Erase.lean` in
#1716; `Composition.lean` in #1717),
`ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean` (#1718), helpers in those
modules and in `StageChain` and the RBR implications (#1727), and
`ArkLib/ProofSystem/Sumcheck/Relative.lean` (#1719, with this design record).

Every `ArkLib/Interactive/` module keeps Lean 4.36 module structure (`module`, `public import`,
`@[expose] public section`), satisfies the universe rule (`lake exe universe-rule`), and introduces
zero new protocol trees or ad-hoc executors: `Choreo` indexes directly over PolyFun's
`FreeM PlainPoly Unit` (`ProtocolSpec`) and `FreeM OraclePoly Unit` (`OracleProtocolSpec`).
Unlike records D0–D12 (which specified work before implementation), this record documents code
from PRs #1715–#1718, #1727 and #1719; the Lean block below quotes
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
`ProtocolSpec`, and `Mode.Tree .oracle` is definitionally `OracleProtocolSpec`, with no universe lift.

- **Binders vs. private state (`Context.lean`, `Basic.lean`).** Every public message, verifier
  challenge, oracle handle (`OracleHandle c o`), and query result (`VerifierComp.query`) enters
  scope as an ordinary Lean binder. Only the honest prover's private state is tracked as a type index
  `P → Q` (`Choreo m c Out P Q StmtOut p`). Lean's typing enforces two facts. The protocol spec
  fixed at a challenge or an oracle message does not depend on that challenge or payload. Verifier
  checks (`VerifierComp`, `verifierRun`, and `check`, which is defined as a `verifierRun` of one
  `VerifierComp.check`) never read prover state. A later public message
  can still select the protocol spec, whatever the prover computed it from.
- **Linear oracle scopes (`OracleScope`, `PrefixOf`).** Extending an oracle scope at `.sendOracle`
  produces `.extend c B`. `PrefixOf` resolves linearly along `.extend` chains without unfolding
  bundle sums. Thus `VerifierComp.query h q` and `OracleMap.weaken` operate on first-order
  `OracleHandle` / `OracleMap` terms usable by both `eval` and `OracleVerifier.verify`.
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
`.sendOracle`, `.sendOracle` erases definitionally to `.send` on `p.toPlain` with zero casts. The module proves `Choreo.toPlain_oracleVerifier_eq_verifier_erase`
(`(Choreo.oracleVerifier s).toPlain = Choreo.verifier (Choreo.erase s)`) and `Choreo.prover_erase`
(relating `Choreo.prover (Choreo.erase s)` to `OracleProtocolSpec.classicalProverToPlain`).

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
`RBRSoundnessTree.toRbrSoundnessUsing`, `RBRSoundnessTree.verifier_rbrSoundnessUsing`, and
`RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing` compile an `RBRSoundnessTree` into
`Interactive.rbrSoundnessUsing`, `Verifier.rbrSoundnessUsing`, and `OracleVerifier.rbrSoundnessUsing` with no
manual `Cursor.Spine` or `PartialTranscriptAt` induction in protocol proofs.

### 4. Sequential composition and mode lifting (`Composition.lean`)

`ArkLib/Interactive/Choreo/Composition.lean` (PR #1717) defines:

- `Choreo.bindPath` and `Choreo.bind` along `FreeM.append` in both `.plain` and `.oracle` modes,
  with `Choreo.eval_bindPath` and `Choreo.eval_bind`.
- `Choreo.bindPath_verifier_eq_append` and `Choreo.bind_verifier_eq_append`: plain `Choreo.bindPath`
  and `Choreo.bind` equal `Verifier.append`.
- `OracleVerifier.Agrees` (`∀ stmt data tr, V.decisionOn (stmt, data) tr = V'.decisionOn (stmt, data) tr`,
  in `ArkLib/Interactive/Security/Agreement.lean`): two verifiers agree when their decisions are
  equal. Since only decisions are compared, rejecting transcripts need not have identical
  `outputMap.f`. Agreement transfers `toPlain`, `run`, `validAcceptance`,
  `nonAdaptiveSoundness`, `nonAdaptiveKnowledgeSoundness`, `rbrSoundness`,
  `rbrKnowledgeSoundness`, and `completeness` for the same honest prover paired with either
  verifier. PR #1717 added this notion as `OracleVerifier.DecisionAgrees`, next to an `Agrees`
  that also compared raw output maps; PR #1729 merged the two into `Agrees`.
  - `Choreo.bindPath_oracleVerifier_agrees_append` and
    `Choreo.bind_oracleVerifier_agrees_append`: hold for every `OutputCompatibility`
    passed to `OracleVerifier.append`. `Choreo.bind` itself takes none.
- `ProtocolSpec.toOracle` (`ArkLib/Interactive/Oracle/ToPlain.lean`) and `Choreo.toOracleMode`: embed
  `.plain` choreographies into `.oracle` mode at `p.toOracle` so that plain and oracle stages
  compose via `Choreo.bind`.

### 5. `StageChain` round-by-round composition (`RoundByRoundSoundness.lean`)

`ArkLib/Interactive/Security/Composition/RoundByRoundSoundness.lean` (PR #1718, stated with the
`Pr{...}[...]` notation introduced in PR #1722) completes the RBR layer next to
`RoundByRoundKnowledge.lean` and `ChainCompleteness.lean`:

- `StateFunction.extendToLanguage` forces a state function to hold on its input language so that its
  local challenge bound holds on every statement (including statements that fall into an
  intermediate language `Lmid tr₁` on a lucky prefix transcript).
- `StateFunction.append` and `BoundedAt.append` prove `rbrSoundnessUsing_append` and
  `rbrSoundnessUsing_append_of_mid` over any `roles : PFunctor.Lens P rolePoly0`.
- `Verifier.rbrSoundnessUsing_append`, `Verifier.rbrSoundnessUsing_append_of_pure`,
  `OracleVerifier.rbrSoundnessUsing_append`, and `OracleVerifier.rbrKnowledgeSoundnessUsing_append`
  lift composition to plain and `Accepts`-equipped oracle verifiers.
- `StageChain.RbrSoundnessStages` and `StageChain.RbrKnowledgeStages` provide `composed`,
  `iterate`, and `ofFinThen` for multi-stage chains (`StageChain.Composed`, whose own `iterate`
  combinator landed earlier in #1633).

### 6. Relative Sumcheck (`ArkLib/ProofSystem/Sumcheck/Relative.lean`)

[D14](D14-sumcheck-summands.md) supersedes this section: it generalizes the round and the chain
from the input polynomial to any summand and splits the file into
`ArkLib/ProofSystem/Sumcheck/`. D14's round sends its polynomial in the clear. Its
script places the sum check before the challenge line, which means the check reads only data fixed
before the challenge `r` is drawn: the claim and the round polynomial. A failed check does not stop
the run: the verifier draws `r` in every run and evaluates the check on the completed transcript.
The text below records #1719 as merged.

PR #1719 states Sumcheck as one round, repeated once per variable, in parallel with
`indexedVerifier`. `Sumcheck.Relative` builds on `Choreo` (#1716, #1717), `RBRSoundnessTree`
(#1715), `StageChain.Composed.consFree` (#1633), `StageChain.RbrSoundnessStages` (#1718), and the
helpers of #1727 (`VerifierComp.sumFin`, `Choreo.oracleReduction_completeness_of_jointRun`, the
count-down iterators and the error and challenge-count lemmas):

- **Claims and oracles.** A claim with `k` variables left is a target `t` and a polynomial
  `f : CMvPolynomial k R` with degree at most `deg` in each variable. It holds when
  `∑ x : Fin k → Fin d, f(D ∘ x) = t` (`sumcheckLang`). The input oracle `input R deg k` answers
  evaluation queries at points `Fin k → R`. The round message is
  `Sumcheck.Impl.Representation.Message R deg`, queried at points of `R`.
- **One round.** `round deg D k t` is a `Choreo` script. The prover sends `roundMessage`, the
  computable honest polynomial `g(X) = ∑ x, f(X, D ∘ x)`, as an oracle. The verifier draws `r`,
  checks `∑ i, g(D i) = t` with `d` queries (`roundCheck`, through `VerifierComp.sumFin`) and
  outputs the claim `g(r)` about the virtual oracle `fixFirstVar r`. The data of `fixFirstVar r`
  is `CMvPolynomial.partialEvalFirst r f`, and it answers a query `x` with the single query
  `Fin.cons r x`. The verifier, acceptance certificate, prover and reduction are
  `Choreo.oracleVerifier`, `Choreo.oracleAccepts`, `Choreo.oracleProver` and
  `Choreo.oracleReduction` of the script. No verifier is written by hand, and all four are
  computable because the carriers are CompPoly types.
- **One-round security.** `round_completeness` proves perfect completeness for every challenge
  oracle, stateful or stateless (`StatefulOracle`), from the joint run
  (`Choreo.PerfectlyComplete.completeness`).
  `round_rbrSoundnessUsing` proves round-by-round soundness with error `deg / |R|` through
  `RBRSoundnessTree`. From a false claim `t`, a message that passes the check sums to `t` over `D`
  and the honest message does not. The two messages therefore differ. When `R` is a finite integral
  domain and `r` is uniform, they agree at `r` with probability at most `deg / |R|`.
- **The loop.** `sumcheck D k` runs `k` rounds, from `k` variables down to `0`. It is a
  `protocol` block whose body is one `repeat downward` line over `round`, with the witness type
  passed through. The loop recurses on the number of remaining variables. Hence
  `sumcheck D (k + 1)` is `round D k` bound to `sumcheck D k` by definition (`sumcheck_succ`,
  `rfl`), and no cast between variable counts appears. Each round's output map `fixFirstVar r`
  answers a query with one query to its input. A query to the final oracle therefore makes one
  query to the input polynomial, at the challenge point, and none to the round messages. The loop
  does not check its final claim; `checkedSumcheck` runs `FinalEval.finalCheck` after it, which
  checks the claim with one query for `oracleSummand`. (Before this change, `chain D k` built the
  same rounds as a `StageChain.Composed`; the stage-chain form now lives only in
  `ArkLibTest/Interactive/Oracle/StageChainAppend.lean`.)
- **Loop security.** `Choreo.PerfectlyComplete.repeatDown` composes `round_perfectlyComplete`
  into `sumcheck_perfectlyComplete`, and `sumcheck_completeness` is perfect completeness for every
  challenge oracle, stateful or stateless (`StatefulOracle`), and every type of prover state.
  Under the uniform sampler `Choreo.uniformDraw`, `Choreo.rbrSoundness_repeatDown`
  composes `round_rbrSoundnessUsing` into `sumcheck_rbrSoundness` with error `sumcheckRbrError`, at
  most `deg / |R|` at every challenge, and `sumcheck_nonAdaptiveSoundness` gives soundness with error
  `k * deg / |R|` through `Choreo.nonAdaptiveSoundness_of_rbrSoundnessUsing_le`.
  `Choreo.rbrKnowledgeSoundness_repeatDown` gives `sumcheck_rbrKnowledgeSoundness` with
  the witness type `Unit`. The soundness theorems are stated for prover state `Unit`, and
  `oracleVerifier_sumcheck` states that the verifier is the same for every prover state.
- **Loop output.** `eval_sumcheck_stmt`, `eval_sumcheck_data` and `eval_sumcheck_target` give the
  output claim and oracle data on every transcript. The target is `sumcheckTarget`: the input
  target with no rounds, and the last message evaluated at the last challenge after `k + 1`
  rounds (`eval_sumcheck_succ_target`). `output_sumcheck_eq_of_verifyWith_eq_some` gives the
  whole accepted statement for every prover state.

### 7. Context lifting and the bind laws (`Lift.lean`, `BindLaws.lean`)

`ArkLib/Interactive/Choreo/Lift.lean` runs a script written for a small context inside a larger
one, on the same protocol. A port of Sum-check into Spartan needs this. The Sum-check script sees
a claim and a part of the witness, and Spartan's statement and witness are larger.

The lift covers a narrower Spartan handoff than the legacy lenses. A lifted script exports the
output oracles of the inner script and nothing else, and the next `run` sees that bundle alone.
The legacy first and second Spartan Sum-check lenses, now deleted, kept the original matrix and
witness tables while they projected the input to a virtual polynomial. A lift of a script built
from `oracleSummand` cannot reproduce that handoff. `L.oracles` may discard outer input oracles,
and the output oracles have no route back to them. The Spartan port in
[D14](D14-sumcheck-summands.md), section on Spartan's handoff, uses Spartan-specific summands that
already export the row-restricted matrix tables and the witness table. For that port,
pass-through of the output oracles is enough. The loop `S.sumcheck` is a Choreo script. A `run`
line can therefore call it, as `checkedSumcheck` and `zeroCheck` do.

- **Lift data.** `Choreo.ContextLift` holds five functions of the outer input statement `x`:
  `proj x` (the inner input statement), `lift x` (inner output statement to outer output
  statement), `oracles x` (an `OracleMap` from the outer input oracles to the inner ones, by
  default the identity), `get x` (outer state to inner state) and `put x` (outer state at the
  start and inner final state to outer final state). `ContextLift.ofState` changes the prover's
  state only.
- **Combinators.** `Choreo.liftContext s L` is built from three steps:
  - the state lens `Choreo.liftState s get put`, built from the state frame `Choreo.frame F s`
    and `Choreo.mapFinalState`. Each of the three has a `toPublic` law (the verifier's part is
    unchanged), an `eval` law and a joint-run law (`jointRunAux_frame`,
    `jointRunAux_mapFinalState`, `jointRunAux_liftState`). The state lens leaves the verifiers
    unchanged (`oracleVerifier_liftState`, `verifier_liftState`);
  - the output-statement map `Choreo.mapStmt f s`, with an `eval` law (`eval_mapStmt`), a
    joint-run law (`jointRunAux_mapStmt`) and verifier laws. Its oracle verifier maps the
    decision of the original verifier by `f` (`oracleVerifier_mapStmt_decisionOn`,
    `oracleVerifier_mapStmt_run`);
  - `Choreo.mapBundle` with `L.oracles x` on the input oracles, with the existing `eval` and
    joint-run laws (`eval_mapBundle`, `jointRunAux_mapBundle`).
- **Bridges to the existing lenses.** `ContextLift.toOracleStatementLens` reads `proj`, `lift`
  and `oracles` as an `OracleStatementLens` whose output oracles pass through.
  `ContextLift.toWitnessLens` reads `get` and `put` as a `WitnessLens`.
  `oracleVerifier_liftContext_agrees` states that the oracle verifier of the lifted script agrees
  with `OracleVerifier.liftContext` along the statement lens.
  `oracleReduction_liftContext_runOutcome` states that the lifted oracle reduction runs the lifted
  verifier against `Generic.ProverStrategy.liftContext` of the inner prover.
- **Security.** `liftContext_nonAdaptiveSoundness`, `liftContext_rbrSoundnessUsing`,
  `liftContext_rbrKnowledgeSoundnessPrefixDraw` and `liftContext_completeness` transfer through the
  theorems of `ArkLib/Interactive/Oracle/LiftContext.lean`. `PerfectlyComplete.liftState` and
  `PerfectlyComplete.liftContext` transfer perfect completeness in both modes, with direct
  conditions on the relations. Their output condition quantifies over every related inner output,
  while `ContextLens.IsComplete` asks only about compatible honest outcomes. The `_induced` output
  relations quantify existentially over the starting input. They can lose invariants that depend
  on which starting input produced the run, while constraints encoded in the output itself
  remain. The knowledge-soundness lens condition ranges over every terminal witness. A
  `witInLift` that copies a carried witness component must establish outer input validity for
  every terminal witness, given a valid inner input witness. When it cannot, the component needs
  a certified type or a reconstruction from the public input.
- **Notation.** A lifted script is an ordinary script, and a `protocol` block runs it with
  `run y ← (e).liftContext L`. The aliases `OracleScript.liftContext` and
  `PlainScript.liftContext` make the dot notation work. No new syntax was added.

`ArkLib/Interactive/Choreo/BindLaws.lean` proves the monad laws of `Choreo.bind` with the unit
`Choreo.done x (OracleMap.id _)`. It proves each law for `eval`, for the oracle verifier and for
the possible outcomes of the joint run. Left unit holds as equality of `eval` and of
`jointRunAux`, and as `OracleVerifier.Agrees`. Right unit and associativity hold on transcripts
built with `Generic.Transcript.append`, with `decisionOn` for the oracle verifier. The composed
protocols are propositionally equal (`FreeM.append_assoc` and the right unit of free-monad bind),
but their indices are generally not definitionally equal. The laws therefore need a transcript
correspondence. No statement contains a cast. The joint-run laws rest on
`mem_support_jointRunAux_bindPath_iff`, an exact characterization of the possible outcomes of a
`bindPath` joint run.

The following are intended, not existing:

- a plain-mode bridge from `Choreo.verifier (liftContext s L)` to `Verifier.liftContext`;
- an output route over the outer input oracles and the inner output oracles, which a handoff
  that keeps the original tables, like that of the deleted legacy Spartan, would need;
- a statement lift that depends on the transcript path;
- the bind laws as equalities of joint-run distributions, which need the distribution law for the
  joint run of `bindPath` that `Completeness.lean` names as missing.

## Alternatives considered

1. **Separate `Choreo` protocol trees.** Defining a dedicated `Choreo` interaction tree with a
   translation pass to `ProtocolSpec` / `OracleProtocolSpec` would duplicate transcripts, execution, and
   security definitions. Indexing `Choreo` directly over `Mode.Tree` (`ProtocolSpec` and `OracleProtocolSpec`)
   avoids duplicate interaction types.
2. **Mathlib carriers with a hand-written executable verifier.** An earlier version of #1719 used
   Mathlib polynomials and a noncomputable honest round polynomial, so the projected verifier
   could not run. It wrote a second, executable verifier and proved the two equal. With CompPoly
   carriers the honest message is computable, so the projected verifier runs as it is.
3. **Agreement that also compares raw output maps.** Requiring `outputMap.f` agreement on
   rejecting transcripts fails for `Choreo.bind`. Its output map computes the intermediate values
   of the script on every transcript, while an `OutputCompatibility` passed to
   `OracleVerifier.append` constrains the appended output map only when the prefix accepts. The
   two maps can therefore differ on a transcript that both verifiers reject. Comparing decisions
   only, as `OracleVerifier.Agrees` does, keeps the security transfers listed in section 4
   (completeness for the same honest prover paired with either verifier) and holds for every
   `OutputCompatibility`.
4. **The `Fin`-indexed `StageChain.Composed.iterate` for the Sumcheck chain.** Indexing round `i`
   by `i : Fin (n + 1)` with `n - i` variables left needs a cast between `n - i.succ + 1` and
   `n - i` at every round, and transports of provers and certificates along chain equalities.
   Counting down on the number `k : ℕ` of remaining variables makes each step hold by definition.
   The Choreo loop `sumcheck` keeps this choice with `repeat downward`.

## Consequences

- **Endpoint execution and security transfer:** a plain-mode `Choreo` script compiles to a plain
  prover, verifier and reduction, equivalent to `Choreo.plainJointRun`. An oracle-mode script over
  a base scope compiles to an oracle prover, verifier, `Accepts` certificate and reduction,
  equivalent to `Choreo.jointRun`, and `Choreo.erase` turns it into a plain script. Under
  `Choreo.bind` the oracle verifier satisfies `Agrees` with `OracleVerifier.append` for
  every `OutputCompatibility`. The raw output maps can differ on rejecting transcripts, and
  completeness transfers for the same honest prover paired with either verifier.
- **Coexisting Sumcheck formulations:** `Sumcheck.Relative` lived alongside `indexedVerifier` as a
  parallel relative-round formulation without altering `indexedVerifier` or its existing proofs.
  A PR of 2026-12-10 removed `indexedVerifier` and the rest of the old interaction-layer
  Sumcheck, so one interaction-layer Sumcheck implementation is left.
- **Executable relative Sumcheck:** `Sumcheck.Relative` uses the CompPoly carriers that
  `Sumcheck.Computable` used (`CMvPolynomial` inputs and `Representation.Message`), so its tests run
  the honest provers against the projected verifiers. `Sumcheck.Computable` was removed in the same
  PR; the carriers stay in `Sumcheck.Impl.Representation` and CompPoly.
- **Placement of generic helpers:** the generic lemmas that the chain needs (`VerifierComp.sumFin`,
  `Choreo.oracleReduction_completeness_of_jointRun`, the count-down iterators, `combineDraw_le`, `StageChain.RbrSoundnessStages.error_le` and the
  challenge-count lemmas) live with their owners in `ArkLib/Interactive/`, added by PR #1727. The
  Sumcheck module contains no generic lemma.

## Open points

1. **Relation to `indexedVerifier` (closed).** This point asked to relate
   `(oracleSummand R deg).chain`, which replaced `Sumcheck.Relative.chain`
   ([D14](D14-sumcheck-summands.md)), to `indexedVerifier`, the passive verifier that carried the
   prefix of challenges in its statement. A PR of 2026-12-10 removed `indexedVerifier` instead, so
   no such relation is needed.
