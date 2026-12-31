# Context lifting in the interaction layer

> On 2026-12-31 ArkLib deleted the legacy bridge (`ArkLib/Interactive/Legacy/`) and the legacy
> modules that only the bridge used. This record still cites some of them.

The legacy layer lifts a reduction into a larger context with `liftContext`
(`ArkLib/OracleReduction/LiftContext/`). The interaction layer now has the same operation in
`ArkLib/Interactive/LiftContext.lean` and `ArkLib/Interactive/Oracle/LiftContext.lean`. This
note records which legacy notions get a counterpart, how they fit the core's types, and which
legacy pieces are retired.

The core's design principles stay as they are:

- **Passive verifiers.** A lifted verifier still decides once, from the completed public
  transcript. Lifting changes only what the decision receives and what it returns.
- **Bundle queries happen only in the decision.** A lifted oracle verifier routes the inner
  decision's bundle queries through an `OracleMap`. Nothing else queries a bundle.
- **No new axioms or classes.** Lens conditions are ordinary `Prop`-valued structures, passed
  as explicit arguments.

## Lenses

| Legacy notion | Core counterpart | Shape |
|---|---|---|
| `Statement.Lens` | `StatementLens s OuterIn InnerIn OuterOut InnerOut` | `proj : OuterIn → InnerIn` and `lift : OuterIn → Path s → InnerOut → OuterOut` |
| `Witness.Lens` | `WitnessLens l s OuterIn OuterWit InnerWit OuterOut InnerOut` | `proj : OuterIn → OuterWit → InnerWit` and `lift : OuterIn → OuterWit → Generic.Transcript l s → InnerOut → OuterOut` |
| `Context.Lens` | `ContextLens` | a statement lens `stmt` and a witness lens whose outputs are the pairs `OuterStmtOut × OuterWitOut` and `InnerStmtOut × InnerWitOut` |
| `OracleStatement.ExecutableLens` | `OracleStatementLens` | a statement lens, `projOracle : OuterIn → OracleMap outerInputs innerInputs`, and `liftOracle : OuterIn → Path s → OracleMap (outerInputs.sum outputs) outerOutputs` |
| `Witness.InvLens`, `Extractor.Lens` | `ExtractorLens` | a statement lens, `witOutProj` from outer to inner output witnesses, and `witInLift` from inner to outer input witnesses |

Statements, witnesses, output families and oracle index families of every lens lie in `Type`,
as the [universe policy](../interaction-rebuild/D2-ownership-and-universes.md#universe-policy)
requires. The lenses take a move functor whose moves lie in `Type`, as the core's verifiers and
provers do.

Four differences from the legacy shapes follow from the core's types.

1. **The statement lift takes the path of the protocol spec.** Core output statement types are plain, but the
   lift also receives the public path of the protocol spec `p` of the run, so the outer output may depend on
   it. A lift that does not need the path ignores `p`.
2. **The witness lens maps the whole prover output.** An honest core prover returns a pair of
   output statement and witness, `StmtOut × WitOut`. The witness lens maps the inner pair to the
   outer pair, and its lift also receives the completed transcript. A legacy context lens gives a
   core context lens with the same types (`ContextLens.ofLegacy`).
3. **Witness types are plain.** A core reduction takes a plain input witness type `WitIn`, the
   same for every input statement. A protocol whose witness depends on the statement tags the
   witness with what it depends on, for example a sigma type. The witness lens therefore projects
   an outer witness to an inner one without a statement projection.
4. **Oracle lenses go through `OracleMap`.** The legacy executable lens has a materialization
   function and a query simulation for each direction, together with laws that they agree. An
   `OracleMap` is exactly such a pair with its law, so the core lens stores two oracle maps.
   The input map routes the inner decision's input queries to outer input queries. The output
   map builds the outer output oracles from the outer inputs and the inner outputs. Both maps
   receive the outer input statement, and the output map also receives the path of the protocol spec. Neither
   receives the verifier's view or the inner decision's result. See
   [What the oracle lens sees](#what-the-oracle-lens-sees).

### What the oracle lens sees

`OracleStatementLens.projOracle` receives the outer input statement.
`OracleStatementLens.liftOracle` receives the outer input statement and the path of the protocol spec `p`. The
path of the protocol spec erases challenge values, so neither map can read a challenge. A verifier's own
`OracleVerifier.outputMap` receives the view, which contains the challenges, so it can.

For example, suppose a protocol draws `r : Bool` and the inner verifier keeps an input oracle
`f : Bool → Bool` as its output oracle, unchanged. Suppose the lifted context should export
`x ↦ f (xor x r)`. For `r = false` and `r = true` the lens receives the same outer input
statement, the same path of the protocol spec, the same outer input data and the same inner output data, so it
returns the same output oracle for both. It cannot build `x ↦ f (xor x r)`, which differs between
the two runs, for example when `f = id`. A directly written `outputMap` can read `r` from the view
and build it.

A lift whose output oracles depend on a challenge therefore needs the inner verifier to carry
that dependence in its output oracle data. In the example, the inner output map would export
`x ↦ f (xor x r)` itself. A lens whose output map also receives the view is a possible
extension, and this pull request does not add it. The extension would also change the
materialized statement lens `OracleStatementLens.toStatementLens`, whose `lift` receives no view,
and the transfers built on it.

### Alternatives considered

- **Bundled structures or pairs of functions.** The core already bundles `OracleMap`,
  `Verifier` and `OracleVerifier` as structures with named fields. The lenses follow that
  style. PolyFun's `PFunctor.Lens` is a pair of functions too, but its fiber map is indexed by
  positions, which does not match a lift that also takes the path of the protocol spec. A named structure
  also keeps error messages readable.
- **Oracle lenses as a materialization and a simulation without a law.** This repeats the
  legacy split and would need a separate agreement proof at every use. `OracleMap` carries the
  law, and its `impl` routes queries directly for oracle decisions (which have no ambient oracle),
  as in oracle composition. The oracle lens reuses both.
- **Output oracle maps that read the inner output statement.** The core's `outputMap` sees
  the input statement and the view transcript, not the decision's result, because a decision
  may reject (`OptionT`) whereas an output map is total. The lifted output map keeps this
  restriction. A lift that needs the inner output statement must recompute it. For composition,
  `OracleVerifier.OutputCompatibility` recomputes the intermediate statement from the input
  statement and the view. The lens receives only the outer input statement and the
  path of the protocol spec, not the view, so it can recompute only values that those two determine. A value
  that depends on a challenge must be carried in the inner output oracle data (see
  [What the oracle lens sees](#what-the-oracle-lens-sees)).
- **Classes for lens conditions.** Legacy uses the classes `Context.Lens.IsComplete`,
  `Statement.Lens.IsSound` and `Extractor.Lens.IsKnowledgeSound`. The core uses no class for a
  security property, so the conditions are structures passed explicitly. This also lets one
  lens carry different conditions for different problems without instance search.

## Lifting

- `Verifier.liftContext lens V` decides with `V` on `lens.proj stmt` and maps an accepted
  inner statement through `lens.lift stmt p`. It makes no other query.
- `Generic.ProverStrategy.liftContext proj wit P stmt w` runs `P (proj stmt) (wit.proj stmt w)` and
  maps its output pair `(stmtOut, witOut)` through `wit.lift stmt w tr`. The prover's own output
  statement is part of that pair and is lifted by the witness lens. The statement lens's `lift`
  maps only the statement the verifier accepts, so the prover takes only the statement
  projection, not a whole statement lens. It is a `Strategy.mapOutput`, so every node slot is the
  inner prover's slot.
- `Reduction.liftContext` pairs the two.
- `OracleVerifier.liftContext lens V` runs the inner decision with its bundle queries routed
  through `(lens.projOracle stmt).par (OracleMap.id messages)` and maps an accepted inner
  statement through `lens.lift`. Its output map is `lens.liftOracle stmt p` after the fan-out
  of the outer inputs and the routed inner output map. `OracleMap.pair` is the new fan-out
  combinator.

### Run laws

The lifted run against any prover is a post-map of the inner run on the projected input:

```lean
(V.liftContext lens).run stmt prover =
  (fun obs => ⟨obs.1, obs.2.1, obs.2.2.map (lens.lift stmt obs.1.path)⟩) <$>
    V.run (lens.proj stmt) prover
```

This is `Verifier.liftContext_run`. The reduction law `Reduction.liftContext_runOutcome` also
maps the prover output through the witness lens. It follows from `Verifier.run_mapOutput`:
running a verifier against a prover with a mapped output maps the prover output of the outcome.
That lemma rests on `run_mapOutput_focal`, the same fact for `TwoParty.Lens.run` on a focal
strategy.

The oracle laws `OracleVerifier.liftContext_run` and `OracleVerifier.run_mapOutput` have the same
form, with the input data projected through `lens.projOracle` and the output data built by
`lens.liftOracle`. Their proofs use `OracleMap.simulate_eq`.

These laws hold for every prover, not only for lifted ones. A soundness adversary against the
lifted verifier is therefore already an adversary against the inner verifier on the projected
statement. Legacy needs `frozen` provers to state this, because a legacy verifier receives its
statement through the prover's run. The core needs no counterpart.

## Lens conditions and transfers

Each condition is guarded by a compatibility predicate `compat stmt p t`: the inner decision
on the projected statement can return `t` at path `p` for some view. For a plain verifier this
is `Verifier.Compatible`. For an oracle verifier it is `OracleVerifier.Compatible`, which also
fixes the inner output data to the inner output map's value. The conditions take `compat` as a
parameter, so the plain and oracle transfers share them.

| Condition | Fields | Transfers |
|---|---|---|
| `StatementLens.IsSound` | `proj_sound`: a false outer input projects to a false inner input. `lift_sound`: on such an input, a compatible inner output whose lift is in the outer output language is in the inner output language. | soundness, round-by-round soundness |
| `ContextLens.IsComplete` | `proj_complete`: a valid outer input pair projects to a valid inner input pair. `lift_complete`: a compatible honest inner outcome lifts to an honest outer outcome. | completeness at the same error, so perfect completeness |
| `ExtractorLens.IsKnowledgeSound` | `lift_knowledgeSound`: a valid inner input witness lifts to a valid outer one. `proj_knowledgeSound`: a compatible accepted outer output witness projects to a valid inner one, or every inner input witness lifts to a valid outer one. | round-by-round knowledge soundness |

The plain transfers `Reduction.liftContext_completeness` and
`Verifier.liftContext_nonAdaptiveSoundness` use the `WithOracle` forms with the same joint
oracle on both sides. The plain round-by-round transfers keep `world` and `draw` fixed and
require `[Nonempty world.State]`. Their leaf proofs use `Verifier.validAcceptance_liftContext`
at `world.impl`. This lemma relates the `validAcceptanceWithImpl` predicates for any handler.

The generic transfers for `Interactive.rbrSoundnessUsing` and
`Interactive.rbrKnowledgeSoundnessUsing` preserve the draw and error at each challenge node.
They require a statement map and an implication between the leaf acceptance predicates.
The plain and oracle forms derive that implication from the lens condition and their
acceptance lemmas.

- The lifted state function is true on inputs in the outer language. On other inputs, its value
  is the inner state at the projected statement.
- The lifted knowledge state carries the completed transcript and the outer output witness
  beside the inner intermediate witness. Its predicate is the inner predicate, or the shortcut
  that every inner input witness lifts to a valid outer one. Root extraction applies
  `witInLift` to the inner root extraction, or to a fixed inner witness when the inner root map
  returns `none`. The transfers therefore require a nonempty inner input witness type at each
  projected statement. Without it the shortcut can hold vacuously while no outer witness exists
  (the test `contextLift_needs_nonempty_innerWitness`).

Both round-by-round transfers keep the inner draw and the inner error unchanged.

## Retired legacy pieces

- **`frozen` provers and their run lemmas.** The run laws above hold for every prover.
- **Classes for lens conditions.** Replaced by explicit structures.
- **`OracleStatement.Lens` as a `PFunctor.Lens` on materialized data.** The executable form
  with `OracleMap`s is the only oracle lens. Its materialized statement lens on
  `S × inputs.Data` is derived (`OracleStatementLens.toStatementLens`) and is what the oracle
  security statements use.
- **`Inhabited` assumptions** on inner output statements and witnesses. Legacy needs defaults
  because a legacy run can fail before the output exists. A core outcome always carries an
  `Option` verdict, so no default is needed.

## Legacy correspondence

`ArkLib/Interactive/Legacy/LiftContext.lean` relates the two layers for plain reductions.
`StatementLens.ofLegacy` turns a legacy statement lens into a core statement lens between the
same plain statement types. `ContextLens.ofLegacy` turns a legacy context lens into a core
context lens. Its witness lens maps the prover's output pair of output statement and witness
with the legacy lens's `lift`. Then:

- `Legacy.embedVerifier_liftContext`: embedding a legacy verifier lifted along a legacy
  statement lens gives the core lift of the embedded verifier.
- `Legacy.embedProver_liftContext`: embedding a legacy prover lifted along a legacy context lens
  gives the core lift of the embedded prover. The proof goes round by round
  (`Legacy.roundSlot_liftContext`, `Legacy.embedFrom_liftContext`).
- `Legacy.embedReduction_liftContext`: the same for reductions.

All three are equalities of the embedded objects, so lifting then embedding equals embedding
then lifting on every run.

## Not covered

- **Straight-line knowledge soundness.** The core's `Security/KnowledgeSoundness.lean` has its own
  extraction interface. A transfer needs an extractor lens on that interface and is left for a
  follow-up.
- **Oracle correspondence with legacy.** The oracle bridge in
  `Interactive/Legacy/OracleReduction.lean` embeds oracle verifiers on the oracle tree with
  its own output-oracle representations. Relating `OracleVerifier.liftContext` to legacy
  `OracleVerifier.liftContext` needs an `OracleMap` from a legacy `ExecutableLens`, built with
  `OracleMap.ofLegacySimulation`, and a commuting lemma for the embedded decision's query
  routing. It is left for a follow-up.
