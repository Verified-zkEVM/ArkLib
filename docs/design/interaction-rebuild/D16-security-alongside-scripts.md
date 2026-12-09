# D16. Security alongside scripts: bad events at challenge lines

**Status:** Proposed: awaiting maintainer approval.
**Implemented by:** branch `feat/rbr-bad-events` (bad-event round-by-round soundness and its
corollaries). Section 7 lists intended work (not existing).
**Scope:** How a security proof of a `Choreo` script (D13), written in the `protocol` notation
(D15), follows the script line by line. The new modules are
`ArkLib/Interactive/Security/RoundByRound/BadEvents.lean` and
`ArkLib/Interactive/Security/Implications/BadEvents.lean`. The tests are in
`ArkLibTest/Interactive/Security/BadEvents.lean`.

## 1. Goal

A protocol written in the notation should come with a security proof whose structure mirrors the
script: a reader who checks one line of the script finds the one obligation that line creates, and
no proof step reaches across lines. Paper proofs of round-by-round soundness for FRI, Sum-check and
their relatives already have this shape. They name one bad event per challenge, bound it, and show
that a transcript with no bad event is rejected.

The legacy layer proves round-by-round soundness this way (`Verifier.badEventState`,
`Verifier.rbrSoundness_of_badEvents` and the union bound
`Verifier.prob_terminal_event_le_of_badEvents`, in `ArkLib/OracleReduction/Security/BadEvents.lean`
and `Accumulation.lean`), and legacy FRI uses it. This record states the scheme for the new layer
and records the decision of how bad events reach `Interactive.rbrSoundness`. The new modules reuse
the argument of the legacy proofs and import nothing from the legacy layer.

## 2. The scheme, line by line

The state of the round-by-round argument is "the input is in the language, or a bad event has
happened". Each kind of line of a script contributes one part of the proof.

| Line | Obligation | Lean |
|---|---|---|
| `input …` | The state is false on an input outside the language. | Holds by construction: the root state of the tree is `False`. |
| `prover sends a : X := e` | None. The state is kept. | `BadEventTree.message`, `BadEventTree.plainMessage` |
| `prover sends oracle g : X := e` | None. The state is kept. | `BadEventTree.oracle` |
| `verifier sends challenge r : C` | One bad event `bad r` and its bound: if no earlier challenge was bad, `Pr[bad r] ≤ ε`. This is the only line where the state goes from false to true. | `BadEventTree.oracleChallenge`, `BadEventTree.plainChallenge`, and one conjunct of `BadEventTree.Bounded` |
| `verifier queries …`, `verifier checks …`, `output …` | Together, one terminal lemma: if every check holds and the output lies in the output language, a bad event has occurred. | The `hterminal` hypothesis of `Choreo.oracleVerifier_rbrSoundness_of_badEvents`, stated with `Choreo.eval` |

The terminal lemma is the contrapositive of "a transcript with no bad event is rejected, or its
output lies outside the output language". With the output language `Set.univ`, it says that a
transcript on which every check holds has a bad event.

The bound at a challenge may use the moves before it and the fact that no earlier challenge was bad.
The test script `foldZeroTest` (a toy FRI) shows both kinds of bound:

```lean
protocol
  input (), oracles f
  verifier sends challenge α : R                      -- bad: f₀ + α f₁ = 0;       ≤ 1 / |R|
  prover sends oracle g : R⦃≤ d⦄[X] := f.1 + α • f.2  -- no event
  verifier sends challenge z : R                      -- bad: (f₀ + α f₁)(z) = 0;  ≤ d / |R|
  verifier queries f₀z : R := f (Sum.inl z)
  verifier queries f₁z : R := f (Sum.inr z)
  verifier queries gz : R := g z
  verifier checks "fold" : gz = f₀z + α * f₁z
  verifier checks "zero" : gz = 0                     -- terminal: both checks give bad z
  output ()
```

The bound at `α` holds on every transcript before it. The bound at `z` holds only when `α` was not
bad, because only then is `f₀ + α f₁` a nonzero polynomial of degree at most `d`. The bad-event tree
of the script repeats the challenge lines:

```lean
def foldZeroBad (x : Unit × (zeroSlot R d).bundle.Data) :
    BadEventTree oracleRoles (foldZeroProto R d) :=
  .oracleChallenge (fun α : R => x.2.1 + α • x.2.2 = 0) fun α =>
  .oracle fun _ =>
  .oracleChallenge (fun z : R => (x.2.1 + α • x.2.2).1.eval z = 0) fun _ =>
  .done
```

## 3. Decision: bad events compile into `RBRSoundnessTree`

### 3.1 The question

The new layer has two ways to state a round-by-round soundness proof: a state function
(`StateFunction`, indexed by a cursor `Cursor.Spine` and a partial transcript
`PartialTranscriptAt`) and a tree (`RBRSoundnessTree`, which binds each move as an ordinary Lean
variable and compiles to a state function through `RBRSoundnessTree.toRbrSoundness`). Bad events
could be a separate theorem on `StateFunction`, as in the legacy layer, or a builder of
`RBRSoundnessTree`.

### 3.2 The decision

Bad events are data, `BadEventTree roles p`, with one constructor per kind of move:

```lean
inductive BadEventTree {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0) :
    FreeM P Unit → Type uA
  | done : BadEventTree roles (.pure ())
  | proverMove (hsender : owner roles a = .sender)
      (k : ∀ x : Move roles a, BadEventTree roles (next (roles.toFunB a x))) : …
  | challenge (hrec : owner roles a = .receiver) (bad : Move roles a → Prop)
      (k : ∀ ch : Move roles a, BadEventTree roles (next (roles.toFunB a ch))) : …
```

Two predicates read a tree:

* `BadEventTree.Occurs E tr`: some challenge of the full transcript `tr` satisfies its bad event.
* `BadEventTree.Bounded E draw ε`: at the root challenge, `Pr[bad ch] ≤ ε root`, and the subtree
  after every challenge `ch` that is not bad is bounded. Since `Bounded` recurses only through
  challenges that are not bad, each bound may assume that no earlier challenge was bad.

`RBRSoundnessTree.ofBadEvents` builds the `RBRSoundnessTree` whose state at a node is "the root
state holds, or a bad event has happened": a prover move keeps the state, and a challenge `ch` takes
the state `s` to `s ∨ bad ch`. Every theorem goes through it and then through
`RBRSoundnessTree.toRbrSoundness`:

* `rbrSoundness_of_badEvents` (any `roles`), `Verifier.rbrSoundness_of_badEvents`,
  `OracleVerifier.rbrSoundness_of_badEvents`;
* `Verifier.soundness_of_badEvents`, `OracleVerifier.soundness_of_badEvents`, through
  `Verifier.soundness_of_rbrSoundness` and `OracleVerifier.soundness_of_rbrSoundness`;
* `Choreo.verifier_rbrSoundness_of_badEvents`, `Choreo.verifier_soundness_of_badEvents`,
  `Choreo.oracleVerifier_rbrSoundness_of_badEvents`,
  `Choreo.oracleVerifier_soundness_of_badEvents`, with the terminal lemma stated through
  `Choreo.eval`.

The oracle form of the main theorem is

```lean
theorem OracleVerifier.rbrSoundness_of_badEvents {protocol : OracleProtocol}
    {StmtIn StmtOut : Type} {In Out : OracleBundle}
    (V : OracleVerifier protocol StmtIn StmtOut In Out)
    (inputLanguage : Set (StmtIn × In.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut Out))
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞)
    (bad : StmtIn × In.Data → BadEventTree oracleRoles protocol)
    (hbound : ∀ x ∉ inputLanguage, (bad x).Bounded draw ε)
    (hterminal : ∀ x ∉ inputLanguage, ∀ tr,
      V.validAcceptance x tr outputLanguage → (bad x).Occurs tr) :
    V.rbrSoundness inputLanguage outputLanguage draw ε
```

### 3.3 Why

1. **One route to `rbrSoundness`.** `RBRSoundnessTree.toRbrSoundness` stays the only place where a
   certificate becomes a state function. A bad-event theorem on `StateFunction` would add a second
   compilation with its own cursor induction, and the two would have to be kept in step.
2. **Bounds over the transcript prefix.** A bad event at a challenge is a predicate on the
   challenge with the earlier moves in scope as bound variables. A bound that holds for every
   prefix is then a `∀` over those variables. FRI's fold bound has this form. A conditional bound, such
   as FRI's query bound, uses the hypothesis that the earlier challenges were not bad, which
   `Bounded` supplies. On `StateFunction`, the event would instead be a function of a cursor and a
   `PartialTranscriptAt`, and "no earlier bad event" a recursion over that partial transcript.
3. **Events separate from bounds.** A `BadEventTree` is data, and `Bounded` and `Occurs` are
   statements about it. A proof of a script states the events once, then proves the bounds and the
   terminal lemma as separate lemmas, as the test does (`foldZeroBad_bounded`,
   `foldZeroBad_occurs`). The same tree can later serve other notions that charge errors to bad
   events (section 7).
4. **Same shape as the script.** The constructors of `BadEventTree` follow the moves of the
   protocol. The tree of a script therefore repeats its `prover sends` and `verifier sends
   challenge` lines, with `oracle`, `message` and `oracleChallenge` in place of the words.

### 3.4 Ordinary soundness

The union bound is `Verifier.soundness_of_rbrSoundness` and `OracleVerifier.soundness_of_rbrSoundness`
(`ArkLib/Interactive/Security/Implications/RoundByRound.lean`). The bad-event corollaries add no
second union bound. Their error is `⨆ path, ∑ c ∈ challengeNodesOn roles protocol path, ε c`, the
largest sum of the errors on one shape path. For a protocol whose shape does not depend on prover
messages, every path meets every challenge, and `sum_challengeNodesOn_receiver` and
`sum_challengeNodesOn_sender` compute the sum; the test shows that `foldZeroTest` has error
`(1 + d) / |R|`.

## 4. FRI

The FRI port needs `k` fold challenges and one query challenge. Its bad-event tree has one
`oracleChallenge` per fold, with the event "folding a function far from the code gives a function
close to it" and the bound `foldingError i`, which holds for every prefix. The query challenge
draws the vector of `l` query points, with the event "every query misses the disagreement set" and
the bound `(1 - min θ δ)^l`. This bound holds when no fold was bad, which `Bounded` provides. The
terminal lemma says that if every consistency check passes and no fold was bad, the queries missed
every disagreement. The fold rounds are a recursive protocol; the tree is defined by the same
recursion, as `buildIndexedRBR` in `ArkLibTest/Interactive/Security/RoundByRoundTree.lean` builds a
tree for indexed Sum-check.

## 5. Completeness along the same lines

Completeness of a script is a statement about honest runs. `Choreo.oracleReduction_completeness_of_jointRun`
(`ArkLib/Interactive/Choreo/Projection.lean`) proves perfect completeness from a statement about
every outcome of the honest joint run `jointRun`. A proof of that statement follows the script:
each `verifier checks` line gives one obligation, that the check holds on the honest messages, and
the `output` line gives one obligation, that the output lies in the output relation. Existing
proofs discharge these obligations by hand, as `round_completeness` in
`ArkLib/ProofSystem/Sumcheck/Relative.lean` does. A theorem that states them as one hypothesis per
check is intended (section 7).

## 6. Sequential composition

A script composed of stages is a `StageChain` (D13, section 5). Round-by-round soundness composes
per stage: `rbrSoundness_append` and `StageChain.RbrSoundnessStages` take one round-by-round
soundness proof per stage, and each stage's proof may come from its own bad-event tree through the
theorems of section 3. A bad-event tree for an appended protocol, built from the trees of the
stages, is intended, not existing; with `StageChain.Composed.append` (also intended, D15
section 9, item 2) it would let a script that calls Sum-check as a sub-protocol state its bad events
stage by stage.

## 7. What exists, what this branch adds, what is intended

| Part | State |
|---|---|
| `RBRSoundnessTree`, `RBRSoundnessTree.toRbrSoundness` | Exists (D13) |
| `Verifier.soundness_of_rbrSoundness`, `OracleVerifier.soundness_of_rbrSoundness` | Exist |
| `Choreo.oracleVerifier_validAcceptance_iff`, `Choreo.verifier_validAcceptance_iff` | Exist |
| `Choreo.oracleReduction_completeness_of_jointRun` | Exists |
| `rbrSoundness_append`, `StageChain.RbrSoundnessStages` | Exist |
| `BadEventTree`, `Occurs`, `Bounded`, `RBRSoundnessTree.ofBadEvents` | Added by this branch |
| `rbrSoundness_of_badEvents` and its plain, oracle and `Choreo` forms | Added by this branch |
| `Verifier.soundness_of_badEvents`, `OracleVerifier.soundness_of_badEvents` and their `Choreo` forms | Added by this branch |
| Tactics that walk a script and leave one obligation per challenge line and one terminal lemma | Intended, not existing |
| A completeness theorem with one hypothesis per `verifier checks` line | Intended, not existing |
| Bad-event trees for `RBRKnowledgeTree` (round-by-round knowledge soundness) | Intended, not existing |
| `BadEventTree.append` for appended protocols and `StageChain` | Intended, not existing |
| A bound on the probability of any terminal event that implies a bad event, as the legacy `prob_terminal_event_le_of_badEvents` gives | Intended, not existing |

The intended parts, in more detail:

1. **Tactics.** A tactic `bad_events` would take a script and a list of events, one per challenge
   line, and leave the goals `Pr[bad r] ≤ ε` (one per challenge line, with the earlier moves and
   "no earlier bad event" in context) and the terminal lemma, with `Choreo.eval` unfolded to the
   script's checks. The obligations are those of `BadEventTree.Bounded` and `Occurs`: the tactic
   would only build the tree and split the conjunctions of `Bounded`.
2. **Round-by-round knowledge soundness.** `RBRKnowledgeTree` (`RoundByRound/KnowledgeTree.lean`)
   asks at each challenge that a bad step be unlikely (`hbound`). The same scheme applies: the
   state is "the extracted witness is valid, or a bad event has happened", the challenge
   obligation is a bound on the bad event, and the leaf obligation says that a valid output with no
   bad event extracts a valid witness. A builder `RBRKnowledgeTree.ofBadEvents` with the same
   events would keep `RBRKnowledgeCert` the one route to `rbrKnowledgeSoundnessOfNodes`.
3. **Composition.** `BadEventTree.append` along `FreeM.append` would join the trees of two stages,
   with `Bounded` and `Occurs` splitting over the two parts.
4. **Terminal events.** The legacy union bound bounds every terminal event that implies a bad
   event, including events that read the prover's output. The new layer bounds valid acceptance
   (soundness). A bound for any terminal event would follow `prEvent_runPrefixChallenges_soundness`
   (`Implications/RoundByRound.lean`).

## 8. Alternatives considered

1. **A theorem on `StateFunction`.** Define the state at a cursor as "some challenge of the
   partial transcript was bad" and prove the three obligations of `StateFunction` by cursor
   induction, as the legacy `stateFunctionOfBadEvents` does over `Fin`-indexed transcripts. This
   gives a second route to `rbrSoundness`, and events and bounds would be stated over cursors and
   partial transcripts, which a script's author does not write. Rejected.
2. **Smart constructors on `RBRSoundnessTree` only.** A constructor `RBRSoundnessTree.badChallenge`
   with the next state `curState ∨ bad ch` and the bound obligation `Pr[bad ch] ≤ ε` would give
   the same proofs without a new type. The events would then exist only inside a proof term, and a
   theorem could not take the events, the bounds and the terminal lemma as separate hypotheses, as
   the legacy `rbrSoundness_of_badEvents` does. Rejected in favour of `BadEventTree` and
   `ofBadEvents`, which keep the tree as the one route and still name the events.
3. **Bad events with the bound inside the tree.** An inductive whose challenge constructor carries
   both the event and its bound would merge `BadEventTree` and `Bounded`. The tree would then
   depend on `draw` and `ε`, and could not be stated once and reused for several draws or for
   knowledge soundness. Rejected.

## 9. Open points

1. **Names.** `BadEventTree.Occurs` and `BadEventTree.Bounded` follow the Mathlib rule for
   predicates (`UpperCamelCase`), as `ReceiverPrefix.Flips` and `OracleVerifier.Agrees` do. Older
   predicates in the layer (`validAcceptance`, `rbrSoundness`, `RBRSoundnessTree.stateAt`) use
   `lowerCamelCase`.
2. **Tree constructors.** `BadEventTree` repeats the plain and oracle constructors of
   `RBRSoundnessTree` (`plainMessage`, `plainChallenge`, `message`, `oracle`, `oracleChallenge`).
   A shared way to state constructors for `PlainPoly` and `OraclePoly` across the trees would
   remove the repetition.
