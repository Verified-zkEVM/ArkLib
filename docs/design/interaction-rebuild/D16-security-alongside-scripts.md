# D16. Security alongside scripts: bad events at challenge lines

**Status:** Proposed: awaiting maintainer approval.
**Implemented by:** `ArkLib.Interactive.Security.RoundByRound.BadEvents` (bad-event
round-by-round soundness) and `ArkLib.Interactive.Security.Implications.BadEvents` (ordinary
soundness and the `Choreo` corollaries), with the composition lemmas of
`ArkLib.Interactive.Security.Composition.BadEvents` added by the FRI soundness proof (D17,
section 7). Section 7 lists intended work (not existing).
**Scope:** How a security proof of a `Choreo` script (D13), written in the `protocol` notation
(D15), follows the script line by line. The new modules are
`ArkLib/Interactive/Security/RoundByRound/BadEvents.lean` and
`ArkLib/Interactive/Security/Implications/BadEvents.lean`. The tests are in
`ArkLibTest/Interactive/Security/BadEvents.lean`.

## 1. Goal

A protocol written in the notation should come with a security proof whose structure mirrors the
script: a reader who checks one line of the script finds the obligation that line creates. Each
challenge line creates one bound, and the checks and the output together create one terminal
implication. The obligations are local in this sense only. The bound at a challenge may read the
earlier moves and assume that no earlier challenge was bad, and the terminal implication combines
all the checks of the script. Paper proofs of round-by-round soundness for FRI, Sum-check and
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
supremum over shape paths of the sum of the errors of the challenge nodes on the path. The
supremum need not be attained: a protocol can let the prover send a number `n : ℕ` and then draw
one challenge with error `n / (n + 1)`, so the supremum is `1` and no path reaches it.

A challenge node records the public messages before it. Two paths can therefore meet the same
sequence of challenges at different nodes, and `ε` may give those nodes different errors. If there
is at least one path and the sum is the same total on every path, the supremum equals that total. A
sufficient condition is that every path meets the same sequence of challenges and `ε` gives the
`i`-th challenge the same error `e i` on every path. The error is then `∑ i, e i`, and
`sum_challengeNodesOn_receiver` and `sum_challengeNodesOn_sender` compute it path by path. The test
shows this for `foldZeroTest`, whose error is `(1 + d) / |R|`.

## 4. FRI

This section maps the legacy FRI proof (`ArkLib/ProofSystem/Fri/Spec/`) onto `BadEventTree`. The
native proof exists: `Fri.Choreo.chain_rbrSoundness` and `Fri.Choreo.chain_soundness` in
`ArkLib/ProofSystem/Fri/Choreo/Soundness.lean` follow this mapping, and
[D17, section 7](D17-fri.md#7-soundness) describes them. The legacy files are cited for the
argument only. The native modules do not import them, and no result transfers from them.

**Schedule.** For `s : Fin (k + 1) → ℕ+`, legacy FRI (`pSpec` in
`ArkLib/ProofSystem/Fri/Spec/General.lean`) has `k + 1` fold challenges, indexed by `i : Fin (k +
1)`. The first `k` are ordinary folds (`pSpecFold`), each followed by a committed word. The last is
the final fold (`FinalFoldPhase.pSpec`), followed by the final polynomial. One more challenge then
draws the vector of `l` query points (`QueryRound.pSpec`). Each fold challenge is uniform over the
field, and the query vector is uniform over `Fin l → (ω.subdomain 0).toFinset`, with independent
coordinates. The bounds below use these laws, while `BadEventTree.Bounded` accepts any draws, so the
port must fix them in its sampler. The bad-event tree has one `oracleChallenge` for each of the `k +
1` folds and one for the query vector. The folds are a recursive protocol, and the tree is defined
by the same recursion, as `buildIndexedRBR` in
`ArkLibTest/Interactive/Security/RoundByRoundTree.lean` builds a tree for indexed Sum-check.

**Fold events.** The event at fold `i` is `foldingBad`
(`ArkLib/ProofSystem/Fri/Spec/RoundSoundness.lean`). It applies `FoldingAgreementFailure`
(`ArkLib/ProofSystem/Fri/FoldingSoundness.lean`) to the word `f` read at fold `i`, the fold exponent
`s i` (the fold groups `2 ^ (s i).val` positions) and the degree bound `foldingDegree s d i.succ`.
The word is the input word at `i = 0` and the word committed before the challenge otherwise. A
challenge `α` is bad when there is a set `T` of positions of the folded domain such that

* `T` contains at least a `1 - θ` fraction of the folded domain,
* the word folded with `α`, restricted to `T`, agrees with a codeword of the folded code, and
* no codeword of the unfolded code (degree bound `2 ^ (s i) * foldingDegree s d i.succ`) agrees
  with `f` at every position that folds into `T`.

The folded word thus agrees with the folded code on `T`, but this agreement does not lift to the
positions of `f` above `T`. The bound is `foldingError i`, the MCA error of the powers generator
(`foldingBad_prob_le`). It holds on every prefix, so it does not use the hypothesis of `Bounded`.

**Query event.** The event at the query vector is `queryBad`
(`ArkLib/ProofSystem/Fri/Spec/BadEvents.lean`): the final polynomial has degree less than `d`,
**and** every queried consistency check passes. It reads the committed words, the fold challenges
and the final polynomial of the prefix. Its bound is `ENNReal.ofReal (1 - min θ δ) ^ l`
(`queryBad_prob_le`) under two hypotheses: the input word lies at relative distance at least `δ`
from the initial code, which holds on an input outside the language, and no fold on the prefix was
bad, which `Bounded` provides. The proof splits on the degree check. If the degree is less than
`d`, the bound is the query estimate `QueryRound.verifyQueries_soundness`, whose premises are the
degree bound, the safe history that the clean prefix gives (`safeHistory_queryHistory`) and the
distance of the input word. Otherwise the event is empty. A port must keep the degree check inside the event, since the query estimate
needs it as a premise.

**Terminal implication.** The verifier accepts exactly when the degree check and every query check
pass (`reduction_run` in `ArkLib/ProofSystem/Fri/Spec/VerifierExecution.lean`). An accepting
transcript therefore satisfies `queryBad` directly from the terminal checks. The terminal
implication uses neither the fold events nor the hypothesis that no fold was bad. With the output
language `Set.univ`, this is the whole terminal obligation.

**Error.** Every path meets each fold and the query vector once. With errors that depend only on the
round (which fold, or the query vector), every path sums to
`∑ i, foldingError i + ENNReal.ofReal (1 - min θ δ) ^ l`, the legacy `soundnessError`. This holds
also if the port sends the final polynomial as a public message, which gives the query challenge
one node for each final polynomial. `iSup_sum_challengeNodesOn_le_rank_sum` gives the upper bound
on the supremum. The native proof bounds it stage by stage instead, with
`StageChain.Composed.iSup_sum_ofFinThenError_le` (section 6).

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
theorems of section 3.

A single bad-event tree can also cover the whole chain.
`ArkLib/Interactive/Security/Composition/BadEvents.lean` builds it from the trees of the stages:

- `BadEventTree.append` joins a tree of the first protocol with a family of trees of the second,
  along `FreeM.append`. `occurs_append` splits `Occurs` over the two parts of the transcript, and
  `bounded_append` composes `Bounded` with the per-challenge errors combined by `combineDraw`.
- `BadEventTree.ofFinThen` follows `StageChain.Composed.ofFinThen`, a chain of uniform stages
  followed by a tail, with a step function that computes each stage boundary. `bounded_cons` and
  `bounded_ofFinThen` compose `Bounded` along it.
- `OracleVerifier.validAcceptance_append_transcript` splits an accepting transcript of an appended
  verifier into an accepting first part, with output `mid`, and an accepting second part started
  from `mid`. `occurs_cons_of_validAcceptance` uses it for a `cons`: if every such pair of
  accepting parts makes the first tree occur on the first part or the second tree occur on the
  second part, the appended tree occurs on every accepting transcript.
- `occurs_ofFinThen_of_validAcceptance` proves the terminal hypothesis of an `ofFinThen` chain from
  two facts: each accepting stage outputs the boundary state that the tree's step function
  computes (per-stage output agreement), and every accepting transcript of the tail makes an event
  of the tail's tree occur. Only the tail has to force an event.
- `StageChain.Composed.ofFinThenError` combines per-stage errors, and
  `sum_ofFinThenError_le` and `iSup_sum_ofFinThenError_le` bound the sum along every path by the
  sum of the per-stage bounds.

FRI (D17, section 7) uses these lemmas.

`StageChain.Composed.append` (D15 section 9, item 1) runs one composed chain after another. It is
`cons` with the composed verifier of the first chain as its only first stage, by definition. The
`cons` lemmas therefore apply to it directly: `BadEventTree.append` builds its tree,
`bounded_cons` composes the bounds of the two chains' trees, `occurs_cons_of_validAcceptance`
splits its terminal hypothesis, and `sum_challengeNodesOn_combineDraw` splits the errors along a
path. The `run` line of the notation calls a sub-protocol, such as Sum-check inside Spartan, through
`Choreo.bind` rather than a stage chain (D15 section 4). Theorems that connect such a script to the
stage chain of its parts are intended, not existing (D15 section 9, item 1). So is a convenience
API that states these lemmas in terms of `append` itself.

## 7. What exists, what D16 adds, what is intended

| Part | State |
|---|---|
| `RBRSoundnessTree`, `RBRSoundnessTree.toRbrSoundness` | Exists (D13) |
| `Verifier.soundness_of_rbrSoundness`, `OracleVerifier.soundness_of_rbrSoundness` | Exist |
| `Choreo.oracleVerifier_validAcceptance_iff`, `Choreo.verifier_validAcceptance_iff` | Exist |
| `Choreo.oracleReduction_completeness_of_jointRun` | Exists |
| `rbrSoundness_append`, `StageChain.RbrSoundnessStages` | Exist |
| `BadEventTree`, `Occurs`, `Bounded`, `RBRSoundnessTree.ofBadEvents` | Added in `ArkLib.Interactive.Security.RoundByRound.BadEvents` |
| `rbrSoundness_of_badEvents` and its plain and oracle forms | Added in `ArkLib.Interactive.Security.RoundByRound.BadEvents` |
| `Choreo.verifier_rbrSoundness_of_badEvents`, `Choreo.oracleVerifier_rbrSoundness_of_badEvents` | Added in `ArkLib.Interactive.Security.Implications.BadEvents` |
| `Verifier.soundness_of_badEvents`, `OracleVerifier.soundness_of_badEvents` and their `Choreo` forms | Added in `ArkLib.Interactive.Security.Implications.BadEvents` |
| Tactics that walk a script and leave one obligation per challenge line and one terminal lemma | Intended, not existing |
| A completeness theorem with one hypothesis per `verifier checks` line | Intended, not existing |
| Bad-event trees for `RBRKnowledgeTree` (round-by-round knowledge soundness) | Intended, not existing |
| `BadEventTree.append`, `BadEventTree.ofFinThen` and their `Occurs`, `Bounded` and error lemmas for appended protocols and `StageChain.Composed.ofFinThen` | Added in `ArkLib.Interactive.Security.Composition.BadEvents` (with D17) |
| Bad-event trees, bounds and terminal splitting for `StageChain.Composed.append`, through the `cons` lemmas above (section 6) | Exist |
| Script-level sub-protocol calls, and a convenience API that states the bad-event lemmas for `StageChain.Composed.append` itself | Intended, not existing |
| A bound on the probability of any terminal event that implies a bad event, as the legacy `prob_terminal_event_le_of_badEvents` gives | Intended, not existing |

The intended parts, in more detail:

1. **Tactics.** A tactic `bad_events` would take a script and a list of events, one per challenge
   line, and leave the goals `Pr[bad r] ≤ ε` (one per challenge line, with the earlier moves and
   "no earlier bad event" in context) and the terminal lemma, with `Choreo.eval` unfolded to the
   script's checks. The obligations are those of `BadEventTree.Bounded` and `Occurs`: the tactic
   would only build the tree and split the conjunctions of `Bounded`.
2. **Round-by-round knowledge soundness (intended, not existing).** `RBRKnowledgeTree`
   (`RoundByRound/KnowledgeTree.lean`) carries a witness backward through the protocol, and the
   state at a node is "the witness is good, or a bad event has happened". A builder
   `RBRKnowledgeTree.ofBadEvents` with the same events would keep `RBRKnowledgeCert` the one route
   to `rbrKnowledgeSoundnessOfNodes`. Bounded events and a leaf lemma are not enough to build the
   certificate. The builder would take these obligations:
   * **Prover moves.** A backward witness map `extract x` at each prover move `x`, and a proof that
     it maps every good witness after the move to a good witness before it (`hmove`). Prover moves
     carry no bad event, so this is a statement about the witnesses alone.
   * **Challenges.** The bound `hbound` of a challenge node is on the event that *some* good witness
     after the challenge maps, under `extract ch`, to a witness before it that is not good. A
     bound on `bad ch` discharges this only with a coverage lemma: on a prefix on which no earlier
     challenge was bad, every such failure implies `bad ch`. The bound on `bad ch` then gives
     `hbound` by monotonicity.
   * **Leaf.** A leaf map from the output witness, and a proof that a valid output witness on a
     transcript with no bad event maps to a good leaf witness (`hfull`).
   * **Root.** A root extraction `extractRoot` and its validity `extractRoot_valid`: every good root
     witness extracts to an input witness in the input relation. `RBRKnowledgeCert.ofTree` gives
     this when the root witness type is the input witness type and the root predicate is the
     input relation.
3. **Composition.** `BadEventTree.append` along `FreeM.append` exists, and the `cons` lemmas apply
   to `StageChain.Composed.append` (section 6). A script-level line for a sub-protocol call, and
   lemmas stated for `append` itself, are intended, not existing.
4. **Terminal events.** The legacy union bound `Verifier.prob_terminal_event_le_of_badEvents`
   bounds every terminal event `E : pSpec.FullTranscript → Prop` that implies a bad event. Its
   experiment runs the prover, including the prover's output computation, but `E` reads only the
   full transcript (`E x.1.1`). The new layer bounds valid acceptance (soundness). A bound for any
   terminal event, possibly one that also reads the prover's output, would extend the legacy
   interface. It would follow `prEvent_runPrefixChallenges_soundness`
   (`Implications/RoundByRound.lean`), whose final continuation `k tr out` is explicit and receives
   both the transcript and the prover's output.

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
