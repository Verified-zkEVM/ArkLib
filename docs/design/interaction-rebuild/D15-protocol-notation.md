# D15. Step names and the protocol notation for `Choreo` scripts

**Status:** Proposed: awaiting maintainer approval.
**Implemented by:** PR #1732 (step names) and PR #1733 (notation).
**Scope:** The names of the steps of `Choreo` (`ArkLib/Interactive/Choreo/Basic.lean`) and of
`VerifierComp` (`ArkLib/Interactive/Choreo/Context.lean`), and the `protocol` notation
(`ArkLib/Interactive/Choreo/Notation.lean`), which writes a `Choreo` script one step per line.
The tests are in `ArkLibTest/Interactive/Choreo/Notation.lean` and
`ArkLibTest/Interactive/Choreo/NotationProver.lean`. The library writes
`Sumcheck.Summand.round` (`ArkLib/ProofSystem/Sumcheck/Round.lean`,
[D14](D14-sumcheck-summands.md)) in the notation. Section 9 lists intended work (not existing).

## 1. Goal

A reader who knows interactive proofs should be able to read a protocol in ArkLib as they read one
in a paper, and check that the formal object is the protocol they have in mind. A paper describes
one round of Sum-check whose claim is a sum over an evaluation domain `D` like this:

```text
Input: claim t, point xs; oracle f.
1. P → V (oracle): g := roundFn(f, xs).
2. V → P: r ∈ R.
3. V queries g at D_0, …, D_{d-1}, checks Σ_i g(D_i) = t, and queries g at r.
Output: claim g(r), point xs ++ [r]; oracle f.
```

The notation writes the same round as

```lean
protocol
  input (t, xs), oracles f
  prover sends oracle g : C.U using C.toInterface := roundFn f xs
  verifier sends challenge r : R
  verifier queries a i := g (D i) for i < d
  verifier checks "sum" : ∑ i, a i = t
  verifier queries b := g r
  output (b, xs ++ [r]), oracles f
```

The script is a function of the input statement `(t, xs)`. Applied to a statement, it gives a term
of type `Choreo`, and every theorem about the round is a theorem about that term.

## 2. Requirements

1. **One semantics.** `Choreo.eval`, the projections (`Choreo.verifier`, `Choreo.oracleVerifier`,
   `Choreo.prover`, `Choreo.oracleProver`) and the security definitions give a protocol its
   meaning. The notation adds none.
2. **The verifier cannot read prover data.** This holds because of the types of the steps, not
   because the macro is written carefully.
3. **A short, checkable translation.** The notation expands line by line, and one table
   (section 4) documents the expansion.
4. **Paper words.** Each line reads like a line of a paper protocol, and each word matches what
   the semantics does.

## 3. The steps of a script

A `Choreo` script is a tree of steps. Each step says which party computes what and what the rest
of the script may depend on. Six of the steps are the constructors of `Choreo`. The step
`check name ok k` is derived: it is `verifierRun (VerifierComp.check name ok) fun _ => k`, since a
check is a verifier program that makes no query and returns no result.

| Step | What happens |
|---|---|
| `send X msg k` | The prover computes the public message `x : X` and its next private state with `msg`, from its private state and the data of the oracles in scope. The rest `k x` may depend on `x`. |
| `sendOracle X I msg k` | The prover sends `x : X` as an oracle (oracle mode only). The verifier accesses `x` only through queries of the interface `I`. The rest `k h` receives a handle `h` to the new oracle. |
| `challenge C k` | The verifier sends a public challenge `ch : C`. The rest `k ch` may depend on it. The distribution of `ch` comes from the challenge implementation of the security statement, not from the script. |
| `proverUpdate step k` | The prover updates its private state. Nothing is sent. |
| `check name ok k` | The verifier checks the Boolean `ok` under the label `name`. The verifier rejects if any check of the script fails. This step is derived, not a constructor: `Choreo.check` is defined as `verifierRun (VerifierComp.check name ok) fun _ => k`. |
| `verifierRun prog k` | The verifier runs `prog`, which may query oracles and make checks, and binds its result for the rest `k` of the script. The prover's projection computes the same result from the oracle data. The notation uses this step for queries before the last move (section 4). |
| `finish outputOracles decision` | The verifier's last step: `decision` computes the output statement and may query oracles and make checks, and `outputOracles` maps the oracles in scope to the output oracles. |

A verifier computation (`VerifierComp c α`) has three constructors: `pure`, `queryThen` and
`checkThen`. Programs are written with the helpers `query h q` and `check name ok`, which build a
`queryThen` or `checkThen` node followed by `pure`, with `do` notation and
`VerifierComp.ofFn n f`, which runs `f 0, …, f (n - 1)` in this order and collects the results.
Its interpreters treat a failed check differently: `eval` records it and continues, `run` rejects
without making any later query, and `value` ignores it. The constructor `queryThen h q k` takes a
handle `h : OracleHandle c o` at the program's own scope `c`. The helper `query h q` accepts a
handle at the current scope or an earlier scope `c₀` and moves it to `c` with `OracleMap.weaken`, through the
instance `PrefixOf c₀ c`.

## 4. The notation

`protocol`, followed by indented lines from an `input` line to an `output` line or a `run` line,
is a script.
`OracleScript StmtIn In StmtOut Out p` and `PlainScript StmtIn StmtOut p` give its type. The
indices are in the order a paper states a reduction: input statement, input oracles, output
statement, output oracles, protocol. The types of the prover's private state at the start and at
the end are optional trailing arguments, `Unit` by default.

In the table, `k` is the expansion of the remaining lines, `w` is the prover's private state (the
witness) and `data` is the data of the oracles in scope.

| Line | Expands to |
|---|---|
| `input pat, oracles F, witness w` | `fun pat => withInputOracles fun F => k` |
| `input pat, oracles F : B, witness w : W` | `fun pat => withInputOracles (In := B) (P := W) fun F => k` |
| `prover sends oracle g : X using I := e, witness w'` | `Choreo.sendOracle X I (fun w data => pure (e, w')) fun g => k` |
| `prover sends a : X := e, witness w'` | `Choreo.send X (P' := fun _ => _) (fun w data => pure ⟨e, w'⟩) fun a => k` |
| `prover updates witness := e` | `Choreo.proverUpdate (fun w data => pure e) k` |
| `prover updates witness ← e` | `Choreo.proverUpdate (fun w data => e) k` |
| `prover runs pat ← e₀` (above a consuming line) | binds `e₀ : ProbComp _` into the consuming line below (see below) |
| `verifier sends challenge r : C` | `Choreo.challenge C fun r => k` |
| `verifier queries a := h q` | `Choreo.verifierRun (VerifierComp.query h q) fun a => k` |
| `verifier queries a i := h q for i < n` | `Choreo.verifierRun (VerifierComp.ofFn n fun (i : Fin n) => VerifierComp.query h q) fun a => k` |
| `verifier runs v := prog` | `Choreo.verifierRun prog fun v => k` |
| `verifier checks "name" : φ` | `Choreo.check "name" (decide φ) k` |
| `output e, oracles M, witness e'` | `Choreo.proverUpdate (fun w data => pure e') (Choreo.finish M.weaken (pure e))` |

One or more consecutive `prover runs patᵢ ← eᵢ` lines form a stack consumed by the line immediately
below it: a `prover sends`, `prover sends oracle` or `prover updates witness` line, or an `output`
line with a `witness` clause. The stack runs the computations in order inside that single step's
prover function. When the consuming line gives a pure result `r` (`⟨e, w'⟩`, `(e, w')`, the `e` of
`prover updates witness := e`, or the `w'` of `output ..., witness w'`), earlier runs bind with
`>>=` and the last maps with `<$>`:
`e₁ >>= fun pat₁ => … eₖ₋₁ >>= fun patₖ₋₁ => (fun patₖ => r) <$> eₖ`. For
`prover updates witness ← e`, every run binds with `>>=` and the chain ends in `e`. A
`prover updates witness` line sends nothing, may change the witness type, and keeps the witness
name for the lines below. See `ArkLib/Interactive/Choreo/Notation.lean` for the exact rules.

A *move* is a `prover sends`, `prover runs`, `prover updates witness`, `verifier sends challenge`,
`run` or `repeat` line. A `run` or `repeat` line counts as a move even when the script it runs
sends nothing. The final computation `decision` is the suffix of the block that ends in the
`output` line and contains no move. A bare `output e, oracles M, witness e'` line creates no move
boundary of its own: queries and checks after the previous move stay inside `decision`, and the
`witness e'` clause wraps `Choreo.finish` in `Choreo.proverUpdate`. By contrast, a
`prover updates witness` line or a `prover runs` stack immediately above `output` is a move, so
earlier queries and checks become `Choreo.verifierRun` and `Choreo.check` steps outside `decision`.
In the final suffix, a query or check line becomes a step of `decision`, and the steps end in
`pure e`:

- a query line becomes `VerifierComp.query h q >>= fun a => …`;
- a query line over `i < n` becomes the same with `VerifierComp.ofFn`;
- a `verifier runs` line becomes `prog >>= fun v => …`;
- a check line becomes `VerifierComp.check "name" (decide φ) >>= fun _ => …`.

A `verifier runs` line runs a verifier computation `prog : VerifierComp …` that the script's author
defines outside the script. An example is the FRI query phase, which checks every fold along the
path of each query (D17). `prog` is a verifier line: it sees the oracles in scope as handles
only. Its result is public, and its checks become checks of the script, in the order `prog` makes
them.

Queries before the last move, including those of a `verifier runs` program, are replayed each
time a query reaches an output oracle. The output oracle map (`Choreo.Public.outputMap`) needs
their answers to follow the script to `finish`, and it reruns the queries of each `verifierRun` to
get them. It skips `decision` and with it the queries after the last move. Scripts should
therefore put queries after the last move when they can. A block whose last line is a `run` line
has no `decision` of its own. Therefore the queries of the block before that line are replayed,
even if the script it runs sends nothing. The same holds for queries before a
`prover updates witness` line (even an identity update `prover updates witness := w`) or before a
`prover runs` stack immediately above `output`: both create a move boundary and move earlier
queries out of `Choreo.finish` into `Choreo.verifierRun`. By contrast, a bare
`output ..., oracles f, witness w` creates no move boundary. For example, take a block that
queries its input oracle at `1` and passes the oracle on. If it ends in a bare `output` (with or
without `, witness w`), a later query at `3` to its output oracle reads `[3]`. If a
`prover updates witness` line, a `prover runs` stack above `output`, or a `run` line of a script
with no messages follows the query at `1`, the same query at `3` reads `[1, 3]`.

### Running other scripts

Two lines run other scripts inside a block (`ArkLib/Interactive/Choreo/Repeat.lean`). In the
table, `x` is the current statement. It is a fresh name that the macro binds to the input:
`fun pat => let x := pat; …` if the input pattern is a name, and `fun x => match x with | pat => …`
otherwise. A public line between the input and the `run` or `repeat` line may therefore reuse the
name of the input, as in `verifier sends challenge x : ℕ` after `input x`. The script still runs
on the input. `k` is the expansion of the lines after the `run` line, and `tail` that of the
lines after the loop.

| `run` or `repeat` line | Expands to |
|---|---|
| `run e` (last line) | `e x` |
| `run pat, oracles G, witness w ← e` | `Choreo.bind (e x) (fun pat => withInputOracles fun G => k)` |
| `run pat, oracles G : B, witness w : W ← e` | `Choreo.bind (e x) (fun pat => withInputOracles (In := B) (P := W) fun G => k)` |
| `run … ← e using M` | the same, with `Choreo.mapBundle (e x) (OracleMap.weaken M)` for `e x` |
| `repeat i < n from x₀, statement T, oracles B, witness W, protocol p` with a body | `Choreo.repeatUp (T := fun (i : ℕ) => T) (B := fun (i : ℕ) => B) (W := fun (i : ℕ) => W) (p := fun (i : ℕ) => p) n (fun (i : Fin n) => body) tail x₀` |
| `repeat downward k < n from x₀, statement T, oracles B, witness W, protocol p` with a body | `Choreo.repeatDown (T := fun (k : ℕ) => T) (B := fun (k : ℕ) => B) (W := fun (k : ℕ) => W) (p := fun (k : ℕ) => p) n (fun (k : Fin n) => body) tail x₀` |

- `e` is any term that gives a script when it is applied to the statement, such as a script
  function `e'`, `fun x => e' (f x)`, or `(e').liftContext L`. The last one runs `e'` in the
  larger context of `L` (`ArkLib/Interactive/Choreo/Lift.lean`). To run `e'` on other oracles,
  write `run e' using M`. `Choreo.mapBundle` takes a script whose statement is already supplied.
  `e'.mapBundle M` therefore does not apply to a script function. The notation has no syntax for
  lenses or frames.
- `pat` names the statement that `e` outputs, `G` its output oracles and `w` the prover's state at
  its end. Without the part up to `←`, an `input` line right below the `run` line names them.
  Without that line either, the macro binds the statement to a fresh name.
- A `run` line after an oracle message of the block needs `using M`. Here `M` is an oracle map
  from the oracles in scope to the input oracles of `e`. A `run` line can need it even without an
  oracle message before it, when the input oracles of `e` differ from the oracles in scope.
- The body of a `repeat` line is a block that starts with an `input` line, or a single `run` line.
  An `input` line right below the body names the loop's output. The `statement` clause is
  required, and the clauses come in the order of the table. Without `from x₀`, the loop starts
  from `x`. Without `oracles`, `witness` or `protocol`, the family is `Function.const ℕ _`. In the
  families, `i` is a natural number, and in the body it has type `Fin n`.
- `repeat downward` is the loop that counts down. Protocols whose claims are indexed by what is
  left use it, such as Sum-check with the number of variables left. It runs round `k` for
  `k = n - 1, …, 0`. Round `k` takes a statement of type `T` with `k + 1` in place of `k`, and
  outputs one of type `T`. The loop starts from `x₀`, of type `T` with `n` in place of `k`. The
  tail starts from `T` with `0` in place of `k`. The oracles and the prover's state follow the
  same indices. `Choreo.repeatDown (n + 1)` is its first round, `body (Fin.last n)`, followed by
  `Choreo.repeatDown n` (`Choreo.repeatDown_succ`, by `rfl`), and every boundary type agrees by
  definition. The optional parts are those of `repeat`. The word `downward` comes right after
  `repeat`, since Lean would parse `n downward` after the bound as an application.
- After a `run` or `repeat` line, the oracles in scope are the output oracles of the script that
  the line runs. The prover's state is the state at the end of that script. The macro rejects a
  later use of the names the block gave its oracles and witness before the line. Public names stay
  in scope.

The FRI protocol `Fri.fri` (`ArkLib/ProofSystem/Fri/Protocol.lean`, D17) is one
block:

```lean
def fri : OracleScript (Fin 0 → F) (historySlot F 0).bundle (FinalStatement F k)
    (historySlot F k).bundle (friProtocolSpec F n k l) (CPolynomial F) (CPolynomial F) :=
  protocol
    input α, witness p
    repeat i < k from α, statement (Fin i → F), oracles (historySlot F i).bundle
      run foldRound s i
    run finalFold s d
    run queryRound ω s hs l
```

The `repeat` line runs the `k` fold rounds. Before round `i` the statement is the list of
challenges `Fin i → F` and the oracles are the history of `i + 1` words, both functions of the
counter. The last two lines are the loop's tail: the final fold, bound to the query round. The
input line names no oracles, since the first fold round reads them. `Fri.fri_eq_repeatUp`
states the expansion by `rfl`:

```lean
fri ω s hs d l = fun α =>
  Choreo.repeatUp (m := .oracle) (T := fun i => Fin i → F)
    (B := fun i => (historySlot F i).bundle) (W := fun _ => CPolynomial F)
    (p := fun _ => foldProtocolSpec F) k
    (fun i x => foldRound s i x)
    (fun x => (finalFold s d x).bind fun y => queryRound ω s hs l y) α
```

A `run` line as the last line of a block is the script itself, and the script's decision stays
the block's decision. A `run` line before other lines becomes `Choreo.bind`. `Choreo.bind` turns
the decision of its script into a `verifierRun` step, and the output oracle map replays the
queries of that step (see the paragraph above). A script whose decision makes queries, such as
FRI's query round, should therefore be the last `run` line of its block.
`ArkLibTest/ProofSystem/Fri/Protocol.lean` checks that one query to FRI's output oracles makes one
read.

The security of a block with `run` and `repeat` lines follows from that of the scripts it runs:

- `Choreo.PerfectlyComplete.bind`, `.bindPath`, `.repeatUp` and `.repeatDown`
  (`ArkLib/Interactive/Choreo/Completeness.lean`) compose perfect completeness, and
  `Choreo.PerfectlyComplete.completeness` turns it into `completeness … 0` of the oracle
  reduction.
- `Choreo.CompleteOutside.bind` and `Choreo.CompleteOutside.precompose`
  (`ArkLib/Interactive/Choreo/CompletenessError.lean`) compose completeness outside bad events at
  the challenges, and `Choreo.PerfectlyComplete.completeOutside` enters a perfectly complete script
  with no bad events. `Choreo.CompleteOutside.completeness` turns bounded bad events into
  completeness of the oracle reduction, with the supremum over paths of the summed node errors as
  the error.
- `Choreo.rbrSoundnessUsing_bind`, `Choreo.rbrSoundnessUsing_bindPath`, `Choreo.rbrSoundnessUsing_repeatUp` and
  `Choreo.rbrSoundnessUsing_repeatDown` (`ArkLib/Interactive/Choreo/Soundness.lean`) compose
  round-by-round soundness with per-round errors. `Choreo.nonAdaptiveSoundness_repeatUp` and
  `Choreo.nonAdaptiveSoundness_repeatDown` give soundness with the summed errors.
- `Choreo.rbrKnowledgeSoundnessUsing_bind`, `Choreo.rbrKnowledgeSoundnessUsing_bindPath`,
  `Choreo.rbrKnowledgeSoundnessUsing_repeatUp` and `Choreo.rbrKnowledgeSoundnessUsing_repeatDown`
  (`ArkLib/Interactive/Choreo/Knowledge.lean`) compose round-by-round knowledge soundness with
  per-round errors. `Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing` gives it from round-by-round
  soundness for witness `Unit`.
- `Choreo.srKnowledgeSoundness_of_rbrKnowledgeSoundness` and
  `Choreo.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness`
  (`ArkLib/Interactive/Choreo/FiatShamir.lean`) turn round-by-round knowledge soundness with the
  sampler `Choreo.uniformDraw p` into state-restoration and Fiat–Shamir knowledge soundness of the
  plain verifier `V.toPlain`, with error `(Q + k) * e`. The step between them,
  `Choreo.toPlain_rbrKnowledgeSoundness`, states round-by-round knowledge soundness of
  `V.toPlain` with the sampler `challengeQueryImpl plainRoles p.toPlain` and the error of the
  erased node at each plain challenge node. The corollaries need a decoder compatible with the
  oracle statement (`hrel`) and every keyed challenge query counted toward the budget
  (`hcounts`). The Fiat–Shamir game runs over `world.prod (.cached _)`, the product of the
  ambient world and the cache of the keyed challenge oracle. The ambient oracle spec of
  `V.toPlain` is empty, and `world` implements that empty spec. The plain theorem
  `Verifier.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness` already takes any ambient
  spec and world, and it applies to a verifier that queries an ambient hash oracle once that
  verifier has round-by-round knowledge soundness over its world. The transport from a Choreo
  statement to such a verifier, and a commitment compiler such as BCS, are intended, not
  existing.
  `ArkLibTest/Interactive/Choreo/FiatShamir.lean` follows a toy block from its `protocol`
  definition to a Fiat–Shamir knowledge statement, and applies the Fiat–Shamir corollary to two
  rounds of Sum-check with a positive error.
- `Choreo.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness`
  (`ArkLib/Interactive/Choreo/Extraction.lean`) turns round-by-round knowledge soundness with the
  sampler `Choreo.uniformDraw p` into non-adaptive straight-line knowledge soundness of the oracle
  verifier, with every challenge drawn by `uniformDraw p` and error `k • e`. It applies
  `OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing_uniform`
  (`ArkLib/Interactive/Security/Implications/KnowledgeSoundness.lean`), whose extractor
  `KnowledgeStateFunction.oracleStraightLineExtractor` runs the backward maps of the knowledge
  state function along the transcript. It needs a decoder condition `hrel` like that of the
  corollaries above, restricted to the witnesses that the output decoder reads from the prover's
  output. It needs no plain verifier or sampler transport.
  `ArkLibTest/Interactive/Choreo/Extraction.lean` applies it to the toy block and to two rounds of
  Sum-check, with error `2 / 17`. It also runs the extractor of the first step of the toy block on
  concrete transcripts over `ZMod 17`.
- `Choreo.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness` is the measured form.
  It starts from a named `MeasuredKnowledgeStateFunction`, whose backward maps carry budgeted
  stage programs, and a budgeted program for `decode`. It gives the same error for the extractor
  `M.oracleStraightLineExtractor decode`. It also proves that the extractor returns the run of
  `M.straightLineProgram decodeProgram stmt tr`, and it bounds the operation counts of that
  program by the decoding budget plus the stage bounds along the transcript. The test above gives
  the first step stage programs that count `read` and `decode` instructions. It runs
  `straightLineProgram` when decoding succeeds and when a charged decoder fails, and it
  instantiates the measured theorem with error `0`.
- A measured form of the Choreo state-restoration theorem is intended, not existing. It needs a
  named plain image of the supplied oracle state function, with its local bound, and a lemma that
  transports `extractAlong` from that image to the oracle function at `p.ofPlainTranscript tr`.
  `OracleProtocolSpec.rbrKnowledgeSoundnessPrefixDraw_toPlain_iff` builds the image only inside an existential
  proof, from the private helpers `stepOfPlain` and `leafOfPlain`. The cost proof can run the
  original oracle stage programs at `p.ofPlainTranscript tr`. The world and sampler facts are
  public already (`OracleVerifier.toPlain_validAcceptance_iff_ofPlainTranscript`,
  `Choreo.prEvent_challengeQueryImpl_toPlain`).
- The challenge sampler is a parameter of each statement, never of the script.
  `Choreo.uniformDraw p` (`ArkLib/Interactive/Choreo/Draw.lean`) samples every challenge of `p`
  uniformly. `uniformDraw_append`, `uniformDraw_repeatProtocolSpec` and
  `uniformDraw_repeatDownProtocolSpec` state that it splits like the protocol.

FRI is the worked example. Each round is proved secure on its own, and the proofs of `fri` compose
them as the block composes the rounds (D17 §5 and §7):

- `Fri.fri_completeness` applies `PerfectlyComplete.repeatUp` to the fold rounds and
  `PerfectlyComplete.bind` to the final fold and the query round, through the boundary relations
  `foldRel ω s d i`.
- `Fri.fri_rbrSoundness` applies `rbrSoundnessUsing_bind` to the final fold and the query
  round, and `rbrSoundness_repeatUp` to the fold rounds. It goes through the boundary
  languages `boundaryLanguage ω s d θ δ i` and `finalLanguage ω s d θ δ`, with the sampler
  `uniformDraw (friProtocolSpec F n k l)`. `Fri.fri_nonAdaptiveSoundness` sums the errors along a path.
- The composition theorems index the relations and languages of a loop by `ℕ`, and FRI's are
  indexed by the boundary `i ≤ k`. A small wrapper (`foldRelNat`, `boundaryLanguageNat`) extends
  them past `k`, and a lemma rewrites it back at every boundary that FRI meets. The statements of
  the main theorems have no cast.

Batched FRI (`Fri.batchedFri`) is two `run` lines, `run batchRound G` and then
`run fri ω s hs d l`, and its theorems compose the batching round with FRI's by `bind`.

Optional parts:

- `using I` may be left out when `X` has an `OracleInterface` instance.
- The `witness w'` clause of a `prover sends` or `prover sends oracle` line sets the prover's
  private state after the move, possibly to a new type, keeping the state's name for later lines.
  Without it, the state stays unchanged (`w'` is `w`).
- A query line may give the answer type, `verifier queries a : T := h q`. A query line over `i < n`
  may give the type of each answer, `verifier queries a i : T := h q for i < n`, where `T` may
  depend on `i`. The answers then have type `(i : Fin n) → T`.
- A `verifier runs` line may give the result type, `verifier runs v : T := prog`, and may discard
  the result, `verifier runs _ := prog`.
- A check without a label is labelled by the source text of its condition.
- Without `oracles` on the `input` line, the input oracles are not named. Without `oracles` on the
  `output` line, the output oracles are the empty bundle (`OracleMap.toEmpty`).
- Without `witness` on the `input` line, the prover's private state is not named, and prover
  expressions cannot refer to it by name. Without `witness` on the `output` line, the prover keeps
  its current private state, including any updates (and type changes) from earlier `prover sends`
  or `prover updates witness` lines.
- The `oracles` and `witness` clauses of an `input` line, of a `run` line and of an `input` line
  after a loop may give types, as binders do in Lean: `input pat, oracles F : B, witness w : W`.
  `B` is the bundle of the oracles and `W` the type of the prover's private state. The types
  become the named arguments `In` and `P` of `withInputOracles` (rows above). A line that gives
  only some of the types passes only those arguments, and a line with a type but no `oracles`
  clause expands to `withInputOracles … fun _ => k`. Lean elaborates the named arguments before
  `k`, and the lines below see `F` and `w` with these types. A script can then leave out a type
  that Lean would otherwise need, such as the type of the whole script when a prover expression
  reads an input oracle. A type that does not match is a type error, as for any argument, and
  the macro inserts no cast. A line without types expands as before. The types set indices that
  Lean otherwise infers, and the extra `withInputOracles fun _ => …` reduces away. The same
  script with and without types is therefore equal by `rfl` when its lines elaborate to
  definitionally equal terms. They need not: a type can change how Lean resolves a term below it,
  such as which of two methods `w.score` names when `W` is one of two abbreviations of the same
  type. The `output` line takes no types: its clauses are terms, and an ordinary ascription
  `(e : T)` gives a term a type.

Since the words of a line are non-reserved tokens, `input`, `output` and `verifier` remain
ordinary identifiers. `protocol` is a scoped keyword: it parses only where
`Interactive.Choreo.ProtocolNotation` is open.

## 5. Names

The names of oracles and of the witness mean different things to the two parties.

- In a prover expression (the computation of a `prover runs` line, the expression of a
  `prover updates witness` line, the `:= e` and `witness w'` of a `prover sends` line, and the
  `witness e'` of the `output` line), an oracle name stands for the oracle's contents. The prover
  function reads them from the data of the oracles in scope,
  `let f := (OracleMap.weaken f).f data`, for each oracle whose name occurs in the expression.
- In a verifier line, in the `oracles M` clause of `output` and in the `using M` clause of `run`,
  an oracle name stands for query access: an `OracleMap` from the oracles in scope, which the
  verifier can query but cannot read.
- The witness is bound only in prover expressions.

The variables bound by a `prover runs` stack are visible only in later lines of the stack and in
the payload, `witness` clause and message-name rebinding of the immediately following consuming
line. The message type `X` and `using I` interface of a send line, and the output statement and
`oracles M` clause of an `output` line, lie outside the stack and cannot mention its variables. A
`prover runs` variable cannot reuse an oracle or witness name, and stays stale in later lines
(unless rebound as the message of a `prover sends` line or in a later `prover runs` stack),
including after a `repeat` body.

A name that rebinds an oracle or the witness would refer to the private value in prover expressions
and to a public value in verifier lines. The macro therefore rejects a script in which an oracle or
the witness has the name of anything else the script introduces (an input variable, a message, a
challenge, a query answer, the result of a `verifier runs` line, a `repeat` loop counter in its
body, another oracle), whichever comes first. The index of a query line is bound in that line only.
It cannot have the name of an oracle or of the witness already in scope. The counter of a `repeat`
line is a public name inside its body and is out of scope in the loop's tail. Public names may be
reused. A later message or challenge with the name of an earlier one shadows it for both parties,
as in ordinary Lean.

The clauses of the `output` line see different names. The output statement `e` is the result of
`decision`. It sees the answers of the queries and the results of the `verifier runs` lines after
the last move. The `oracles M` and `witness e'` clauses lie outside `decision`, and the macro
rejects them if they mention such an answer or result. Without this check, a mention would refer
to an earlier value of the same name, or to a variable outside the script.

These checks look at the identifiers written in the lines, with their macro scopes, as Lean's
resolution of local names does. They therefore also hold for scripts that a macro writes. They are
conservative:

- Every identifier without a dot in the input pattern counts as a variable, including constructor
  names and type names in ascriptions.
- The types of the `oracles` and `witness` clauses of an `input` or `run` line introduce no names.
  They are terms, which the line passes to `withInputOracles` inside the binder of its statement
  pattern and outside the binders of its oracles and its witness. A type may mention the
  variables of the pattern and earlier public names. It cannot mention the names of the oracles
  and the witness of its own line, nor the name of an oracle or of the witness before a `run` or
  `repeat` line. The macro rejects both, also as a local binder. A type that mentions the
  statement must still reduce to the index that the script's type gives. `OracleScript` and the
  continuation of `Choreo.bind` have one bundle and one witness type for all statements. A
  bundle that varies with the statement needs a dependent function type `(x : T) → Choreo …` at
  top level, and cannot vary with the statement that the script of a `run` line outputs.
- The test for an occurrence of a name ignores binders. A local variable inside a prover
  expression with the name of an oracle also adds the `let` that reads the oracle's contents,
  which the local variable then shadows. In the
  `oracles` and `witness` clauses, a local binder or a named argument `(a := e)` with the name of a
  final query answer makes the macro reject the clause.

A term that reaches a variable without writing its name, such as `‹ℕ›`, a tactic block or a macro
that expands to a name or a binder, sees every variable in scope where Lean elaborates it,
including those the macro generates, and the checks do not apply to it. In a prover expression,
these variables include the witness and the data of the oracles in scope, even when the script
does not name them, and the contents of each oracle whose name occurs in the expression. In the
`oracles` and `witness` clauses, they include the values bound up to and including the last move,
and in the `witness` clause also the witness and the oracle data. These may include an earlier
value with the name of a final query answer. The verifier's part of the term never receives the
witness or the oracle data as an argument. It learns about them only through what the protocol
makes public.

## 6. What Lean checks and what a reader trusts

A theorem about a script is checked against the elaborated `Choreo` term, while a reader reads the
notation. If the macro mistranslated a line, a reader would believe a theorem about one protocol
while Lean proved it about another, and the kernel would not notice. The reader therefore trusts
that the macro translates each line as the table in section 4 states, including what each line
makes public. Since the macro emits
ordinary terms that the kernel checks and adds no axioms, this trust concerns what a script means,
not whether a proof about it is correct. Three things limit it.

1. **A syntax-directed translation.** The macro works on the syntax of each line and emits the
   constructor or verifier step of the table. It also inserts the helper terms of the table:
   `withInputOracles`, `OracleMap.weaken`, `VerifierComp.ofFn`, `decide`, and `inferInstance` for
   an omitted `using` clause, which Lean resolves by instance search. It labels a check without a
   label by the source text of the condition. Lean elaborates the terms written in a line,
   including any `by` blocks, as written.
2. **Information flow from types.** In the elaborated term, `Choreo.send` and `Choreo.sendOracle`
   pass the oracle data only to the prover's message function, and the witness is only an argument
   of the prover's functions. The verifier's part of the script receives the public messages, the
   challenges, query handles and query answers. A verifier line therefore has no oracle data and no
   witness to read: it can query an oracle through its handle, but the handle's data map needs the
   data as an argument. The verifier learns what the protocol makes public, which includes messages
   computed from the witness and the answers of an interface that may reveal a whole oracle. In
   the tests, `leakOracle` writes `f.1 z` in a verifier check and fails to elaborate, because `f`
   there is an `OracleMap`. `leakWitness` mentions the witness in a verifier check and fails with
   an unknown identifier. If a variable outside the script has the name of the witness, a verifier
   line that mentions the name refers to that variable.
3. **An evaluation theorem in ordinary Lean.** A protocol written in the notation should come with
   a theorem that states its `Choreo.eval`: on each transcript, the list of checks with their
   labels and outcomes, the output statement and the output oracles. The notation does not
   generate this theorem; its author states it and proves it, usually by `rfl` or `simp`. A
   dropped check changes that list, and so do two reordered checks unless they have the same label
   and the same outcome. `Choreo.eval` does not run the prover's message functions and does not see
   the order or the number of the verifier's queries.

The tests cover what the evaluation theorems do not. They prove that the notation's Sum-check
round, FRI fold and plain fold have the same `eval` as hand-written scripts, by `rfl`. They run the
honest plain fold with a witness that differs from every public value, and compare the run with the
hand-written script's. They run an oracle script whose honest message reads the oracle and the
witness, check its message and its output witness, and record the verifier's queries: the verifier
queries in the order of the lines and makes no query after a failed check. Further tests check that
the macro rejects reused names of oracles and of the witness, a final query answer in the `witness`
clause, and malformed scripts, also when another macro writes the script.

## 7. Alternatives considered

- **A deep embedding with its own `denote`.** `Choreo` already is the deep embedding. A second one
  would need a second semantics, its interpreters and a proof that the two agree, and a reader
  would have to know which of the two a theorem is about.
- **An indexed monad and `do` notation.** Lean's `do` needs one monad for the whole block, while
  each `Choreo` step changes the protocol index. This needs a redesign of `Choreo`, and it would
  hide which lines the prover runs and which the verifier runs.
- **A printer only.** It would make goals and `#print` output readable, but not writing scripts.
- **Function syntax for oracle maps** (`M F` for `M.comp F`, through a `CoeFun` instance). A global
  instance would change the meaning of `m x` for every oracle map, and the notation does not add
  one. Output oracles built from earlier oracles are written with `OracleMap.comp`.
- **Lexical shadowing for oracle and witness names.** A later public name could hide an oracle or
  the witness in both prover expressions and verifier lines, so that the latest binding wins
  everywhere. The macro would then have to rename the prover's binders behind the reader's back,
  and a script that reuses a private name is more likely a mistake than an intent. The notation
  rejects such scripts instead.
- **`for i : Fin n` in query lines.** The macro would have to recognize `Fin` in the syntax, which
  breaks on `_root_.Fin` and on a local definition named `Fin`. The line `for i < n` gives `n`
  directly.

## 8. Known limits

1. **Product oracles may need typed answers.** In the FRI-style fold test,
   `verifier queries f₀z : F := f (Sum.inl z)` needs `: F`, because
   `(friInSlot F).Resp (Sum.inl z)` does not reduce during elaboration. Named
   components of input oracles (`oracles (f₀, f₁)`) would remove this, and need projection maps
   for `OracleInterface.instProd`. After a `run` line, `verifier queries z : T := G q` fails when
   nothing fixes the bundle of `G` before Lean elaborates the query line. This happens when the
   script of the `run` line is polymorphic in its bundle and the block has no type of its own:
   Lean then cannot find the answer type of `G q`. A type on the `run` line,
   `run y, oracles G : B ← e`, fixes the bundle, as does a type for the whole script. The test
   `passThrough` in section 10 of `ArkLibTest/Interactive/Choreo/Notation.lean` covers the case.
   A `verifier runs` line with `VerifierComp.query (c₀ := …) (o := …) G q` also works.
2. **Round messages have no interface instance.** A Sum-check round that sends its message
   `Message R deg` as an oracle needs `using Interpreted.messageInterface (evaluate R deg)` because
   the interface depends on `evaluate`. The Sum-check round sends it in the clear and
   needs no interface. A named instance for `Message R deg` would remove the clause.
3. **The leak error names `f.f`**, because the data map of `OracleMap` is a field named `f`.
   Renaming the fields `f`, `impl` and `law` would make the message clearer.
4. **Uncovered steps.** The notation does not yet cover several named input oracles, which needs
   one more row of the table. (Prover randomness and pre-output prover-state updates are covered by
   `prover runs`, `prover updates witness` and the `witness w'` clause of `prover sends`; see
   section 4.)
5. **Query lines and `simp`.** `VerifierComp.eval_ofFn` states the checks and results of a query
   line over `i < n`, and `VerifierComp.eval_ofFn_of_checks_eq_nil` covers queries, which make no
   checks. The side condition `∀ i, … = []` of the second lemma holds by `fun _ => rfl` for a
   query, and the tests pass that proof to `rw`.
6. **Output maps built from scratch.** `oracles M` expands to `OracleMap.weaken M`, which infers
   the scope that `M` starts from. A map built from oracle names, such as `g` or `M.comp g`, has
   that scope in its type. A map built without them, such as `OracleMap.id B`, has only a bundle in
   its type, and Lean cannot infer the scope: give it a type of the form `OracleMap c.bundle B` for
   a scope `c`.
7. **`repeat` after an oracle message.** The rounds of `Choreo.repeatUp` start from the oracles
   `B i` alone, and the macro rejects a `repeat` line after an oracle message of its block. A
   block that sends an oracle and then loops ends with an `output` line, and a block around it
   runs it and then the loop.
8. **Families of a loop.** The macro passes the families `T`, `B`, `W` and `p` of
   `Choreo.repeatUp` and `Choreo.repeatDown` explicitly. Lean cannot infer them from the type of
   the body by higher-order unification. A hand-written call of `repeatUp` or `repeatDown` needs
   them too. Lean elaborates the family of a `protocol` clause before it knows the mode of the
   script, and infers the mode from the type of the family. The family can have the type
   `ℕ → OracleProtocolSpec` or `ℕ → ProtocolSpec` as it is: the unification hints `Mode.treeOracle` and
   `Mode.treePlain` (`Choreo/Context.lean`) let Lean solve `Mode.Tree ?m` against
   `OracleProtocolSpec` and `ProtocolSpec`. The Sum-check loop writes `protocol roundProtocolSpec R deg`.

## 9. Intended work (not existing)

1. **Sub-protocols in a script.** Spartan runs Sum-check twice between its own messages. The
   `run` line (section 4) now runs a script between other lines of a block, through
   `Choreo.bind`. The composition theorems listed there give the security of the block.
   `StageChain.Composed.append` and `StageChain.Composed.appendFree` compose stage chains in the
   same way. The security of the result follows from that of its parts:
   `StageChain.Provers.append` with `StageChain.Provers.completeness_append`,
   `StageChain.RbrSoundnessStages.append` with `rbrSoundnessUsing_append` and
   `nonAdaptiveSoundness_append`, and
   `StageChain.RbrKnowledgeStages.append` with `rbrKnowledgeSoundnessUsing_append`. Theorems that
   connect a block with `run` lines to the stage chain of its parts are intended, not existing.
2. **An independent printer.** A command `#show_protocol s` would walk the elaborated `Choreo` term
   and print it as lines, and tests would check that printing the elaboration of a script gives back
   the script. Since the printer and the macro are separate code, a bug in the macro would pass
   such a test only if the printer had a matching bug or the bug did not change the printed lines
   of the tested scripts.
3. **`OracleSlot` into `OracleBundle`.** A single oracle is `OracleBundle.of X I`, and
   `OracleHandle c B := OracleMap c.bundle B` would then work for any bundle. This also gives named
   components of a product oracle (section 8, item 1).
4. **More laws for `run` and `repeat` lines.** `Choreo.repeatUp` adds rounds at the end
   (`repeatUp_succ`), and `Choreo.repeatDown` adds them at the front (`repeatDown_succ`). An
   equation that peels the first round of `repeatUp` off the front needs associativity of
   `FreeM.append` on the protocol indices, and a cast along it. Completeness with additive errors,
   beyond perfect completeness, also remains to be stated and proved for `Choreo.bind` and
   `Choreo.repeatUp`.

## 10. Decisions taken

The record took these defaults; a maintainer may change them.

1. Lines use words (`prover sends oracle g : X := e`, `verifier sends challenge r : C`), not
   arrows (`P → V`, `V → P`).
2. The type keeps the name `Choreo`. `OracleScript` and `PlainScript` give the signatures of
   scripts.
3. The names of oracles and of the witness cannot be reused, while public names can (section 5).
4. A query line over several points writes its index as `for i < n`.
