/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Repeat

/-!
# Protocol notation for choreographies

This module defines `protocol`, a notation that writes a `Choreo` script one step per line, in
the words of a pen-and-paper protocol description. The FRI fold, for example, reads

```
protocol
  input (), oracles f
  verifier sends challenge α : F
  prover sends oracle g : F → F := fun y => f.1 y + α * f.2 y
  verifier sends challenge z : F
  verifier queries f₀z : F := f (Sum.inl z)
  verifier queries f₁z : F := f (Sum.inr z)
  verifier queries gz : F := g z
  verifier checks "fold" : gz = f₀z + α * f₁z
  output (α, z), oracles g
```

The notation is a macro. It rewrites the lines into a `Choreo` term, and Lean elaborates that term
like any other. `Choreo.eval`, the projections and the security statements give a script its
meaning, and the notation adds none of its own.

## The lines

A script starts with an `input` line and ends with an `output` line or a `run` line. In the
list, `k` is the expansion of the remaining lines. `w` is the prover's private state (the
witness), and `data` is the data of the oracles in scope.

* `input pat, oracles F, witness w` expands to `fun pat => withInputOracles fun F => k`.
* `prover sends oracle g : X using I := e, witness w'` expands to
  `Choreo.sendOracle X I (fun w data => pure (e, w')) fun g => k`.
* `prover sends a : X := e, witness w'` expands to
  `Choreo.send X (P' := fun _ => _) (fun w data => pure ⟨e, w'⟩) fun a => k`.
* `prover updates witness := e` expands to `Choreo.proverUpdate (fun w data => pure e) k`, and
  `prover updates witness ← e`, with a computation `e : ProbComp _`, to
  `Choreo.proverUpdate (fun w data => e) k`. The line sends nothing and is a move. The new state
  may have another type, and the lines below keep the name of the state.
* `prover runs pat ← e₀`, right above a `prover sends` line, runs the computation
  `e₀ : ProbComp _` and binds its result to `pat`. With the line below it, it expands to
  `Choreo.send X (P' := fun _ => _) (fun w data => (fun pat => ⟨e, w'⟩) <$> e₀) fun a => k`,
  and to `Choreo.sendOracle X I (fun w data => (fun pat => (e, w')) <$> e₀) fun g => k` for a
  `prover sends oracle` line. The line below may also be a `prover updates witness` line, which
  expands to `Choreo.proverUpdate (fun w data => (fun pat => e) <$> e₀) k` for `:= e`, and to
  `Choreo.proverUpdate (fun w data => e₀ >>= fun pat => e) k` for `← e`. It may also be an
  `output e, oracles M, witness w'` line, which expands to
  `Choreo.proverUpdate (fun w data => (fun pat => w') <$> e₀) (Choreo.finish M.weaken (pure e))`.
  Several `prover runs pat₁ ← e₁`, …, `prover runs patₖ ← eₖ` lines in a row form a stack. The
  stack runs the computations in order. If the line below gives a pure result `r`, the earlier
  runs bind and the chain ends in a map:
  `e₁ >>= fun pat₁ => … eₖ₋₁ >>= fun patₖ₋₁ => (fun patₖ => r) <$> eₖ`. If the line below is
  `prover updates witness ← e`, every run binds and the chain ends in `e`:
  `e₁ >>= fun pat₁ => … eₖ >>= fun patₖ => e`. A later computation `eᵢ` may use the variables of
  the earlier patterns, and a pattern may shadow an earlier variable.
* `verifier sends challenge r : C` expands to `Choreo.challenge C fun r => k`.
* `verifier queries a := h q` expands to
  `Choreo.verifierRun (VerifierComp.query h q) fun a => k`.
* `verifier queries a i := h q for i < n` expands to
  `Choreo.verifierRun (VerifierComp.ofFn n fun (i : Fin n) => VerifierComp.query h q) fun a => k`.
* `verifier runs v := prog` expands to `Choreo.verifierRun prog fun v => k`. Here `prog` is a
  `VerifierComp` computation, which may query the oracles in scope and log checks.
* `verifier checks "name" : φ` expands to `Choreo.check "name" (decide φ) k`.
* `output e, oracles M, witness e'` expands to
  `Choreo.proverUpdate (fun w data => pure e') (Choreo.finish M.weaken (pure e))`.
* `output e, oracles (M₁, …, Mₖ), witness e'`, with a tuple of `k ≥ 2` oracle maps, expands like
  the line with `oracles M`, where `Choreo.finish` receives the right-nested pair
  `(OracleMap.weaken M₁).pair (… ((OracleMap.weaken Mₖ₋₁).pair (OracleMap.weaken Mₖ)))`
  (`OracleMap.pair`). If `Mᵢ` maps to the bundle `Bᵢ`, the output oracles are
  `B₁.sum (… (Bₖ₋₁.sum Bₖ))`. The script `output x, oracles (o, Z)` thus keeps the input oracles
  `o` and adds the oracle `Z`. A parenthesized single map `(M)` is the map `M`. Ordinary
  parentheses around a tuple are ignored, and a component may itself be a tuple, read by the same
  rule: `(f, (g, h))` gives the same map as `(f, g, h)`, and `((f, g), h)` a left-nested pair.

In this module, a *move* is a `prover sends`, `prover runs`, `prover updates witness`,
`verifier sends challenge`, `run` or `repeat` line. The final computation is the suffix of the
block after its last move, which ends in the `output` line. A `run` or `repeat` line counts as a
move even when the script it runs sends nothing. The
verifier's final computation is the second argument of `Choreo.finish`. After the last move,
queries and checks become its steps:
`VerifierComp.query h q >>= fun a => …`,
`VerifierComp.ofFn n (fun (i : Fin n) => VerifierComp.query h q) >>= fun a => …`,
`prog >>= fun v => …` and `VerifierComp.check "name" (decide φ) >>= fun _ => …`, ending in
`pure e`.

Optional parts:

* `using I` may be left out when `X` has an `OracleInterface` instance.
* The clause `witness w'` of a `prover sends` line gives the prover's private state after the
  move. Without it, the state does not change (`w'` is `w`). The type of `w'` may differ from the
  type of `w`. The lines below keep the name that the `input` or `run` line gave the state, and it
  has the new type. The clause works with and without a `prover runs` line above.
* A query line may give the answer type, `verifier queries a : T := h q`. A query line over
  `i < n` may give the type of each answer, `verifier queries a i : T := h q for i < n`, where `T`
  may depend on `i`; the answers then have type `(i : Fin n) → T`.
* A `verifier runs` line may give the result type, `verifier runs v : T := prog`, and may discard
  the result, `verifier runs _ := prog`.
* A check without a name is named by its source text.
* Without `oracles` on the `input` line, the input oracles are not named. Without `oracles` on the
  `output` line, the output oracles are the empty bundle (`OracleMap.toEmpty`).
* Without `witness` on the `input` line, the prover's private state is not named, and prover
  expressions cannot refer to it by name. Without `witness` on the `output` line, the prover keeps
  its current private state, including any updates from earlier steps.
* The `oracles` and `witness` clauses of an `input` line may give types, as binders do in Lean:
  `input pat, oracles F : B, witness w : W`. Here `B` is the bundle of the input oracles and `W`
  the type of the prover's private state. The types become named arguments of
  `withInputOracles`: the line expands to
  `fun pat => withInputOracles (In := B) (P := W) fun F => k`, with only the arguments whose types
  the line gives, and with `fun _ => k` if the line names no oracles. Lean elaborates the types
  before the lines below, which therefore see `F` and `w` with these types. A type may mention the
  variables of `pat` (see Names). A type that does not match the script's type is a type error, as
  for any argument: the macro inserts no cast. A line without types expands as before. The `run`
  line and the `input` line after a loop take types in the same way (see below). The `output`
  line takes none: its clauses are terms, and an ordinary ascription `(e : T)` gives a term a
  type.

## Running other scripts: `run` and `repeat`

Two lines run other scripts inside a block. In the list, `x` is the current statement. It is a
fresh name that the macro binds to the input: `fun pat => let x := pat; …` if the input pattern
is a name, and `fun x => match x with | pat => …` otherwise. A public line between the input and
the `run` or `repeat` line may reuse the name of the input, for example
`verifier sends challenge x : ℕ` after `input x`. The script still runs on the input.

* `run e` as the last line of a block expands to `e x`. The block's output is the output of `e`,
  and the line names nothing.
* `run pat, oracles G, witness w ← e` followed by more lines expands to
  `Choreo.bind (e x) (fun pat => withInputOracles fun G => k)`. Here `pat` names the statement that
  `e` outputs, `G` its output oracles and `w` the prover's state at its end. Without the part up
  to `←`, an `input pat, oracles G, witness w` line right below the `run` line names them.
  Without that line either, the macro binds the statement to a fresh name. The clauses may give
  types, as on an `input` line. Here `B` in `oracles G : B` is the bundle of the output oracles of
  `e`, and `W` in `witness w : W` the type of the prover's state at its end. The line
  `run pat, oracles G : B, witness w : W ← e` expands to
  `Choreo.bind (e x) (fun pat => withInputOracles (In := B) (P := W) fun G => k)`.
* `run … ← e using M` runs `e` on the oracles that `M` selects:
  `Choreo.mapBundle (e x) (OracleMap.weaken M)` in place of `e x`. Here `M` is an oracle map from
  the oracles in scope to the input oracles of `e`. A `run` line after an oracle message of the
  block needs it, since `e` starts from the input oracles alone. A `run` line can need it even
  without an oracle message before it, when the input oracles of `e` differ from the oracles in
  scope. A tuple `using (M₁, …, Mₖ)` of `k ≥ 2` oracle maps expands as in the `oracles` clause
  of the `output` line, to the right-nested pair of the moved maps. The line `run e using (o, Z)`
  runs `e` on the input oracles `o` and the oracle `Z`.
* `repeat i < n from x₀, statement T, oracles B, witness W, protocol p`, followed by an indented
  body and more lines, expands to
  `Choreo.repeatUp (T := fun (i : ℕ) => T) (B := fun (i : ℕ) => B) (W := fun (i : ℕ) => W)`
  `(p := fun (i : ℕ) => p) n (fun (i : Fin n) => body) tail x₀`. Round `i` takes a statement of
  type `T`, the oracles `B` and the prover's state of type `W`, and runs the protocol `p`. The
  body is a block that starts with an `input` line, or a single `run` line. `tail` binds the
  loop's output like the lines after a `run` line without `←`. In `T`, `B`, `W` and `p` the index
  `i` is a natural number, and in the body it has type `Fin n`. The `statement` clause is
  required, and the clauses come in the order shown. Without `from x₀` the loop starts from `x`.
  Without `oracles`, `witness` or `protocol`, the family is `Function.const ℕ _`, the same for
  every round.
* `repeat downward k < n from x₀, statement T, oracles B, witness W, protocol p`, followed by an
  indented body and more lines, is the loop that counts down. It expands to
  `Choreo.repeatDown (T := fun (k : ℕ) => T) (B := fun (k : ℕ) => B) (W := fun (k : ℕ) => W)`
  `(p := fun (k : ℕ) => p) n (fun (k : Fin n) => body) tail x₀`. It runs round `k` for
  `k = n - 1, …, 0`. Round `k` takes a statement of type `T` with `k + 1` in place of `k`, with the
  oracles and the prover's state at `k + 1` too. It runs the protocol `p` and outputs a statement
  of type `T`. The loop starts from `x₀`, of type `T` with `n` in place of `k`. The tail starts
  from `T` with `0` in place of `k`. The optional parts are those of `repeat`.

The script `e` of a `run` line is any term that gives a script when it is applied to the
statement. Examples are a script function `e'` and `fun x => e' (f x)`. To run `e'` on other
oracles, write `run e' using M` rather than applying `Choreo.mapBundle` by hand: `mapBundle`
takes a script whose statement is already supplied. To run a script in a larger context, write
`run y ← (e').liftContext L` (`ArkLib/Interactive/Choreo/Lift.lean`). The `witness w` clause only
names the prover's state after the call.

After a `run` or a `repeat` line, the oracles in scope are the output oracles of the script it
runs. The prover's state is the state at the end of that script. The macro rejects a later use
of the names that the block gave its oracles and its witness before the line. The public names
stay in scope. The body of a `repeat` line has its own scope and cannot name the oracles or the
witness of the block around it.

The FRI protocol `Fri.fri` (`ArkLib/ProofSystem/Fri/Protocol.lean`) reads

```
protocol
  input α, witness p
  repeat i < k from α, statement (Fin i → F), oracles (historySlot F i).bundle
    run foldRound s i
  run finalFold s d
  run queryRound ω s hs l
```

and expands to
`fun α => Choreo.repeatUp … k (fun i x => foldRound s i x)`
`(fun x => (finalFold s d x).bind fun y => queryRound ω s hs l y) α`
(`Fri.fri_eq_repeatUp`).

## Names

The lines introduce names. They name the variables of the input pattern, the input oracles and
the witness. They also name messages, oracles, challenges, query answers and the results of
`verifier runs` lines. A query line over `i < n` names its index, which is bound in that line
only. The names of oracles and of the witness mean different things to the two parties.

* In a prover expression (the computation of a `prover runs` line, the expression of a
  `prover updates witness` line, the `:= e` and `witness w'` of a `prover sends` line, and the
  `witness e'` of the `output` line), an oracle name stands for
  the oracle's contents. The prover function reads them from the
  data of the oracles in scope, `let F := (OracleMap.weaken F).f data`, for each oracle whose name
  occurs in the expression. Since the test for an occurrence does not look at binders, a local
  variable of the same name inside the expression also adds this `let`, which the local variable
  then shadows.
* In a verifier line, in the `oracles M` clause of the `output` line and in the `using M` clause
  of a `run` line, an oracle name stands for query access. It is an `OracleMap` from the oracles
  in scope at the line that names the oracle. The verifier can query it but cannot read it.
  Lines that add oracles enlarge the scope. A verifier line queries a map through
  `VerifierComp.query`, and the two clauses apply `OracleMap.weaken`. Both move the map to the
  current scope. In the clauses, each component of a tuple `(M₁, …, Mₖ)` is moved on its own.
  The output oracles `(o, Z)` therefore need no `o.weaken` for the input oracles `o`, although
  `o` was named before the scope grew by `Z`.
* The witness is bound only in prover expressions.

The variables of the patterns of a stack of `prover runs` lines are visible in the later lines of
the stack and in the line right below it. That line is a `prover sends` line, a
`prover sends oracle` line, a `prover updates witness` line or an `output` line with a `witness`
clause. It sees them in its payload, its `witness` clause and its message name. The variables are
not names of the script: the macro rejects a later line that mentions one, unless the `prover sends`
line gives its message or oracle the same name. A variable of a `prover runs` line cannot reuse the
name of an oracle or of the witness. The `prover sends` line may rebind the name of such a variable
as its message, as in `prover sends m : M := m`. The message type `X` and the interface `I` of
`using I` are outside the stack, and so are the output statement and the `oracles` clause of an
`output` line. They cannot mention a variable of the stack, nor a name that an earlier stack made
stale. A variable of a `prover runs` line in the body of a `repeat` line, also of a nested loop,
stays stale after the loop.

The pattern of a `prover runs` line is an identifier, `_`, an anonymous constructor `⟨p, …⟩`, a
tuple `(p, …)`, a parenthesized pattern or an ascription `(p : T)`, built from these. The macro
rejects any other pattern, such as a constructor application `Prod.mk x y` or a structure instance
`{fst := x, snd := y}`, since it could not tell the binders from constructor names, field labels
and types. Write `⟨x, y⟩` instead. The binders are the identifiers outside the type `T` of an
ascription. The macro checks each `T` against the stale names as they were before the line, with
the variables of the earlier lines of the stack usable, and the identifiers of `T` are not
variables of the pattern.

A name that rebinds an oracle or the witness would therefore have two meanings. It would refer to
the private value in prover expressions and to the public value in verifier lines. The macro
rejects such a name. An oracle or the witness needs a name that no earlier line has introduced,
other than as the index of a query line. No later line may reuse that name, not even as the index
of a query line. Public names (input variables, messages, challenges, query answers and run
results) may be reused. The new value shadows the old one for both parties, as in ordinary Lean.

The clauses of the `output` line see different names. The output statement `e` is the result of
the verifier's final computation. It sees the answers of the queries and the results of the
`verifier runs` lines after the last move. The `oracles M` and `witness e'` clauses lie outside
that computation, and the macro rejects them if they mention such an answer or result. In a
tuple `oracles (M₁, …, Mₖ)` the check applies to every component.

The types in the `oracles` and `witness` clauses of an `input` or `run` line are terms that the
line passes to `withInputOracles`. The expansion puts them inside `fun pat =>` (or inside the
`match` on the statement) and outside `fun F =>`. A type may therefore mention the variables of
the line's pattern and the public names of earlier lines. It cannot mention the oracles and the
witness of its own line, which the expansion binds only below the type. Nor can it mention the
name of an oracle or of the witness before a `run` or `repeat` line. The macro rejects both.
Unlike the ascriptions in an input pattern, the types introduce no names.

A type that mentions the statement must still reduce to the index that the script's type gives.
`OracleScript` gives one bundle and one witness type for all statements. The continuation of
`Choreo.bind`, which a `run` line builds, also has one bundle and one witness type. A bundle that
varies with the statement needs a script whose type is a dependent function
`(x : T) → Choreo …`, written at top level. After a `run` line, the bundle and the witness type
cannot vary with the statement that the script outputs.

These checks look at the identifiers written in the lines, with their macro scopes, so that they
also apply to scripts that a macro writes. They are conservative. Every identifier without a dot
in the input pattern counts as a variable, including constructor names and type names in
ascriptions. In the `oracles` and `witness` clauses of the `output` line, the macro rejects any
identifier with the name of a final query answer or run result. This includes a local binder and a
named argument `(a := e)`. The check of the types of an `input` or `run` line also rejects a local
binder with one of the names it looks for.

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

## What Lean checks and what a reader trusts

A theorem about a script is checked against the elaborated `Choreo` term, while a reader reads the
notation. The reader therefore trusts that the macro translates each line as the list above
states, including what each line makes public. Since the macro emits ordinary terms that the
kernel checks and adds no axioms, this trust concerns what a script means, not whether a proof
about it is correct.

* **The translation.** The macro works line by line on the syntax: each line becomes the
  constructor or the verifier step that the list above gives. It also inserts the helper terms of
  that list: `withInputOracles`, `OracleMap.weaken`, `OracleMap.pair`, `VerifierComp.ofFn`,
  `decide`, and `inferInstance` for an omitted `using` clause, which Lean resolves by instance
  search. It names a check without a label by the source text of the condition. Lean elaborates
  the terms written in a line, including any `by` blocks, as written.
* **Information flow.** In the elaborated term, `Choreo.send` and `Choreo.sendOracle` pass the
  oracle data only to the prover's message function. The witness is an argument of the prover's
  functions only. The verifier's part of the script receives the public messages, the
  challenges, query handles, query answers and the results of `verifier runs` lines. A verifier
  line therefore has no oracle data and no witness to read. It can query an oracle through its
  handle, but the handle's data map needs the data as an argument. The program of a
  `verifier runs` line is a verifier line too: a `VerifierComp` term that receives handles, which
  the macro passes on unchanged. A reader trusts its checks as far as its definition. The verifier
  learns what the protocol makes public. This includes messages computed from the witness, and
  the answers of an interface that may reveal a whole oracle. A verifier line that names the
  witness fails to elaborate. The exception is a variable outside the script with the same name:
  the verifier line then refers to that variable.
* **The evaluation theorem.** A protocol written in the notation should come with a theorem that
  states `Choreo.eval` of the script in ordinary Lean: on each transcript, the list of checks with
  their names and outcomes, the output statement and the output oracles. The notation does not
  generate this theorem; its author states it and proves it, usually by `rfl` or `simp`. A dropped
  check changes that list, and so do two reordered checks unless they have the same name and the
  same outcome. `Choreo.eval` does not run the prover's message functions and does not see the
  order or the number of the verifier's queries. Tests that run the honest prover and the verifier
  cover them.

The tests in `ArkLibTest/Interactive/Choreo/Notation.lean` and
`ArkLibTest/Interactive/Choreo/NotationProver.lean` prove evaluation theorems and prove
that scripts in the notation agree with hand-written scripts. They also run an oracle script to
check its honest message, its output witness and the order of its queries. The tests in
`ArkLibTest/Interactive/Choreo/RunRepeat.lean` prove by `rfl` that `run` and `repeat` lines expand
as stated above.

## Main definitions

* `Choreo.OracleScript`, `Choreo.PlainScript`: the type of a script from an input statement,
  with the indices in the order a paper states a reduction.
* `Choreo.withInputOracles`: name the input oracles of a script.
* `protocol` (`Choreo.ProtocolNotation.protocolNotation`): the notation, a scoped keyword. Open
  `Interactive.Choreo.ProtocolNotation` to use it.

## Implementation notes

* Since the words of a line are non-reserved tokens, `input`, `output` and `verifier` remain
  ordinary identifiers outside the notation.
* The notation does not yet cover named components of a product oracle. A query to a product
  oracle may need its answer type, as in `verifier queries f₀z : F := f (Sum.inl z)`, where `F` is
  the answer type of the left component.
* A `prover runs` line has no expansion of its own: the line below its stack (a `prover sends`,
  `prover sends oracle` or `prover updates witness` line, or an `output` line with a `witness`
  clause) expands with the stack into one step, whose function binds the patterns over the
  computations. This is why a stack must be followed by one of these lines. For a pure result `r`
  and one line, the step maps the pattern over the computation, `(fun pat => r) <$> e₀`. A send
  immediately below a single run has the same expansion by `rfl` as in the earlier notation for a
  single draw. A run pattern may shadow a public input or an earlier run binder. The macro rejects
  patterns that reuse an oracle or witness name. For `k ≥ 2`
  lines the earlier lines bind with `>>=`. A `prover updates witness ← e` line puts `e` at the
  end of the chain with `>>=` and no `<$>`, since `e` is already a computation. The variables of
  the patterns go to the names that later lines may not mention (the stale names of `run` and
  `repeat` lines), except the name of the message. A `prover sends` line with a `witness` clause
  and no `prover runs` line above it uses `pure` in place of the computation. `Choreo.send` types
  the next state by a family `P' : X → Type`, which the macro sets to `fun _ => _`, a state type
  that does not depend on the message.
  `Choreo.sendOracle` takes a plain type `P'`. The binders of a pattern are its identifiers outside
  the type of an ascription `(pat : T)`. The macro checks `T` and the computations against the
  stale names before the line.
* A `prover updates witness` line is a move. The lines after the last move of a block, up to its
  `output` line, are the verifier's final computation. In a block ending in `output`, each query or
  check after the last move runs inside `Choreo.finish`. If a later move follows a query or check,
  the macro expands that line to `Choreo.verifierRun` or `Choreo.check`, respectively. The update
  line cannot be the last line of a block.
* A `run` line as the last line of a block is the script itself, not `Choreo.bind` with a script
  that only outputs. The decision of the script, its final computation, stays the decision of the
  block. A `run` line before other lines becomes `Choreo.bind`, which turns the decision of its
  script into a `Choreo.verifierRun` step. Its queries are then queries before the last move, and
  the output oracle map replays them each time a query reaches an output oracle (see
  `Choreo.Public.outputMap`). The same holds for queries of the block itself before a `run` or
  `repeat` line, even one whose script sends nothing. A script whose decision makes queries should
  therefore be the last `run` line of its block when it can. The FRI test `readCounts` in
  `ArkLibTest/ProofSystem/Fri/Protocol.lean` checks that one query to FRI's output oracles makes one
  read.
* The macro passes the families `T`, `B`, `W` and `p` of `Choreo.repeatUp` and `Choreo.repeatDown`
  explicitly. Lean cannot infer them from the type of the body, since that needs higher-order
  unification. Lean elaborates the family of a `protocol` clause before it knows the mode of the
  script, and infers the mode from the type of the family. A family of `OracleProtocolSpec`s or of
  `Mode.oracle.Tree`s gives `.oracle`, and a family of `ProtocolSpec`s or of `Mode.plain.Tree`s
  gives `.plain`. For `OracleProtocolSpec` and `ProtocolSpec`, the unification hints
  `Mode.treeOracle` and `Mode.treePlain` solve the mode.
* The word `downward` comes right after `repeat`, not after the bound `n` as in
  `repeat k < n downward`. The bound is a term, and Lean would parse `n downward` as the
  application of `n` to a variable `downward`. A loop index named `downward` still works:
  `repeat downward < n` is a loop that counts up.
* A `repeat` line cannot follow an oracle message of its block, because the rounds of
  `Choreo.repeatUp` and `Choreo.repeatDown` start from the oracles of the round alone. End the
  block with an `output` line, and run that block and then the loop from a block around both.
* The lemmas about `run` and `repeat` lines are those of `Choreo.bind`, `Choreo.repeatUp` and
  `Choreo.repeatDown`: `Choreo.eval_bind`, `Choreo.repeatUp_succ`, `Choreo.repeatDown_succ`,
  `Choreo.PerfectlyComplete.bind`, `Choreo.PerfectlyComplete.repeatUp`,
  `Choreo.PerfectlyComplete.repeatDown`, `Choreo.rbrSoundnessUsing_bind`,
  `Choreo.rbrSoundnessUsing_repeatUp` and `Choreo.rbrSoundnessUsing_repeatDown`.
* The types of the `oracles` and `witness` clauses of an `input` or `run` line become the named
  arguments `In` and `P` of `withInputOracles`. They set these indices at the application that
  binds the oracle map, and that application gives the continuation `fun F => k` its type. Lean
  elaborates the named arguments before `fun F => k`, and `F` and the witness therefore have their
  types while Lean elaborates `k`. The types set indices that Lean otherwise infers, and add no
  term of their own: on a line without an `oracles` clause they add `withInputOracles fun _ => …`,
  which reduces away. A script with types and the same script without them are therefore equal by
  `rfl` when their lines elaborate to definitionally equal terms. The lines can elaborate
  differently: a type can change how Lean resolves a term below it. With two abbreviations
  `FirstWitness` and `SecondWitness` of `ℕ`, `w.score` reads `FirstWitness.score` without a type
  and `SecondWitness.score` under `witness w : SecondWitness`, even when the script's type gives
  `FirstWitness` (`ArkLibTest/Interactive/Choreo/Notation.lean`).
* `oracles M` expands to `OracleMap.weaken M`, which infers the scope that `M` starts from. A map
  built from oracle names, such as `g` or `M.comp g`, has that scope in its type. A map built
  without them, such as `OracleMap.id B`, has only a bundle in its type: give it a type of the
  form `OracleMap c.bundle B` for a scope `c`. The same holds for each component of a tuple
  `oracles (M₁, …, Mₖ)` and for the `using` clause. A pair written by hand in the clause, such as
  `oracles o.weaken.pair Z`, is itself weakened, along the identity of the current scope.
  `OracleMap.comp_id` shows that this changes no map, but the script is then not equal by `rfl` to
  the one with `oracles (o, Z)`.
* The macro detects a tuple by its syntax, `(M₁, …, Mₖ)` with `k ≥ 2`, in the `oracles` clause of
  the `output` line and in the `using` clause. It ignores ordinary parentheses around a tuple and
  reads each component by the same rule, so that a component may itself be a tuple. An
  `OracleMap` is not a product, and a tuple in these clauses could not elaborate before the
  notation accepted it.

## References

* `ArkLib.Interactive.Choreo.Basic`: the protocol steps `Choreo.send`, `Choreo.sendOracle`,
  `Choreo.challenge`, `Choreo.verifierRun`, `Choreo.check`, `Choreo.proverUpdate` and
  `Choreo.finish` that the lines expand to.
-/

@[expose] public section

namespace Interactive

open Lean

namespace Choreo

/-! ### Script types and input oracles -/

/-- **A script for an interactive oracle reduction.** It takes the input statement of type
`StmtIn` and describes a reduction with input oracles `In`, output statement type `StmtOut`,
output oracles `Out` and protocol `p`. The prover's private state has type `WitIn` at the start and
`WitOut` at the end, both `Unit` by default. -/
abbrev OracleScript (StmtIn : Type) (In : OracleBundle) (StmtOut : Type) (Out : OracleBundle)
    (p : OracleProtocolSpec) (WitIn WitOut : Type := Unit) : Type 1 :=
  StmtIn → Choreo .oracle (.base In) Out WitIn WitOut StmtOut p

/-- **A script for a plain interactive reduction.** It takes the input statement of type
`StmtIn` and describes a reduction with output statement type `StmtOut` and protocol `p`. The
prover's private state has type `WitIn` at the start and `WitOut` at the end, both `Unit` by
default. -/
abbrev PlainScript (StmtIn StmtOut : Type) (p : ProtocolSpec) (WitIn WitOut : Type := Unit) :
    Type 1 :=
  StmtIn → PlainChoreo WitIn WitOut StmtOut p

/-- Name the input oracles of a script: `withInputOracles fun F => s` is `s` with `F` the identity
map on the input oracles, through which the verifier queries them. The line
`input pat, oracles F` of the `protocol` notation expands to it. -/
@[reducible]
def withInputOracles {m : Mode} {In Out : OracleBundle} {P Q StmtOut : Type} {p : m.Tree}
    (k : OracleMap (OracleScope.base In).bundle In → Choreo m (.base In) Out P Q StmtOut p) :
    Choreo m (.base In) Out P Q StmtOut p :=
  k (OracleMap.id In)

/-! ### The notation -/

/-- A line of a script in the `protocol` notation. -/
declare_syntax_cat protocolLine (behavior := both)

namespace ProtocolNotation

/-- `input pat, oracles F : B, witness w : W`: the script takes the input statement `pat` (a
pattern), and names the input oracles `F` and the prover's private state `w`. Both clauses are
optional. So are their types: `B` is the bundle of the input oracles and `W` the type of the
prover's private state. -/
syntax (name := inputLine) &"input " term:max (atomic(", " &"oracles ") ident (" : " term)?)?
  (atomic(", " &"witness ") ident (" : " term)?)? : protocolLine

/-- `prover sends oracle g : X using I := e, witness w'`: the prover sends `e : X` as an oracle,
which the verifier may query through the interface `I` but cannot read. Later lines refer to it as
`g`. `using I` may be left out when `X` has an `OracleInterface` instance. The optional clause
`witness w'` sets the prover's private state after the move to `w'`, whose type may differ from the
type of the state before. -/
syntax (name := sendOracleLine) &"prover " &"sends " &"oracle " ident " : " term
  (" using " term)? " := " term (atomic(", " &"witness ") term)? : protocolLine

/-- `prover sends a : X := e, witness w'`: the prover sends the public message `e : X`, which
later lines refer to as `a`. The optional clause `witness w'` sets the prover's private state after
the move to `w'`, whose type may differ from the type of the state before. -/
syntax (name := sendLine) &"prover " &"sends " ident " : " term " := " term
  (atomic(", " &"witness ") term)? : protocolLine

/-- `prover runs pat ← e`: the prover runs the computation `e`, which may read the oracles in
scope and the prover's private state, and binds its result to `pat`. Several `prover runs` lines in
a row run one after the other, and a later line may use the variables of an earlier one. The line
right below the last of them is a `prover sends`, `prover sends oracle` or `prover updates witness`
line, or an `output` line with a `witness` clause. Only these lines (and the `prover runs` lines of
the stack) can use the variables of `pat`, in their payload, their `witness` clause and their
message name. The pattern is an identifier, `_`, an anonymous constructor `⟨p, …⟩`, a tuple
`(p, …)`, a parenthesized pattern or an ascription `(p : T)`, built from these. The macro rejects
any other pattern, such as `Prod.mk x y` or a structure instance: write `⟨x, y⟩` instead. -/
syntax (name := proverRunLine) &"prover " &"runs " term:max " ← " term : protocolLine

/-- `prover updates witness := e`: the prover sets its private state to `e`. Nothing is sent. The
new state may have a different type, and the lines below keep the name of the state. -/
syntax (name := proverUpdateDetLine) &"prover " &"updates " &"witness" " := " term : protocolLine

/-- `prover updates witness ← e`: the prover sets its private state to the result of the
computation `e`, which may read the oracles in scope and the prover's private state. Nothing is
sent. The new state may have a different type, and the lines below keep the name of the state. -/
syntax (name := proverUpdateCompLine) &"prover " &"updates " &"witness" " ← " term : protocolLine

/-- `verifier sends challenge r : C`: the verifier sends a challenge `r : C`. -/
syntax (name := challengeLine) &"verifier " &"sends " &"challenge " ident " : " term :
  protocolLine

/-- `verifier queries a : T := h q`: the verifier queries the oracle `h` at `q` and names the
answer `a`. The answer type `T` is optional. -/
syntax (name := queryLine) &"verifier " &"queries " ident (" : " term)? " := " ident term:max :
  protocolLine

/-- `verifier queries a i : T := h q for i < n`: the verifier queries the oracle `h` at `q` for
`i = 0, …, n - 1`, in this order, and names the answers `a i`. The answer type `T` is optional and
may depend on `i`. -/
syntax (name := queryEachLine) &"verifier " &"queries " ident ident (" : " term)? " := " ident
  term:max " for " ident " < " term : protocolLine

/-- `verifier runs v : T := prog`: the verifier runs the computation `prog : VerifierComp …`,
which may query the oracles in scope and log checks, and names its result `v`. The result type `T`
is optional, and `v` may be `_`. -/
syntax (name := runLine) &"verifier " &"runs " binderIdent (" : " term)? " := " term :
  protocolLine

/-- `verifier checks "name" : φ`: the verifier checks the decidable proposition `φ` under the
name `"name"`, and rejects if it fails. Without a name, the check is named by the source text of
`φ`. -/
syntax (name := checkLine) &"verifier " &"checks " (str " : ")? term : protocolLine

/-- `output e, oracles M, witness e'`: the output statement is `e`, the output oracles are `M`
and the prover's private state at the end is `e'`. Both clauses are optional. The statement `e`
may use the answers of queries after the last move; the clauses `M` and `e'` may not. The oracle
map `M` may be a tuple `(M₁, …, Mₖ)` of maps, whose output oracles are the sum of their bundles. -/
syntax (name := outputLine) &"output " term (atomic(", " &"oracles ") term)?
  (atomic(", " &"witness ") term)? : protocolLine

/-- `run pat, oracles G : B, witness w : W ← e using M`: run the script `e` on the current
statement. `pat` names the statement that `e` outputs, `G` its output oracles and `w` the prover's
state at its end, for the lines below. The part up to `←` is optional, and so are its two clauses
and their types. `B` is the bundle of the output oracles of `e`, and `W` is the type of the
prover's state at its end. The oracle map `M` goes from the oracles in scope to the input oracles
of `e`. A `run` line needs it after an oracle message of the block. It also needs it when the input
oracles of `e` differ from the oracles in scope, even with no oracle message before it. The map `M`
may be a tuple `(M₁, …, Mₖ)` of maps, which runs `e` on the sum of their bundles. As the last line
of a block, `run e` is the block's output and names nothing. -/
syntax (name := runScriptLine) &"run "
  (atomic(term (atomic(", " &"oracles ") ident (" : " term)?)?
    (atomic(", " &"witness ") ident (" : " term)?)? " ← "))?
  term (" using " term)? : protocolLine

/-- `repeat i < n from x₀, statement T i, oracles B i, witness W i, protocol p i` followed by
indented lines: run the indented body for `i = 0, …, n - 1`, from the statement `x₀ : T 0`. Round
`i` takes a statement of type `T i` with the oracles `B i` and the prover's state of type `W i`,
and has the protocol `p i`. The body is a block that starts with an `input` line, or a single
`run` line. The `statement` clause is required. The clauses `from x₀`, `oracles`, `witness` and
`protocol` are optional, and the clauses that are present come in this order. An `input` line
right after the body names the loop's output.

`repeat downward k < n from x₀, statement T k, …` counts down: it runs the body for
`k = n - 1, …, 0`, from the statement `x₀ : T n`. Round `k` takes a statement of type `T (k + 1)`
with the oracles `B (k + 1)` and the prover's state of type `W (k + 1)`, has the protocol `p k`,
and outputs a statement of type `T k`. -/
syntax (name := repeatLine) &"repeat " (atomic(&"downward " lookahead(ident)))? ident " < " term
  (" from " term)? ", " &"statement " withPosition(term)
  (atomic(", " &"oracles ") withPosition(term))? (atomic(", " &"witness ") withPosition(term))?
  (atomic(", " &"protocol ") withPosition(term))? colGt many1Indent(protocolLine) : protocolLine

/-- **The protocol notation.** `protocol` followed by indented lines, from an `input` line to an
`output` line or a `run` line, is a script of type `Choreo.OracleScript` or `Choreo.PlainScript`.
See the module documentation of `ArkLib.Interactive.Choreo.Notation` for the lines, their
expansion and the rules for names. -/
scoped syntax (name := protocolNotation) "protocol" many1Indent(protocolLine) : term

/-- Whether the identifier `v` refers to the variable `n`, alone or as the head of a dotted
identifier such as `n.foo`. As in Lean's resolution of local names, the two must have the same
macro scopes, and the name of `n` without its scopes must be a prefix of that of `v`. A quotation
appends its scopes after the last component: `n.foo` written next to `n` in the same quotation
becomes `n.foo` with the scopes of `n`. -/
private meta def refersTo (n v : Name) : Bool :=
  let nv := extractMacroScopes n
  let vv := extractMacroScopes v
  nv.scopes == vv.scopes && nv.ctx == vv.ctx && nv.imported == vv.imported &&
    nv.name.isPrefixOf vv.name

/-- An identifier in `s` that refers to the variable `n` (see `refersTo`). The search does not look
at binders: an occurrence bound inside `s` counts, and so does a named argument `(n := e)`. -/
private meta partial def findIdent (n : Name) (s : Syntax) : Option Syntax :=
  match s with
  | .ident _ _ v _ => if refersTo n v then some s else none
  | .node _ _ args => args.findSome? (findIdent n)
  | _ => none

/-- The identifiers of an input pattern whose names, without macro scopes, have no dot: the
variables of the pattern, and also constructor names such as `none` and type names in ascriptions
if the pattern has them. -/
private meta partial def patternVars (s : Syntax) : Array Name :=
  match s with
  | .ident _ _ v _ =>
    if !v.isAnonymous && v.eraseMacroScopes.isAtomic then #[v] else #[]
  | .node _ _ args => args.foldl (fun acc a => acc ++ patternVars a) #[]
  | _ => #[]

/-- The binders of the pattern of a `prover runs` line, with the type expressions of its
ascriptions. The supported patterns are identifiers, `_`, anonymous constructors `⟨p, …⟩`, tuples
`(p, …)`, ordinary parentheses `(p)` and ascriptions `(p : T)`, built from these. Any other pattern,
such as a structure instance `{fst := x}`, is an error, since its field labels and types would
count as binders. In an ascription, only `p` has binders, and `T` is returned as a type. A simple
identifier counts as a binder, also a constructor name such as `none`, as in `patternVars`. -/
private meta partial def patternBinders (s : Syntax) : MacroM (Array Name × Array Syntax) := do
  match s with
  | .ident _ _ v _ =>
    pure (if !v.isAnonymous && v.eraseMacroScopes.isAtomic then #[v] else #[], #[])
  | .atom .. => pure (#[], #[])
  | .node _ k args =>
    if k == ``Lean.Parser.Term.hole || k == ``Lean.Parser.hygieneInfo ||
        k == ``Lean.Parser.Term.hygienicLParen then
      pure (#[], #[])
    else if k == ``Lean.Parser.Term.typeAscription && args.size > 1 then
      let (vs, tys) ← patternBinders args[1]!
      pure (vs, tys ++ args.extract 2 args.size)
    else if k == ``Lean.Parser.Term.anonymousCtor || k == ``Lean.Parser.Term.tuple ||
        k == ``Lean.Parser.Term.paren || k == nullKind then
      args.foldlM (init := (#[], #[])) fun (vs, tys) a => do
        let (vs', tys') ← patternBinders a
        pure (vs ++ vs', tys ++ tys')
    else
      Macro.throwErrorAt s "a `prover runs` pattern supports only identifiers, `_`, `⟨...⟩`, \
        tuples and type ascriptions"
  | _ => pure (#[], #[])

/-- The `i`-th argument of the optional clause `opt`, if the clause is present. -/
private meta def optArg (opt : Syntax) (i : Nat) : Option Syntax :=
  if opt.getNumArgs == 0 then none else some opt[i]

/-- Whether a line is a move of the protocol: a message, a challenge, a `prover runs` or
`prover updates witness` line, or a `run` or `repeat` line. The verifier's final computation is the
part of the block after the last move. -/
private meta def isMove (s : Syntax) : Bool :=
  s.getKind == ``sendOracleLine || s.getKind == ``sendLine || s.getKind == ``challengeLine ||
    s.getKind == ``proverRunLine || s.getKind == ``proverUpdateDetLine ||
    s.getKind == ``proverUpdateCompLine || s.getKind == ``runScriptLine ||
    s.getKind == ``repeatLine

/-- Whether a line is a `run` line or a `repeat` line, which read the current statement. -/
private meta def readsCurrent (s : Syntax) : Bool :=
  s.getKind == ``runScriptLine || s.getKind == ``repeatLine

/-- Whether a line is a `run` line that names nothing: no pattern, oracles or witness. -/
private meta def isBareRun (s : Syntax) : Bool :=
  s.getKind == ``runScriptLine && s[1].getNumArgs == 0

/-- Check a name `x` that a line introduces, against the names of the script so far. These are a
pair: the names of the oracles and of the witness, each with a description for error messages, and
every name the lines have introduced. The name `x` must not be the name of an oracle or of the
witness, and if `x` names a new oracle or the witness (`isPrivate`), no line may have introduced
it before. -/
private meta def checkFresh (names : Array (Name × String) × Array Name) (x : Ident)
    (isPrivate : Bool) : MacroM Unit := do
  let n := x.getId
  if let some (_, what) := names.1.find? (·.1 == n) then
    Macro.throwErrorAt x s!"`{n.eraseMacroScopes}` already names {what}. A script cannot reuse the \
      name of an oracle or of the witness, because prover expressions and verifier lines read it \
      differently."
  if isPrivate && names.2.contains n then
    Macro.throwErrorAt x s!"`{n.eraseMacroScopes}` already names a value of this script. An oracle \
      or the witness needs a name of its own, because prover expressions and verifier lines read \
      it differently."

/-- Record a public name: an input variable, a message, a challenge or a query answer. -/
private meta def addPublic (names : Array (Name × String) × Array Name) (n : Name) :
    Array (Name × String) × Array Name :=
  (names.1, names.2.push n)

/-- Record the name of an oracle or of the witness, described by `what`. -/
private meta def addPrivate (names : Array (Name × String) × Array Name) (n : Name)
    (what : String) : Array (Name × String) × Array Name :=
  (names.1.push (n, what), names.2.push n)

/-- The label of a check line: the named string, or the source text of the condition. -/
private meta def checkLabel (s : Syntax) : TSyntax `str :=
  match optArg s[2] 0 with
  | some n => ⟨n⟩
  | none => Syntax.mkStrLit ((s[3].reprint.getD "check").trimAscii.toString)

/-- The binder of the answer of a query line, with its type if the line gives one. -/
private meta def queryBinder (s : Syntax) : MacroM Term := do
  let a : Ident := ⟨s[2]⟩
  match optArg s[3] 1 with
  | some T => `(($a : $(⟨T⟩)))
  | none => pure a

/-- The binder of the result of a `verifier runs` line, with its type if the line gives one.
Also returns the name that the binder introduces, unless the binder is `_`. -/
private meta def runBinder (s : Syntax) : MacroM (Term × Option Ident) := do
  let b := s[2][0]
  let (v, x) : Term × Option Ident ←
    if b.isIdent then pure (⟨b⟩, some ⟨b⟩) else do pure (← `(_), none)
  match optArg s[3] 1 with
  | some T => return (← `(($v : $(⟨T⟩))), x)
  | none => return (v, x)

/-- The parts of a query line over `i < n`: the binder of the answers, with their type
`(i : Fin n) → T` if the line gives `T`, and the query computation
`VerifierComp.ofFn n fun (i : Fin n) => VerifierComp.query h q`. -/
private meta def queryEachParts (names : Array (Name × String) × Array Name) (s : Syntax) :
    MacroM (Term × Term) := do
  let a : Ident := ⟨s[2]⟩
  let i : Ident := ⟨s[3]⟩
  let h : Ident := ⟨s[6]⟩
  let q : Term := ⟨s[7]⟩
  let j : Ident := ⟨s[9]⟩
  let n : Term := ⟨s[11]⟩
  unless i.getId == j.getId do
    Macro.throwErrorAt j s!"expected the index `{i.getId.eraseMacroScopes}` of \
      `{a.getId.eraseMacroScopes} {i.getId.eraseMacroScopes}`"
  checkFresh names i false
  let binder ← match optArg s[4] 1 with
    | some A => `(($a : ($i : Fin $n) → $(⟨A⟩)))
    | none => pure a
  return (binder, ← `(VerifierComp.ofFn $n fun ($i : Fin $n) => VerifierComp.query $h $q))

/-- The prover's function for a line, `fun w data => result`, where `result` first reads from
`data` the contents of each oracle in `oracles` whose name occurs in `uses`. -/
private meta def proverFun (oracles : Array Ident) (wit : Ident) (uses : Syntax) (result : Term) :
    MacroM Term := do
  let mut body := result
  for n in oracles.reverse do
    if (findIdent n.getId uses).isSome then
      body ← `(let $n := (OracleMap.weaken $n).f data; $body)
  `(fun $wit data => $body)

/-- The term inside the ordinary parentheses around `M`, or `M` itself. A type ascription
`(M : T)` is not an ordinary parenthesis and stays. -/
private meta partial def stripParens (M : Term) : Term :=
  match M with
  | `(($M')) => stripParens M'
  | _ => M

/-- The oracle map of the `oracles` clause of an `output` line or of the `using` clause of a `run`
line, moved to the current scope. A tuple `(M₁, …, Mₖ)` of `k ≥ 2` maps gives the right-nested
pair `M₁'.pair (… Mₖ')` of its components, each read by the same rule. Hence `(f, (g, h))` gives
the same map as `(f, g, h)`, and `((f, g), h)` gives a left-nested pair. Ordinary parentheses
around a tuple are ignored. Any other term `M`, including a parenthesized `(M)`, gives
`OracleMap.weaken M`, with the parentheses kept. -/
private meta partial def weakenMap (M : Term) : MacroM Term := do
  match stripParens M with
  | `(($M₁, $Ms,*)) =>
    let Ms : Array Term := #[M₁] ++ Ms.getElems
    let mut acc ← weakenMap Ms.back!
    for Mi in Ms.pop.reverse do
      acc ← `(OracleMap.pair $(← weakenMap Mi) $acc)
    return acc
  | _ => `(OracleMap.weaken $M)

/-- The names of a script so far. The first component lists the names of the oracles and of the
witness in scope, each with a description for error messages. The second lists every name the
lines have introduced. -/
private abbrev Names := Array (Name × String) × Array Name

/-- The description of a variable of a `prover runs` pattern in `stale`. -/
private meta def proverRunDesc : String := "a value bound by a `prover runs` line"

/-- Reject an identifier in `stx` that refers to a name of `stale`. These are the names of the
oracles and the witness of a scope that a `run` or `repeat` line has ended, and the variables of
a `prover runs` line, which only the lines of its stack and the line right below it can use. -/
private meta def checkStale (stale : Array (Name × String)) (stx : Syntax) : MacroM Unit := do
  for (n, what) in stale do
    if let some occ := findIdent n stx then
      if what == proverRunDesc then
        Macro.throwErrorAt occ s!"`{n.eraseMacroScopes}` is bound by a `prover runs` line. Only \
          the later `prover runs` lines of its stack and the line right below the stack can use \
          it."
      else
        Macro.throwErrorAt occ s!"`{n.eraseMacroScopes}` names {what} before a `run` or \
          `repeat` line. After such a line, the oracles in scope are the output oracles of the \
          script it runs, and the prover's state is the state at its end. Name them with the \
          `oracles` and `witness` clauses of the line, or of an `input` line after a loop."

/-- The verifier's final computation, from the lines after the last move: their queries and
checks, then the output statement of the `output` line. `finals` are the answers of the queries
and the results of the `verifier runs` lines before the current line, each with a description for
error messages. Returns the computation, the output oracles and the prover's final state,
if the `output` line gives them. -/
private meta partial def finalComp (names : Names) (stale : Array (Name × String))
    (finals : Array (Ident × String)) :
    List Syntax → MacroM (Term × Option Term × Option Term)
  | [] => Macro.throwError "a protocol ends with an `output` line"
  | s :: rest => do
    checkStale stale s
    let kind := s.getKind
    if kind == ``outputLine then
      let M : Option Term := (optArg s[2] 2).map (⟨·⟩)
      let w : Option Term := (optArg s[3] 2).map (⟨·⟩)
      for (a, what) in finals do
        for clause in [M, w] do
          if let some occ := clause.bind (findIdent a.getId ·.raw) then
            Macro.throwErrorAt occ s!"`{a.getId.eraseMacroScopes}` is {what} after the last \
              move. The output statement can use it, but the `oracles` and `witness` clauses \
              cannot."
      return (← `(pure $(⟨s[1]⟩)), M, w)
    else if kind == ``queryLine then
      let a : Ident := ⟨s[2]⟩
      checkFresh names a false
      let (k, M, w) ← finalComp (addPublic names a.getId) stale
        (finals.push (a, "the answer of a query")) rest
      let h : Ident := ⟨s[5]⟩
      let q : Term := ⟨s[6]⟩
      return (← `(VerifierComp.query $h $q >>= fun $(← queryBinder s) => $k), M, w)
    else if kind == ``queryEachLine then
      let a : Ident := ⟨s[2]⟩
      checkFresh names a false
      let (binder, comp) ← queryEachParts names s
      let (k, M, w) ← finalComp (addPublic names a.getId) stale
        (finals.push (a, "the answer of a query")) rest
      return (← `($comp >>= fun $binder => $k), M, w)
    else if kind == ``runLine then
      let (binder, x) ← runBinder s
      let (names, finals) ← match x with
        | some x => do
          checkFresh names x false
          pure (addPublic names x.getId, finals.push (x, "the result of a `verifier runs` line"))
        | none => pure (names, finals)
      let (k, M, w) ← finalComp names stale finals rest
      return (← `($(⟨s[5]⟩) >>= fun $binder => $k), M, w)
    else if kind == ``checkLine then
      let (k, M, w) ← finalComp names stale finals rest
      let φ : Term := ⟨s[3]⟩
      return (← `(VerifierComp.check $(checkLabel s) (decide ($φ)) >>= fun _ => $k), M, w)
    else Macro.throwErrorAt s "unexpected line"

/-- The state of the expansion before a line. -/
private structure Ctx where
  /-- The names of the oracles in scope. -/
  oracles : Array Ident
  /-- The name that the prover's functions give the prover's state. -/
  wit : Ident
  /-- The names of the script so far. -/
  names : Names
  /-- The names that later lines may not mention: the oracles and witnesses of scopes that a `run`
  or `repeat` line has ended, and the variables of a `prover runs` stack after the line that
  consumes it (see `checkStale`). -/
  stale : Array (Name × String)
  /-- The current statement, which a `run` or `repeat` line runs its script on. -/
  cur : Term
  /-- Whether the block has sent an oracle message since its scope began. -/
  extended : Bool

/-- The error for a `prover runs` line that no line of the right kind follows. -/
private meta def proverRunFollowMsg : String :=
  "a `prover runs` line must be followed by another `prover runs` line, a `prover sends` line, a \
    `prover updates witness` line or an `output` line with a `witness` clause"

/-- A stack of `prover runs` lines that a consuming line follows, as the macro reads it. -/
private structure Runs where
  /-- The patterns and computations of the lines, in order. -/
  binds : Array (Term × Term) := #[]
  /-- The patterns and computations again, for the oracles that the prover's function reads. -/
  uses : Array Syntax := #[]
  /-- The variables that the patterns bind. -/
  vars : Array Name := #[]
  /-- The stale names before the stack. -/
  outer : Array (Name × String)
  /-- The stale names that the consuming line sees: those before the stack, without the variables
  that the stack binds. -/
  cur : Array (Name × String)

/-- The empty stack, in a scope with the stale names `stale`. -/
private meta def Runs.empty (stale : Array (Name × String)) : Runs :=
  { outer := stale, cur := stale }

/-- Reject an identifier in `stx` that refers to a variable of the stack `runs`, or to an earlier
stale name in `runs.outer`. Variables of `runs` get a message naming `allowed` and `field`, since
the line itself consumes the stack while `field` lies outside it; earlier stale names keep the
ordinary `checkStale` error. -/
private meta def checkOutside (runs : Runs) (stx : Syntax) (allowed field : String) :
    MacroM Unit := do
  for v in runs.vars do
    if let some occ := findIdent v stx then
      Macro.throwErrorAt occ s!"`{v.eraseMacroScopes}` is bound by the `prover runs` stack \
        above. Only {allowed} can use it, not {field}."
  checkStale runs.outer stx

/-- The `ProbComp` that computes `result` after the stack `binds`: `pure result` for the empty
stack, and `(fun pat => result) <$> e` for one line. For `k ≥ 2` lines, the earlier lines bind
through `e >>= fun pat => …`. -/
private meta def bindPure (binds : Array (Term × Term)) (result : Term) : MacroM Term := do
  let some (pat, e) := binds.back? | `(pure $result)
  let mut acc ← `((fun $pat => $result) <$> $e)
  for (pat, e) in binds.pop.reverse do
    acc ← `($e >>= fun $pat => $acc)
  return acc

/-- The `ProbComp` `comp` after the stack `binds`: `e₁ >>= fun pat₁ => … => comp`. -/
private meta def bindComp (binds : Array (Term × Term)) (comp : Term) : MacroM Term := do
  let mut acc := comp
  for (pat, e) in binds.reverse do
    acc ← `($e >>= fun $pat => $acc)
  return acc

/-- The names after a `run` or `repeat` line ends the scope. The oracles and the witness of the
scope become stale, and the public names stay. -/
private meta def endScope (names : Names) (stale : Array (Name × String)) :
    Names × Array (Name × String) :=
  ((#[], names.2.filter fun n => !names.1.any (·.1 == n)), stale ++ names.1)

/-- The name that the `oracles` or the `witness` clause of an `input` or `run` line gives, with
the type that the clause gives it, if any. -/
private abbrev ClauseName := Ident × Option Term

/-- The name and the type of an optional `oracles` or `witness` clause `opt`, if the clause is
present. -/
private meta def clauseName (opt : Syntax) : Option ClauseName :=
  (optArg opt 2).map fun x => (⟨x⟩, (optArg opt[3] 1).map (⟨·⟩))

/-- The parts of an `input` line: its pattern and its `oracles` and `witness` clauses. -/
private meta def inputParts (s : Syntax) : Term × Option ClauseName × Option ClauseName :=
  (⟨s[1]⟩, clauseName s[2], clauseName s[3])

/-- Check the types of the `oracles` and `witness` clauses `clauses` of one line. A type is a term
that the macro passes to `withInputOracles`, inside the binder of the line's statement pattern and
outside the binders of its oracles and its witness. It may mention the variables of the pattern
and earlier public names. It must not mention the names of the line's oracles and witness, nor a
name of `stale`: the name of an oracle or of the witness of a scope that a `run` or `repeat` line
has ended, or a variable of a `prover runs` line (see `checkStale`). A type introduces no
names. -/
private meta def checkClauseTypes (stale : Array (Name × String))
    (clauses : List (Option ClauseName × String)) : MacroM Unit := do
  for (c, _) in clauses do
    let some (_, some T) := c | continue
    for (c', what) in clauses do
      let some (x, _) := c' | continue
      if let some occ := findIdent x.getId T then
        Macro.throwErrorAt occ s!"`{x.getId.eraseMacroScopes}` is the name that this line gives \
          {what}. A type in the line cannot mention it, because Lean elaborates the types before \
          the line binds its oracles and its witness."
    checkStale stale T

/-- `withInputOracles fun F => body`, with the types of the clauses `F` and `W` as the named
arguments `In` and `P` if the clauses give them. With a type and no `oracles` clause, the binder
is `_`. Without types and without an `oracles` clause, the result is `body` itself. -/
private meta def withClauses (F W : Option ClauseName) (body : Term) : MacroM Term := do
  let binder : Term ← match F with
    | some (F, _) => pure F
    | none => `(_)
  match F.bind (·.2), W.bind (·.2) with
  | some B, some T => `(withInputOracles (In := $B) (P := $T) fun $binder => $body)
  | some B, none => `(withInputOracles (In := $B) fun $binder => $body)
  | none, some T => `(withInputOracles (P := $T) fun $binder => $body)
  | none, none => if F.isSome then `(withInputOracles fun $binder => $body) else pure body

/-- The variables of `prover runs` lines that stay stale at the end of the lines `lines` of a block,
in the order of the lines: a `prover runs` line makes its variables stale after the line below its
stack, and a later `prover runs` line that binds a name makes it usable again for its own stack. A
send that names its message like such a variable counts too: the message is in scope only inside
the loop body, so the name is stale after the loop. The lines of the body of a `repeat` line count
too. `stale` are the variables of `prover runs` lines that are stale before `lines`. -/
private meta partial def proverRunStale (stale : Array (Name × String)) :
    List Syntax → MacroM (Array (Name × String))
  | [] => pure stale
  | s :: rest => do
    if s.getKind == ``proverRunLine then
      let (vars, _) ← patternBinders s[2]
      let kept := stale.filter fun (n, _) => !vars.contains n
      proverRunStale (kept ++ vars.map (·, proverRunDesc)) rest
    else if s.getKind == ``repeatLine then
      let inside ← proverRunStale #[] (s[s.getNumArgs - 1].getArgs.toList)
      proverRunStale (stale ++ inside) rest
    else proverRunStale stale rest

/-- Check the order of the lines of a block. An `input` line comes first, and an `output` line or
a `run` line comes last. An `output` line appears nowhere else. A `prover runs` line is followed by
another `prover runs` line, a `prover sends` line, a `prover updates witness` line or an `output`
line with a `witness` clause. An `input` line appears elsewhere
only right after a `repeat` line or a `run` line that names nothing. The error points at the
first misplaced line. -/
private meta def checkBlock (first : Syntax) (rest : List Syntax) : MacroM Unit := do
  unless first.getKind == ``inputLine do
    Macro.throwErrorAt first "a protocol starts with an `input` line"
  let mut prev := first
  for s in rest do
    if prev.getKind == ``proverRunLine then
      unless [``proverRunLine, ``sendLine, ``sendOracleLine, ``proverUpdateDetLine,
          ``proverUpdateCompLine].contains s.getKind ||
          (s.getKind == ``outputLine && (optArg s[3] 2).isSome) do
        Macro.throwErrorAt prev proverRunFollowMsg
    if s.getKind == ``inputLine then
      unless prev.getKind == ``repeatLine || isBareRun prev do
        Macro.throwErrorAt s "an `input` line is the first line of a block, or follows a \
          `repeat` line or a `run` line that names nothing"
    if prev.getKind == ``outputLine then
      Macro.throwErrorAt prev "`output` must be the last line"
    prev := s
  if prev.getKind == ``proverRunLine then
    Macro.throwErrorAt prev proverRunFollowMsg
  unless prev.getKind == ``outputLine || prev.getKind == ``runScriptLine do
    Macro.throwErrorAt prev "a protocol ends with an `output` line or a `run` line"

/-- The names that bind the output of a `run` or `repeat` line for the lines `rest` below it.
These are the names of the `run` line itself, or those of an `input` line right below, or a fresh
name for the statement. Returns them with the lines after the `input` line, and whether the macro
made the name of the statement. -/
private meta def outputNames
    (named : Option (Term × Option ClauseName × Option ClauseName)) (rest : List Syntax) :
    MacroM (Term × Option ClauseName × Option ClauseName × List Syntax × Bool) := do
  if let some (pat, F, W) := named then return (pat, F, W, rest, false)
  if let s :: rest' := rest then
    if s.getKind == ``inputLine then
      let (pat, F, W) := inputParts s
      return (pat, F, W, rest', false)
  return (mkIdent (← Macro.addMacroScope `x), none, none, rest, true)

/-- Read the `prover runs` lines `lines`, a whole stack from top to bottom. Each line may use the
variables of the lines above it. A variable cannot reuse the name of an oracle or of the witness. -/
private meta def readRuns (ctx : Ctx) (lines : List Syntax) : MacroM Runs := do
  let mut runs := Runs.empty ctx.stale
  for s in lines do
    let pat : Term := ⟨s[2]⟩
    let e : Term := ⟨s[4]⟩
    checkStale runs.cur e
    let (vars, tys) ← patternBinders pat
    for ty in tys do checkStale runs.cur ty
    for v in vars do
      if let some (_, what) := ctx.names.1.find? (·.1 == v) then
        Macro.throwErrorAt pat s!"`{v.eraseMacroScopes}` already names {what}. A value bound by \
          a `prover runs` line cannot reuse the name of an oracle or of the witness."
    runs := { runs with
      binds := runs.binds.push (pat, e)
      uses := runs.uses ++ #[pat.raw, e.raw]
      vars := vars.foldl (fun vs v => if vs.contains v then vs else vs.push v) runs.vars
      cur := runs.cur.filter fun (n, _) => !vars.contains n }
  return runs

/-- Expand an `output` line `stx` that follows the stack `runs` of `prover runs` lines and has a
`witness` clause. The new state is computed from the stack. The statement and the `oracles` clause
lie outside the stack, so they cannot mention its variables. -/
private meta def expandRunsOutput (ctx : Ctx) (stx : Syntax) (runs : Runs) :
    MacroM Term := do
  let { oracles, wit, .. } := ctx
  let e : Term := ⟨stx[1]⟩
  let M : Option Term := (optArg stx[2] 2).map (⟨·⟩)
  let some (w' : Term) := (optArg stx[3] 2).map (⟨·⟩) | Macro.throwErrorAt stx proverRunFollowMsg
  let allowed := "the `witness` clause of this `output` line"
  checkOutside runs e allowed "its output statement"
  if let some M := M then
    checkOutside runs M allowed "its `oracles` clause"
  checkStale runs.cur w'
  let out ← match M with
    | some M => weakenMap M
    | none => `(OracleMap.toEmpty _)
  let comp ← bindPure runs.binds w'
  let step ← proverFun oracles wit (Syntax.node .none `null (runs.uses.push w')) comp
  `(Choreo.proverUpdate $step (Choreo.finish $out (pure $e)))

/-- The names and the stale names at the start of a scope whose oracles and witness have the names
`F` and `W`, if these are given. Rejects a name that the script already uses. -/
private meta def beginScope (names : Names) (stale : Array (Name × String)) (F W : Option Ident) :
    MacroM (Names × Array (Name × String)) := do
  let mut names := names
  let mut stale := stale
  -- A new oracle or witness may reuse the name of an old one, but not that of a `prover runs` one.
  let bound := stale.filter (·.2 == proverRunDesc)
  if let some F := F then
    checkStale bound F
    stale := stale.filter (·.1 != F.getId)
    checkFresh names F true
    names := addPrivate names F.getId "an oracle"
  if let some W := W then
    checkStale bound W
    stale := stale.filter (·.1 != W.getId)
    checkFresh names W true
    names := addPrivate names W.getId "the witness"
  return (names, stale)

/-- Expand the lines `lines` after the last move of a block: the verifier's final computation and
the `output` line. A `witness` clause of the `output` line becomes a last update of the prover's
state. -/
private meta def expandFinal (ctx : Ctx) (lines : List Syntax) : MacroM Term := do
  let (comp, M, w) ← finalComp ctx.names ctx.stale #[] lines
  let out ← match M with
    | some M => weakenMap M
    | none => `(OracleMap.toEmpty _)
  let fin ← `(Choreo.finish $out $comp)
  match w with
  | some w => do
    `(Choreo.proverUpdate $(← proverFun ctx.oracles ctx.wit w (← `(pure $w))) $fin)
  | none => pure fin

/-- The prover's function of a `prover sends` or `prover sends oracle` line `stx`, which computes
the message and the next state after the stack `runs` of `prover runs` lines. The variables of the
stack are in scope in the payload, the `witness` clause and the message name only. The message type
and the interface `using I` lie outside the stack, and the macro checks them against the stale names
before the stack and its variables. -/
private meta def sendFun (ctx : Ctx) (stx : Syntax) (runs : Runs) : MacroM Term := do
  let { oracles, wit, names, .. } := ctx
  checkStale runs.cur stx
  let isOracle := stx.getKind == ``sendOracleLine
  let a : Ident := ⟨stx[if isOracle then 3 else 2]⟩
  let X : Term := ⟨stx[if isOracle then 5 else 4]⟩
  let e : Term := ⟨stx[if isOracle then 8 else 6]⟩
  let w' : Option Term := (optArg stx[if isOracle then 9 else 7] 2).map (⟨·⟩)
  checkFresh names a isOracle
  let allowed := if isOracle then
      "the payload and `witness` clause of this `prover sends oracle` line"
    else
      "the payload and `witness` clause of this `prover sends` line"
  checkOutside runs X allowed "its message type"
  if isOracle then
    if let some I := optArg stx[6] 1 then
      checkOutside runs I allowed "its `using` interface"
  let wnew : Term := w'.getD wit
  let result : Term ← if isOracle then `(($e, $wnew)) else `(⟨$e, $wnew⟩)
  let comp ← bindPure runs.binds result
  proverFun oracles wit (Syntax.node .none `null (runs.uses ++ #[e, wnew])) comp

/-- The loop of a `repeat` line `stx`, on the statement `x₀`. `body` is the expansion of the loop's
body, and `tail` is the expansion of the lines after the loop. -/
private meta def repeatLoop (stx : Syntax) (x₀ body tail : Term) : MacroM Term := do
  let downward := stx[1].getNumArgs != 0
  let i : Ident := ⟨stx[2]⟩
  let n : Term := ⟨stx[4]⟩
  let T : Term := ⟨stx[8]⟩
  let B : Option Term := (optArg stx[9] 2).map (⟨·⟩)
  let W : Option Term := (optArg stx[10] 2).map (⟨·⟩)
  let p : Option Term := (optArg stx[11] 2).map (⟨·⟩)
  let family (t : Option Term) : MacroM Term := match t with
    | some t => `(fun ($i : ℕ) => $t)
    | none => `(Function.const ℕ _)
  if downward then
    `(Choreo.repeatDown (T := fun ($i : ℕ) => $T) (B := $(← family B)) (W := $(← family W))
        (p := $(← family p)) $n (fun ($i : Fin $n) => $body) $tail $x₀)
  else
    `(Choreo.repeatUp (T := fun ($i : ℕ) => $T) (B := $(← family B)) (W := $(← family W))
        (p := $(← family p)) $n (fun ($i : Fin $n) => $body) $tail $x₀)

mutual

/-- Bind a statement and continue with `rest`: `fun pat => withInputOracles fun F => k`. Here `k`
is the expansion of `rest` with the oracles `F` in scope and the prover's state named `W`. The
`input` line, the part up to `←` of a `run` line and an `input` line after a loop expand to it.
If the clauses give types, they become the named arguments `In` and `P` of `withInputOracles`
(see `withClauses`).

If a later line reads the current statement (a `run` line, or a `repeat` line without `from`), the
statement is bound to a fresh name `x`, and `x` is the current statement. For a name `pat` the
expansion is `fun pat => let x := pat; …`, and for any other pattern it is
`fun x => match x with | pat => …`. A public line between the two can then reuse the name of the
pattern, for example a challenge named like the input. This does not change the statement that
the `run` or `repeat` line reads. `fresh` says that `pat` is a name the macro made, which no line
can reuse, and then no extra name is bound. -/
private meta partial def bindStatement (names : Names) (stale : Array (Name × String))
    (pat : Term) (F W : Option ClauseName) (rest : List Syntax) (fresh : Bool := false) :
    MacroM Term := do
  checkClauseTypes stale [(F, "the oracles"), (W, "the witness")]
  checkStale stale pat
  let clauses := (F, W)
  let F := F.map (·.1)
  let W := W.map (·.1)
  let (names, stale) ← beginScope (names.1, names.2 ++ patternVars pat) stale F W
  let wit : Ident ← match W with
    | some w => pure w
    | none => pure (mkIdent (← Macro.addMacroScope `w))
  -- Only the first `run` or `repeat` line reads this statement: each such line ends the scope.
  let usesCur := match rest.find? readsCurrent with
    | some s => s.getKind == ``runScriptLine || (optArg s[5] 1).isNone
    | none => false
  let rebind := usesCur && !fresh
  let x : Ident := mkIdent (← Macro.addMacroScope `x)
  let cur : Term := if rebind then x else pat
  let body ← expand (Ctx.mk (F.map (#[·]) |>.getD #[]) wit names stale cur false) rest
  let body ← withClauses clauses.1 clauses.2 body
  if !rebind then `(fun $pat => $body)
  else if pat.raw.isIdent then `(fun $pat => let $x := $pat; $body)
  else `(fun $x => match $x:ident with | $pat => $body)

/-- Expand the lines of a block after its `input` line, in the state `ctx`. -/
private meta partial def expand (ctx : Ctx) : List Syntax → MacroM Term
  | [] => Macro.throwError "a protocol ends with an `output` line or a `run` line"
  | stx :: rest => do
    let { names, stale, .. } := ctx
    unless isMove stx || rest.any isMove do
      return ← expandFinal ctx (stx :: rest)
    let kind := stx.getKind
    if kind == ``runScriptLine then
      expandRun ctx stx rest
    else if kind == ``repeatLine then
      expandRepeat ctx stx rest
    else if kind == ``proverRunLine then
      expandProverRuns ctx stx rest
    else if kind == ``sendOracleLine || kind == ``sendLine then
      expandSend ctx stx (Runs.empty stale) rest
    else if kind == ``proverUpdateDetLine || kind == ``proverUpdateCompLine then
      expandUpdate ctx stx (Runs.empty stale) rest
    else
    checkStale stale stx
    if kind == ``challengeLine then
      let r : Ident := ⟨stx[3]⟩
      checkFresh names r false
      let C : Term := ⟨stx[5]⟩
      let k ← expand { ctx with names := addPublic names r.getId } rest
      `(Choreo.challenge $C fun $r => $k)
    else if kind == ``checkLine then
      let φ : Term := ⟨stx[3]⟩
      let k ← expand ctx rest
      `(Choreo.check $(checkLabel stx) (decide ($φ)) $k)
    else if kind == ``queryLine then
      let a : Ident := ⟨stx[2]⟩
      checkFresh names a false
      let h : Ident := ⟨stx[5]⟩
      let q : Term := ⟨stx[6]⟩
      let k ← expand { ctx with names := addPublic names a.getId } rest
      `(Choreo.verifierRun (VerifierComp.query $h $q) fun $(← queryBinder stx) => $k)
    else if kind == ``queryEachLine then
      let a : Ident := ⟨stx[2]⟩
      checkFresh names a false
      let (binder, comp) ← queryEachParts names stx
      let k ← expand { ctx with names := addPublic names a.getId } rest
      `(Choreo.verifierRun $comp fun $binder => $k)
    else if kind == ``runLine then
      let (binder, x) ← runBinder stx
      let names ← match x with
        | some x => do checkFresh names x false; pure (addPublic names x.getId)
        | none => pure names
      let k ← expand { ctx with names } rest
      `(Choreo.verifierRun $(⟨stx[5]⟩) fun $binder => $k)
    else Macro.throwErrorAt stx "unexpected line"

/-- Expand a `prover sends` or `prover sends oracle` line `stx`, followed by the lines `rest`.
The stack `runs` of `prover runs` lines sits right above it. The message and the next state are
computed from the stack (see `sendFun`). The variables of the stack are stale after the line,
except for one that the message is named like. -/
private meta partial def expandSend (ctx : Ctx) (stx : Syntax) (runs : Runs)
    (rest : List Syntax) : MacroM Term := do
  let { oracles, names, .. } := ctx
  let isOracle := stx.getKind == ``sendOracleLine
  let a : Ident := ⟨stx[if isOracle then 3 else 2]⟩
  let X : Term := ⟨stx[if isOracle then 5 else 4]⟩
  let msg ← sendFun ctx stx runs
  let bound : Array (Name × String) :=
    runs.vars.filterMap fun v => if v == a.getId then none else some (v, proverRunDesc)
  let ctx' := { ctx with stale := runs.cur ++ bound }
  if isOracle then
    let ctx' := { ctx' with oracles := oracles.push a, extended := true }
    let k ← expand { ctx' with names := addPrivate names a.getId "an oracle" } rest
    let I : Term ← match optArg stx[6] 1 with
      | some I => pure ⟨I⟩
      | none => `(inferInstance)
    `(Choreo.sendOracle $X $I $msg fun $a => $k)
  else
    let k ← expand { ctx' with names := addPublic names a.getId } rest
    `(Choreo.send $X (P' := fun _ => _) $msg fun $a => $k)

/-- Expand a `prover updates witness` line `stx`, followed by the lines `rest`. The stack `runs` of
`prover runs` lines sits right above it. The line `:= e` sets the state to `pure e`, and the line
`← e` to the computation `e`. The variables of the stack are stale after the line. -/
private meta partial def expandUpdate (ctx : Ctx) (stx : Syntax) (runs : Runs)
    (rest : List Syntax) : MacroM Term := do
  let { oracles, wit, .. } := ctx
  let e : Term := ⟨stx[4]⟩
  checkStale runs.cur e
  let comp ← if stx.getKind == ``proverUpdateDetLine then bindPure runs.binds e
    else bindComp runs.binds e
  let step ← proverFun oracles wit (Syntax.node .none `null (runs.uses.push e)) comp
  let k ← expand { ctx with stale := runs.cur ++ runs.vars.map (·, proverRunDesc) } rest
  `(Choreo.proverUpdate $step $k)

/-- Expand a stack of `prover runs` lines, from `stx`, followed by the lines `rest`. The line right
below the stack consumes it: a `prover sends` or `prover sends oracle` line (see `expandSend`), a
`prover updates witness` line (see `expandUpdate`) or an `output` line with a `witness` clause (see
`expandRunsOutput`). The variables of the patterns become stale for the lines after that. -/
private meta partial def expandProverRuns (ctx : Ctx) (stx : Syntax) (rest : List Syntax) :
    MacroM Term := do
  let lines := stx :: rest
  let runs ← readRuns ctx (lines.takeWhile (·.getKind == ``proverRunLine))
  let some next := (lines.dropWhile (·.getKind == ``proverRunLine)).head?
    | Macro.throwErrorAt stx proverRunFollowMsg
  let tail := (lines.dropWhile (·.getKind == ``proverRunLine)).tail
  let kind := next.getKind
  if kind == ``sendLine || kind == ``sendOracleLine then expandSend ctx next runs tail
  else if kind == ``proverUpdateDetLine || kind == ``proverUpdateCompLine then
    expandUpdate ctx next runs tail
  else if kind == ``outputLine then expandRunsOutput ctx next runs
  else Macro.throwErrorAt next proverRunFollowMsg

/-- Expand a `run` line `stx`, followed by the lines `rest`. -/
private meta partial def expandRun (ctx : Ctx) (stx : Syntax) (rest : List Syntax) :
    MacroM Term := do
  let e : Term := ⟨stx[2]⟩
  let M : Option Term := (optArg stx[3] 1).map (⟨·⟩)
  checkStale ctx.stale e
  if let some M := M then checkStale ctx.stale M
  let named : Option (Term × Option ClauseName × Option ClauseName) :=
    if stx[1].getNumArgs == 0 then none
    else some (⟨stx[1][0]⟩, clauseName stx[1][1], clauseName stx[1][2])
  if let some (pat, _, _) := named then checkStale ctx.stale pat
  let s₁ ← match M with
    | some M => `(Choreo.mapBundle ($e $(ctx.cur)) $(← weakenMap M))
    | none =>
      if ctx.extended then
        Macro.throwErrorAt stx "a `run` line after an oracle message of the block needs \
          `using M`, an oracle map from the oracles in scope to the input oracles of the script"
      else `($e $(ctx.cur))
  if rest.isEmpty then
    if named.isSome then
      Macro.throwErrorAt stx "the last line of a block is its output and names nothing: write \
        `run e`"
    return s₁
  let (pat, F, W, rest, fresh) ← outputNames named rest
  let (names, stale) := endScope ctx.names ctx.stale
  `(Choreo.bind $s₁ $(← bindStatement names stale pat F W rest fresh))

/-- Expand the body of a `repeat` line. The body is a block that starts with an `input` line, or a
single `run` line, which runs its script on the round's statement. `names` and `stale` are the
names of the block around the loop. Its oracles and witness are stale, since the body has its own
scope. Returns the expansion with the `prover runs` variables that are stale at the end of the body,
including those of nested loops: the lines after the loop may not mention them either. -/
private meta partial def expandBody (names : Names) (stale : Array (Name × String)) :
    List Syntax → MacroM (Term × Array (Name × String))
  | first :: rest => do
    if first.getKind == ``inputLine then
      checkBlock first rest
      let (pat, F, W) := inputParts first
      return (← bindStatement names stale pat F W rest, ← proverRunStale #[] rest)
    else if rest.isEmpty && isBareRun first then
      let x ← Macro.addMacroScope `x
      return (← bindStatement names stale (mkIdent x) none none [first] true, #[])
    else Macro.throwErrorAt first "the body of a `repeat` line is a single `run` line or a block \
      that starts with an `input` line"
  | [] => Macro.throwError "the body of a `repeat` line is empty"

/-- Expand a `repeat` line `stx`, followed by the lines `rest`. -/
private meta partial def expandRepeat (ctx : Ctx) (stx : Syntax) (rest : List Syntax) :
    MacroM Term := do
  let i : Ident := ⟨stx[2]⟩
  let x₀ : Term := (optArg stx[5] 1).map (⟨·⟩) |>.getD ctx.cur
  let body := stx[stx.getNumArgs - 1].getArgs.toList
  for part in [some i.raw, some stx[4], optArg stx[5] 1, some stx[8]] ++
      [stx[9], stx[10], stx[11]].map (optArg · 2) do
    if let some part := part then checkStale ctx.stale part
  if ctx.extended then
    Macro.throwErrorAt stx "a `repeat` line cannot follow an oracle message of the block: end \
      the block with an `output` line and `run` it"
  let (names, stale) := endScope ctx.names ctx.stale
  let (bodyTerm, bound) ← expandBody (addPublic names i.getId) stale body
  if rest.isEmpty then
    Macro.throwErrorAt stx "a protocol ends with an `output` line or a `run` line, not with a \
      `repeat` line"
  let (pat, F, W, rest, fresh) ← outputNames none rest
  repeatLoop stx x₀ bodyTerm (← bindStatement names (stale ++ bound) pat F W rest fresh)

end

macro_rules
  | `(protocol $lines*) => do
    match lines.toList.map (·.raw) with
    | first :: rest =>
      checkBlock first rest
      let (pat, F, W) := inputParts first
      bindStatement (#[], #[]) #[] pat F W rest
    | [] => Macro.throwError "a protocol has at least an `input` and an `output` line"

end ProtocolNotation

end Choreo

end Interactive
