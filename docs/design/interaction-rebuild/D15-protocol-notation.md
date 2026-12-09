# D15. Step names and a pen-and-paper notation for protocol scripts

**Status:** Proposed: awaiting maintainer approval.
**Scope:** The names and docstrings of the `Choreo` and `VerifierComp` constructors, and the
`protocol` notation (`ArkLib/Interactive/Choreo/Notation.lean`), which writes a `Choreo` script
one step per line. Sections 1 and 2 give the motivation, sections 3 to 6 describe the code, and
section 7 lists intended work (not existing).

## 1. Motivation

A cryptographer describes one round of Sum-check like this:

```text
Input: claim t; oracle f.
1. P → V (oracle): g := roundMessage_D(f).
2. V → P: r ∈ R.
3. V queries g at D_0, …, D_{d-1} and at r, and checks Σ_i g(D_i) = t.
Output: claim g(r); oracle fix_r(f).
```

At 02b020850d the library wrote it like this (`ArkLib/ProofSystem/Sumcheck/Relative.lean:284`):

```lean
def round (k : ℕ) (t : R) :
    Choreo .oracle (.base (input R deg (k + 1))) (input R deg k) Unit Unit R
      (roundProtocol R deg) :=
  .sendOracleInterface (Message R deg) (Interpreted.messageInterface (evaluate R deg))
    (fun () f => pure (roundMessage deg D f, ())) fun g =>
  .challenge R fun r =>
  .finish ((fixFirstVar r).comp (OracleMap.fst _ _)) (roundCheck deg D g t r)
```

with the check in a separate definition that uses `VerifierComp.sumFin` and `VerifierComp.ask`.
A reader has to decode several things that the paper version does not mention:

1. **Seven type indices.** `Choreo .oracle (.base In) Out Unit Unit StmtOut p` restates the mode,
   the oracle scope, the output oracles, the prover's input and output state, the output
   statement and the protocol.
2. **The prover's function.** `fun () f => pure (…, ())` takes the prover's state `()` and the
   data of the oracles in scope `f`, wraps the result in `pure`, and pairs it with the next prover
   state `()`.
3. **Continuations.** Each step ends with `fun g =>` or `fun r =>`.
4. **Scope layout.** The output oracle `(fixFirstVar r).comp (OracleMap.fst _ _)` is correct only
   because the input oracles sit on the left of the scope after one oracle message.

The step names also said the wrong thing:

| Name at 02b020850d | Problem |
|---|---|
| `sendOracleInterface X I msg k` | The prover sends `x : X`, which the verifier may query through `I`. The name describes the interface, not the step. |
| `sendOracle` (takes an `OracleSlot`) | A second name for the same step. |
| `finish fwdMap body` | `fwdMap` is the output oracles and `body` is the verifier's final computation. |
| `guard` (in `Choreo`), `require` (in `VerifierComp`), `check` (helper) | Three names for "the verifier checks a condition". |
| `ask` (helper), `query` (constructor) | Two names for "the verifier queries an oracle". |
| `proverStep` | It updates the prover's private state; nothing is sent. |
| `verifierStep` | It runs verifier queries and checks before the last message and binds the result. |

## 2. Design constraints

1. **One semantics.** `Choreo.eval`, the projections (`Choreo.verifier`, `Choreo.oracleVerifier`,
   `Choreo.prover`, `Choreo.oracleProver`) and the security definitions stay the only meaning of a
   protocol. The notation adds no semantics.
2. **The verifier cannot read prover data.** This must hold because of types, not because a macro
   is written carefully.
3. **A reviewer can check the translation once.** The notation expands line by line into
   constructors, so that a short list documents it.
4. **Paper words.** Each line reads like a line of a paper protocol, and each word matches what
   the semantics does.

## 3. Renames in the core

| Before | After | Reason |
|---|---|---|
| `Choreo.sendOracleInterface X I msg k` | `Choreo.sendOracle X I msg k` | The step sends an oracle. |
| `Choreo.sendOracle` (takes an `OracleSlot`) | deleted | Duplicate of the above. |
| `Choreo.finish fwdMap body` | `Choreo.finish outputOracles decision` | Arguments named for what they are. |
| `Choreo.guard` | `Choreo.check` | One concept, one name. |
| `VerifierComp.require` (constructor) | `VerifierComp.checkThen` | The constructor checks, then continues; programs use the helper `VerifierComp.check`. |
| `VerifierComp.query` (constructor) | `VerifierComp.queryThen` | The constructor queries, then continues. |
| `VerifierComp.ask` (helper), `eval_ask` | `VerifierComp.query`, `eval_query` | One concept, one name. |
| `Choreo.proverStep`, `plainProve` | `Choreo.proverUpdate`, `plainProverUpdate` | Nothing is sent. |
| `Choreo.verifierStep` | `Choreo.verifierRun` | The verifier runs queries and checks and binds the result. |
| `jointRunAux_guard` | `jointRunAux_check` | Follows `Choreo.check`. |
| `OracleHandle.weaken` | `OracleMap.weaken` | Works for any oracle map from an earlier scope, not only for a handle to one slot. `h.weaken` still works on handles. |

Every constructor and smart constructor has a docstring that says what the step does, who
computes what, and what the rest of the script may depend on.

## 4. The notation

The FRI fold of `ArkLibTest/Interactive/Security/RoundByRoundKnowledgeTree.lean`, in the
notation (`ArkLibTest/Interactive/Choreo/Notation.lean`):

```lean
def friFoldPP :
    OracleScript Unit (friInSlot F).bundle (F × F) (friOutSlot F).bundle (friFoldProto F) :=
  protocol
    input (), oracles f
    verifier sends challenge α : F
    prover sends oracle g : F → F using OracleInterface.instFunction :=
      fun y => f.1 y + α * f.2 y
    verifier sends challenge z : F
    verifier queries f₀z : F := f (Sum.inl z)
    verifier queries f₁z : F := f (Sum.inr z)
    verifier queries gz : F := g z
    verifier checks "fold_consistent" : gz = f₀z + α * f₁z
    output (α, z), oracles g
```

A Sum-check round whose claim is a sum over an evaluation domain `D : Fin d → R`:

```lean
  protocol
    input (t, xs), oracles f
    prover sends oracle g : C.U using C.toInterface := roundFn f xs
    verifier sends challenge r : R
    verifier queries a i := g (D i) for i : Fin d
    verifier checks "sum" : ∑ i, a i = t
    verifier queries b := g r
    output (b, xs ++ [r]), oracles f
```

A plain fold, with a witness:

```lean
  protocol
    input (p₀, v₁), witness p₁
    verifier sends challenge r : F
    prover sends q : Fin (d + 1) → F := p₀ + r • p₁
    verifier checks "fold_eval" : ∀ i, evalCoeffs q (dom i) = evalCoeffs p₀ (dom i) + r * v₁ i
    output r, witness ()
```

`OracleScript StmtIn In StmtOut Out p` and `PlainScript StmtIn StmtOut p` list the indices in the
order a paper states a reduction: input statement, input oracles, output statement, output
oracles, protocol. The prover's input and output state types are optional trailing arguments,
`Unit` by default.

### Translation

In the list, `k` is the expansion of the remaining lines, `w` is the prover's private state and
`data` is the data of the oracles in scope.

| Line | Expands to |
|---|---|
| `input pat, oracles F, witness w` | `fun pat => withInputOracles fun F => k` |
| `prover sends oracle g : X using I := e` | `Choreo.sendOracle X I (fun w data => pure (e, w)) fun g => k` |
| `prover sends a : X := e` | `Choreo.send X (fun w data => pure ⟨e, w⟩) fun a => k` |
| `verifier sends challenge r : C` | `Choreo.challenge C fun r => k` |
| `verifier queries a := h q` | `Choreo.verifierRun (VerifierComp.query h q) fun a => k` |
| `verifier queries a i := h q for i : Fin n` | `Choreo.verifierRun (VerifierComp.ofFn n fun i => VerifierComp.query h q) fun a => k` |
| `verifier checks "name" : φ` | `Choreo.check "name" (decide φ) k` |
| `output e, oracles M, witness e'` | `Choreo.proverUpdate (fun w data => pure e') (Choreo.finish M.weaken (pure e))` |

After the last message or challenge, a query or check line becomes a step of the final
computation of `Choreo.finish` instead: `VerifierComp.query h q >>= fun a => …` and
`VerifierComp.check "name" (decide φ) >>= fun _ => …`, ending in `pure e`. The output oracle map
(`Choreo.Public.outputMap`) reruns the queries of a `verifierRun` before the last move whenever an
output oracle is queried, so scripts should put queries after the last move when they can.

Optional parts: `using I` when `X` has an `OracleInterface` instance; the answer type of a query
line (`verifier queries a : T := h q`); the name of a check, which defaults to the source text of
the condition; the `oracles` clauses (without them, the input oracles are not named and the output
oracles are the empty bundle); and the `witness` clauses (without them, the prover's state passes
through unchanged).

### Meaning of an oracle name

Each oracle has one name, and the name means what the party using it can do with it.

- In a prover expression, `f` and `g` stand for the oracles' contents. The prover function reads
  them from the scope data: `let f := (OracleMap.weaken f).f data`. It binds only the oracle names
  that occur in the expression.
- In a verifier line and in `oracles M`, they stand for query access, an `OracleMap` from the
  oracles in scope. The verifier can query them but cannot read them.

The witness is bound only in prover expressions.

The words of a line are non-reserved tokens (`&"verifier"` and so on), so `input`, `output` and
`verifier` remain ordinary identifiers. `protocol` is a scoped keyword: it parses only where
`Interactive.Choreo.ProtocolNotation` is open.

## 5. Trust

A theorem about a script is checked against the elaborated `Choreo` term, while a reader reads the
notation. If the macro mistranslated, a reader would believe a theorem about one protocol while
Lean proved it about another, and the kernel would not notice. The notation is therefore trusted
for the meaning of a script, though not for soundness: it emits ordinary terms that the kernel
checks, and it adds no axioms. The design keeps the trusted part small and checks it in three
ways.

1. **A small, syntax-directed translation.** The macro emits only constructor applications,
   lambdas and `let`s, one constructor per line, as the table in section 4 states. It runs no
   tactic, searches nothing and computes nothing at elaboration time.
2. **Information flow from types.** `Choreo.send` and `Choreo.sendOracle` give the scope data only
   to the prover's message function. The rest of the script receives the public message or a query
   handle, never the data. A verifier line that reads an oracle's contents does not type-check,
   whatever the macro does. The tests pin this: `leakOracle` writes `f.1 z` in a verifier check and
   fails to elaborate, because `f` there is an `OracleMap`. `leakWitness` mentions the witness in a
   verifier check and fails with an unknown identifier.
3. **Theorems in plain mathematics.** Each script in `ArkLibTest/Interactive/Choreo/Notation.lean`
   comes with a theorem that states its `Choreo.eval` (checks, output statement and output oracles)
   in ordinary Lean, and the tests prove that the notation's Sum-check round, FRI fold and plain
   fold have the same `eval` as the hand-written scripts, by `rfl`. A plain-fold `#eval` runs both
   honest provers and compares the runs. A dropped or reordered check makes these theorems false.

The words also match the semantics:

- `verifier sends challenge r : R` says nothing about the distribution, and neither does
  `Choreo.challenge`. The distribution comes from the challenge implementation of the security
  statement, so the notation does not say "samples uniformly".
- `verifier checks` records a named check. The verifier accepts when every check holds.

### Alternatives considered

- **A deep embedding with its own `denote`.** `Choreo` already is the deep embedding. A second one
  would need a second semantics and a proof that the two agree, which adds trusted code.
- **An indexed monad and `do` notation.** Lean's `do` needs one monad for the whole block, while
  each `Choreo` step changes the protocol index. This needs a redesign of `Choreo`, and it would
  hide which lines the prover runs and which the verifier runs.
- **A printer only.** It would fix reading goals and `#print` output but not writing scripts.
- **Function syntax for oracle maps** (`M F` for `M.comp F`, through a `CoeFun` instance). A global
  instance would change the meaning of `m x` for every oracle map, so the notation does not add
  one. Output oracles built from earlier oracles are written with `OracleMap.comp`.

## 6. Findings from the prototype, and their status

1. **Query vectors.** In the prototype, a query vector had one answer type for all indices, and
   `simp` could not rewrite the queries with `eval_ask`. `VerifierComp.ofFn` now lets the answer
   type depend on the index, so each query keeps its type `o.Resp (q i)`.
   `VerifierComp.eval_ofFn` states the checks and results, and
   `VerifierComp.eval_ofFn_of_checks_eq_nil` covers queries, which make no checks. A `simp only`
   call cannot discharge that lemma's side condition `∀ i, … = []`; proofs `rw` with it first.
2. **Product oracles need typed answers** (open). `verifier queries f₀z : F := f (Sum.inl z)`
   needs `: F`, because `(friInSlot F).Resp (Sum.inl z)` does not reduce during elaboration. Named
   components of input oracles (`oracles (f₀, f₁)`) would remove this, and need projection maps for
   `OracleInterface.instProd`.
3. **Round messages have no interface instance** (open). `using Interpreted.messageInterface
   (evaluate R deg)` is needed because the interface depends on `evaluate`. A named instance for
   `Message R deg` would remove the clause.
4. **The leak error names `f.f`** (open), because the data map of `OracleMap` is a field named
   `f`. Renaming the fields `f`, `impl` and `law` would make the message clearer.

The notation does not yet cover prover randomness, prover-state updates before the `output` line,
or several named input oracles. Each is one more row of the table.

## 7. Intended work (not existing)

1. **Rewrite `Summand.round` in the notation** once #1731 merges, with its `eval` theorem
   unchanged.
2. **An independent printer.** A command `#show_protocol s` would walk the elaborated `Choreo` term
   and print it as lines, and tests would check that printing the elaboration of a script gives back
   the script. The printer and the macro are separate code, so a bug would have to appear in both,
   in matching ways, to go unnoticed.
3. **Composition from a script.** `StageChain.Composed.consFreeSeg` takes the verifier, the
   acceptance predicate and the output map of a script as separate arguments
   (`ArkLib/ProofSystem/Sumcheck/Relative.lean:341`). An API `consScript s draw t ht` would derive
   them from the script, with the statement-independence of the output oracles as a proof
   argument. It needs its own design, since `finish` lets the output oracles depend on the
   statement.
4. **`OracleSlot` into `OracleBundle`.** A single oracle is `OracleBundle.of X I`, and
   `OracleHandle c B := OracleMap c.bundle B` would then work for any bundle. This also gives named
   components of a product oracle (finding 2).

## 8. Decisions taken

The record took these defaults; a maintainer may change them.

1. Lines use words (`prover sends oracle g : X := e`, `verifier sends challenge r : C`), not
   arrows (`P → V`, `V → P`).
2. The type keeps the name `Choreo`. `OracleScript` and `PlainScript` cover signatures.
3. The renames land first, in their own PR (#1732) on top of #1729, so that #1731 can adopt the
   new names before it merges.
