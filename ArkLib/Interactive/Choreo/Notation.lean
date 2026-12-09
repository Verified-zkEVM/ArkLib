/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Basic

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

A script starts with an `input` line and ends with an `output` line. In the list, `k` is the
expansion of the remaining lines, `w` is the prover's private state (the witness) and `data` is
the data of the oracles in scope.

* `input pat, oracles F, witness w` expands to `fun pat => withInputOracles fun F => k`.
* `prover sends oracle g : X using I := e` expands to
  `Choreo.sendOracle X I (fun w data => pure (e, w)) fun g => k`.
* `prover sends a : X := e` expands to `Choreo.send X (fun w data => pure ⟨e, w⟩) fun a => k`.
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

After the last `prover sends` or `verifier sends challenge` line, queries and checks become steps
of the verifier's final computation, the second argument of `Choreo.finish`:
`VerifierComp.query h q >>= fun a => …`,
`VerifierComp.ofFn n (fun (i : Fin n) => VerifierComp.query h q) >>= fun a => …`,
`prog >>= fun v => …` and `VerifierComp.check "name" (decide φ) >>= fun _ => …`, ending in
`pure e`.

Optional parts:

* `using I` may be left out when `X` has an `OracleInterface` instance.
* A query line may give the answer type, `verifier queries a : T := h q`. A query line over
  `i < n` may give the type of each answer, `verifier queries a i : T := h q for i < n`, where `T`
  may depend on `i`; the answers then have type `(i : Fin n) → T`.
* A `verifier runs` line may give the result type, `verifier runs v : T := prog`, and may discard
  the result, `verifier runs _ := prog`.
* A check without a name is named by its source text.
* Without `oracles` on the `input` line, the input oracles are not named. Without `oracles` on the
  `output` line, the output oracles are the empty bundle (`OracleMap.toEmpty`).
* Without `witness` on the `input` line, the prover's private state is not named, and prover
  expressions cannot refer to it by name. Without `witness` on the `output` line, the prover's
  private state at the end is its state at the start.

## Names

The lines introduce names: the variables of the input pattern, the input oracles, the witness,
the names of messages, oracles, challenges, query answers and the results of `verifier runs`
lines, and the index of each query line
over `i < n`, which is bound in that line only. The names of oracles and of the witness mean
different things to the two parties.

* In a prover expression (the `:= e` of a `prover sends` line and the `witness e'` of the `output`
  line), an oracle name stands for the oracle's contents. The prover function reads them from the
  data of the oracles in scope, `let F := (OracleMap.weaken F).f data`, for each oracle whose name
  occurs in the expression. Since the test for an occurrence does not look at binders, a local
  variable of the same name inside the expression also adds this `let`, which the local variable
  then shadows.
* In a verifier line and in the `oracles M` clause of the `output` line, an oracle name stands for
  query access, an `OracleMap` from the oracles in scope. The verifier can query it but cannot
  read it.
* The witness is bound only in prover expressions.

A name that rebinds an oracle or the witness would therefore refer to the private value in prover
expressions and to the public value in verifier lines. The macro rejects it: an oracle or the
witness needs a name that no earlier line has introduced, other than as the index of a query
line, and no later line may reuse it, not even as the index of a query line. Public names (input
variables, messages, challenges, query answers and run results) may be reused; the new value
shadows the old one for both parties, as in ordinary Lean.

The clauses of the `output` line see different names. The output statement `e` is the result of
the verifier's final computation and sees the answers of the queries and the results of the
`verifier runs` lines after the last move. The `oracles M` and `witness e'` clauses lie outside
that computation, and the macro rejects them if they mention such an answer or result.

These checks look at the identifiers written in the lines, with their macro scopes, so that they
also apply to scripts that a macro writes. They are conservative. Every identifier without a dot
in the input pattern counts as a variable, including constructor names and type names in
ascriptions. In the `oracles` and `witness` clauses, any identifier with the name of a final query
answer or run result is rejected, including a local binder and a named argument `(a := e)`.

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
  that list: `withInputOracles`, `OracleMap.weaken`, `VerifierComp.ofFn`, `decide`, and
  `inferInstance` for an omitted `using` clause, which Lean resolves by instance search. It names
  a check without a label by the source text of the condition. Lean elaborates the terms written
  in a line, including any `by` blocks, as written.
* **Information flow.** In the elaborated term, `Choreo.send` and `Choreo.sendOracle` pass the
  oracle data only to the prover's message function, and the witness is only an argument of the
  prover's functions. The verifier's part of the script receives the public messages, the
  challenges, query handles, query answers and the results of `verifier runs` lines. A verifier
  line therefore has no oracle data and no witness to read: it can query an oracle through its
  handle, but the handle's data map needs the data as an argument. The program of a
  `verifier runs` line is a verifier line too: a `VerifierComp` term that receives handles, which
  the macro passes on unchanged. A reader trusts its checks as far as its definition. The verifier
  learns what the protocol makes public, which includes messages computed from the witness and the
  answers of an interface that may reveal a whole oracle. A verifier line that names the witness
  fails to elaborate, unless a variable outside the script has the same name; it then refers to
  that variable.
* **The evaluation theorem.** A protocol written in the notation should come with a theorem that
  states `Choreo.eval` of the script in ordinary Lean: on each transcript, the list of checks with
  their names and outcomes, the output statement and the output oracles. The notation does not
  generate this theorem; its author states it and proves it, usually by `rfl` or `simp`. A dropped
  check changes that list, and so do two reordered checks unless they have the same name and the
  same outcome. `Choreo.eval` does not run the prover's message functions and does not see the
  order or the number of the verifier's queries. Tests that run the honest prover and the verifier
  cover them.

The tests in `ArkLibTest/Interactive/Choreo/Notation.lean` prove evaluation theorems, prove that
scripts in the notation agree with hand-written scripts, and run an oracle script to check its
honest message, its output witness and the order of its queries.

## Main definitions

* `Choreo.OracleScript`, `Choreo.PlainScript`: the type of a script from an input statement,
  with the indices in the order a paper states a reduction.
* `Choreo.withInputOracles`: name the input oracles of a script.
* `protocol` (`Choreo.ProtocolNotation.protocolNotation`): the notation, a scoped keyword. Open
  `Interactive.Choreo.ProtocolNotation` to use it.

## Implementation notes

* Since the words of a line are non-reserved tokens, `input`, `output` and `verifier` remain
  ordinary identifiers outside the notation.
* The notation does not yet cover prover randomness, prover-state updates before the `output`
  line, or named components of a product oracle. A query to a product oracle may need its answer
  type, as in `verifier queries f₀z : F := f (Sum.inl z)`, where `F` is the answer type of the
  left component.
* `oracles M` expands to `OracleMap.weaken M`, which infers the scope that `M` starts from. A map
  built from oracle names, such as `g` or `M.comp g`, has that scope in its type. A map built
  without them, such as `OracleMap.id B`, has only a bundle in its type: give it a type of the
  form `OracleMap c.bundle B` for a scope `c`.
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
    (p : OracleProtocol) (WitIn WitOut : Type := Unit) : Type 1 :=
  StmtIn → Choreo .oracle (.base In) Out WitIn WitOut StmtOut p

/-- **A script for a plain interactive reduction.** It takes the input statement of type
`StmtIn` and describes a reduction with output statement type `StmtOut` and protocol `p`. The
prover's private state has type `WitIn` at the start and `WitOut` at the end, both `Unit` by
default. -/
abbrev PlainScript (StmtIn StmtOut : Type) (p : Protocol) (WitIn WitOut : Type := Unit) :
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

/-- `input pat, oracles F, witness w`: the script takes the input statement `pat` (a pattern), and
names the input oracles `F` and the prover's private state `w`. Both clauses are optional. -/
syntax (name := inputLine) &"input " term:max (atomic(", " &"oracles ") ident)?
  (atomic(", " &"witness ") ident)? : protocolLine

/-- `prover sends oracle g : X using I := e`: the prover sends `e : X` as an oracle, which the
verifier may query through the interface `I` but cannot read. Later lines refer to it as `g`.
`using I` may be left out when `X` has an `OracleInterface` instance. -/
syntax (name := sendOracleLine) &"prover " &"sends " &"oracle " ident " : " term
  (" using " term)? " := " term : protocolLine

/-- `prover sends a : X := e`: the prover sends the public message `e : X`, which later lines
refer to as `a`. -/
syntax (name := sendLine) &"prover " &"sends " ident " : " term " := " term : protocolLine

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
may use the answers of queries after the last move; the clauses `M` and `e'` may not. -/
syntax (name := outputLine) &"output " term (atomic(", " &"oracles ") term)?
  (atomic(", " &"witness ") term)? : protocolLine

/-- **The protocol notation.** `protocol` followed by indented lines, from an `input` line to an
`output` line, is a script of type `Choreo.OracleScript` or `Choreo.PlainScript`. See the module
documentation of `ArkLib.Interactive.Choreo.Notation` for the lines, their expansion and the rules
for names. -/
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
  | .ident _ _ v _ => if v.eraseMacroScopes.isAtomic then #[v] else #[]
  | .node _ _ args => args.foldl (fun acc a => acc ++ patternVars a) #[]
  | _ => #[]

/-- The `i`-th argument of the optional clause `opt`, if the clause is present. -/
private meta def optArg (opt : Syntax) (i : Nat) : Option Syntax :=
  if opt.getNumArgs == 0 then none else some opt[i]

/-- Whether a line is a move of the protocol: a message or a challenge. -/
private meta def isMove (s : Syntax) : Bool :=
  s.getKind == ``sendOracleLine || s.getKind == ``sendLine || s.getKind == ``challengeLine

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

/-- The label of a check line: the given string, or the source text of the condition. -/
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

/-- The binder of the result of a `verifier runs` line, with its type if the line gives one, and
the name it introduces, if it is not `_`. -/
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

/-- The verifier's final computation, from the lines after the last move: their queries and
checks, then the output statement of the `output` line. `finals` are the answers of the queries
and the results of the `verifier runs` lines before the current line, each with a description for
error messages. Returns the computation, the output oracles and the prover's final state,
if the `output` line gives them. -/
private meta partial def finalComp (names : Array (Name × String) × Array Name)
    (finals : Array (Ident × String)) :
    List Syntax → MacroM (Term × Option Term × Option Term)
  | [] => Macro.throwError "a protocol ends with an `output` line"
  | s :: rest => do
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
      let (k, M, w) ←
        finalComp (addPublic names a.getId) (finals.push (a, "the answer of a query")) rest
      let h : Ident := ⟨s[5]⟩
      let q : Term := ⟨s[6]⟩
      return (← `(VerifierComp.query $h $q >>= fun $(← queryBinder s) => $k), M, w)
    else if kind == ``queryEachLine then
      let a : Ident := ⟨s[2]⟩
      checkFresh names a false
      let (binder, comp) ← queryEachParts names s
      let (k, M, w) ←
        finalComp (addPublic names a.getId) (finals.push (a, "the answer of a query")) rest
      return (← `($comp >>= fun $binder => $k), M, w)
    else if kind == ``runLine then
      let (binder, x) ← runBinder s
      let (names, finals) ← match x with
        | some x => do
          checkFresh names x false
          pure (addPublic names x.getId, finals.push (x, "the result of a `verifier runs` line"))
        | none => pure (names, finals)
      let (k, M, w) ← finalComp names finals rest
      return (← `($(⟨s[5]⟩) >>= fun $binder => $k), M, w)
    else if kind == ``checkLine then
      let (k, M, w) ← finalComp names finals rest
      let φ : Term := ⟨s[3]⟩
      return (← `(VerifierComp.check $(checkLabel s) (decide ($φ)) >>= fun _ => $k), M, w)
    else Macro.throwErrorAt s "unexpected line"

/-- Expand the lines after the `input` line. `oracles` are the oracles in scope, `wit` names the
prover's private state, and `names` are the names of the script so far. -/
private meta partial def expand (oracles : Array Ident) (wit : Ident)
    (names : Array (Name × String) × Array Name) :
    List Syntax → MacroM Term
  | [] => Macro.throwError "a protocol ends with an `output` line"
  | stx :: rest => do
    unless isMove stx || rest.any isMove do
      let (comp, M, w) ← finalComp names #[] (stx :: rest)
      let out ← match M with
        | some M => `(OracleMap.weaken $M)
        | none => `(OracleMap.toEmpty _)
      let fin ← `(Choreo.finish $out $comp)
      return ← match w with
        | some w => do `(Choreo.proverUpdate $(← proverFun oracles wit w (← `(pure $w))) $fin)
        | none => pure fin
    let kind := stx.getKind
    if kind == ``sendOracleLine then
      let g : Ident := ⟨stx[3]⟩
      checkFresh names g true
      let X : Term := ⟨stx[5]⟩
      let e : Term := ⟨stx[8]⟩
      let I : Term ← match optArg stx[6] 1 with
        | some I => pure ⟨I⟩
        | none => `(inferInstance)
      let msg ← proverFun oracles wit e (← `(pure ($e, $wit)))
      let k ← expand (oracles.push g) wit (addPrivate names g.getId "an oracle") rest
      `(Choreo.sendOracle $X $I $msg fun $g => $k)
    else if kind == ``sendLine then
      let a : Ident := ⟨stx[2]⟩
      checkFresh names a false
      let X : Term := ⟨stx[4]⟩
      let e : Term := ⟨stx[6]⟩
      let msg ← proverFun oracles wit e (← `(pure ⟨$e, $wit⟩))
      let k ← expand oracles wit (addPublic names a.getId) rest
      `(Choreo.send $X (P' := fun _ => _) $msg fun $a => $k)
    else if kind == ``challengeLine then
      let r : Ident := ⟨stx[3]⟩
      checkFresh names r false
      let C : Term := ⟨stx[5]⟩
      let k ← expand oracles wit (addPublic names r.getId) rest
      `(Choreo.challenge $C fun $r => $k)
    else if kind == ``checkLine then
      let φ : Term := ⟨stx[3]⟩
      let k ← expand oracles wit names rest
      `(Choreo.check $(checkLabel stx) (decide ($φ)) $k)
    else if kind == ``queryLine then
      let a : Ident := ⟨stx[2]⟩
      checkFresh names a false
      let h : Ident := ⟨stx[5]⟩
      let q : Term := ⟨stx[6]⟩
      let k ← expand oracles wit (addPublic names a.getId) rest
      `(Choreo.verifierRun (VerifierComp.query $h $q) fun $(← queryBinder stx) => $k)
    else if kind == ``queryEachLine then
      let a : Ident := ⟨stx[2]⟩
      checkFresh names a false
      let (binder, comp) ← queryEachParts names stx
      let k ← expand oracles wit (addPublic names a.getId) rest
      `(Choreo.verifierRun $comp fun $binder => $k)
    else if kind == ``runLine then
      let (binder, x) ← runBinder stx
      let names ← match x with
        | some x => do checkFresh names x false; pure (addPublic names x.getId)
        | none => pure names
      let k ← expand oracles wit names rest
      `(Choreo.verifierRun $(⟨stx[5]⟩) fun $binder => $k)
    else Macro.throwErrorAt stx "unexpected line"

/-- Check the order of the lines: an `input` line first, an `output` line last, and neither
anywhere else. The error points at the first misplaced line. -/
private meta def checkOrder (first : Syntax) (rest : List Syntax) : MacroM Unit := do
  unless first.getKind == ``inputLine do
    Macro.throwErrorAt first "a protocol starts with an `input` line"
  for s in rest.dropLast do
    if s.getKind == ``inputLine then
      Macro.throwErrorAt s "`input` must be the first line"
    if s.getKind == ``outputLine then
      Macro.throwErrorAt s "`output` must be the last line"
  match rest.getLast? with
  | some last =>
    if last.getKind == ``inputLine then
      Macro.throwErrorAt last "`input` must be the first line"
    unless last.getKind == ``outputLine do
      Macro.throwErrorAt last "a protocol ends with an `output` line"
  | none => Macro.throwErrorAt first "a protocol ends with an `output` line"

macro_rules
  | `(protocol $lines*) => do
    match lines.toList.map (·.raw) with
    | first :: rest =>
      checkOrder first rest
      let pat : Term := ⟨first[1]⟩
      let F : Option Ident := (optArg first[2] 2).map (⟨·⟩)
      let W : Option Ident := (optArg first[3] 2).map (⟨·⟩)
      let mut names : Array (Name × String) × Array Name := (#[], patternVars pat)
      if let some F := F then
        checkFresh names F true
        names := addPrivate names F.getId "an oracle"
      if let some W := W then
        checkFresh names W true
        names := addPrivate names W.getId "the witness"
      let wit : Ident ← match W with
        | some w => pure w
        | none => pure (mkIdent (← Macro.addMacroScope `w))
      let body ← expand (F.map (#[·]) |>.getD #[]) wit names rest
      let body ← match F with
        | some F => `(withInputOracles fun $F => $body)
        | none => pure body
      `(fun $pat:term => $body)
    | [] => Macro.throwError "a protocol has at least an `input` and an `output` line"

end ProtocolNotation

end Choreo

end Interactive
