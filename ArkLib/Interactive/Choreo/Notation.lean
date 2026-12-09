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

The notation adds no semantics. Each line expands into one constructor of `Choreo`, or, after the
last message or challenge, into one step of the verifier's final computation (`Choreo.finish`).
`Choreo.eval`, the projections and the security statements remain the only meaning of a script.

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
* `verifier queries a i := h q for i : Fin n` expands to
  `Choreo.verifierRun (VerifierComp.ofFn n fun i => VerifierComp.query h q) fun a => k`.
* `verifier checks "name" : φ` expands to `Choreo.check "name" (decide φ) k`.
* `output e, oracles M, witness e'` expands to
  `Choreo.proverUpdate (fun w data => pure e') (Choreo.finish M.weaken (pure e))`.

After the last `prover sends` or `verifier sends challenge` line, queries and checks become steps
of the final computation instead: `VerifierComp.query h q >>= fun a => …`,
`VerifierComp.ofFn n (fun i => VerifierComp.query h q) >>= fun a => …` and
`VerifierComp.check "name" (decide φ) >>= fun _ => …`, ending in `pure e`.

Optional parts:

* `using I` may be left out when `X` has an `OracleInterface` instance.
* A query line may give the answer type, `verifier queries a : T := h q`, and a query line over
  `Fin n` the type of each answer, `verifier queries a i : T := h q for i : Fin n`.
* A check without a name is named by its source text.
* Without `oracles`, the input oracles are not named, and the output oracles are the empty bundle
  (`OracleMap.toEmpty`). Without `witness`, the prover's state passes through unchanged and is not
  named.

## Meaning of an oracle name

Each oracle has one name, and the name means what the party using it can do with it.

* In a prover expression (the `:= e` of a `prover sends` line and the `witness e'` of the `output`
  line), an oracle name stands for the oracle's contents. The prover function reads them from the
  scope data: `let F := (OracleMap.weaken F).f data`.
* In a verifier line and in the `oracles M` of the `output` line, an oracle name stands for query
  access, an `OracleMap` from the oracles in scope. The verifier can query it but cannot read it.

The witness is bound only in prover expressions. A verifier line that mentions it does not
elaborate.

## Trust

A theorem about a script is checked against the elaborated `Choreo` term, while a reader reads the
notation. The notation is therefore trusted for the meaning of a script, though not for
soundness: it emits ordinary terms that the kernel checks, and it adds no axioms. Three checks
limit that trust.

* **A line-by-line translation.** The macro emits constructor applications, lambdas and `let`s,
  one constructor per line, as the list above states. It runs no tactic and searches nothing.
* **Information flow from types.** `Choreo.send` and `Choreo.sendOracle` give the scope data only
  to the prover's message function, and the witness is only an argument of the prover's
  functions. The rest of the script receives the public message or a query handle, never the
  data. A verifier line that reads an oracle's contents or the witness does not elaborate,
  whatever the macro does.
* **A theorem in plain mathematics.** A protocol written in the notation comes with a theorem
  that states `Choreo.eval` of the script (its checks, output statement and output oracles) in
  ordinary Lean, proved by `rfl` or `simp`. A dropped or reordered check makes the theorem false.
  The tests in `ArkLibTest/Interactive/Choreo/Notation.lean` prove such theorems, and prove that
  scripts in the notation agree with hand-written scripts.

## Main definitions

* `Choreo.OracleScript`, `Choreo.PlainScript`: the type of a script from an input statement,
  with the indices in the order a paper states a reduction.
* `Choreo.withInputOracles`: name the input oracles of a script.
* `protocol` (`Choreo.ProtocolNotation.protocolNotation`): the notation, a scoped keyword. Open
  `Interactive.Choreo.ProtocolNotation` to use it.

## Implementation notes

* The words of a line are non-reserved tokens, so `input`, `output` and `verifier` remain
  ordinary identifiers outside the notation.
* The notation does not yet cover prover randomness, prover-state updates before the `output`
  line, or named components of a product oracle. A query to a product oracle needs its answer
  type, as in `verifier queries f₀z : F := f (Sum.inl z)`.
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

/-- `verifier queries a i : T := h q for i : Fin n`: the verifier queries the oracle `h` at `q`
for `i = 0, …, n - 1`, in this order, and names the answers `a i`. The answer type `T` is
optional. -/
syntax (name := queryEachLine) &"verifier " &"queries " ident ident (" : " term)? " := " ident
  term:max " for " ident " : " term : protocolLine

/-- `verifier checks "name" : φ`: the verifier checks the decidable proposition `φ` under the
name `"name"`, and rejects if it fails. Without a name, the check is named by the source text of
`φ`. -/
syntax (name := checkLine) &"verifier " &"checks " (str " : ")? term : protocolLine

/-- `output e, oracles M, witness e'`: the output statement is `e`, the output oracles are `M`
and the prover's private state at the end is `e'`. Both clauses are optional. -/
syntax (name := outputLine) &"output " term (atomic(", " &"oracles ") term)?
  (atomic(", " &"witness ") term)? : protocolLine

/-- **The protocol notation.** `protocol` followed by indented lines, from an `input` line to an
`output` line, is a script of type `Choreo.OracleScript` or `Choreo.PlainScript`. See the module
documentation of `ArkLib.Interactive.Choreo.Notation` for the lines and their expansion. -/
scoped syntax (name := protocolNotation) "protocol" many1Indent(protocolLine) : term

/-- Whether the identifier `n` occurs in `s`, alone or as the head of a dotted identifier such as
`n.foo`. -/
private meta partial def occurs (n : Name) (s : Syntax) : Bool :=
  match s with
  | .ident _ _ v _ => n.isPrefixOf v
  | .node _ _ args => args.any (occurs n)
  | _ => false

/-- The `i`-th argument of the optional clause `opt`, if the clause is present. -/
private meta def optArg (opt : Syntax) (i : Nat) : Option Syntax :=
  if opt.getNumArgs == 0 then none else some opt[i]

/-- Whether a line is a move of the protocol: a message or a challenge. -/
private meta def isMove (s : Syntax) : Bool :=
  s.getKind == ``sendOracleLine || s.getKind == ``sendLine || s.getKind == ``challengeLine

/-- The name of a check line: the given string, or the source text of the condition. -/
private meta def checkName (s : Syntax) : TSyntax `str :=
  match optArg s[2] 0 with
  | some n => ⟨n⟩
  | none => Syntax.mkStrLit ((s[3].reprint.getD "check").trimAscii.toString)

/-- The binder of the answer of a query line, with its type if the line gives one. -/
private meta def queryBinder (s : Syntax) : MacroM Term := do
  let a : Ident := ⟨s[2]⟩
  match optArg s[3] 1 with
  | some T => `(($a : $(⟨T⟩)))
  | none => pure a

/-- The parts of a query line over `Fin n`: the binder of the answers, with their type if the
line gives one, and the query computation `VerifierComp.ofFn n fun i => VerifierComp.query h q`.
-/
private meta def queryEachParts (s : Syntax) : MacroM (Term × Term) := do
  let a : Ident := ⟨s[2]⟩
  let i : Ident := ⟨s[3]⟩
  let h : Ident := ⟨s[6]⟩
  let q : Term := ⟨s[7]⟩
  let j : Ident := ⟨s[9]⟩
  let T : Term := ⟨s[11]⟩
  unless i.getId == j.getId do
    Macro.throwErrorAt j s!"expected the index `{i.getId}` of `{a.getId} {i.getId}`"
  let n ← match T with
    | `(Fin $n) => pure n
    | _ => Macro.throwErrorAt T "expected `Fin n`"
  let binder ← match optArg s[4] 1 with
    | some A => `(($a : Fin $n → $(⟨A⟩)))
    | none => pure a
  return (binder, ← `(VerifierComp.ofFn $n fun $i => VerifierComp.query $h $q))

/-- The prover's function for a line, `fun w data => result`, where `result` first reads from
`data` the contents of each oracle in `names` that occurs in `uses`. -/
private meta def proverFun (names : Array Ident) (wit : Ident) (uses : Syntax) (result : Term) :
    MacroM Term := do
  let mut body := result
  for n in names.reverse do
    if occurs n.getId uses then
      body ← `(let $n := (OracleMap.weaken $n).f data; $body)
  `(fun $wit data => $body)

/-- The verifier's final computation, from the lines after the last move: their queries and
checks, then the output statement of the `output` line. Returns the computation, the output
oracles and the prover's final state, if the `output` line gives them. -/
private meta partial def finalComp : List Syntax → MacroM (Term × Option Term × Option Term)
  | [] => Macro.throwError "a protocol ends with an `output` line"
  | [s] =>
    if s.getKind == ``outputLine then do
      let e : Term := ⟨s[1]⟩
      return (← `(pure $e), (optArg s[2] 2).map (⟨·⟩), (optArg s[3] 2).map (⟨·⟩))
    else Macro.throwErrorAt s "a protocol ends with an `output` line"
  | s :: rest => do
    let kind := s.getKind
    if kind == ``outputLine then
      Macro.throwErrorAt s "`output` must be the last line"
    let (k, M, w) ← finalComp rest
    if kind == ``queryLine then
      let h : Ident := ⟨s[5]⟩
      let q : Term := ⟨s[6]⟩
      return (← `(VerifierComp.query $h $q >>= fun $(← queryBinder s) => $k), M, w)
    else if kind == ``queryEachLine then
      let (binder, comp) ← queryEachParts s
      return (← `($comp >>= fun $binder => $k), M, w)
    else if kind == ``checkLine then
      let φ : Term := ⟨s[3]⟩
      return (← `(VerifierComp.check $(checkName s) (decide ($φ)) >>= fun _ => $k), M, w)
    else if kind == ``inputLine then
      Macro.throwErrorAt s "`input` must be the first line"
    else Macro.throwErrorAt s "unexpected line"

/-- Expand the lines after the `input` line. `names` are the oracles in scope and `wit` names the
prover's private state. -/
private meta partial def expand (names : Array Ident) (wit : Ident) :
    List Syntax → MacroM Term
  | [] => Macro.throwError "a protocol ends with an `output` line"
  | stx :: rest => do
    unless isMove stx || rest.any isMove do
      let (comp, M, w) ← finalComp (stx :: rest)
      let out ← match M with
        | some M => `(OracleMap.weaken $M)
        | none => `(OracleMap.toEmpty _)
      let fin ← `(Choreo.finish $out $comp)
      return ← match w with
        | some w => do `(Choreo.proverUpdate $(← proverFun names wit w (← `(pure $w))) $fin)
        | none => pure fin
    let kind := stx.getKind
    if kind == ``sendOracleLine then
      let g : Ident := ⟨stx[3]⟩
      let X : Term := ⟨stx[5]⟩
      let e : Term := ⟨stx[8]⟩
      let I : Term ← match optArg stx[6] 1 with
        | some I => pure ⟨I⟩
        | none => `(inferInstance)
      let msg ← proverFun names wit e (← `(pure ($e, $wit)))
      let k ← expand (names.push g) wit rest
      `(Choreo.sendOracle $X $I $msg fun $g => $k)
    else if kind == ``sendLine then
      let a : Ident := ⟨stx[2]⟩
      let X : Term := ⟨stx[4]⟩
      let e : Term := ⟨stx[6]⟩
      let msg ← proverFun names wit e (← `(pure ⟨$e, $wit⟩))
      let k ← expand names wit rest
      `(Choreo.send $X (P' := fun _ => _) $msg fun $a => $k)
    else if kind == ``challengeLine then
      let r : Ident := ⟨stx[3]⟩
      let C : Term := ⟨stx[5]⟩
      let k ← expand names wit rest
      `(Choreo.challenge $C fun $r => $k)
    else if kind == ``checkLine then
      let φ : Term := ⟨stx[3]⟩
      let k ← expand names wit rest
      `(Choreo.check $(checkName stx) (decide ($φ)) $k)
    else if kind == ``queryLine then
      let h : Ident := ⟨stx[5]⟩
      let q : Term := ⟨stx[6]⟩
      let k ← expand names wit rest
      `(Choreo.verifierRun (VerifierComp.query $h $q) fun $(← queryBinder stx) => $k)
    else if kind == ``queryEachLine then
      let (binder, comp) ← queryEachParts stx
      let k ← expand names wit rest
      `(Choreo.verifierRun $comp fun $binder => $k)
    else if kind == ``inputLine then
      Macro.throwErrorAt stx "`input` must be the first line"
    else if kind == ``outputLine then
      Macro.throwErrorAt stx "`output` must be the last line"
    else Macro.throwErrorAt stx "unexpected line"

macro_rules
  | `(protocol $lines*) => do
    match lines.toList.map (·.raw) with
    | first :: rest =>
      unless first.getKind == ``inputLine do
        Macro.throwErrorAt first "a protocol starts with an `input` line"
      let pat : Term := ⟨first[1]⟩
      let F : Option Ident := (optArg first[2] 2).map (⟨·⟩)
      let wit : Ident ← match optArg first[3] 2 with
        | some w => pure ⟨w⟩
        | none => pure (mkIdent (← Macro.addMacroScope `w))
      let body ← expand (F.map (#[·]) |>.getD #[]) wit rest
      let body ← match F with
        | some F => `(withInputOracles fun $F => $body)
        | none => pure body
      `(fun $pat:term => $body)
    | [] => Macro.throwError "a protocol has at least an `input` and an `output` line"

end ProtocolNotation

end Choreo

end Interactive
