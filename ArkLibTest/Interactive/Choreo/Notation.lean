/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Choreo.Notation
import ArkLibTest.Interactive.Choreo.Basic
import ArkLibTest.Interactive.Security.RoundByRoundKnowledgeTree

/-!
# Tests for the protocol notation

Each script below is written in the `protocol` notation and checked in up to three ways:

* against a hand-written script from the existing tests, by proving that both have the same
  `Choreo.eval` on every transcript, or the same honest run;
* by a theorem that states `Choreo.eval` of the script in ordinary Lean;
* by running the honest prover and the verifier.

1. One round of oracle Sum-check, against `Choreo.BasicTests.sumcheckRoundScript`.
2. The same round with the sum over an evaluation domain `D : Fin d → R`, which exercises the
   query line over `i < d` and `VerifierComp.eval_ofFn`.
3. The FRI fold, against `Security.RoundByRoundKnowledgeTreeTests.friFoldChoreo`, also written by
   a macro.
4. The plain fold with a witness, against `Security.RoundByRoundKnowledgeTreeTests.plainFoldChoreo`,
   including a run of the honest prover whose private witness differs from the public values.
5. A check without a name, which the notation names by its source text.
6. Query lines over `i < n` with answer types, before and after the last move, including answer
   types that depend on `i`.
7. A run of an oracle script: the honest message reads the oracle and the witness, the output
   witness uses the input statement, and the verifier makes its queries in order and stops at a
   failed check.
8. `verifier runs` lines. The FRI fold with its check as a verifier program has the same
   evaluation as `friFoldPP`. A program before and after the last move comes with an evaluation
   theorem.
9. Scripts that must not elaborate. They include a verifier line that reads an oracle's contents
   or the witness, and reused names of oracles and of the witness. They also include a query answer
   or a run result after the last move in the `witness` clause, and malformed scripts. The name
   checks also apply to scripts that a macro writes.
10. Types on the `oracles` and `witness` clauses of `input` and `run` lines. In the tested cases a
    script with types equals the script without them by `rfl`. Without a type for the whole script,
    the types let Lean
    elaborate a prover expression that reads an input oracle, and a query after a `run` line whose
    script is polymorphic in its bundle. The same scripts without them fail. A type can change
    how Lean resolves a name below it, and the script then differs from the one without the type.
    A type that does not match is a type error. The name checks reject a type that mentions the
    oracle or witness name of its own line, or an oracle or witness name from before a `run` line,
    and a typed name that reuses another name. The statement pattern of the line is in scope in
    its types.
11. Tuples of oracle handles in the `oracles` clause of the `output` line and in the `using`
    clause of a `run` line. A script with a tuple of two or three handles equals by `rfl` the
    hand-written script with the right-nested pair of the weakened handles. A tuple component
    that names a query answer after the last move is rejected. A run of a script with three
    output oracles reads each component of the output data. It also answers one query to each
    component through the verifier's output map.
12. Prover sampling and witness updates (`prover samples`, `, witness w'`). Scripts equal by `rfl`
    the raw `Choreo.send` and `Choreo.sendOracle` terms, also with a witness of a new type.
    Rejected: a `prover samples` line without a `prover sends` line below it, a pattern that is
    not an identifier, `_`, `⟨...⟩`, tuple or ascription, and a later mention of a sampled
    variable, also in a type. Only binders are sampled variables: `Bool` in `(b : Bool)` is free.

## References

* `ArkLib.Interactive.Choreo.Notation`: the syntax under test.
-/

open Interactive Interactive.Choreo Interaction OracleComp
open scoped Interactive.Choreo.ProtocolNotation

namespace Choreo.NotationTests

open Choreo.BasicTests Security.RoundByRoundKnowledgeTreeTests

/-! ### 1. One round of oracle Sum-check -/

section SumcheckRound

variable {R : Type} [CommRing R] [DecidableEq R]

/-- The oracle protocol of one Sum-check round: an oracle message, then a challenge. -/
abbrev sumcheckRoundProtocolSpec (C : UnivCarrier R) : OracleProtocolSpec :=
  OracleProtocolSpec.oracle C.U C.toInterface
    (OracleProtocolSpec.challenge R OracleProtocolSpec.done)

/-- `sumcheckRoundScript` in the notation. -/
def sumcheckRoundPP (C : UnivCarrier R) (n : ℕ) (roundFn : EvalFn R n → List R → C.U) :
    OracleScript (R × List R) (mvSlot R n).bundle (R × List R) (mvSlot R n).bundle
      (sumcheckRoundProtocolSpec C) :=
  protocol
    input (t, xs), oracles f
    prover sends oracle g : C.U using C.toInterface := roundFn f xs
    verifier sends challenge r : R
    verifier queries v₀ := g 0
    verifier queries v₁ := g 1
    verifier checks "sum_eq_claim" : v₀ + v₁ = t
    verifier queries vr := g r
    output (vr, xs ++ [r]), oracles f

/-- The notation's round and `sumcheckRoundScript` have the same evaluation. -/
example (C : UnivCarrier R) (n : ℕ) (roundFn : EvalFn R n → List R → C.U) (t : R) (xs : List R)
    (f : EvalFn R n) (g : C.U) (r : R) :
    (sumcheckRoundPP C n roundFn (t, xs)).eval f ⟨g, ⟨r, ⟨⟩⟩⟩ =
      (sumcheckRoundScript C n roundFn (OracleMap.id _) (t, xs)).eval f ⟨g, ⟨r, ⟨⟩⟩⟩ :=
  rfl

/-- On the transcript `(g, r)`, the round checks `g(0) + g(1) = t` and outputs the claim `g(r)`
about `xs ++ [r]`, with the input oracle `f` unchanged. -/
theorem eval_sumcheckRoundPP (C : UnivCarrier R) (n : ℕ) (roundFn : EvalFn R n → List R → C.U)
    (t : R) (xs : List R) (f : EvalFn R n) (g : C.U) (r : R) :
    (sumcheckRoundPP C n roundFn (t, xs)).eval f ⟨g, ⟨r, ⟨⟩⟩⟩ =
      ([⟨"sum_eq_claim", decide (C.evalAt g 0 + C.evalAt g 1 = t)⟩],
        (C.evalAt g r, xs ++ [r]), f) :=
  rfl

end SumcheckRound

/-! ### 2. A Sum-check round over an evaluation domain -/

section SumcheckRoundDomain

variable {R : Type} [CommRing R] [DecidableEq R]

/-- One round of Sum-check whose claim is a sum over the evaluation domain `D`: the verifier
queries `g` at every point of `D` and checks that the answers sum to `t`. -/
def sumcheckRoundDomainPP (C : UnivCarrier R) (n : ℕ) (roundFn : EvalFn R n → List R → C.U)
    {d : ℕ} (D : Fin d → R) :
    OracleScript (R × List R) (mvSlot R n).bundle (R × List R) (mvSlot R n).bundle
      (sumcheckRoundProtocolSpec C) :=
  protocol
    input (t, xs), oracles f
    prover sends oracle g : C.U using C.toInterface := roundFn f xs
    verifier sends challenge r : R
    verifier queries a i := g (D i) for i < d
    verifier checks "sum" : ∑ i, a i = t
    verifier queries b := g r
    output (b, xs ++ [r]), oracles f

/-- On the transcript `(g, r)`, the round checks `∑ i, g(D i) = t` and outputs the claim `g(r)`
about `xs ++ [r]`. The `d` queries make no checks of their own. -/
theorem eval_sumcheckRoundDomainPP (C : UnivCarrier R) (n : ℕ)
    (roundFn : EvalFn R n → List R → C.U) {d : ℕ} (D : Fin d → R) (t : R) (xs : List R)
    (f : EvalFn R n) (g : C.U) (r : R) :
    (sumcheckRoundDomainPP C n roundFn D (t, xs)).eval f ⟨g, ⟨r, ⟨⟩⟩⟩ =
      ([⟨"sum", decide (∑ i, C.evalAt g (D i) = t)⟩], (C.evalAt g r, xs ++ [r]), f) := by
  simp only [sumcheckRoundDomainPP, withInputOracles, Choreo.eval, VerifierComp.eval_monadBind]
  rw [VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ => rfl]
  simp only [VerifierComp.eval_check, VerifierComp.eval_query, VerifierComp.eval_monadPure,
    List.nil_append, List.append_nil]
  rfl

end SumcheckRoundDomain

/-! ### 3. The FRI fold -/

section FriFold

variable (F : Type) [Field F] [DecidableEq F]

/-- `friFoldChoreo` in the notation. -/
def friFoldPP :
    OracleScript Unit (friInSlot F).bundle (F × F) (friOutSlot F).bundle (friFoldProtocolSpec F) :=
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

/-- The notation's fold and `friFoldChoreo` have the same evaluation. -/
example (f : (F → F) × (F → F)) (α z : F) (g : F → F) :
    (friFoldPP F ()).eval f ⟨α, ⟨g, ⟨z, ⟨⟩⟩⟩⟩ = (friFoldChoreo F ()).eval f ⟨α, ⟨g, ⟨z, ⟨⟩⟩⟩⟩ :=
  rfl

/-- The fold without the `using` clause: the interface of `F → F` comes from the instance
`OracleInterface.instFunction`, and the evaluation is the same. The prover's expression reads the
input oracles through the dotted names `f.fst` and `f.snd`. -/
def friFoldInferredPP :
    OracleScript Unit (friInSlot F).bundle (F × F) (friOutSlot F).bundle (friFoldProtocolSpec F) :=
  protocol
    input (), oracles f
    verifier sends challenge α : F
    prover sends oracle g : F → F := fun y => f.fst y + α * f.snd y
    verifier sends challenge z : F
    verifier queries f₀z : F := f (Sum.inl z)
    verifier queries f₁z : F := f (Sum.inr z)
    verifier queries gz : F := g z
    verifier checks "fold_consistent" : gz = f₀z + α * f₁z
    output (α, z), oracles g

example (f : (F → F) × (F → F)) (α z : F) (g : F → F) :
    (friFoldInferredPP F ()).eval f ⟨α, ⟨g, ⟨z, ⟨⟩⟩⟩⟩ =
      (friFoldChoreo F ()).eval f ⟨α, ⟨g, ⟨z, ⟨⟩⟩⟩⟩ :=
  rfl

/-- On the transcript `(α, g, z)`, the fold checks `g(z) = f₀(z) + α f₁(z)`, outputs `(α, z)` and
forwards `g`. -/
theorem eval_friFoldPP (f₀ f₁ g : F → F) (α z : F) :
    (friFoldPP F ()).eval (f₀, f₁) ⟨α, ⟨g, ⟨z, ⟨⟩⟩⟩⟩ =
      ([⟨"fold_consistent", decide (g z = f₀ z + α * f₁ z)⟩], (α, z), g) :=
  rfl

end FriFold

/-- The FRI fold over `ℚ`, written by a macro. Inside a quotation, Lean adds the quotation's macro
scopes to every name, and the dotted names `f.fst` and `f.snd` must still read the input oracles. -/
local macro "quotedFriFold" : term => `(
  protocol
    input (), oracles f
    verifier sends challenge α : ℚ
    prover sends oracle g : ℚ → ℚ := fun y => f.fst y + α * f.snd y
    verifier sends challenge z : ℚ
    verifier queries f₀z : ℚ := f (Sum.inl z)
    verifier queries f₁z : ℚ := f (Sum.inr z)
    verifier queries gz : ℚ := g z
    verifier checks "fold_consistent" : gz = f₀z + α * f₁z
    output (α, z), oracles g)

/-- The macro writes the same script as `friFoldInferredPP`. -/
example :
    (quotedFriFold :
      OracleScript Unit (friInSlot ℚ).bundle (ℚ × ℚ)
        (friOutSlot ℚ).bundle (friFoldProtocolSpec ℚ)) =
      friFoldInferredPP ℚ :=
  rfl

/-! ### 4. The plain fold, with a witness -/

section PlainFold

variable (F : Type) [Field F] [DecidableEq F] {n d : ℕ} (dom : Fin n → F)

/-- `plainFoldChoreo` in the notation. The prover holds `p₁` until the end. -/
def plainFoldPP :
    PlainScript ((Fin (d + 1) → F) × (Fin n → F)) F (plainFoldProtocolSpec F d) (Fin (d + 1) → F) :=
  protocol
    input (p₀, v₁), witness p₁
    verifier sends challenge r : F
    prover sends q : Fin (d + 1) → F := p₀ + r • p₁
    verifier checks "fold_eval" : ∀ i, evalCoeffs q (dom i) = evalCoeffs p₀ (dom i) + r * v₁ i
    output r, witness ()

/-- The notation's fold and `plainFoldChoreo` have the same evaluation. -/
example (p₀ : Fin (d + 1) → F) (v₁ : Fin n → F) (tr : Transcript (plainFoldProtocolSpec F d)) :
    (plainFoldPP F dom (p₀, v₁)).eval () tr = (plainFoldChoreo F dom (p₀, v₁)).eval () tr :=
  rfl

/-- On the transcript `(r, q)`, the fold checks `q(dom i) = p₀(dom i) + r v₁(i)` for every `i` and
outputs `r`. -/
theorem eval_plainFoldPP (p₀ : Fin (d + 1) → F) (v₁ : Fin n → F) (r : F)
    (q : Fin (d + 1) → F) :
    (plainFoldPP F dom (p₀, v₁)).eval () ⟨r, ⟨q, ⟨⟩⟩⟩ =
      ([⟨"fold_eval", decide (∀ i, evalCoeffs q (dom i) = evalCoeffs p₀ (dom i) + r * v₁ i)⟩],
        r, ()) :=
  rfl

/-- The challenge handler that answers the one challenge of `plainFoldProtocolSpec` with `r`. -/
def plainFoldChallenge (r : F) :
    QueryImpl (challengeSpec plainRoles (plainFoldProtocolSpec F d)) Id :=
  ⟨fun
    | ⟨.inl ⟨⟩, _⟩ => pure r
    | ⟨.inr ⟨_, .inl ⟨⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, _⟩ => n.elim⟩

/-- The honest run of a plain fold script over `ℚ` with `d = 1`, on the statement `p₀ = 2`,
`v₁ = ![9]`, the witness `p₁ = 5 + 2X`, the domain `dom = ![2]` and the challenge `3`. It returns
the challenge, the two coefficients of the message, the prover's output statement and the
verifier's output statement. The public `v₁` is `p₁(2)`. No public value equals a coefficient of
`p₁`, and a message computed from a public value in place of `p₁` would therefore differ. -/
def plainFoldRun (s : PlainScript ((Fin 2 → ℚ) × (Fin 1 → ℚ)) ℚ (plainFoldProtocolSpec ℚ 1)
    (Fin 2 → ℚ)) :
    Option (ℚ × ℚ × ℚ × ℚ × ℚ) :=
  let handler : QueryImpl
      (unifSpec + (([]ₒ : OracleSpec PEmpty.{1}) +
        challengeSpec plainRoles (plainFoldProtocolSpec ℚ 1))) Id :=
    detUnifImpl + ((⟨fun q => q.elim⟩ : QueryImpl ([]ₒ : OracleSpec PEmpty.{1}) Id) +
      plainFoldChallenge ℚ 3)
  (Id.run (simulateQ handler
    ((Interactive.Choreo.reduction s).run (![2, 0], ![9]) ![5, 2]).run)).map
    fun x => (x.1.1, x.1.2.1 0, x.1.2.1 1, x.2.1.1, x.2.2)

-- The honest prover sends `q = p₀ + 3 • p₁ = 17 + 6X`, the check `q(2) = p₀(2) + 3 * 9` holds
-- (`29 = 29`), and both parties output the challenge `3`.
/-- info: true -/
#guard_msgs in
#eval plainFoldRun (plainFoldPP ℚ ![2]) == some (3, 17, 6, 3, 3)

-- The hand-written script runs the same way.
/-- info: true -/
#guard_msgs in
#eval plainFoldRun (plainFoldPP ℚ ![2]) == plainFoldRun (plainFoldChoreo ℚ ![2])

end PlainFold

/-! ### 5. A check without a name -/

/-- The plain protocol with one message `a : ℕ`. -/
abbrev oneMessageProtocolSpec : ProtocolSpec := ProtocolSpec.message ℕ fun _ => ProtocolSpec.done

/-- A script whose check has no name. -/
def unnamedCheckPP : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover sends a : ℕ := w
    verifier checks a + 1 = t
    output a

-- The check is named by its source text.
/-- info: true -/
#guard_msgs in
#eval
  let tr : Transcript oneMessageProtocolSpec := ⟨(4 : ℕ), ⟨⟩⟩
  ((unnamedCheckPP 5).eval () tr).1.map (fun c => (c.name, c.holds)) == [("a + 1 = t", true)]

/-! ### 6. Query lines over `i < n` with answer types -/

section QueryVectors

/-- An oracle `ℕ → ℕ`, queried at a point. -/
abbrev natSlot : OracleSlot := ⟨ℕ → ℕ, inferInstance⟩

/-- A script with a query line over `i < 2` before the challenge and one over `i < 3` after it,
both with the answer type `ℕ`. -/
def queryVectorPP :
    OracleScript Unit natSlot.bundle (ℕ × ℕ) .empty
      (OracleProtocolSpec.challenge ℕ OracleProtocolSpec.done) :=
  protocol
    input (), oracles f
    verifier queries a i : ℕ := f i.val for i < 2
    verifier sends challenge r : ℕ
    verifier queries b i : ℕ := f (r + i.val) for i < 3
    output (a 1, b 2)

/-- On the challenge `r`, the script outputs `(f 1, f (r + 2))` and makes no checks. -/
theorem eval_queryVectorPP (f : ℕ → ℕ) (r : ℕ) :
    (queryVectorPP ()).eval f ⟨r, ⟨⟩⟩ = ([], (f 1, f (r + 2)), ()) :=
  rfl

/-- The answer type at the point `i : Fin 2`: `ℕ` at `0` and `Bool` at `1`. -/
abbrev depAnswer (i : Fin 2) : Type := if i.val = 0 then ℕ else Bool

/-- The oracle interface of a dependent function on `Fin 2`, queried at a point. -/
abbrev depInterface : OracleInterface ((i : Fin 2) → depAnswer i) where
  Query := Fin 2
  spec := depAnswer
  answer f i := f i

/-- An oracle whose answer type depends on the query. -/
abbrev depSlot : OracleSlot := ⟨(i : Fin 2) → depAnswer i, depInterface⟩

/-- A query line over `i < 2` whose answer type `depAnswer i` depends on `i`. -/
def dependentQueryPP : OracleScript Unit depSlot.bundle (ℕ × Bool) .empty OracleProtocolSpec.done :=
  protocol
    input (), oracles f
    verifier queries a i : depAnswer i := f i for i < 2
    output ((a 0 : ℕ), (a 1 : Bool))

/-- The script outputs the oracle's values at `0` and `1`. -/
theorem eval_dependentQueryPP (f : (i : Fin 2) → depAnswer i) :
    (dependentQueryPP ()).eval f ⟨⟩ = ([], ((f 0 : ℕ), (f 1 : Bool)), ()) :=
  rfl

end QueryVectors

/-! ### 7. A run of an oracle script -/

section Run

/-- The protocol of `runPP`: one public message `a : ℕ`. -/
abbrev runProtocolSpec : OracleProtocolSpec :=
    OracleProtocolSpec.message ℕ fun _ => OracleProtocolSpec.done

/-- A script whose honest message reads the input oracle and the witness, whose verifier queries
the oracle before and after a check, and whose output witness uses the input statement. The
input statement `t`, the query answers `x` and `y` and the witness `w` are all distinct in the
runs below. -/
def runPP : OracleScript ℕ natSlot.bundle ℕ natSlot.bundle runProtocolSpec ℕ ℕ :=
  protocol
    input t, oracles f, witness w
    prover sends a : ℕ := f w + w
    verifier queries x : ℕ := f (1 : ℕ)
    verifier checks "first" : x = t + 1
    verifier queries y : ℕ := f a
    output x + y, oracles f, witness t + w

/-- On the message `a`, the script checks `f 1 = t + 1`, outputs `f 1 + f a` and forwards `f`. -/
theorem eval_runPP (t : ℕ) (f : ℕ → ℕ) (a : ℕ) :
    (runPP t).eval f ⟨a, ⟨⟩⟩ = ([⟨"first", decide (f 1 = t + 1)⟩], f 1 + f a, f) :=
  rfl

/-- The challenge handler of `runProtocolSpec`, which has no challenges. -/
def runChallenges : QueryImpl (challengeSpec oracleRoles runProtocolSpec) Id where
  toFun
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, n⟩, _⟩ => n.elim

/-- The honest run of `runPP` on the statement `t`, the oracle `q ↦ 10 + q` and the witness `w`:
the honest message, the prover's output statement and final witness, and the verifier's output
statement, `none` if it rejects. -/
def runHonest (t w : ℕ) : ℕ × ℕ × ℕ × Option ℕ :=
  let o := Id.run (simulateQ (detUnifImpl + runChallenges)
    ((Interactive.Choreo.oracleReduction runPP).runOutcome t (fun q => 10 + q) w))
  (o.1.1, o.2.1.1.1, o.2.1.2, o.2.2.map Prod.fst)

-- With `t = 10` and `w = 3`: the message is `f 3 + 3 = 16`, the check `f 1 = 11` holds, both
-- parties output `f 1 + f 16 = 37`, and the prover's final witness is `t + w = 13`.
/-- info: true -/
#guard_msgs in
#eval runHonest 10 3 == (16, 37, 13, some 37)

-- The message depends on the witness: with `w = 5` it is `f 5 + 5 = 20`.
/-- info: true -/
#guard_msgs in
#eval runHonest 10 5 == (20, 41, 15, some 41)

-- With `t = 11` the check fails and the verifier rejects. The prover's output does not depend on
-- the verifier's checks.
/-- info: true -/
#guard_msgs in
#eval runHonest 11 3 == (16, 37, 14, none)

/-- The oracle `q ↦ 10 + q`, which records each query in its state. -/
def loggingOracle : QueryImpl natSlot.bundle.spec (StateM (List ℕ)) where
  toFun q := do
    modify (· ++ [q])
    pure (10 + q)

/-- The verifier of `runPP` on the statement `t` and the message `a`, run against
`loggingOracle`: its output statement, `none` if it rejects, and the queries it made, in order. -/
def runQueries (t a : ℕ) : Option ℕ × List ℕ :=
  let v : VerifierComp (.base natSlot.bundle) ℕ :=
    (runPP t).toPublic.compile ⟨a, ⟨⟩⟩ (OracleMap.id natSlot.bundle)
      (OracleMap.toEmpty natSlot.bundle)
  (simulateQ loggingOracle (v.run (OracleMap.id natSlot.bundle)).run).run []

-- The verifier queries `1`, checks, then queries the message `16`.
/-- info: true -/
#guard_msgs in
#eval runQueries 10 16 == (some 37, [1, 16])

-- When the check fails, the verifier rejects before its second query.
/-- info: true -/
#guard_msgs in
#eval runQueries 11 16 == (none, [1])

end Run

/-! ### 8. Verifier programs -/

section Programs

variable (F : Type) [Field F] [DecidableEq F]

/-- The check of the FRI fold as a verifier program: query `f₀`, `f₁` and `g` at `z`, check
`g(z) = f₀(z) + α f₁(z)` and return `g(z)`. The handles may come from earlier scopes. -/
def foldCheck {c₀ c₁ c : OracleScope} [PrefixOf c₀ c] [PrefixOf c₁ c]
    (f : OracleHandle c₀ (friInSlot F)) (g : OracleHandle c₁ ⟨F → F, inferInstance⟩) (α z : F) :
    VerifierComp c F := do
  let f₀z : F ← VerifierComp.query f (Sum.inl z)
  let f₁z : F ← VerifierComp.query f (Sum.inr z)
  let gz : F ← VerifierComp.query g z
  VerifierComp.check "fold_consistent" (decide (gz = f₀z + α * f₁z))
  pure gz

/-- `friFoldPP` with its queries and its check in the program `foldCheck`. -/
def friFoldRunPP :
    OracleScript Unit (friInSlot F).bundle (F × F) (friOutSlot F).bundle (friFoldProtocolSpec F) :=
  protocol
    input (), oracles f
    verifier sends challenge α : F
    prover sends oracle g : F → F := fun y => f.1 y + α * f.2 y
    verifier sends challenge z : F
    verifier runs _ := foldCheck F f g α z
    output (α, z), oracles g

/-- The two scripts have the same evaluation, since the program's check is the check of
`friFoldPP`. -/
example (f : (F → F) × (F → F)) (α z : F) (g : F → F) :
    (friFoldRunPP F ()).eval f ⟨α, ⟨g, ⟨z, ⟨⟩⟩⟩⟩ = (friFoldPP F ()).eval f ⟨α, ⟨g, ⟨z, ⟨⟩⟩⟩⟩ :=
  rfl

/-- A verifier program on an oracle `ℕ → ℕ`: query it at `x` and `x + 1`, check that the values
increase and return their sum. -/
def sumNext {c₀ c : OracleScope} [PrefixOf c₀ c] (f : OracleHandle c₀ natSlot) (x : ℕ) :
    VerifierComp c ℕ := do
  let a : ℕ ← VerifierComp.query f x
  let b : ℕ ← VerifierComp.query f (x + 1)
  VerifierComp.check "increasing" (decide (a ≤ b))
  pure (a + b)

/-- A script that runs `sumNext` before the challenge, at the input `x`, and after it, at the
challenge `r`. The first result is public and goes into the output statement. -/
def runAroundMovePP :
    OracleScript ℕ natSlot.bundle (ℕ × ℕ) .empty
      (OracleProtocolSpec.challenge ℕ OracleProtocolSpec.done) :=
  protocol
    input x, oracles f
    verifier runs s : ℕ := sumNext f x
    verifier sends challenge r : ℕ
    verifier runs t := sumNext f r
    output (s, t)

/-- On the challenge `r`, the script makes the check of each run in order and outputs the two
sums. -/
theorem eval_runAroundMovePP (f : ℕ → ℕ) (x r : ℕ) :
    (runAroundMovePP x).eval f ⟨r, ⟨⟩⟩ =
      ([⟨"increasing", decide (f x ≤ f (x + 1))⟩, ⟨"increasing", decide (f r ≤ f (r + 1))⟩],
        (f x + f (x + 1), f r + f (r + 1)), ()) :=
  rfl

end Programs

/-! ### 9. Scripts that must not elaborate -/

section Rejected

variable (F : Type) [Field F] [DecidableEq F]

-- In a verifier line `f` is query access to the input oracles, not the pair of functions, and the
-- verifier cannot read `f.1 z`. Lean reads `f.1` as `f.f`, the data map of the oracle map `f`,
-- which needs the oracle data as its argument. The test requires only the start of the error.
/--
error: Application type mismatch: The argument
  z
has type
  F
but is expected to have type
-/
#guard_msgs (error, drop warning, substring := true) in
def leakOracle :
    OracleScript Unit (friInSlot F).bundle (F × F) (friOutSlot F).bundle (friFoldProtocolSpec F) :=
  protocol
    input (), oracles f
    verifier sends challenge α : F
    prover sends oracle g : F → F using OracleInterface.instFunction :=
      fun y => f.1 y + α * f.2 y
    verifier sends challenge z : F
    verifier queries gz := g z
    verifier checks "leak" : gz = f.1 z + α * f.2 z
    output (α, z), oracles g

-- A verifier line cannot mention the witness `p₁`, which is bound only in prover expressions.
/-- error: Unknown identifier `p₁` -/
#guard_msgs (error, drop warning) in
def leakWitness {n d : ℕ} :
    PlainScript ((Fin (d + 1) → F) × (Fin n → F)) F (plainFoldProtocolSpec F d) (Fin (d + 1) → F) :=
  protocol
    input (p₀, _v₁), witness p₁
    verifier sends challenge r : F
    prover sends q : Fin (d + 1) → F := p₀ + r • p₁
    verifier checks "leak" : q = p₀ + r • p₁
    output r, witness ()

/-- error: a protocol ends with an `output` line or a `run` line -/
#guard_msgs (error, drop warning) in
def noOutput : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover sends a : ℕ := w
    verifier checks a = t

/-- error: `output` must be the last line -/
#guard_msgs (error, drop warning) in
def outputNotLast : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    output t
    prover sends a : ℕ := w

/-- error: expected the index `i` of `a i` -/
#guard_msgs (error, drop warning) in
def wrongIndex {R : Type} [CommRing R] (C : UnivCarrier R) (n : ℕ)
    (roundFn : EvalFn R n → List R → C.U) {d : ℕ} (D : Fin d → R) :
    OracleScript (R × List R) (mvSlot R n).bundle (R × List R) (mvSlot R n).bundle
      (sumcheckRoundProtocolSpec C) :=
  protocol
    input (_t, xs), oracles f
    prover sends oracle g : C.U using C.toInterface := roundFn f xs
    verifier sends challenge r : R
    verifier queries a i := g (D i) for j < d
    output (r, xs), oracles f

-- A message cannot reuse the name of the witness. Otherwise the prover's expressions would read the
-- private `w` and the verifier's lines the public one.
/--
error: `w` already names the witness. A script cannot reuse the name of an oracle or of the
witness, because prover expressions and verifier lines read it differently.
-/
#guard_msgs (error, drop warning) in
def reuseWitness :
    PlainScript Unit (ℕ × ℕ)
      (ProtocolSpec.message ℕ fun _ => ProtocolSpec.message ℕ fun _ => ProtocolSpec.done) ℕ ℕ :=
  protocol
    input (), witness w
    prover sends w : ℕ := w + 1
    prover sends a : ℕ := w + 2
    output (w, a), witness w

-- A query answer cannot reuse the name of an oracle.
/--
error: `f` already names an oracle. A script cannot reuse the name of an oracle or of the
witness, because prover expressions and verifier lines read it differently.
-/
#guard_msgs (error, drop warning) in
def reuseOracle : OracleScript Unit natSlot.bundle ℕ natSlot.bundle OracleProtocolSpec.done :=
  protocol
    input (), oracles f
    verifier queries f : ℕ := f (5 : ℕ)
    output f, oracles f

-- A new oracle needs a name that no earlier line introduced.
/--
error: `g` already names a value of this script. An oracle or the witness needs a name of its
own, because prover expressions and verifier lines read it differently.
-/
#guard_msgs (error, drop warning) in
def oracleReusesChallenge :
    OracleScript Unit natSlot.bundle ℕ natSlot.bundle
      (OracleProtocolSpec.challenge ℕ
        (OracleProtocolSpec.oracle (ℕ → ℕ) inferInstance OracleProtocolSpec.done)) :=
  protocol
    input (), oracles f
    verifier sends challenge g : ℕ
    prover sends oracle g : ℕ → ℕ := fun q => f q
    output 0, oracles f

-- The witness cannot have the name of an input variable.
/--
error: `w` already names a value of this script. An oracle or the witness needs a name of its
own, because prover expressions and verifier lines read it differently.
-/
#guard_msgs (error, drop warning) in
def witnessReusesInput : PlainScript ℕ ℕ ProtocolSpec.done ℕ ℕ :=
  protocol
    input w, witness w
    output w

-- The `witness` clause lies outside the verifier's final computation and cannot use the answer `a`
-- of the query after the last move. Without the check, `a` there would refer to the input `a`.
/--
error: `a` is the answer of a query after the last move. The output statement can use it, but the
`oracles` and `witness` clauses cannot.
-/
#guard_msgs (error, drop warning) in
def finalAnswerInWitness :
    OracleScript ℕ natSlot.bundle ℕ natSlot.bundle OracleProtocolSpec.done ℕ ℕ :=
  protocol
    input a, oracles f, witness w
    verifier queries a : ℕ := f (4 : ℕ)
    output a, oracles f, witness a + w

/-- A script written by a macro, whose input variable and witness are both `w`. Both names carry
the quotation's macro scopes. -/
local macro "quotedWitnessReusesInput" : term => `(
  protocol
    input w, witness w
    prover sends a : ℕ := w + 1
    output w + a, witness w + 2)

-- The macro's script is rejected as `witnessReusesInput` is.
/--
error: `w` already names a value of this script. An oracle or the witness needs a name of its
own, because prover expressions and verifier lines read it differently.
-/
#guard_msgs (error, drop warning) in
def quotedSplit : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  quotedWitnessReusesInput

/-- A script written by a macro, whose `witness` clause uses `a.succ`, a dotted name headed by the
answer `a` of the query after the last move. -/
local macro "quotedFinalAnswer" : term => `(
  protocol
    input a, oracles f, witness w
    verifier queries a : ℕ := f (4 : ℕ)
    output a, oracles f, witness a.succ + w)

-- The macro's script is rejected as `finalAnswerInWitness` is. Without the check, `a.succ` would
-- read the input `a`.
/--
error: `a` is the answer of a query after the last move. The output statement can use it, but the
`oracles` and `witness` clauses cannot.
-/
#guard_msgs (error, drop warning) in
def quotedFinalAnswerInWitness :
    OracleScript ℕ natSlot.bundle ℕ natSlot.bundle OracleProtocolSpec.done ℕ ℕ :=
  quotedFinalAnswer

-- The result of a `verifier runs` line cannot reuse the name of an oracle.
/--
error: `f` already names an oracle. A script cannot reuse the name of an oracle or of the
witness, because prover expressions and verifier lines read it differently.
-/
#guard_msgs (error, drop warning) in
def runReusesOracle : OracleScript ℕ natSlot.bundle ℕ natSlot.bundle OracleProtocolSpec.done :=
  protocol
    input x, oracles f
    verifier runs f := sumNext f x
    output f, oracles f

-- A program is a verifier line and cannot mention the witness `w`.
/-- error: Unknown identifier `w` -/
#guard_msgs (error, drop warning) in
def runLeaksWitness : OracleScript ℕ natSlot.bundle ℕ natSlot.bundle OracleProtocolSpec.done ℕ ℕ :=
  protocol
    input x, oracles f, witness w
    verifier runs a := sumNext f (x + w)
    output a, oracles f

-- The `witness` clause cannot use the result `a` of a `verifier runs` line after the last move.
/--
error: `a` is the result of a `verifier runs` line after the last move. The output statement can
use it, but the `oracles` and `witness` clauses cannot.
-/
#guard_msgs (error, drop warning) in
def finalRunInWitness :
    OracleScript ℕ natSlot.bundle ℕ natSlot.bundle OracleProtocolSpec.done ℕ ℕ :=
  protocol
    input a, oracles f, witness w
    verifier runs a := sumNext f 4
    output a, oracles f, witness a + w

end Rejected

/-! ### 10. Typed `oracles` and `witness` clauses -/

section Typed

/-- The protocol of `typedPP`: one oracle message `ℕ → ℕ`. -/
abbrev oneOracleProtocolSpec : OracleProtocolSpec :=
  OracleProtocolSpec.oracle (ℕ → ℕ) inferInstance OracleProtocolSpec.done

/-- A hand-written script: on the statement `t`, the input oracle `f` and the witness `w`, the
prover sends the oracle `z ↦ f z + w.1 * t`, and the verifier outputs its value at `t`. -/
def typedHand : OracleScript ℕ natSlot.bundle ℕ (OracleBundle.of (ℕ → ℕ) inferInstance)
    oneOracleProtocolSpec (ℕ × ℕ) (ℕ × ℕ) :=
  fun t => withInputOracles fun f =>
    Choreo.sendOracle (ℕ → ℕ) inferInstance
      (fun w data => let f := (OracleMap.weaken f).f data; pure (fun z => f z + w.1 * t, w))
      fun g => Choreo.finish (OracleMap.weaken g) (VerifierComp.query g t >>= fun v => pure v)

/-- `typedHand` in the notation, with types on the `oracles` and `witness` clauses. -/
def typedPP : OracleScript ℕ natSlot.bundle ℕ (OracleBundle.of (ℕ → ℕ) inferInstance)
    oneOracleProtocolSpec (ℕ × ℕ) (ℕ × ℕ) :=
  protocol
    input t, oracles f : natSlot.bundle, witness w : ℕ × ℕ
    prover sends oracle g : ℕ → ℕ := fun z => f z + w.1 * t
    verifier queries v : ℕ := g t
    output v, oracles g

/-- The types change nothing: the script with types is the script without them. -/
example : typedPP = (protocol
    input t, oracles f, witness w
    prover sends oracle g : ℕ → ℕ := fun z => f z + w.1 * t
    verifier queries v : ℕ := g t
    output v, oracles g :
      OracleScript ℕ natSlot.bundle ℕ (OracleBundle.of (ℕ → ℕ) inferInstance)
        oneOracleProtocolSpec (ℕ × ℕ) (ℕ × ℕ)) :=
  rfl

/-- The script in the notation is `typedHand`. -/
example : typedPP = typedHand :=
  rfl

/-- Without a type for the whole script, the clauses fix the input oracles and the witness: the
prover reads `f z` and `w.1`. The output oracles and the protocol come from the oracle message. -/
example : (protocol
    input (t : ℕ), oracles f : natSlot.bundle, witness w : ℕ × ℕ
    prover sends oracle g : ℕ → ℕ := fun z => f z + w.1 * t
    verifier queries v : ℕ := g t
    output v, oracles g) = typedHand :=
  rfl

-- The same comparison without the types: Lean elaborates the script before it compares it with
-- `typedHand`, and cannot read `f z` without the bundle of `f`. The test requires only the start
-- of the error.
/--
error: Function expected at
  f
but this term has type
-/
#guard_msgs (error, substring := true) in
example : (protocol
    input (t : ℕ), oracles f, witness w
    prover sends oracle g : ℕ → ℕ := fun z => f z + w.1 * t
    verifier queries v : ℕ := g t
    output v, oracles g) = typedHand :=
  rfl

/-- A typed `witness` clause in a plain script, which names no oracles. The line adds
`withInputOracles fun _ => …`, and the script is still the one without the type. -/
example : (protocol
    input t, witness w : ℕ × ℕ
    prover sends a : ℕ := w.1 + w.2
    output a + t : PlainScript ℕ ℕ oneMessageProtocolSpec (ℕ × ℕ) (ℕ × ℕ)) =
    fun t => Choreo.send ℕ (fun w _ => pure ⟨w.1 + w.2, w⟩) fun a =>
      Choreo.finish (OracleMap.toEmpty _) (pure (a + t)) :=
  rfl

/-- A typed `run` line. The clauses fix the output oracles of `runPP` and the prover's state at
its end, and the query line below reads the output oracle `G`. -/
example : (protocol
    input t
    run y, oracles G : natSlot.bundle, witness v : ℕ ← runPP
    verifier queries z : ℕ := G y
    output y + z, oracles G, witness v + 1 :
      OracleScript ℕ natSlot.bundle ℕ natSlot.bundle
        (PFunctor.FreeM.append runProtocolSpec fun _ => OracleProtocolSpec.done) ℕ ℕ) =
    fun t => (runPP t).bind fun y => withInputOracles fun G =>
      Choreo.proverUpdate (fun v _ => pure (v + 1)) (Choreo.finish (OracleMap.weaken G)
        (VerifierComp.query G y >>= fun z => pure (y + z))) :=
  rfl

/-- A script that forwards its input oracles, for any bundle `B`. -/
def passThrough {B : OracleBundle} : OracleScript Unit B Unit B OracleProtocolSpec.done :=
  protocol
    input (), oracles f
    output (), oracles f

/-- A typed `run` line after a script that is polymorphic in its bundle, in a block without a type
of its own. The type fixes the bundle of `G`, and the query line can find the answer type
`depAnswer 0` of `G 0`. -/
def typedPassThrough (x : Unit) :=
  (protocol
    input x
    run _, oracles G : depSlot.bundle ← passThrough
    verifier queries a : depAnswer 0 := G (0 : Fin 2)
    output (a : ℕ)) x

example : typedPassThrough = fun x => (passThrough (B := depSlot.bundle) x).bind fun _ =>
    withInputOracles fun G => Choreo.finish (OracleMap.toEmpty _)
      (VerifierComp.query G (0 : Fin 2) >>= fun a => pure (a : ℕ)) :=
  rfl

-- The same block without the type on the `run` line fails: nothing fixes the bundle of `G`.
#guard_msgs (drop info) in
#check_failure fun (x : Unit) => (protocol
    input x
    run _, oracles G ← passThrough
    verifier queries a : depAnswer 0 := G (0 : Fin 2)
    output (a : ℕ)) x

-- With a type for the whole script, the block without the type on the `run` line is
-- `typedPassThrough`.
example : (protocol
    input x
    run _, oracles G ← passThrough
    verifier queries a : depAnswer 0 := G (0 : Fin 2)
    output (a : ℕ) : OracleScript Unit depSlot.bundle ℕ .empty
      (PFunctor.FreeM.append OracleProtocolSpec.done fun _ => OracleProtocolSpec.done)) =
    typedPassThrough :=
  rfl

/-- One of two abbreviations of `ℕ` with a method `score`. -/
abbrev FirstWitness := ℕ

/-- The other abbreviation of `ℕ`, with a different method `score`. -/
abbrev SecondWitness := ℕ

/-- The method `score` of `FirstWitness`: `1`. -/
def FirstWitness.score (_ : FirstWitness) : ℕ := 1

/-- The method `score` of `SecondWitness`: `2`. -/
def SecondWitness.score (_ : SecondWitness) : ℕ := 2

/-- A type can change how Lean resolves a name below it. Both scripts below have the type
`PlainScript Unit ℕ oneMessageProtocolSpec FirstWitness FirstWitness`. Without a type on the
`witness` clause, `w.score` is `FirstWitness.score w`. -/
example : (protocol
    input (), witness w
    prover sends a : ℕ := w.score
    output a : PlainScript Unit ℕ oneMessageProtocolSpec FirstWitness FirstWitness) =
    fun _ => Choreo.send ℕ (fun w _ => pure ⟨FirstWitness.score w, w⟩) fun a =>
      Choreo.finish (OracleMap.toEmpty _) (pure a) :=
  rfl

/-- Under `witness w : SecondWitness`, `w.score` is `SecondWitness.score w`. -/
example : (protocol
    input (), witness w : SecondWitness
    prover sends a : ℕ := w.score
    output a : PlainScript Unit ℕ oneMessageProtocolSpec FirstWitness FirstWitness) =
    fun _ => withInputOracles fun _ =>
      Choreo.send ℕ (fun w _ => pure ⟨SecondWitness.score w, w⟩) fun a =>
        Choreo.finish (OracleMap.toEmpty _) (pure a) :=
  rfl

-- A type that does not match the script's type is a type error. Each script below fails, and the
-- same script with the matching type, right after it, elaborates.
#guard_msgs (drop info) in
#check_failure (protocol
    input x, oracles f : depSlot.bundle
    output x, oracles f : OracleScript ℕ natSlot.bundle ℕ natSlot.bundle OracleProtocolSpec.done)

example : OracleScript ℕ natSlot.bundle ℕ natSlot.bundle OracleProtocolSpec.done :=
  protocol
    input x, oracles f : natSlot.bundle
    output x, oracles f

#guard_msgs (drop info) in
#check_failure (protocol
    input x, oracles f, witness w : ℤ
    output x, oracles f : OracleScript ℕ natSlot.bundle ℕ natSlot.bundle OracleProtocolSpec.done
      ℕ ℕ)

example : OracleScript ℕ natSlot.bundle ℕ natSlot.bundle OracleProtocolSpec.done ℕ ℕ :=
  protocol
    input x, oracles f, witness w : ℕ
    output x, oracles f

-- A type cannot mention the oracle or witness name that its own line binds.
/--
error: `f` is the name that this line gives the oracles. A type in the line cannot mention it,
because Lean elaborates the types before the line binds its oracles and its witness.
-/
#guard_msgs (error, drop warning) in
def typeNamesOracle : OracleScript ℕ natSlot.bundle ℕ natSlot.bundle OracleProtocolSpec.done ℕ ℕ :=
  protocol
    input x, oracles f, witness w : (OracleMap.weaken f).Data
    output x, oracles f

-- A type on a `run` line cannot mention the oracles of the block before the line.
/--
error: `f` names an oracle before a `run` or `repeat` line. After such a line, the oracles in scope
are the output oracles of the script it runs, and the prover's state is the state at its end. Name
them with the `oracles` and `witness` clauses of the line, or of an `input` line after a loop.
-/
#guard_msgs (error, drop warning) in
def typeNamesStale :
    OracleScript ℕ natSlot.bundle ℕ natSlot.bundle
      (PFunctor.FreeM.append runProtocolSpec fun _ => OracleProtocolSpec.done) ℕ ℕ :=
  protocol
    input x, oracles f
    run y, oracles G : f.Out, witness w ← runPP
    output y, oracles G, witness w

-- The name checks apply to typed clauses: the witness cannot have the name of an input variable.
/--
error: `w` already names a value of this script. An oracle or the witness needs a name of its
own, because prover expressions and verifier lines read it differently.
-/
#guard_msgs (error, drop warning) in
def typedWitnessReusesInput : PlainScript ℕ ℕ ProtocolSpec.done ℕ ℕ :=
  protocol
    input w, witness w : ℕ
    output w

-- A query answer cannot reuse the name of a typed oracle.
/--
error: `f` already names an oracle. A script cannot reuse the name of an oracle or of the
witness, because prover expressions and verifier lines read it differently.
-/
#guard_msgs (error, drop warning) in
def typedReuseOracle : OracleScript Unit natSlot.bundle ℕ natSlot.bundle OracleProtocolSpec.done :=
  protocol
    input (), oracles f : natSlot.bundle
    verifier queries f : ℕ := f (5 : ℕ)
    output f, oracles f

end Typed

/-! ### 11. Tuples of oracle handles -/

section Tuples

/-- The protocol of `pairPP`: one oracle message `ℕ → ℕ`. -/
abbrev pairProtocolSpec : OracleProtocolSpec :=
  OracleProtocolSpec.oracle (ℕ → ℕ) inferInstance OracleProtocolSpec.done

/-- A script that keeps its input oracle `f` and adds the oracle `g` it sends. -/
def pairPP : OracleScript ℕ natSlot.bundle ℕ (natSlot.bundle.sum natSlot.bundle) pairProtocolSpec :=
  protocol
    input x, oracles f
    prover sends oracle g : ℕ → ℕ := fun q => f q + x
    output x, oracles (f, g)

/-- The tuple `(f, g)` expands to the pair of the weakened handles. -/
example : pairPP = (fun x => withInputOracles fun f =>
    Choreo.sendOracle (ℕ → ℕ) inferInstance
      (fun w data => let f := (OracleMap.weaken f).f data; pure (fun q => f q + x, w)) fun g =>
        Choreo.finish ((OracleMap.weaken f).pair (OracleMap.weaken g)) (pure x) :
      OracleScript ℕ natSlot.bundle ℕ (natSlot.bundle.sum natSlot.bundle) pairProtocolSpec) :=
  rfl

/-- `pairPP` with redundant parentheses around its tuple. -/
def pairParenPP : OracleScript ℕ natSlot.bundle ℕ (natSlot.bundle.sum natSlot.bundle)
    pairProtocolSpec :=
  protocol
    input x, oracles f
    prover sends oracle g : ℕ → ℕ := fun q => f q + x
    output x, oracles ((f, g))

/-- Ordinary parentheses around a tuple change nothing. -/
example : pairParenPP = pairPP := rfl

/-- The protocol of `triplePP`: two oracle messages `ℕ → ℕ`. -/
abbrev tripleProtocolSpec : OracleProtocolSpec :=
  OracleProtocolSpec.oracle (ℕ → ℕ) inferInstance
    (OracleProtocolSpec.oracle (ℕ → ℕ) inferInstance OracleProtocolSpec.done)

/-- A script that keeps its input oracle `f`, adds the oracles `g` and `h` it sends, and queries
`h` after the last move. Each handle comes from a different scope. -/
def triplePP :
    OracleScript ℕ natSlot.bundle ℕ (natSlot.bundle.sum (natSlot.bundle.sum natSlot.bundle))
      tripleProtocolSpec :=
  protocol
    input x, oracles f
    prover sends oracle g : ℕ → ℕ := fun q => f q + x
    prover sends oracle h : ℕ → ℕ := fun q => 2 * g q
    verifier queries a : ℕ := h (1 : ℕ)
    output x + a, oracles (f, g, h)

/-- The tuple `(f, g, h)` expands to the right-nested pair of the weakened handles. -/
example : triplePP = (fun x => withInputOracles fun f =>
    Choreo.sendOracle (ℕ → ℕ) inferInstance
      (fun w data => let f := (OracleMap.weaken f).f data; pure (fun q => f q + x, w)) fun g =>
    Choreo.sendOracle (ℕ → ℕ) inferInstance
      (fun w data => let g := (OracleMap.weaken g).f data; pure (fun q => 2 * g q, w)) fun h =>
        Choreo.finish ((OracleMap.weaken f).pair ((OracleMap.weaken g).pair (OracleMap.weaken h)))
          (VerifierComp.query h (1 : ℕ) >>= fun (a : ℕ) => pure (x + a)) :
      OracleScript ℕ natSlot.bundle ℕ (natSlot.bundle.sum (natSlot.bundle.sum natSlot.bundle))
        tripleProtocolSpec) :=
  rfl

/-- `triplePP` with its tuple written as a nested pair `(f, (g, h))`. -/
def tripleNestedPP :
    OracleScript ℕ natSlot.bundle ℕ (natSlot.bundle.sum (natSlot.bundle.sum natSlot.bundle))
      tripleProtocolSpec :=
  protocol
    input x, oracles f
    prover sends oracle g : ℕ → ℕ := fun q => f q + x
    prover sends oracle h : ℕ → ℕ := fun q => 2 * g q
    verifier queries a : ℕ := h (1 : ℕ)
    output x + a, oracles (f, (g, h))

/-- A component of a tuple may itself be a tuple: `(f, (g, h))` is the tuple `(f, g, h)`. -/
example : tripleNestedPP = triplePP := rfl

/-- The three handles of `triplePP` grouped to the left, `((f, g), h)`. -/
def tripleLeftPP :
    OracleScript ℕ natSlot.bundle ℕ ((natSlot.bundle.sum natSlot.bundle).sum natSlot.bundle)
      tripleProtocolSpec :=
  protocol
    input x, oracles f
    prover sends oracle g : ℕ → ℕ := fun q => f q + x
    prover sends oracle h : ℕ → ℕ := fun q => 2 * g q
    output x, oracles ((f, g), h)

/-- The tuple `((f, g), h)` expands to the left-nested pair of the weakened handles. -/
example : tripleLeftPP = (fun x => withInputOracles fun f =>
    Choreo.sendOracle (ℕ → ℕ) inferInstance
      (fun w data => let f := (OracleMap.weaken f).f data; pure (fun q => f q + x, w)) fun g =>
    Choreo.sendOracle (ℕ → ℕ) inferInstance
      (fun w data => let g := (OracleMap.weaken g).f data; pure (fun q => 2 * g q, w)) fun h =>
        Choreo.finish (((OracleMap.weaken f).pair (OracleMap.weaken g)).pair (OracleMap.weaken h))
          (pure x) :
      OracleScript ℕ natSlot.bundle ℕ ((natSlot.bundle.sum natSlot.bundle).sum natSlot.bundle)
        tripleProtocolSpec) :=
  rfl

/-- On the messages `g` and `h`, the script makes no check, outputs `x + h 1` and the oracle
data `(f, (g, h))`. -/
theorem eval_triplePP (x : ℕ) (f g h : ℕ → ℕ) :
    (triplePP x).eval f ⟨g, ⟨h, ⟨⟩⟩⟩ = ([], x + h 1, (f, (g, h))) :=
  rfl

/-- A script on two input oracles that queries each at the statement `x` and outputs the sum. -/
def sumBoth : OracleScript ℕ (natSlot.bundle.sum natSlot.bundle) ℕ .empty OracleProtocolSpec.done :=
  protocol
    input x, oracles fg
    verifier runs a : ℕ :=
      VerifierComp.query ((OracleMap.fst natSlot.bundle natSlot.bundle).comp fg) x
    verifier runs b : ℕ :=
      VerifierComp.query ((OracleMap.snd natSlot.bundle natSlot.bundle).comp fg) x
    output a + b

/-- A script that sends `g` and runs `sumBoth` on its input oracle `f` and on `g`. -/
def usingPP : OracleScript ℕ natSlot.bundle ℕ .empty pairProtocolSpec :=
  protocol
    input x, oracles f
    prover sends oracle g : ℕ → ℕ := fun q => f q + x
    run sumBoth using (f, g)

/-- The tuple `using (f, g)` expands to the pair of the weakened handles. -/
example : usingPP = (fun x => withInputOracles fun f =>
    Choreo.sendOracle (ℕ → ℕ) inferInstance
      (fun w data => let f := (OracleMap.weaken f).f data; pure (fun q => f q + x, w)) fun g =>
        Choreo.mapBundle (sumBoth x) ((OracleMap.weaken f).pair (OracleMap.weaken g)) :
      OracleScript ℕ natSlot.bundle ℕ .empty pairProtocolSpec) :=
  rfl

/-- On the message `g`, `sumBoth` reads `f` and `g` at `x`. -/
theorem eval_usingPP (x : ℕ) (f g : ℕ → ℕ) :
    (usingPP x).eval f ⟨g, ⟨⟩⟩ = ([], f x + g x, ()) :=
  rfl

-- A component of the tuple cannot name the answer `a` of a query after the last move.
/--
error: `a` is the answer of a query after the last move. The output statement can use it, but the
`oracles` and `witness` clauses cannot.
-/
#guard_msgs (error, drop warning) in
def finalAnswerInTuple :
    OracleScript ℕ natSlot.bundle ℕ (natSlot.bundle.sum natSlot.bundle) pairProtocolSpec :=
  protocol
    input x, oracles f
    prover sends oracle g : ℕ → ℕ := fun q => f q + x
    verifier queries a : ℕ := g (1 : ℕ)
    output x, oracles (f, a)

/-- The challenge handler of `tripleProtocolSpec`, which has no challenges. -/
def tripleChallenges : QueryImpl (challengeSpec oracleRoles tripleProtocolSpec) Id where
  toFun
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, _⟩ => n.elim

/-- The honest run of `triplePP` on the statement `x` and the input oracle `q ↦ 10 + q`. It
returns four values. The first is the prover's output statement. The second and the third are the
prover's and the verifier's output oracle data, each component read at `5`. The last are the
answers to the query `5` to each component through the verifier's output map, against the input
oracle and the messages of the run. -/
def tripleRun (x : ℕ) : ℕ × List ℕ × List ℕ × List ℕ :=
  let f : ℕ → ℕ := fun q => 10 + q
  let o := Id.run (simulateQ (detUnifImpl + tripleChallenges)
    ((Interactive.Choreo.oracleReduction triplePP).runOutcome x f ()))
  let m := (Interactive.Choreo.oracleVerifier triplePP).outputMap x (toView _ o.1)
  let answers := OracleBundle.answer (pathBundle natSlot.bundle tripleProtocolSpec _)
    (f, viewMessages _ o.1)
  let a₁ : ℕ := Id.run (simulateQ answers (m.impl (.inl (5 : ℕ))))
  let a₂ : ℕ := Id.run (simulateQ answers (m.impl (.inr (.inl (5 : ℕ)))))
  let a₃ : ℕ := Id.run (simulateQ answers (m.impl (.inr (.inr (5 : ℕ)))))
  let d := o.2.1.1.2
  (o.2.1.1.1, [d.1 5, d.2.1 5, d.2.2 5],
    ((o.2.2.map Prod.snd).map fun d => [d.1 5, d.2.1 5, d.2.2 5]).getD [], [a₁, a₂, a₃])

-- With `x = 2` and `f q = 10 + q`: the prover sends `g q = f q + 2 = 12 + q` and
-- `h q = 2 * g q = 24 + 2 * q`, and the output statement is `x + h 1 = 2 + 26 = 28`. At `5` the
-- three output oracles give `f 5 = 15`, `g 5 = 17` and `h 5 = 34`, in the prover's data, in the
-- verifier's data and as query answers.
/-- info: true -/
#guard_msgs in
#eval tripleRun 2 == (28, [15, 17, 34], [15, 17, 34], [15, 17, 34])

end Tuples

/-! ### 12. Prover sampling and witness updates -/

section Samples

/-- The plain protocol with two messages `ℕ`. -/
abbrev twoMsgSpec : ProtocolSpec := ProtocolSpec.message ℕ fun _ => oneMessageProtocolSpec

/-- A sampled message whose witness changes its type from `ℕ` to `ℕ × Bool`, and the raw
`Choreo.send` term. The output line reads the new state. -/
example : (protocol
    input t, witness w
    prover samples b ← ($ᵗ Bool : ProbComp Bool)
    prover sends a : ℕ := if b then w else t, witness (w, b)
    output a, witness (w.1 + 1, !w.2) : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ (ℕ × Bool)) =
    fun t => Choreo.send ℕ (P' := fun _ => _)
      (fun w _ => (fun b => ⟨if b then w else t, (w, b)⟩) <$> ($ᵗ Bool : ProbComp Bool))
      fun a => Choreo.proverUpdate (fun w _ => pure (w.1 + 1, !w.2))
        (Choreo.finish (OracleMap.toEmpty _) (pure a)) :=
  rfl

/-- Without a `witness` clause, the state after a sampled message is the state before. -/
example : (protocol
    input t, witness w
    prover samples b ← ($ᵗ Bool : ProbComp Bool)
    prover sends a : ℕ := if b then w else t
    output a : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ) =
    fun t => Choreo.send ℕ (P' := fun _ => _)
      (fun w _ => (fun b => ⟨if b then w else t, w⟩) <$> ($ᵗ Bool : ProbComp Bool))
      fun a => Choreo.finish (OracleMap.toEmpty _) (pure a) :=
  rfl

/-- A deterministic state update: a `witness` clause without a `prover samples` line is
`Choreo.send` with the pure message `⟨e, w'⟩`. -/
example : (protocol
    input t, witness w
    prover sends a : ℕ := w + 1, witness (w, t)
    output a, witness (w.1 + w.2, w.2) : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ (ℕ × ℕ)) =
    fun t => Choreo.send ℕ (P' := fun _ => _) (fun w _ => pure ⟨w + 1, (w, t)⟩) fun a =>
      Choreo.proverUpdate (fun w _ => pure (w.1 + w.2, w.2))
        (Choreo.finish (OracleMap.toEmpty _) (pure a)) :=
  rfl

/-- An oracle message after a draw, with a witness that changes its type from `ℕ` to `ℕ × Bool`,
and the raw `Choreo.sendOracle` term. The draw reads the input oracle `f`, and the message reads
`f` and the witness. -/
example : (protocol
    input t, oracles f : natSlot.bundle, witness w : ℕ
    prover samples r ← (fun b => if b then f t else w) <$> ($ᵗ Bool : ProbComp Bool)
    prover sends oracle g : ℕ → ℕ := fun z => f z + r, witness (w, r == w)
    verifier queries v : ℕ := g t
    output v, oracles g : OracleScript ℕ natSlot.bundle ℕ
      (OracleBundle.of (ℕ → ℕ) inferInstance) oneOracleProtocolSpec ℕ (ℕ × Bool)) =
    fun t => withInputOracles (In := natSlot.bundle) (P := ℕ) fun f =>
      Choreo.sendOracle (ℕ → ℕ) inferInstance
        (fun w data => let f := (OracleMap.weaken f).f data
          (fun r => (fun z => f z + r, (w, r == w))) <$>
            ((fun b => if b then f t else w) <$> ($ᵗ Bool : ProbComp Bool)))
        fun g => Choreo.finish (OracleMap.weaken g) (VerifierComp.query g t >>= fun v => pure v) :=
  rfl

/-- A deterministic update after an oracle message is `Choreo.sendOracle` with `pure`. -/
example : (protocol
    input t, oracles f : natSlot.bundle, witness w : ℕ
    prover sends oracle g : ℕ → ℕ := fun z => f z + w, witness (w, t)
    verifier queries v : ℕ := g t
    output v, oracles g : OracleScript ℕ natSlot.bundle ℕ
      (OracleBundle.of (ℕ → ℕ) inferInstance) oneOracleProtocolSpec ℕ (ℕ × ℕ)) =
    fun t => withInputOracles (In := natSlot.bundle) (P := ℕ) fun f =>
      Choreo.sendOracle (ℕ → ℕ) inferInstance
        (fun w data => let f := (OracleMap.weaken f).f data; pure (fun z => f z + w, (w, t)))
        fun g => Choreo.finish (OracleMap.weaken g) (VerifierComp.query g t >>= fun v => pure v) :=
  rfl

/-- Two sampled pairs with the same pattern, as raw terms. The first message `m` has the name of a
sampled variable, and the second draw reads that message. -/
example : (protocol
    input t, witness w
    prover samples (m, p') ← (fun b => (if b then w else t, w + 1)) <$> ($ᵗ Bool : ProbComp Bool)
    prover sends m : ℕ := m, witness p'
    prover samples (m, p') ← (fun b => (if b then m else t, (w, w + 1))) <$> ($ᵗ Bool)
    prover sends b : ℕ := m, witness p'
    output b : PlainScript ℕ ℕ twoMsgSpec ℕ (ℕ × ℕ)) = fun t =>
    Choreo.send ℕ (P' := fun _ => _)
      (fun w _ => (fun (m, p') => ⟨m, p'⟩) <$>
        ((fun b => (if b then w else t, w + 1)) <$> ($ᵗ Bool : ProbComp Bool)))
      fun m => Choreo.send ℕ (P' := fun _ => _)
        (fun w _ => (fun (m, p') => ⟨m, p'⟩) <$>
          ((fun b => (if b then m else t, (w, w + 1))) <$> ($ᵗ Bool)))
        fun b => Choreo.finish (OracleMap.toEmpty _) (pure b) :=
  rfl

-- A `prover samples` line needs a `prover sends` line right below it.
/-- error: a `prover samples` line must be followed by a `prover sends` line -/
#guard_msgs (error, drop warning) in
def samplesThenChallenge : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover samples b ← ($ᵗ Bool : ProbComp Bool)
    verifier sends challenge r : ℕ
    prover sends a : ℕ := w
    output a

/-- error: a `prover samples` line must be followed by a `prover sends` line -/
#guard_msgs (error, drop warning) in
def samplesThenOutput : PlainScript ℕ ℕ ProtocolSpec.done ℕ ℕ :=
  protocol
    input t, witness w
    prover samples b ← ($ᵗ Bool : ProbComp Bool)
    output t

-- The variables of the pattern are visible in the `prover sends` line only. A verifier line
-- before the last move, a verifier line after it, a later prover line and the `output` line
-- all reject them.
/-- error: `b` is a sampled value. Only the `prover sends` line right below its draw can use it. -/
#guard_msgs (error, drop warning) in
def sampleStaleCheckAfter : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover samples b ← ($ᵗ Bool : ProbComp Bool)
    prover sends a : ℕ := if b then w else t
    verifier checks "stale" : b = true
    output a

/-- error: `b` is a sampled value. Only the `prover sends` line right below its draw can use it. -/
#guard_msgs (error, drop warning) in
def sampleStaleCheckBefore : PlainScript ℕ ℕ twoMsgSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover samples b ← ($ᵗ Bool : ProbComp Bool)
    prover sends a : ℕ := if b then w else t
    verifier checks "stale" : b = true
    prover sends c : ℕ := a
    output c

/-- error: `b` is a sampled value. Only the `prover sends` line right below its draw can use it. -/
#guard_msgs (error, drop warning) in
def sampleStaleProver : PlainScript ℕ ℕ twoMsgSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover samples b ← ($ᵗ Bool : ProbComp Bool)
    prover sends a : ℕ := if b then w else t
    prover sends c : ℕ := if b then a else t
    output c

/-- error: `b` is a sampled value. Only the `prover sends` line right below its draw can use it. -/
#guard_msgs (error, drop warning) in
def sampleStaleOutput : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ Bool :=
  protocol
    input t, witness w
    prover samples b ← ($ᵗ Bool : ProbComp Bool)
    prover sends a : ℕ := if b then w else t
    output a, witness b

/--
error: `w` already names the witness. A sampled value cannot reuse the name of an oracle or of the
witness.
-/
#guard_msgs (error, drop warning) in
def sampleReusesWitness : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover samples w ← ($ᵗ Bool : ProbComp Bool)
    prover sends a : ℕ := t
    output a

-- A type annotation of a later pattern is checked against the stale names: `b` is stale after
-- the first `prover sends` line, and the type `Fin (b + 1)` mentions it.
/-- error: `b` is a sampled value. Only the `prover sends` line right below its draw can use it. -/
#guard_msgs (error, drop warning) in
def sampleStaleAnnotation : PlainScript ℕ ℕ twoMsgSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover samples b ← (pure w : ProbComp ℕ)
    prover sends a : ℕ := b
    prover samples (i : Fin (b + 1)) ← pure 0
    prover sends c : ℕ := a + i.val
    output c

/-- Only the pattern binds: in `(b : Bool)` the type `Bool` is not a sampled variable, so later
lines may use it. The script is the one without the type. -/
example : (protocol
    input t, witness w
    prover samples (b : Bool) ← ($ᵗ Bool : ProbComp Bool)
    prover sends a : ℕ := if b then w else t
    prover sends c : Bool := true
    output if c then a else 0 : PlainScript ℕ ℕ
      (ProtocolSpec.message ℕ fun _ => ProtocolSpec.message Bool fun _ => ProtocolSpec.done)
      ℕ ℕ) = (protocol
    input t, witness w
    prover samples b ← ($ᵗ Bool : ProbComp Bool)
    prover sends a : ℕ := if b then w else t
    prover sends c : Bool := true
    output if c then a else 0 : PlainScript ℕ ℕ
      (ProtocolSpec.message ℕ fun _ => ProtocolSpec.message Bool fun _ => ProtocolSpec.done)
      ℕ ℕ) :=
  rfl

-- The annotation of a typed `input` after a bare `run` is checked against the stale names. The
-- outer `b` stays in scope, so only the macro check rejects it.
/-- error: `b` is a sampled value. Only the `prover sends` line right below its draw can use it. -/
#guard_msgs (error, drop warning) in
def staleAfterBare (b : ℕ) (k : PlainScript ℕ (Fin (b + 1)) ProtocolSpec.done ℕ ℕ) :
    PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover samples b ← (pure w : ProbComp ℕ)
    prover sends a : ℕ := b
    run k
    input (x : Fin (b + 1))
    output x.val + a

-- A structure pattern of a typed `input` is checked as a whole: after a bare `run`, after a loop
-- and at the start of a loop body.
/-- error: `b` is a sampled value. Only the `prover sends` line right below its draw can use it. -/
#guard_msgs (error, drop warning) in
def staleBareStruct (b : ℕ) (k : PlainScript ℕ (Fin (b + 1) × ℕ) ProtocolSpec.done ℕ ℕ) :
    PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover samples b ← (pure w : ProbComp ℕ)
    prover sends a : ℕ := b
    run k
    input {fst := x, snd := y : Fin (b + 1) × ℕ}
    output x.val + y + a

/-- error: `b` is a sampled value. Only the `prover sends` line right below its draw can use it. -/
#guard_msgs (error, drop warning) in
def staleAfterLoop (b : ℕ) (k : PlainScript ℕ ℕ ProtocolSpec.done ℕ ℕ) :
    PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover samples b ← (pure w : ProbComp ℕ)
    prover sends a : ℕ := b
    repeat _i < 2, statement ℕ
      run k
    input {fst := x, snd := y : Fin (b + 1) × ℕ}
    output x.val + y + a

/-- error: `b` is a sampled value. Only the `prover sends` line right below its draw can use it. -/
#guard_msgs (error, drop warning) in
def staleInLoopBody (b : ℕ) : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover samples b ← (pure w : ProbComp ℕ)
    prover sends a : ℕ := b
    repeat _i < 2, statement ℕ
      input (x : Fin (b + 1))
      output x.val
    input y
    output y + a

/-- An oracle that only the annotation of a sampled pattern reads. The macro binds the contents of
`f` for the prover's function, although `f` occurs in no other prover expression. -/
def useOracleType : OracleScript ℕ natSlot.bundle ℕ .empty
    (OracleProtocolSpec.message ℕ fun _ => OracleProtocolSpec.done) ℕ ℕ :=
  protocol
    input t, oracles f : natSlot.bundle, witness w : ℕ
    prover samples (i : Fin (f t + 1)) ← pure 0
    prover sends a : ℕ := i.val + w
    output a

/-- The expansion reads `f` through `OracleMap.weaken`. -/
example : useOracleType = (fun t => withInputOracles (In := natSlot.bundle) (P := ℕ) fun f =>
    Choreo.send ℕ (P' := fun _ => _)
      (fun w data => let f := (OracleMap.weaken f).f data
        (fun (i : Fin (f t + 1)) => ⟨i.val + w, w⟩) <$> pure 0)
      fun a => Choreo.finish (OracleMap.toEmpty _) (pure a) :
    OracleScript ℕ natSlot.bundle ℕ .empty
      (OracleProtocolSpec.message ℕ fun _ => OracleProtocolSpec.done) ℕ ℕ) :=
  rfl

-- A structure-instance pattern is not supported: its field labels and type are no binders.
/--
error: a `prover samples` pattern supports only identifiers, `_`, `⟨...⟩`, tuples and type
ascriptions
-/
#guard_msgs (error, drop warning) in
def sampleStructPattern (b : ℕ) : PlainScript ℕ ℕ twoMsgSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover samples b ← (pure w : ProbComp ℕ)
    prover sends a : ℕ := b
    prover samples {fst := x, snd := y : Fin (b + 1) × ℕ} ← pure (0, t)
    prover sends c : ℕ := b + x.val + y
    output a + c

-- A constructor application is no supported pattern either: write `⟨x, y⟩`.
/--
error: a `prover samples` pattern supports only identifiers, `_`, `⟨...⟩`, tuples and type
ascriptions
-/
#guard_msgs (error, drop warning) in
def sampleCtorPattern : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover samples (Prod.mk x y) ← (pure (w, t) : ProbComp (ℕ × ℕ))
    prover sends a : ℕ := x + y
    output a

-- The message type lies outside the draw: a second draw of `b` cannot make it mean the sample.
/-- error: `b` is a sampled value. Only the `prover sends` line right below its draw can use it. -/
#guard_msgs (error, drop warning) in
def sampleStaleSendType (b : ℕ) : PlainScript ℕ ℕ twoMsgSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover samples b ← (pure w : ProbComp ℕ)
    prover sends a : ℕ := b
    prover samples b ← (pure (w + t) : ProbComp ℕ)
    prover sends c : Fin (b + 1) := 0, witness b
    output a + c.val

/-- error: `b` is a sampled value. Only the `prover sends` line right below its draw can use it. -/
#guard_msgs (error, drop warning) in
def sampleSendTypeOuter (b : ℕ) : PlainScript ℕ ℕ oneMessageProtocolSpec ℕ ℕ :=
  protocol
    input t, witness w
    prover samples b ← (pure w : ProbComp ℕ)
    prover sends a : Fin (b + 1) := 0
    output a.val

-- The same for the interface `using I` of an oracle message.
/-- error: `b` is a sampled value. Only the `prover sends` line right below its draw can use it. -/
#guard_msgs (error, drop warning) in
def sampleStaleInterface (b : ℕ) (I : OracleInterface ℕ) :
    OracleScript ℕ natSlot.bundle ℕ (OracleBundle.of ℕ I)
      (OracleProtocolSpec.oracle ℕ I OracleProtocolSpec.done) ℕ ℕ :=
  protocol
    input t, witness w
    prover samples b ← (pure w : ProbComp ℕ)
    prover sends oracle g : ℕ using (if b = 0 then I else I) := b
    output t

/-- Draw patterns of every supported shape: `_`, anonymous constructors, tuples and ascriptions.
The public input `fst` is no sampled variable, and stays usable in the `output` line. -/
def sampleShapesPP : PlainScript ℕ ℕ twoMsgSpec ℕ ℕ :=
  protocol
    input fst, witness w
    prover samples ⟨(x : ℕ), _⟩ ← (fun b => (if b then w else fst, true)) <$>
      ($ᵗ Bool : ProbComp Bool)
    prover sends a : ℕ := x
    prover samples ((y : ℕ), (z : Bool)) ← pure (w, true)
    prover sends c : ℕ := if z then y else a
    output fst + a + c

end Samples

end Choreo.NotationTests
