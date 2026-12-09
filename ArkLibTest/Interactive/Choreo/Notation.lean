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

Each script below is written in the `protocol` notation and checked in two ways:

* against a hand-written script from the existing tests, by proving that both have the same
  `Choreo.eval` on every transcript, or the same honest run;
* by a theorem that states `Choreo.eval` of the script in ordinary Lean.

1. One round of oracle Sum-check, against `Choreo.BasicTests.sumcheckRoundScript`.
2. The same round with the sum over an evaluation domain `D : Fin d → R`, which exercises the
   query line over `Fin d` and `VerifierComp.eval_ofFn`.
3. The FRI fold, against `Security.RoundByRoundKnowledgeTreeTests.friFoldChoreo`.
4. The plain fold with a witness, against `Security.RoundByRoundKnowledgeTreeTests.plainFoldChoreo`,
   including an `#eval` of the honest run.
5. A check without a name, which the notation names by its source text.
6. Scripts that must not elaborate: a verifier line that reads an oracle's contents, a verifier line
   that reads the witness, and malformed scripts.
-/

open Interactive Interactive.Choreo Interaction OracleComp
open scoped Interactive.Choreo.ProtocolNotation

namespace Choreo.NotationTests

open Choreo.BasicTests Security.RoundByRoundKnowledgeTreeTests

/-! ### 1. One round of oracle Sum-check -/

section SumcheckRound

variable {R : Type} [CommRing R] [DecidableEq R]

/-- The oracle protocol of one Sum-check round: an oracle message, then a challenge. -/
abbrev sumcheckRoundProto (C : UnivCarrier R) : OracleProtocol :=
  OracleProtocol.oracle C.U C.toInterface (OracleProtocol.challenge R OracleProtocol.done)

/-- `sumcheckRoundScript` in the notation. -/
def sumcheckRoundPP (C : UnivCarrier R) (n : ℕ) (roundFn : EvalFn R n → List R → C.U) :
    OracleScript (R × List R) (mvSlot R n).bundle (R × List R) (mvSlot R n).bundle
      (sumcheckRoundProto C) :=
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
      (sumcheckRoundProto C) :=
  protocol
    input (t, xs), oracles f
    prover sends oracle g : C.U using C.toInterface := roundFn f xs
    verifier sends challenge r : R
    verifier queries a i := g (D i) for i : Fin d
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

/-- The notation's fold and `friFoldChoreo` have the same evaluation. -/
example (f : (F → F) × (F → F)) (α z : F) (g : F → F) :
    (friFoldPP F ()).eval f ⟨α, ⟨g, ⟨z, ⟨⟩⟩⟩⟩ = (friFoldChoreo F ()).eval f ⟨α, ⟨g, ⟨z, ⟨⟩⟩⟩⟩ :=
  rfl

/-- The fold without the `using` clause: the interface of `F → F` comes from the instance
`OracleInterface.instFunction`, and the evaluation is the same. The prover's expression reads the
input oracles through the dotted names `f.fst` and `f.snd`. -/
def friFoldInferredPP :
    OracleScript Unit (friInSlot F).bundle (F × F) (friOutSlot F).bundle (friFoldProto F) :=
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

/-! ### 4. The plain fold, with a witness -/

section PlainFold

variable (F : Type) [Field F] [DecidableEq F] {n d : ℕ} (dom : Fin n → F)

/-- `plainFoldChoreo` in the notation. The prover holds `p₁` until the end. -/
def plainFoldPP :
    PlainScript ((Fin (d + 1) → F) × (Fin n → F)) F (plainFoldProto F d) (Fin (d + 1) → F) :=
  protocol
    input (p₀, v₁), witness p₁
    verifier sends challenge r : F
    prover sends q : Fin (d + 1) → F := p₀ + r • p₁
    verifier checks "fold_eval" : ∀ i, evalCoeffs q (dom i) = evalCoeffs p₀ (dom i) + r * v₁ i
    output r, witness ()

/-- The notation's fold and `plainFoldChoreo` have the same evaluation. -/
example (p₀ : Fin (d + 1) → F) (v₁ : Fin n → F) (tr : Transcript (plainFoldProto F d)) :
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

/-- The challenge handler that answers the one challenge of `plainFoldProto` with `r`. -/
def plainFoldChallenge (r : F) : QueryImpl (challengeSpec plainRoles (plainFoldProto F d)) Id :=
  ⟨fun
    | ⟨.inl ⟨⟩, _⟩ => pure r
    | ⟨.inr ⟨_, .inl ⟨⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, _⟩ => n.elim⟩

/-- The honest run of a plain fold script on `p₀ = 2`, `p₁ = 5`, `dom = ![1]` and `v₁ = ![5]` over
`ℚ`, with challenge `3`: the challenge, the message at coefficient `0`, the prover's output
statement and the verifier's output statement. -/
def plainFoldRun (s : PlainScript ((Fin 1 → ℚ) × (Fin 1 → ℚ)) ℚ (plainFoldProto ℚ 0)
    (Fin 1 → ℚ)) :
    Option (ℚ × ℚ × ℚ × ℚ) :=
  let handler : QueryImpl
      (unifSpec + (([]ₒ : OracleSpec PEmpty.{1}) +
        challengeSpec plainRoles (plainFoldProto ℚ 0))) Id :=
    detUnifImpl + ((⟨fun q => q.elim⟩ : QueryImpl ([]ₒ : OracleSpec PEmpty.{1}) Id) +
      plainFoldChallenge ℚ 3)
  (Id.run (simulateQ handler ((Interactive.Choreo.reduction s).run (![2], ![5]) ![5]).run)).map
    fun x => (x.1.1, x.1.2.1 0, x.2.1.1, x.2.2)

-- The honest prover sends `q = 2 + 3 • 5 = 17`, the check `q(1) = 2 + 3 * 5` holds, and both
-- parties output the challenge `3`. The hand-written script runs the same way.
/-- info: (some (3, 17, 3, 3), true) -/
#guard_msgs in
#eval (plainFoldRun (plainFoldPP ℚ ![1]),
  plainFoldRun (plainFoldPP ℚ ![1]) == plainFoldRun (plainFoldChoreo ℚ ![1]))

end PlainFold

/-! ### 5. A check without a name -/

/-- The plain protocol with one message `a : ℕ`. -/
abbrev oneMessageProto : Protocol := Protocol.message ℕ fun _ => Protocol.done

/-- A script whose check has no name. -/
def unnamedCheckPP : PlainScript ℕ ℕ oneMessageProto ℕ ℕ :=
  protocol
    input t, witness w
    prover sends a : ℕ := w
    verifier checks a + 1 = t
    output a

-- The check is named by its source text.
/-- info: [("a + 1 = t", true)] -/
#guard_msgs in
#eval
  let tr : Transcript oneMessageProto := ⟨(4 : ℕ), ⟨⟩⟩
  ((unnamedCheckPP 5).eval () tr).1.map fun c => (c.name, c.holds)

/-! ### 6. Scripts that must not elaborate -/

section Rejected

variable (F : Type) [Field F] [DecidableEq F]

-- In a verifier line `f` is query access to the input oracles, not the pair of functions, so the
-- verifier cannot read `f.1 z`. The error names `f.f`, the data map of the oracle map `f`.
/--
error: Application type mismatch: The argument
  z
has type
  F
but is expected to have type
  (OracleScope.base (friInSlot F).bundle).bundle.Data
in the application
  f.f z
---
error: Application type mismatch: The argument
  z
has type
  F
but is expected to have type
  (friInSlot F).bundle.spec.Domain
in the application
  f.impl z
-/
#guard_msgs (error, drop warning) in
def leakOracle :
    OracleScript Unit (friInSlot F).bundle (F × F) (friOutSlot F).bundle (friFoldProto F) :=
  protocol
    input (), oracles f
    verifier sends challenge α : F
    prover sends oracle g : F → F using OracleInterface.instFunction :=
      fun y => f.1 y + α * f.2 y
    verifier sends challenge z : F
    verifier queries gz := g z
    verifier checks "leak" : gz = f.1 z + α * f.2 z
    output (α, z), oracles g

-- The witness `p₁` is bound only in prover expressions, so a verifier line cannot mention it.
/-- error: Unknown identifier `p₁` -/
#guard_msgs (error, drop warning) in
def leakWitness {n d : ℕ} :
    PlainScript ((Fin (d + 1) → F) × (Fin n → F)) F (plainFoldProto F d) (Fin (d + 1) → F) :=
  protocol
    input (p₀, _v₁), witness p₁
    verifier sends challenge r : F
    prover sends q : Fin (d + 1) → F := p₀ + r • p₁
    verifier checks "leak" : q = p₀ + r • p₁
    output r, witness ()

/-- error: a protocol ends with an `output` line -/
#guard_msgs (error, drop warning) in
def noOutput : PlainScript ℕ ℕ oneMessageProto ℕ ℕ :=
  protocol
    input t, witness w
    prover sends a : ℕ := w
    verifier checks a = t

/-- error: `output` must be the last line -/
#guard_msgs (error, drop warning) in
def outputNotLast : PlainScript ℕ ℕ oneMessageProto ℕ ℕ :=
  protocol
    input t, witness w
    output t
    prover sends a : ℕ := w

/-- error: expected the index `i` of `a i` -/
#guard_msgs (error, drop warning) in
def wrongIndex {R : Type} [CommRing R] (C : UnivCarrier R) (n : ℕ)
    (roundFn : EvalFn R n → List R → C.U) {d : ℕ} (D : Fin d → R) :
    OracleScript (R × List R) (mvSlot R n).bundle (R × List R) (mvSlot R n).bundle
      (sumcheckRoundProto C) :=
  protocol
    input (_t, xs), oracles f
    prover sends oracle g : C.U using C.toInterface := roundFn f xs
    verifier sends challenge r : R
    verifier queries a i := g (D i) for j : Fin d
    output (r, xs), oracles f

end Rejected

end Choreo.NotationTests
