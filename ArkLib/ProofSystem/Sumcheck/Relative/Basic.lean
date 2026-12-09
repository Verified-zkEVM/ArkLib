/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.LiftContext
public import ArkLib.ProofSystem.Sumcheck.Impl.IndexedProjection
public import CompPoly.Multivariate.PartialEval

/-!
# Relative Sum-check: polynomial claims, oracles and round messages

This file defines the parts of relative Sum-check that do not depend on how the summand is
presented to the verifier. `Sumcheck.Relative.Summand` describes that presentation, and
`Sumcheck.Relative.Summand.round` and `Sumcheck.Relative.Summand.chain` are the protocol over a
summand.

Fix a commutative semiring `R`, an evaluation domain `D : Fin d → R` and a degree bound `deg`. A
polynomial claim with `k` variables left is a pair `(t, f)` of a target `t : R` and a polynomial
`f` in `k` variables with degree at most `deg` in each variable. It holds when
`∑ x : Fin k → Fin d, f (D ∘ x) = t` (`sumcheckLang`). Since the sum runs over indices into `D`,
a point that `D` lists twice is counted twice.

In a round on the claim `(t, f)` with `k + 1` variables, the prover sends the univariate
polynomial `g(X) = ∑ x : Fin k → Fin d, f(X, D ∘ x)` (`roundMessage`) in the clear. The verifier
draws `r : R`, accepts when `∑ i, g(D i) = t`, and continues with the claim `(g(r), f(r, ·))` with
`k` variables. The check reads only the claim and `g`, which are fixed before `r` is drawn. The
verifier evaluates it on the completed transcript, after the draw. The polynomial `f(r, ·)` is the
data of the virtual oracle `fixFirstVar r`, which answers a query `x` with one query
`Fin.cons r x` to `f`.

The round message has type `Message R deg`, a polynomial together with a proof that its degree is
at most `deg`. A prover therefore cannot send a polynomial of higher degree. A protocol that
serializes the message must have its decoder enforce this bound and reject every encoding of a
polynomial of degree above `deg`. For a list of coefficients, one way is to check that the list
has at most `deg + 1` entries, after the decoder has removed trailing zero coefficients if the
encoding allows them.

## Main definitions

* `Sumcheck.Relative.Input`, `Sumcheck.Relative.input`: polynomials in `k` variables with degree
  at most `deg` in each variable, and the oracle that answers evaluation queries to one of them.
* `Sumcheck.Relative.sumcheckLang`: the polynomial claims that hold.
* `Sumcheck.Relative.fixFirstVar`: the virtual oracle `f(r, ·)`.
* `Sumcheck.Relative.roundPolynomial`, `Sumcheck.Relative.roundMessage`: the honest round
  polynomial and the message that carries it with its degree bound.
* `Sumcheck.Relative.roundProtocol`, `Sumcheck.Relative.draw`: the shape of one round, a public
  message and then a challenge, and its uniform challenge sampler.

## Main results

* `Sumcheck.Relative.sum_evaluate_roundMessage`: the honest message sums over `D` to the sum of
  `f` over the grid.
* `Sumcheck.Relative.evaluate_roundMessage_eq_sum_fixFirstVar`: the honest message at `r` is the
  sum of `f(r, ·)` over the grid.

## Implementation notes

The polynomials are CompPoly's `CPoly.CMvPolynomial` and the message is a `CompPoly.CPolynomial`
(`Sumcheck.Impl.Representation.Message`), not Mathlib polynomials. The honest message, the virtual
oracle and the evaluations of the message are therefore computable, and the protocol runs under
`#eval`.
The proofs move to Mathlib through `Representation.toMessage` and `CPoly.fromCMvPolynomial`.

## References

* [Lund, C., Fortnow, L., Karloff, H., and Nisan, N., *Algebraic methods for interactive proof
  systems*][LFKN92]
* [Thaler, J., *Proofs, Arguments, and Zero-Knowledge*][Thaler2023], §4.1
-/

@[expose] public section

namespace Sumcheck.Relative

open scoped ENNReal NNReal
open CPoly CompPoly Interactive Interaction OracleComp
open Sumcheck.Impl.Representation (Message evaluate toMessage evaluate_eq toMessage_val)

variable {R : Type} [CommSemiring R] (deg : ℕ)

/-! ### Oracle data and claims -/

variable (R) in
/-- Polynomials in `k` variables over `R` with degree at most `deg` in each variable: the data of
the input oracle with `k` variables left. -/
abbrev Input (k : ℕ) : Type := {p : CMvPolynomial k R // ∀ j, p.degreeOf j ≤ deg}

variable (R) in
/-- **The input oracle with `k` variables left.** It holds a polynomial in `Input R deg k` and
answers a point `x : Fin k → R` with the value of the polynomial at `x`. -/
@[reducible]
def input (k : ℕ) : OracleBundle :=
  OracleBundle.of (Input R deg k)
    { Query := Fin k → R
      spec := (Fin k → R) →ₒ R
      answer p x := p.val.eval x }

variable (R) in
/-- **The shape of one round**: the prover sends a public message in `Message R deg`, a univariate
polynomial of degree at most `deg`, then the verifier sends a challenge in `R`. -/
abbrev roundProtocol : OracleProtocol :=
  .liftBind (.message (Message R deg)) fun _ => .liftBind (.challenge R) fun _ => .pure ()

variable (R) in
/-- The uniform challenge sampler of `roundProtocol`: the one challenge, after the round message,
is drawn with `$ᵗ R`. -/
def draw [SampleableType R] :
    (c : ChallengeNode oracleRoles (roundProtocol R deg)) →
      ProbComp (challengeSpec oracleRoles (roundProtocol R deg) c)
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => $ᵗ R
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

variable {d : ℕ} (D : Fin d → R)

/-- **The Sum-check claims with `k` variables left**: pairs `(t, f)` with
`∑ x : Fin k → Fin d, f(D ∘ x) = t`. Since the sum runs over indices into `D`, a point that `D`
lists twice is counted twice. -/
def sumcheckLang (k : ℕ) : Set (R × Input R deg k) :=
  {q | ∑ x : Fin k → Fin d, q.2.val.eval (D ∘ x) = q.1}

/-- With no variables left, a claim `(t, f)` holds exactly when the constant `f()` is `t`. -/
@[simp]
theorem mem_sumcheckLang_zero (t : R) (f : Input R deg 0) :
    (t, f) ∈ sumcheckLang deg D 0 ↔ f.val.eval Fin.elim0 = t := by
  simp only [sumcheckLang, Set.mem_ofPred_eq, Fintype.sum_unique]
  rw [Subsingleton.elim (D ∘ default) Fin.elim0]

variable [DecidableEq R]

section Nontrivial

variable [Nontrivial R]

/-- Fixing the first variable does not raise the degree in any remaining variable:
`(partialEvalFirst r f).degreeOf j ≤ f.degreeOf j.succ`. This packages CompPoly's bound on each
monomial, `CMvPolynomial.partialEvalFirst_degreeOf_le`, as a bound on the polynomial. -/
theorem degreeOf_partialEvalFirst_le {k : ℕ} (r : R) (j : Fin k)
    (f : CMvPolynomial (k + 1) R) :
    (CMvPolynomial.partialEvalFirst r f).degreeOf j ≤ f.degreeOf j.succ :=
  Finset.sup_le fun m hm => CMvPolynomial.partialEvalFirst_degreeOf_le r j f
    (fun m' hm' => Finset.le_sup (f := fun m : CMvMonomial (k + 1) => m.degreeOf j.succ)
      (by simpa using hm')) m (by simpa using hm)

variable {deg} in
/-- **The virtual oracle `f(r, ·)`.** It turns the input oracle with `k + 1` variables into the
input oracle with `k` variables by fixing the first variable to `r`. Its data is
`CMvPolynomial.partialEvalFirst r f`, which keeps the degree bound, and it answers a query `x`
with the single query `Fin.cons r x` to `f`. It is the `fixOracle` of `oracleSummand`, whose
oracle holds the summand itself. -/
def fixFirstVar {k : ℕ} (r : R) : OracleMap (input R deg (k + 1)) (input R deg k)
    where
  f p := ⟨CMvPolynomial.partialEvalFirst r p.val, fun j =>
    (degreeOf_partialEvalFirst_le r j p.val).trans (p.property j.succ)⟩
  impl.toFun x := liftM ((input R deg (k + 1)).spec.query (Fin.cons r x))
  law p x := (CMvPolynomial.partialEvalFirst_eval r p.val x).symm

/-! ### The honest round message -/

/-- **The honest round polynomial** `g(X) = ∑ x : Fin k → Fin d, f(X, D ∘ x)`, computed on
CompPoly's carriers as `Impl.Computable.restrictionSum` at variable `0` with the points `D ∘ x`:
split off the first variable, evaluate the coefficients at `D ∘ x` and sum over every `x`. It
agrees with `indexedRoundPolynomial` at round `0`
with no challenges, without the casts that its prefix of challenges needs. -/
def roundPolynomial {k : ℕ} (f : CMvPolynomial (k + 1) R) : CPolynomial R :=
  Impl.Computable.restrictionSum 0 (fun x : Fin k → Fin d => D ∘ x) f

/-- The honest round polynomial is the sum of the restrictions of `f` to the lines through
`D ∘ x` in the first variable. -/
theorem roundPolynomial_toPoly {k : ℕ} (f : CMvPolynomial (k + 1) R) :
    (roundPolynomial D f).toPoly =
      ∑ x : Fin k → Fin d, (CPoly.fromCMvPolynomial f).evalExcept (0 : Fin (k + 1)) (D ∘ x) :=
  Impl.Computable.restrictionSum_toPoly 0 _ f

/-- The honest round polynomial has degree at most `deg` when `f` has degree at most `deg` in
its first variable. -/
theorem roundPolynomial_degree_le {k : ℕ} (f : CMvPolynomial (k + 1) R)
    (hf : f.degreeOf 0 ≤ deg) :
    (roundPolynomial D f).degree ≤ deg :=
  Impl.Computable.restrictionSum_degree_le 0 _ f hf

/-- **The honest round message**: `roundPolynomial D f` with its degree bound, the message that
the honest prover sends in `Summand.round`. -/
def roundMessage {k : ℕ} (f : Input R deg (k + 1)) :
    Message R deg :=
  ⟨roundPolynomial D f.val, roundPolynomial_degree_le deg D f.val (f.property 0)⟩

/-- The honest message at `y` is the sum of `f(y, D ∘ x)` over every `x`. -/
theorem evaluate_roundMessage {k : ℕ} (f : Input R deg (k + 1)) (y : R) :
    evaluate R deg (roundMessage deg D f) y =
      ∑ x : Fin k → Fin d, f.val.eval (Fin.cons y (D ∘ x)) := by
  rw [evaluate_eq, toMessage_val]
  change (roundPolynomial D f.val).toPoly.eval y = _
  simp only [roundPolynomial_toPoly, Polynomial.eval_finsetSum, MvPolynomial.eval_evalExcept,
    Fin.insertNth_zero', CPoly.eval_equiv]

/-- Summing the honest message over `D` gives the sum of `f` over the whole grid. -/
theorem sum_evaluate_roundMessage {k : ℕ} (f : Input R deg (k + 1)) :
    ∑ i, evaluate R deg (roundMessage deg D f) (D i) =
      ∑ x : Fin (k + 1) → Fin d, f.val.eval (D ∘ x) := by
  simp only [evaluate_roundMessage]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.consEquiv fun _ => Fin d) _ _ fun ⟨a, x⟩ => by
    simp only [Fin.consEquiv_apply, Fin.comp_cons]

/-- The honest message at `r` is the sum of the virtual oracle `f(r, ·)` over the grid. -/
theorem evaluate_roundMessage_eq_sum_fixFirstVar {k : ℕ} (f : Input R deg (k + 1)) (r : R) :
    evaluate R deg (roundMessage deg D f) r =
      ∑ x : Fin k → Fin d, ((fixFirstVar r).f f).val.eval (D ∘ x) := by
  simp only [evaluate_roundMessage, fixFirstVar, CMvPolynomial.partialEvalFirst_eval]

end Nontrivial

end Sumcheck.Relative
