/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Data.Polynomial.GeneratorBatch
public import ArkLib.Interactive.Choreo.Context
public import ArkLib.Relation.OracleInterface.CPolynomial

/-!
# Residuals

The setting is univariate: polynomials of degree at most `d` over a field `F`, and a finite set
of points of `F`. The vanishing checks take this set to be the points `D.points` of a finite
domain `D`. Any finite domain works, and the roots of unity are the main example.

A *residual* is a polynomial of degree at most `d` together with a verifier program. The prover
can compute the polynomial from a statement and the data of the input oracles. The verifier
program computes its value at a point from queries to those oracles. The vanishing checks in
`ArkLib/ProofSystem/VanishingCheck/Univariate/` state their claims about residuals. The zero test
(`VanishingCheck.Univariate.zeroTest`) checks the claim that a residual vanishes on a finite set.
It reduces that claim to one query to a quotient oracle and one run of the residual's evaluator.
Generator batching (`VanishingCheck.Univariate.generatorBatch`) combines `k` residuals into one
with the weights of a generator.

The verifier never reads the polynomial itself. It runs the evaluator, which may query several
oracles and combine their answers. The PLONK verifier works this way: it evaluates its gate and
permutation residuals from the wire, accumulator and index oracles. The field `eval_evalAt` states
that the evaluator computes the value of the polynomial and makes no checks.

Residuals are modelled on the summands of the interaction-layer Sum-check. On the Boolean cube, a
summand (`Sumcheck.Relative.Summand`) with its final evaluator
(`Sumcheck.Relative.Summand.FinalEval`, in `ArkLib/ProofSystem/Sumcheck/Relative/FinalEval.lean`)
plays the role that a residual plays here. Both are polynomials determined by the statement and
the oracles. A residual's evaluator computes its value at any point. The final evaluator computes
the value of the summand after Sum-check has fixed every variable.

The polynomial has type `CPolynomial.DegreeLT F (d + 1)`, the computable polynomials of degree
less than `d + 1`. This is the carrier of the quotient zero test
(`FiniteDomainQuotient.Poly F d`), and the carrier of the oracles that
`CPolynomial.DegreeLT.instOracleInterface` answers by evaluation.

## Main definitions

* `VanishingCheck.Univariate.Residual F Stmt In d`: a polynomial of degree at most `d`, determined
  by a statement of type `Stmt` and the data of the oracles `In`. It comes with a verifier program
  that evaluates it.
* `VanishingCheck.Univariate.Residual.language P H`: the claims whose polynomial vanishes on the
  finite set `H`.
* `VanishingCheck.Univariate.Residual.ofOracle d`: one polynomial oracle of degree at most `d`
  and no statement. The evaluator makes one query.
* `VanishingCheck.Univariate.Residual.ofBatch G R`: the weighted sum of `k` residuals `R` with
  the weights `G σ` of a generator `G` at the seed `σ`. The evaluator runs the `k` evaluators in
  turn.

## Main statements

* `VanishingCheck.Univariate.Residual.mem_language`: a claim lies in `P.language H` exactly when
  the polynomial of `P` vanishes at every point of `H`.
* `VanishingCheck.Univariate.Residual.ofBatch_poly_toPoly`: the polynomial of `ofBatch G R` at
  `(s, σ)` is `∑ i, G σ i • (R i).poly s o`. It is the hypothesis `hB` of
  `VanishingCheck.Univariate.generatorBatch`.

## References

* [Gabizon, A., Williamson, Z. J., and Ciobotaru, O., *PLONK: Permutations over Lagrange-bases
  for Oecumenical Noninteractive arguments of Knowledge*][GWZC19], Section 4.
-/

@[expose] public section

namespace VanishingCheck.Univariate

open CompPoly Interactive Interactive.Choreo Polynomial

/-- **A residual**: a polynomial of degree at most `d`, read from the statement and the data of
the input oracles `In`. It comes with a verifier program that computes its value at a point from
oracle queries and makes no checks. -/
structure Residual (F : Type) [Field F] [DecidableEq F] (Stmt : Type) (In : OracleBundle)
    (d : ℕ) where
  /-- The polynomial of the claim with statement `s` and oracle data `o`. -/
  poly : Stmt → In.Data → CPolynomial.DegreeLT F (d + 1)
  /-- The verifier program of the claim with statement `s`. It computes the value of the claim's
  polynomial at the point `z` from queries to the oracles `In`. -/
  evalAt : Stmt → F → VerifierComp (.base In) F
  /-- On the oracle data `o`, the evaluator makes no checks and returns the value of
  `poly s o` at `z`. -/
  eval_evalAt : ∀ s o z, (evalAt s z).eval o = ([], (poly s o).1.eval z)

namespace Residual

variable {F : Type} [Field F] [DecidableEq F] {Stmt : Type} {In : OracleBundle} {d : ℕ}

/-- **The claims whose polynomial vanishes on `H`.** A claim is a statement `s` with oracle data
`o`. It lies in the language when `P.poly s o` is zero at every point of the finite set `H`. -/
def language (P : Residual F Stmt In d) (H : Finset F) : Set (Stmt × In.Data) :=
  {q | ZeroOn H (P.poly q.1 q.2).1.toPoly}

/-- A claim lies in `P.language H` exactly when the polynomial of `P` is zero at every point of
`H`. -/
theorem mem_language (P : Residual F Stmt In d) (H : Finset F) (s : Stmt) (o : In.Data) :
    (s, o) ∈ P.language H ↔ ∀ x ∈ H, (P.poly s o).1.eval x = 0 := by
  simp only [language, Set.mem_ofPred_eq, ZeroOn, ← CPolynomial.eval_toPoly]

/-- **One polynomial oracle as a residual.** The oracle holds a polynomial of degree at most `d`,
which is the polynomial of the residual. There is no statement, and the evaluator queries the
oracle once at the point. This is the input of the legacy quotient zero test
(`QuotientZeroTest`). -/
def ofOracle (d : ℕ) :
    Residual F Unit
      (OracleBundle.of (CPolynomial.DegreeLT F (d + 1)) CPolynomial.DegreeLT.instOracleInterface) d
    where
  poly _ o := o
  evalAt _ z := VerifierComp.query (c₀ := .base _)
    (o := ⟨CPolynomial.DegreeLT F (d + 1), CPolynomial.DegreeLT.instOracleInterface⟩)
    (OracleMap.id _) z
  eval_evalAt _ o z := congrArg (Prod.mk []) (CPolynomial.eval_horner_eq_eval z o.1)

/-- The polynomial of `ofOracle d` is the oracle data. -/
@[simp]
theorem ofOracle_poly (s : Unit)
    (o : (OracleBundle.of (CPolynomial.DegreeLT F (d + 1))
      CPolynomial.DegreeLT.instOracleInterface).Data) :
    (ofOracle (F := F) d).poly s o = o :=
  rfl

variable {S : Type} {k : ℕ}

/-- **The batch of `k` residuals with the weights of a generator.** At the statement `(s, σ)`,
the polynomial is `∑ i, G σ i • (R i).poly s o`, computed in the residuals' carrier by
`GeneratorBatch.batchLT`. The evaluator runs the evaluators of `R 0, …, R (k - 1)` in turn and
returns `∑ i, G σ i * vᵢ`, where `vᵢ` is the value that the evaluator of `R i` returns. It may
repeat a query that two residuals share. A protocol with a cheaper evaluator for its batch, such
as PLONK, passes its own residual to `VanishingCheck.Univariate.generatorBatch` instead. -/
def ofBatch (G : CoreDefinitions.Generator S (Fin k) F) (R : Fin k → Residual F Stmt In d) :
    Residual F (Stmt × S) In d where
  poly q o := GeneratorBatch.batchLT (G q.2) fun i => (R i).poly q.1 o
  evalAt q z := VerifierComp.sumFin k fun i => (G q.2 i * ·) <$> (R i).evalAt q.1 z
  eval_evalAt q o z := by
    rw [VerifierComp.eval_sumFin_of_checks_eq_nil _ _ _ fun i => by
      rw [VerifierComp.eval_map, (R i).eval_evalAt]]
    simp only [VerifierComp.eval_map, eval_evalAt, CPolynomial.eval_toPoly,
      GeneratorBatch.batchLT_toPoly, generatorBatch_eval]

/-- **The polynomial of a batch** at `(s, σ)` is the weighted sum `∑ i, G σ i • (R i).poly s o`.
It is the hypothesis `hB` of `VanishingCheck.Univariate.generatorBatch` for `ofBatch G R`. -/
theorem ofBatch_poly_toPoly (G : CoreDefinitions.Generator S (Fin k) F)
    (R : Fin k → Residual F Stmt In d) (s : Stmt) (σ : S) (o : In.Data) :
    ((ofBatch G R).poly (s, σ) o).1.toPoly = ∑ i, G σ i • ((R i).poly s o).1.toPoly :=
  GeneratorBatch.batchLT_toPoly _ _

end Residual

end VanishingCheck.Univariate
