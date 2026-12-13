/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Summand

/-!
# Linear combinations of Sum-check summands

A family of summands `S i`, indexed by a finite type `ℓ`, shares a bound `deg` on the degree in
each variable, and each member has its own public statements and oracles. With weights
`a : ℓ → R` in a commutative semiring, the linear combination `∑ i, a i • S i` is again a summand
with the degree bound `deg`. Its statement holds one statement per member, its oracles are the
members' oracles side by side (`OracleBundle.indexed`), and fixing a variable fixes it in every
member.

There are two forms:

* `Sumcheck.Summand.sum a S` fixes the weights `a` in its definition;
* `Sumcheck.Summand.sumOf S` reads the weights from the public statement, as the output of a step
  that draws them does (`Batching.combineClaims`). Fixing a variable keeps the weights
  (`Sumcheck.Summand.sumOf_fixStmts`). Every round of Sum-check therefore works on the same
  combination.

## Main definitions

* `Sumcheck.Summand.sum`: the linear combination with fixed weights.
* `Sumcheck.Summand.sumOf`: the linear combination with the weights in the public statement.

## Main statements

* `Sumcheck.Summand.mem_sum_language`: a claim about `sum a S` holds exactly when the weighted sum
  `∑ i, a i * ∑ y, (S i)(D ∘ y)` of the members' grid sums is the target.
* `Sumcheck.Summand.mem_sumOf_language`: the same for `sumOf S`, with the weights read from the
  statement.
* `Sumcheck.Summand.sumOf_fixStmts`: after every variable is fixed, the statement of `sumOf S` has
  the same weights and the members' statements after their own fixes.
* `Sumcheck.Summand.fixOracles_sumOf`: after every variable is fixed, the oracle data of
  `sumOf S` is the members' oracle data after their own fixes.
* `Sumcheck.Summand.eval_sumOf_fixStmts_fixOracles`: after every variable is fixed to `r`, the
  constant summand of `sumOf S` is the weighted sum `∑ i, a i * (S i)(r)` of the members at `r`.
  This is the value that the final claim of Sum-check over `sumOf S` asserts.

## Implementation notes

* **One arity.** Every member has the same number `k` of variables left. A fixed batch of claims
  with different numbers of variables first pads its members to a common arity (design record
  D21, section 6.6), which this file does not provide.
* **One degree bound.** Every member has the degree bound `deg`. A member with a smaller bound
  enters with `deg` as its bound.
* **The weights are scalars.** The summand of `sum a S` is `∑ i, C (a i) * S i`. Fixing a variable
  commutes with sums and with multiplication by a constant (`CMvPolynomial.partialEvalFirstHom`,
  `CMvPolynomial.partialEvalFirst_C`), which gives `poly_fix` from those of the members.
-/

@[expose] public section

namespace Sumcheck

namespace Summand

open CPoly Interactive

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg : ℕ} {ℓ : Type} [Fintype ℓ]

/-- **The linear combination `∑ i, a i • S i` of the summands `S` with fixed weights `a`.** The
statement with `k` variables left holds one statement of each member, and the oracles are the
members' oracles indexed by member (`OracleBundle.indexed`). The summand is
`∑ i, C (a i) * (S i).poly (x i) (o i)`, with degree at most `deg` in each variable. Fixing the
first variable fixes it in every member: `fixStmt` acts on each member's statement, and the
virtual oracle of member `i` after the fix queries only member `i`'s oracles. -/
def sum (a : ℓ → R) (S : ℓ → Summand R deg) : Summand R deg where
  Stmt k := (i : ℓ) → (S i).Stmt k
  Oracle k := OracleBundle.indexed fun i => (S i).Oracle k
  poly := fun {k} x o =>
    ⟨∑ i, CMvPolynomial.C (a i) * ((S i).poly (x i) (o i)).val, fun j => by
      refine Finset.sum_induction _ (fun p : CMvPolynomial k R => p.degreeOf j ≤ deg)
        (fun _ _ hp hq => (degreeOf_add_le j _ _).trans (max_le hp hq)) (by simp) ?_
      intro i _
      refine (degreeOf_mul_le j _ _).trans ?_
      rw [degreeOf_C, zero_add]
      exact ((S i).poly (x i) (o i)).property j⟩
  fixStmt r x i := (S i).fixStmt r (x i)
  fixOracle r := OracleMap.tuple fun i => ((S i).fixOracle r).comp (OracleMap.component _ i)
  poly_fix r x o := by
    dsimp only [OracleMap.tuple, OracleMap.comp, OracleMap.component, Function.comp_apply]
    rw [← CMvPolynomial.partialEvalFirstHom_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [CMvPolynomial.partialEvalFirstHom_apply, CMvPolynomial.partialEvalFirst_mul,
      CMvPolynomial.partialEvalFirst_C, ← (S i).poly_fix]

/-- **The linear combination of the summands `S` with the weights in the statement.** A statement
with `k` variables left is a pair `(a, x)` of weights `a : ℓ → R` and one statement `x i` of each
member, and the summand at it is that of `sum a S` at `x`. Fixing a variable keeps `a`: every
round of Sum-check works on the same combination. The oracles are those of `sum a S`. -/
def sumOf (S : ℓ → Summand R deg) : Summand R deg where
  Stmt k := (ℓ → R) × ((i : ℓ) → (S i).Stmt k)
  Oracle k := OracleBundle.indexed fun i => (S i).Oracle k
  poly x o := (sum x.1 S).poly x.2 o
  fixStmt r x := (x.1, fun i => (S i).fixStmt r (x.2 i))
  fixOracle r := OracleMap.tuple fun i => ((S i).fixOracle r).comp (OracleMap.component _ i)
  poly_fix r x o := (sum x.1 S).poly_fix r x.2 o

variable (S : ℓ → Summand R deg) {d : ℕ} (D : Fin d → R)

/-! ### Languages -/

/-- **A claim about `sum a S`, by the members.** A claim `((t, x), o)` with `k` variables left
holds exactly when the weighted sum of the members' grid sums is the target:
`∑ i, a i * ∑ y, (S i).poly (x i) (o i) (D ∘ y) = t`. -/
theorem mem_sum_language (a : ℓ → R) {k : ℕ} (t : R) (x : (i : ℓ) → (S i).Stmt k)
    (o : ((sum a S).Oracle k).Data) :
    ((t, x), o) ∈ (sum a S).language D k ↔
      ∑ i, a i * ∑ y : Fin k → Fin d, ((S i).poly (x i) (o i)).val.eval (D ∘ y) = t := by
  refine ((sum a S).mem_language D t x o).trans ?_
  simp only [sum, CMvPolynomial.eval_sum, CMvPolynomial.eval_mul, CMvPolynomial.eval_C,
    Finset.mul_sum]
  rw [Finset.sum_comm]

/-- **A claim about `sumOf S`, by the members.** A claim `((t, (a, x)), o)` with `k` variables
left holds exactly when the weighted sum of the members' grid sums, with the weights `a` of the
statement, is the target: `∑ i, a i * ∑ y, (S i).poly (x i) (o i) (D ∘ y) = t`. -/
theorem mem_sumOf_language {k : ℕ} (t : R) (a : ℓ → R) (x : (i : ℓ) → (S i).Stmt k)
    (o : ((sumOf S).Oracle k).Data) :
    ((t, (a, x)), o) ∈ (sumOf S).language D k ↔
      ∑ i, a i * ∑ y : Fin k → Fin d, ((S i).poly (x i) (o i)).val.eval (D ∘ y) = t :=
  mem_sum_language S D a t x o

/-! ### Fixing variables -/

/-- Fixing the first variable of a statement `(a, x)` of `sumOf S` to `r` keeps the weights `a`
and fixes it in each member's statement. -/
@[simp]
theorem sumOf_fixStmt {k : ℕ} (r : R) (a : ℓ → R) (x : (i : ℓ) → (S i).Stmt (k + 1)) :
    (sumOf S).fixStmt r (a, x) = (a, fun i => (S i).fixStmt r (x i)) :=
  rfl

/-- **The statement of `sumOf S` after every variable is fixed**, to `r 0`, …, `r (k - 1)` in this
order: the weights are unchanged, and each member's statement is its own statement after the same
fixes. -/
theorem sumOf_fixStmts {k : ℕ} (r : Fin k → R) (a : ℓ → R) (x : (i : ℓ) → (S i).Stmt k) :
    (sumOf S).fixStmts r (a, x) = (a, fun i => (S i).fixStmts r (x i)) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih (Fin.tail r) fun i => (S i).fixStmt (r 0) (x i)

/-- **The oracle data of `sumOf S` after every variable is fixed**, to `r 0`, …, `r (k - 1)` in
this order: the data of member `i` is its own data after the same fixes. -/
theorem fixOracles_sumOf {k : ℕ} (r : Fin k → R) (o : ((sumOf S).Oracle k).Data) :
    ((sumOf S).fixOracles r).f o = fun i => ((S i).fixOracles r).f (o i) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih (Fin.tail r) fun i => ((S i).fixOracle (r 0)).f (o i)

/-- **The final value of `sumOf S`.** After every variable of the statement `(a, x)` and the
oracle data `o` is fixed to `r 0`, …, `r (k - 1)` in this order, the constant summand is the
weighted sum `∑ i, a i * (S i).poly (x i) (o i) (r)` of the members at the point `r`. The final
claim of Sum-check over `sumOf S` asserts this value. -/
theorem eval_sumOf_fixStmts_fixOracles {k : ℕ} (r : Fin k → R) (a : ℓ → R)
    (x : (i : ℓ) → (S i).Stmt k) (o : ((sumOf S).Oracle k).Data) :
    ((sumOf S).poly ((sumOf S).fixStmts r (a, x)) (((sumOf S).fixOracles r).f o)).val.eval
        Fin.elim0 =
      ∑ i, a i * ((S i).poly (x i) (o i)).val.eval r := by
  refine ((sumOf S).eval_poly_fixStmts_fixOracles r (a, x) o).trans ?_
  simp only [sumOf, sum, CMvPolynomial.eval_sum, CMvPolynomial.eval_mul, CMvPolynomial.eval_C]

end Summand

end Sumcheck
