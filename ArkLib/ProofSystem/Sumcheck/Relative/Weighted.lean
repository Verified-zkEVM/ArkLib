/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Relative.Codec
public import ArkLib.ProofSystem.Sumcheck.Relative.Summand

/-!
# Weighted summands of Sum-check

A weighted Sum-check claim sums a summand `F` over a grid `D : Fin d → R` with a weight on each
grid point of each variable:

`∑ y : Fin k → Fin d, (∏ j, wⱼ(y j)) · F(D ∘ y) = t`.

A `WeightedSummand R deg d` is a `Summand R deg` together with its grid `D` and, for each
statement `x` with `k` variables left and each variable `j : Fin k`, the weights
`weight x j : Fin d → R` of that variable on the grid. The weights are public: they are a function
of the statement. Plain Sum-check is the case where every weight is `1`
(`language_eq_of_weight_eq_one`, `Summand.toWeighted_language`). Gruen's form of the zero-check
(`Summand.eqFactored`) weighs the variable `j` by `1 − τⱼ` at `0` and `τⱼ` at `1`.

The structure has one law besides those of `Summand`, the *tail-weight law* `weight_fixStmt`:
fixing the first variable to `r` keeps the weights of the other variables,
`weight (S.fixStmt r x) j = weight x j.succ`. The law `poly_fix` of the summand does not imply it.
Over a field of odd characteristic, with the constant summand `1` on the grid `{0, 1}` and one
variable left after the fix, the weights `[1, 0]` give the true sum `1`, and weights that changed
to `[1, 1]` after the fix would give `2`.

In a round on the claim `(t, x)` with oracle data `o`, the honest prover sends the univariate
polynomial

`h(X) = ∑ y : Fin k → Fin d, (∏ j, weight x j.succ (y j)) · F(X, D ∘ y)`

(`honestMessage`), and the verifier checks the rule `S.rule x`: the nodes `D i` with the weights
`weight x 0 i` of the first variable. The two language laws of design record D21 (section 5.1)
hold for every weighted summand.

* The claim `(t, x)` is true exactly when the rule holds at `h`: `(S.rule x).apply h = t`
  (`mem_language_succ_iff`).
* The claim `(a, S.fixStmt r x)` about the oracles `S.fixOracle r` is true exactly when `a = h(r)`
  (`mem_language_fix_iff`). This is where the tail-weight law enters.

`WeightedSummand.roundWith` (`Sumcheck/Relative/WeightedRound.lean`) is the round with these
laws, and its soundness proof uses only them.

## Main definitions

* `Sumcheck.Relative.WeightedSummand`: a summand with a grid and weights.
* `Sumcheck.Relative.WeightedSummand.language`: the weighted claims that hold.
* `Sumcheck.Relative.WeightedSummand.relation`: the true claims together with a prover state that
  satisfies an invariant.
* `Sumcheck.Relative.Summand.toWeighted`: a summand with a grid and every weight `1`.
* `Sumcheck.Relative.lineMessage`, `Sumcheck.Relative.weightedRoundMessage`: the restriction
  `f(X, z)` and the weighted sum of restrictions, as computable messages.
* `Sumcheck.Relative.WeightedSummand.rule`, `Sumcheck.Relative.WeightedSummand.honestMessage`:
  the rule that a round checks and the honest round polynomial.

## Main results

* `Sumcheck.Relative.WeightedSummand.language_eq_of_weight_eq_one`,
  `Sumcheck.Relative.Summand.toWeighted_language`: with every weight `1`, the weighted language is
  the language of the summand.
* `Sumcheck.Relative.WeightedSummand.language_zero`: with no variables left, the weighted
  language is the language of the summand.
* `Sumcheck.Relative.evaluate_weightedRoundMessage`: the value of the weighted message.
* `Sumcheck.Relative.WeightedSummand.rule_apply_honestMessage`: the rule at the honest message is
  the weighted sum over the whole grid.
* `Sumcheck.Relative.WeightedSummand.mem_language_succ_iff`,
  `Sumcheck.Relative.WeightedSummand.mem_language_fix_iff`: the two language laws.

## Implementation notes

* **A separate structure.** The weights live in a structure that extends `Summand` and leaves
  `Summand` unchanged (design record D21, section 11, answer 4). The grid is a field, because the
  weights are indexed by its points. A weighted summand reuses `poly_fix`, `fixStmts`,
  `fixOracles`, `IsFixInvariant` and `FinalEval` of its summand.
* **The honest message.** `weightedRoundMessage` lists the coefficients of `h` directly
  (`Message.ofFn`): the coefficient of `X ^ i` is `∑ y, (∏ j, w j (y j)) · cᵢ(y)`, where `cᵢ(y)`
  is the coefficient of `X ^ i` in the restriction `F(X, D ∘ y)` (`lineMessage`). Both are
  computable.
-/

@[expose] public section

namespace Sumcheck.Relative

open CPoly CompPoly Interactive
open Sumcheck.Impl.Representation (Message evaluate evaluate_eq toMessage_val evaluate_ofFn
  evaluate_eq_sum_coeff)

/-- **A weighted summand of Sum-check.** It is a summand `Summand R deg` together with
its grid `grid : Fin d → R` and, for each statement `x` with `k` variables left and each variable
`j : Fin k`, the weights `weight x j : Fin d → R` of that variable on the grid. A claim `(t, x)`
with oracle data `o` states `∑ y, (∏ j, weight x j (y j)) · F(grid ∘ y) = t`, where
`F = poly x o` (`WeightedSummand.language`). The weights are public: the verifier computes them
from the statement. Fixing the first variable keeps the weights of the others
(`weight_fixStmt`). -/
structure WeightedSummand (R : Type) [CommSemiring R] [DecidableEq R] (deg d : ℕ) : Type 1
    extends Summand R deg where
  /-- The grid: a claim sums the summand over the points `grid ∘ y`, for `y : Fin k → Fin d`. -/
  grid : Fin d → R
  /-- The weights of the variable `j` on the grid, for a statement with `k` variables left. -/
  weight {k : ℕ} : Stmt k → Fin k → Fin d → R
  /-- **The tail-weight law.** Fixing the first variable to `r` keeps the weights of the other
  variables: the variable `j` after the fix is the variable `j.succ` before it. -/
  weight_fixStmt {k : ℕ} (r : R) (x : Stmt (k + 1)) (j : Fin k) :
    weight (fixStmt r x) j = weight x j.succ

namespace WeightedSummand

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg d : ℕ} (S : WeightedSummand R deg d)

/-- **The weighted claims about `S` that hold, with `k` variables left**: the targets `t`,
statements `x` and oracle data `o` with
`∑ y : Fin k → Fin d, (∏ j, S.weight x j (y j)) · F(S.grid ∘ y) = t`, where `F = S.poly x o`. -/
def language (k : ℕ) : Set ((R × S.Stmt k) × (S.Oracle k).Data) :=
  {q | ∑ y : Fin k → Fin d, (∏ j, S.weight q.1.2 j (y j)) *
      (S.poly q.1.2 q.2).val.eval (S.grid ∘ y) = q.1.1}

/-- A claim `((t, x), o)` holds exactly when
`∑ y, (∏ j, S.weight x j (y j)) · (S.poly x o)(S.grid ∘ y) = t`. -/
theorem mem_language {k : ℕ} (t : R) (x : S.Stmt k) (o : (S.Oracle k).Data) :
    ((t, x), o) ∈ S.language k ↔
      ∑ y : Fin k → Fin d, (∏ j, S.weight x j (y j)) *
        (S.poly x o).val.eval (S.grid ∘ y) = t :=
  Iff.rfl

/-- **With every weight `1` at level `k`, the weighted language at level `k` is the language of
the summand** over the grid: the claim `(t, x)` states `∑ y, F(S.grid ∘ y) = t`. Only the weights
of the statements with `k` variables left need to be `1`. -/
theorem language_eq_of_weight_eq_one (k : ℕ)
    (h : ∀ (x : S.Stmt k) (j : Fin k) (i : Fin d), S.weight x j i = 1) :
    S.language k = S.toSummand.language S.grid k := by
  ext ⟨⟨t, x⟩, o⟩
  simp only [mem_language, Summand.mem_language, h, Finset.prod_const_one, one_mul]

/-- **With no variables left, the weighted language is the language of the summand**: the
weights form the empty product, and a final claim `((t, x), o)` holds exactly when the constant
summand `S.poly x o` is `t` (`Summand.mem_language_zero`). The final check of a `FinalEval` of
`S.toSummand` therefore decides the final claims of a weighted loop. -/
theorem language_zero : S.language 0 = S.toSummand.language S.grid 0 := by
  ext ⟨⟨t, x⟩, o⟩
  simp only [mem_language, Summand.mem_language, Finset.univ_eq_empty, Finset.prod_empty,
    one_mul]

/-- **The true weighted claims with `k` variables left, together with a prover state that
satisfies `inv`**: the pairs `(((t, x), o), w)` with `((t, x), o) ∈ S.language k` and
`inv k x o w`, as in `Summand.relation`. -/
def relation {W : Type} (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (k : ℕ) :
    Set (((R × S.Stmt k) × (S.Oracle k).Data) × W) :=
  {q | q.1 ∈ S.language k ∧ inv k q.1.1.2 q.1.2 q.2}

/-- **With the trivial invariant, the relation is the true claims.** -/
theorem relation_top {W : Type} (k : ℕ) :
    S.relation (⊤ : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) k =
      {q | q.1 ∈ S.language k} :=
  Set.ext fun _ => ⟨And.left, fun h => ⟨h, trivial⟩⟩

/-- **With no variables left, the weighted relation is the relation of the summand**
(`language_zero`). -/
theorem relation_zero {W : Type} (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) :
    S.relation inv 0 = S.toSummand.relation S.grid inv 0 := by
  simp only [relation, Summand.relation, language_zero]

end WeightedSummand

/-! ### Unit weights -/

namespace Summand

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg d : ℕ}

/-- **A summand with the grid `D` and every weight `1`.** Its weighted language is the language of
`S` over `D` (`toWeighted_language`). -/
def toWeighted (S : Summand R deg) (D : Fin d → R) : WeightedSummand R deg d :=
  { S with
    grid := D
    weight := fun _ _ _ => 1
    weight_fixStmt := fun _ _ _ => rfl }

/-- **At weight `1` the weighted language is `sumcheckLang`**: the weighted claims about
`S.toWeighted D` are the claims about `S` over the grid `D`. -/
theorem toWeighted_language (S : Summand R deg) (D : Fin d → R) (k : ℕ) :
    (S.toWeighted D).language k = S.language D k :=
  (S.toWeighted D).language_eq_of_weight_eq_one k fun _ _ _ => rfl

end Summand

/-! ### The honest round message -/

section Message

variable {R : Type} [CommSemiring R] [DecidableEq R] [Nontrivial R] (deg : ℕ)

/-- **The restriction `f(X, z)` as a message**: the univariate polynomial that keeps the first
variable of `f` and evaluates the other `k` variables at `z`. It is
`Sumcheck.Impl.Computable.restrictionSum` with the single point `z`, which ArkLib defines from
CompPoly's operations in `ArkLib/ProofSystem/Sumcheck/Impl/IndexedProjection.lean`. It has degree
at most `deg` when `f` has degree at most `deg` in its first variable
(`Impl.Computable.restrictionSum_degree_le`). -/
def lineMessage {k : ℕ} (z : Fin k → R) (f : Input R deg (k + 1)) : Message R deg :=
  ⟨Impl.Computable.restrictionSum 0 (fun _ : Unit => z) f.val,
    Impl.Computable.restrictionSum_degree_le 0 _ f.val (f.property 0)⟩

/-- The restriction `f(X, z)` takes the value `f(a, z)` at `a`. -/
theorem evaluate_lineMessage {k : ℕ} (z : Fin k → R) (f : Input R deg (k + 1)) (a : R) :
    evaluate R deg (lineMessage deg z f) a = f.val.eval (Fin.cons a z) := by
  rw [evaluate_eq, toMessage_val]
  change (Impl.Computable.restrictionSum 0 (fun _ : Unit => z) f.val).toPoly.eval a = _
  simp only [Impl.Computable.restrictionSum_toPoly, Finset.univ_unique, Finset.sum_singleton,
    MvPolynomial.eval_evalExcept, Fin.insertNth_zero', CPoly.eval_equiv]

variable {d : ℕ} (D : Fin d → R)

/-- **The weighted round message** `h(X) = ∑ y : Fin k → Fin d, (∏ j, w j (y j)) · f(X, D ∘ y)`,
for weights `w j : Fin d → R` on the `k` variables after the first. It lists the coefficients of
`h`: the coefficient of `X ^ i` is the weighted sum of the coefficients of `X ^ i` in the
restrictions `f(X, D ∘ y)` (`lineMessage`). With every weight `1` it is the honest message of the
plain round, `roundMessage deg D f`. -/
def weightedRoundMessage {k : ℕ} (w : Fin k → Fin d → R) (f : Input R deg (k + 1)) :
    Message R deg :=
  Message.ofFn fun i => ∑ y : Fin k → Fin d,
    (∏ j, w j (y j)) * (lineMessage deg (D ∘ y) f).val.coeff i

/-- **The value of the weighted round message**: at `a` it is
`∑ y, (∏ j, w j (y j)) · f(a, D ∘ y)`. -/
theorem evaluate_weightedRoundMessage {k : ℕ} (w : Fin k → Fin d → R) (f : Input R deg (k + 1))
    (a : R) :
    evaluate R deg (weightedRoundMessage deg D w f) a =
      ∑ y : Fin k → Fin d, (∏ j, w j (y j)) * f.val.eval (Fin.cons a (D ∘ y)) := by
  simp only [weightedRoundMessage, evaluate_ofFn, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← evaluate_lineMessage deg (D ∘ y) f a, evaluate_eq_sum_coeff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end Message

namespace WeightedSummand

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg d : ℕ} (S : WeightedSummand R deg d)

/-- **The rule of a round on the statement `x`**: the nodes `S.grid i` with the weights
`S.weight x 0 i` of the first variable. A round checks `(S.rule x).apply g = t`, the sum
`∑ i, S.weight x 0 i · g(S.grid i) = t` (`rule_apply`). -/
def rule {k : ℕ} (x : S.Stmt (k + 1)) : Rule R d :=
  ⟨fun i => .pt (S.grid i), S.weight x 0⟩

/-- The rule of a round weighs the value of `g` at each grid point by the first variable's
weight there. -/
theorem rule_apply {k : ℕ} (x : S.Stmt (k + 1)) (g : Message R deg) :
    (S.rule x).apply g = ∑ i, S.weight x 0 i * evaluate R deg g (S.grid i) :=
  rfl

section Nontrivial

variable [Nontrivial R]

/-- **The honest round message** on the statement `x` with oracle data `o`:
`h(X) = ∑ y, (∏ j, S.weight x j.succ (y j)) · F(X, S.grid ∘ y)`, where `F = S.poly x o`. It
weighs the variables after the first by their weights. -/
def honestMessage {k : ℕ} (x : S.Stmt (k + 1)) (o : (S.Oracle (k + 1)).Data) : Message R deg :=
  weightedRoundMessage deg S.grid (fun j => S.weight x j.succ) (S.poly x o)

/-- The honest message at `a` is `∑ y, (∏ j, S.weight x j.succ (y j)) · F(a, S.grid ∘ y)`. -/
theorem evaluate_honestMessage {k : ℕ} (x : S.Stmt (k + 1)) (o : (S.Oracle (k + 1)).Data)
    (a : R) :
    evaluate R deg (S.honestMessage x o) a =
      ∑ y : Fin k → Fin d, (∏ j, S.weight x j.succ (y j)) *
        (S.poly x o).val.eval (Fin.cons a (S.grid ∘ y)) :=
  evaluate_weightedRoundMessage deg S.grid _ _ a

/-- **The rule at the honest message is the weighted sum over the whole grid**: the first
variable's weights times the honest message at the grid points sum to
`∑ y : Fin (k + 1) → Fin d, (∏ j, S.weight x j (y j)) · F(S.grid ∘ y)`. -/
theorem rule_apply_honestMessage {k : ℕ} (x : S.Stmt (k + 1)) (o : (S.Oracle (k + 1)).Data) :
    (S.rule x).apply (S.honestMessage x o) =
      ∑ y : Fin (k + 1) → Fin d, (∏ j, S.weight x j (y j)) *
        (S.poly x o).val.eval (S.grid ∘ y) := by
  simp only [rule_apply, evaluate_honestMessage, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.consEquiv fun _ => Fin d) _ _ fun ⟨a, y⟩ => ?_
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.comp_cons]
  ring

/-- **The first language law**: the claim `(t, x)` with oracle data `o` holds exactly when the
honest message satisfies the round's rule at `t`. -/
theorem mem_language_succ_iff {k : ℕ} (t : R) (x : S.Stmt (k + 1))
    (o : (S.Oracle (k + 1)).Data) :
    ((t, x), o) ∈ S.language (k + 1) ↔ (S.rule x).apply (S.honestMessage x o) = t := by
  rw [rule_apply_honestMessage]
  rfl

/-- **The second language law**: after the first variable is fixed to `r`, the claim with target
`a` about the statement `S.fixStmt r x` and the oracles `S.fixOracle r` holds exactly when `a` is
the honest message at `r`. The proof uses `poly_fix` for the summand and the tail-weight law
`weight_fixStmt` for the weights. -/
theorem mem_language_fix_iff {k : ℕ} (a r : R) (x : S.Stmt (k + 1))
    (o : (S.Oracle (k + 1)).Data) :
    ((a, S.fixStmt r x), (S.fixOracle r).f o) ∈ S.language k ↔
      evaluate R deg (S.honestMessage x o) r = a := by
  rw [mem_language, evaluate_honestMessage]
  simp only [S.weight_fixStmt, S.poly_fix, CMvPolynomial.partialEvalFirst_eval]

end Nontrivial

end WeightedSummand

end Sumcheck.Relative
