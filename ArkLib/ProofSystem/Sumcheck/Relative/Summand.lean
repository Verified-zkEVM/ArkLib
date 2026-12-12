/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Relative.Basic
public import ArkLib.ToCompPoly.Multivariate.Eq
public import CompPoly.Multivariate.Eval
public import CompPoly.Multivariate.VarsDegrees

/-!
# Summands of relative Sum-check

Sum-check proves a claim `∑ x : Fin k → Fin d, F(D ∘ x) = t` about a polynomial `F`, the
*summand*. In plain Sum-check the verifier has oracle access to `F` itself. In the protocols that
use Sum-check, `F` is usually built from other data. Spartan and zero-checks, for example, sum
`eq(τ, ·)` times a combination of committed polynomials, for a public point `τ`. A `Summand`
records how the summand is presented to the verifier, and the protocol of
`Sumcheck.Relative.Summand.round` and the loop `Sumcheck.Relative.Summand.sumcheck` runs over any
summand.

Notation:

* `S : Summand R deg` is a summand, with degree at most `deg` in each variable.
* `D : Fin d → R` is the grid: a claim sums the summand over the points `D ∘ x`, for
  `x : Fin k → Fin d`.
* `G : Summand R degG` is a summand that `eqWeighted` weights by `c · eq(τ, ·)`.

For each number `k` of variables left, the summand `S` gives

* a type `S.Stmt k` of public statements, which the verifier reads directly;
* an oracle bundle `S.Oracle k`, which the verifier only queries;
* the summand `S.poly x o : Input R deg k` of a statement `x` and oracle data `o`.

Fixing the first variable to a challenge `r` maps a statement with `k + 1` variables left to a
statement with `k` variables left (`S.fixStmt r`), and the oracles to virtual oracles over them
(`S.fixOracle r`). The one law, `S.poly_fix`, says that the summand after the fix is the summand
before the fix with its first variable set to `r`.

A claim about `S` with `k` variables left is a target `t`, a statement `x` and oracle data `o`. It
holds when `S.poly x o` sums to `t` over the grid (`Sumcheck.Relative.Summand.language`). In the
round over `S`, the honest prover sends the round polynomial `g` of `S.poly x o` in the clear. The
verifier checks `g` as in plain Sum-check and outputs the claim `(g(r), S.fixStmt r x)` about the
oracles `S.fixOracle r`. The security proofs use only `S.poly_fix`. Every summand therefore has the
security of plain Sum-check: perfect completeness and, over a finite commutative semiring `R`
satisfying `IsDomain R`, with uniform challenges, round-by-round soundness with error `deg / |R|` at
each challenge and soundness with error `k * deg / |R|` over `k` rounds.

## Main definitions

* `Sumcheck.Relative.Summand`: a summand presented by public statements and oracles.
* `Sumcheck.Relative.Summand.language`: the claims about a summand that hold.
* `Sumcheck.Relative.oracleSummand`: plain Sum-check, where the oracle holds the summand itself.
* `Sumcheck.Relative.Summand.fixStmts`, `Sumcheck.Relative.Summand.fixOracles`: the statement and
  the oracles after every variable is fixed, to the challenges in draw order. They are the maps
  that `k` rounds apply to the statement and the oracles.
* `Sumcheck.Relative.Summand.recordChallenges`: the same summand, with the challenges drawn so far
  added to the statement.
* `Sumcheck.Relative.Summand.relation`, `Sumcheck.Relative.Summand.IsFixInvariant`: the true claims
  together with a prover state that satisfies an invariant, and the condition that fixing a variable
  keeps the invariant. The completeness theorem of `round` goes between these relations. A caller
  with no private prover state uses the invariant `⊤` (`IsFixInvariant.top`).
* `Sumcheck.Relative.Summand.mul`: the product of two summands with independent oracles.
* `Sumcheck.Relative.Summand.eqWeighted`: a summand `G` weighted by `c · eq(τ, ·)`, the summand of
  zero-checks and of Spartan's first Sum-check, for a grid whose entries are exactly `0` and `1`, in
  either order. The weight is the computable `CPoly.CMvPolynomial.eqPolynomial` of
  `ArkLib.ToCompPoly.Multivariate.Eq`.

## Main results

* `Sumcheck.Relative.Summand.IsFixInvariant.top`, `Sumcheck.Relative.Summand.relation_top`:
  fixing a variable keeps the trivial invariant `⊤`, the invariant of a caller with no private
  prover state, and with `⊤` the relation holds exactly for the true claims.
* `Sumcheck.Relative.Summand.eval_poly_fixStmts_fixOracles`: after every variable is fixed to
  `r`, the constant summand is the summand before the fixes evaluated at `r`.
* `Sumcheck.Relative.Summand.IsFixInvariant.eqWeighted`: an invariant of `G` is an invariant of
  `G.eqWeighted`.
* `Sumcheck.Relative.Summand.eval_poly_fixStmts_fixOracles`: after every variable is fixed to
  `r`, the constant summand is the input summand at `r`.
* `Sumcheck.Relative.Summand.mem_mul_language`: a claim about `S₁.mul S₂` holds exactly when the
  product of the two summands sums to the target.
* `Sumcheck.Relative.Summand.mem_eqWeighted_language`: a claim `((t, (g, c, τ)), o)` about
  `G.eqWeighted` holds exactly when `c · ∑ y, eq(τ, D ∘ y) · G(D ∘ y) = t`.
* `Sumcheck.Relative.Summand.eqWeighted_fixStmts`,
  `Sumcheck.Relative.Summand.eqWeighted_fixStmts_eq_eval`: after every variable of `(g, c, τ)` is
  fixed to `r`, the scalar is `c · eq(τ, r)`.

## Implementation notes

* **Functional presentation.** The summand is a function of the statement and the oracle data.
  Every claim is therefore true or false independently of any prover, and soundness needs no
  hypothesis on `S`. In some protocols the oracles only constrain the summand: in BaseFold,
  FRI-Binius and WHIR the oracle is a word, and the summand comes from a polynomial whose encoding
  is close to the word. Several polynomials can be that close. Such a presentation goes through a
  witness, and its soundness needs a bound on the number of nearby summands and a reflection
  property of folding with an error of its own. It is not covered here. Design record D14
  (`docs/design/interaction-rebuild/D14-sumcheck-summands.md`) describes it.
* **Virtual oracles.** `S.fixOracle r` is an `OracleMap`: it answers each query by queries to the
  oracles before the fix, and it does not read the statement. The rounds therefore create no new
  input oracles. A query to the oracles of the final claim runs as queries to the oracles of the
  first claim. A compiler that replaces the input oracles by commitments therefore opens them only
  for the final check. The round messages are public, and the compiler has no round-message
  oracles to commit to.
* **Public and oracle data.** Data that the verifier reads in the clear belongs in `S.Stmt k`, and
  data that it only queries belongs in `S.Oracle k`. A compiler commits to exactly the oracles.
* **Prover state.** The rounds carry the prover's private state, of any type `W`, unchanged
  (`Summand.round`). Completeness may need more than the truth of each claim: a later stage may
  need that an oracle holds the prover's witness, for example. `S.relation D inv k` pairs the true
  claims with an invariant `inv` of the statement, the oracle data and the prover state, and the
  completeness theorems hold for every invariant that fixing a variable keeps (`IsFixInvariant`).
  Soundness concerns only the claims.
* **Combinators.** `S₁.mul S₂` and `G.eqWeighted` prove `poly_fix` from those of their parts, with
  CompPoly's `CMvPolynomial.partialEvalFirst_mul`, and their degree bounds with
  `CPoly.degreeOf_mul_le`. The weight of `eqWeighted` is the Boolean `eq`: the weighted sum is the
  multilinear extension of `G` on `{0, 1}^k` when the grid's entries are exactly `0` and `1`, as in
  `![0, 1]` or `![1, 0]`. Interpolation on other nodes needs a weight from the Lagrange
  basis of the nodes, under the conditions of design record D14 (section 6, item 1), and is not
  provided here. The factors of
  `mul` have independent oracles. A product whose factors share oracles, as in GKR, is not
  provided either.
-/

@[expose] public section

namespace Sumcheck.Relative

open CPoly Interactive

/-- **A summand of relative Sum-check, presented by public statements and oracles.** For each
number `k` of variables left, the summand `poly x o` is a polynomial in `k` variables with degree
at most `deg` in each variable, determined by a public statement `x : Stmt k` and the data `o` of
the oracles `Oracle k`. Fixing the first variable to `r` maps the statement by `fixStmt r` and the
oracles by the virtual oracle `fixOracle r`, and the summand changes from `F` to `F(r, ·)`
(`poly_fix`). Plain Sum-check is `oracleSummand`. -/
structure Summand (R : Type) [CommSemiring R] [DecidableEq R] (deg : ℕ) : Type 1 where
  /-- The public statement of a claim with `k` variables left, besides its target. The verifier
  reads it directly. For a summand `eq(τ, ·) · G` it holds the point `τ` and a scalar factor. -/
  Stmt : ℕ → Type
  /-- The oracles of a claim with `k` variables left. The verifier only queries them. -/
  Oracle : ℕ → OracleBundle
  /-- The summand with `k` variables left, determined by the statement and the oracle data. -/
  poly {k : ℕ} : Stmt k → (Oracle k).Data → Input R deg k
  /-- The statement after the first variable is fixed to `r`. -/
  fixStmt {k : ℕ} : R → Stmt (k + 1) → Stmt k
  /-- The oracles after the first variable is fixed to `r`: a virtual oracle that answers each
  query by queries to the oracles before the fix. It does not depend on the statement. -/
  fixOracle {k : ℕ} : R → OracleMap (Oracle (k + 1)) (Oracle k)
  /-- Fixing the first variable of the statement and the oracles to `r` fixes the first variable
  of the summand: the summand after the fix is `F(r, ·)`, where `F` is the summand before. -/
  poly_fix {k : ℕ} (r : R) (x : Stmt (k + 1)) (o : (Oracle (k + 1)).Data) :
    (poly (fixStmt r x) ((fixOracle r).f o)).val = CMvPolynomial.partialEvalFirst r (poly x o).val

namespace Summand

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg : ℕ} (S : Summand R deg)
  {d : ℕ} (D : Fin d → R)

/-- **The claims about the summand `S` that hold, with `k` variables left**: the targets `t`,
statements `x` and oracle data `o` such that `S.poly x o` sums to `t` over the grid `D`, that is,
`(t, S.poly x o) ∈ sumcheckLang deg D k`. A claim is the pair of the statement `(t, x)` and the
oracle data `o`, as in the input of an oracle verifier. -/
def language (k : ℕ) : Set ((R × S.Stmt k) × (S.Oracle k).Data) :=
  {q | (q.1.1, S.poly q.1.2 q.2) ∈ sumcheckLang deg D k}

/-- A claim `((t, x), o)` holds exactly when `∑ y : Fin k → Fin d, (S.poly x o)(D ∘ y) = t`. -/
theorem mem_language {k : ℕ} (t : R) (x : S.Stmt k) (o : (S.Oracle k).Data) :
    ((t, x), o) ∈ S.language D k ↔ ∑ y : Fin k → Fin d, (S.poly x o).val.eval (D ∘ y) = t :=
  Iff.rfl

/-- With no variables left, a claim `((t, x), o)` holds exactly when the constant summand
`S.poly x o` is `t`. A summand need not let a verifier compute this constant from queries to the
oracles. Checking the final claim of the loop `sumcheck` needs that capability in addition to
`S` (`FinalEval`), and for `oracleSummand` it is one query. -/
@[simp]
theorem mem_language_zero (t : R) (x : S.Stmt 0) (o : (S.Oracle 0).Data) :
    ((t, x), o) ∈ S.language D 0 ↔ (S.poly x o).val.eval Fin.elim0 = t :=
  mem_sumcheckLang_zero deg D t (S.poly x o)

/-- `poly_fix` with the virtual oracle `fixFirstVar`: the summand after fixing the first variable
to `r` is `fixFirstVar r` applied to the summand before. -/
theorem poly_fixStmt_fixOracle [Nontrivial R] {k : ℕ} (r : R) (x : S.Stmt (k + 1))
    (o : (S.Oracle (k + 1)).Data) :
    S.poly (S.fixStmt r x) ((S.fixOracle r).f o) = (fixFirstVar r).f (S.poly x o) :=
  Subtype.ext (S.poly_fix r x o)

/-! ### Fixing every variable -/

/-- **The statement after every variable is fixed**, to `r 0`, …, `r (k - 1)` in this order:
`S.fixStmt (r 0)` first, then `S.fixStmt (r 1)`, and so on. These are the maps that `k` rounds of
Sum-check apply to the statement, with the challenges in draw order. -/
def fixStmts : {k : ℕ} → (Fin k → R) → S.Stmt k → S.Stmt 0
  | 0, _, x => x
  | _ + 1, r, x => fixStmts (Fin.tail r) (S.fixStmt (r 0) x)

/-- **The oracles after every variable is fixed**, to `r 0`, …, `r (k - 1)` in this order: the
composition of the virtual oracles `S.fixOracle (r 0)`, …, `S.fixOracle (r (k - 1))`. A query to
the result runs as the queries of these maps, the last one first, to the oracles before the fixes.
These are the maps that `k` rounds of Sum-check apply to the oracles, with the challenges in draw
order. -/
def fixOracles : {k : ℕ} → (Fin k → R) → OracleMap (S.Oracle k) (S.Oracle 0)
  | 0, _ => OracleMap.id _
  | _ + 1, r => (fixOracles (Fin.tail r)).comp (S.fixOracle (r 0))

/-- **Fixing every variable evaluates the summand at the challenges.** After every variable of the
statement `x` and the oracle data `o` is fixed to `r 0`, …, `r (k - 1)` in this order
(`fixStmts`, `fixOracles`), the constant summand is the summand `S.poly x o` at the point `r`. It
follows from `poly_fix` one variable at a time. A read-back theorem about the final point of a
particular summand specializes this statement. -/
theorem eval_poly_fixStmts_fixOracles {k : ℕ} (r : Fin k → R) (x : S.Stmt k)
    (o : (S.Oracle k).Data) :
    (S.poly (S.fixStmts r x) ((S.fixOracles r).f o)).val.eval Fin.elim0 =
      (S.poly x o).val.eval r := by
  induction k with
  | zero => exact congrArg (CMvPolynomial.eval · _) (Subsingleton.elim (α := Fin 0 → R) _ _)
  | succ k ih =>
    refine (ih (Fin.tail r) (S.fixStmt (r 0) x) ((S.fixOracle (r 0)).f o)).trans ?_
    rw [S.poly_fix, CMvPolynomial.partialEvalFirst_eval, Fin.cons_self_tail]

/-- **Record the challenges in the statement.** The statement of `S.recordChallenges` is a
statement of `S` together with the list of challenges drawn so far, and fixing the first variable
to `r` appends `r` to the list. The summand and the oracles are those of `S`. Starting from the
empty list, the final claim of the `k`-round loop `sumcheck` lists the challenges `r₁, …, r_k` in
the order they were drawn. A later stage can read this point from the statement, for example to
evaluate a public polynomial such as `eq(τ, ·)` there. -/
def recordChallenges : Summand R deg where
  Stmt k := S.Stmt k × List R
  Oracle := S.Oracle
  poly x o := S.poly x.1 o
  fixStmt r x := (S.fixStmt r x.1, x.2 ++ [r])
  fixOracle := S.fixOracle
  poly_fix r x o := S.poly_fix r x.1 o

/-! ### Completeness relations with a prover state -/

/-- **The true claims about `S` with `k` variables left, together with a prover state that
satisfies `inv`**: the pairs `(((t, x), o), w)` with `((t, x), o) ∈ S.language D k` and
`inv k x o w`. The invariant `inv` relates the statement `x`, the oracle data `o` and the prover's
private state `w : W`; it does not read the target. With `W := Unit` and the invariant `⊤`, which
holds everywhere, the relation holds exactly for the true claims (`relation_top`). The
completeness theorem of `round` goes from `S.relation D inv (k + 1)` to `S.relation D inv k` when
fixing a variable keeps `inv` (`IsFixInvariant`). -/
def relation {W : Type} (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (k : ℕ) :
    Set (((R × S.Stmt k) × (S.Oracle k).Data) × W) :=
  {q | q.1 ∈ S.language D k ∧ inv k q.1.1.2 q.1.2 q.2}

/-- **Fixing a variable keeps the invariant `inv`.** For every challenge `r`, if a statement `x`,
oracle data `o` and prover state `w` with `k + 1` variables left satisfy `inv`, then so do
`S.fixStmt r x`, `(S.fixOracle r).f o` and the same `w` with `k` variables left. The rounds of
Sum-check keep the prover state, and their completeness needs exactly this of an invariant. -/
def IsFixInvariant {W : Type} (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) :
    Prop :=
  ∀ {k : ℕ} (r : R) (x : S.Stmt (k + 1)) (o : (S.Oracle (k + 1)).Data) (w : W),
    inv (k + 1) x o w → inv k (S.fixStmt r x) ((S.fixOracle r).f o) w

/-- **The trivial invariant is kept.** Fixing a variable keeps the invariant `⊤`, which holds for
every statement, oracle data and prover state. A caller with no private prover state passes
`W := Unit` and `inv := ⊤`: then `S.relation D ⊤ k` holds exactly for the true claims, and this
lemma is the `IsFixInvariant` hypothesis of the completeness theorems. -/
theorem IsFixInvariant.top {S : Summand R deg} {W : Type} :
    S.IsFixInvariant (⊤ : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) :=
  fun _ _ _ _ _ => trivial

/-- **With the trivial invariant, the relation is the true claims.** `S.relation D ⊤ k` holds for a
claim and a prover state exactly when the claim lies in `S.language D k`. -/
theorem relation_top {W : Type} (k : ℕ) :
    S.relation D (⊤ : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) k =
      {q | q.1 ∈ S.language D k} :=
  Set.ext fun _ => ⟨And.left, fun h => ⟨h, trivial⟩⟩

end Summand

section OracleSummand

variable (R : Type) [CommSemiring R] [DecidableEq R] [Nontrivial R] (deg : ℕ)

/-- **Plain Sum-check as a summand: the oracle holds the summand itself.** The oracle with `k`
variables left is the input oracle `input R deg k`, the statement is empty, and fixing the first
variable to `r` is the virtual oracle `fixFirstVar r`. A claim `((t, ()), f)` holds exactly when
`(t, f) ∈ sumcheckLang deg D k`. -/
def oracleSummand : Summand R deg where
  Stmt _ := Unit
  Oracle := input R deg
  poly _ f := f
  fixStmt _ _ := ()
  fixOracle r := fixFirstVar r
  poly_fix _ _ _ := rfl

end OracleSummand

/-! ### Products of summands -/

namespace Summand

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg₁ deg₂ : ℕ}

/-- **The product of two summands with independent oracles.** The statement with `k` variables
left is a pair of statements of `S₁` and `S₂`, and the oracle bundle is that of `S₁` with that of
`S₂` on the right (`OracleBundle.sum`). The summand is the product `S₁.poly x₁ o₁ * S₂.poly x₂ o₂`,
with degree at most `deg₁ + deg₂` in each variable (`CPoly.degreeOf_mul_le`). Fixing the first
variable fixes it in both factors: `fixStmt` acts on both statements and `fixOracle` is
`OracleMap.par` of the two virtual oracles. `poly_fix` follows from those of `S₁` and `S₂`, since
fixing a variable commutes with products (`CMvPolynomial.partialEvalFirst_mul`).

The factors share no oracle. A product whose factors query one oracle bundle, as the wiring and
layer polynomials of GKR do, needs one bundle and fixes that agree on it, which this construction
does not provide. -/
def mul (S₁ : Summand R deg₁) (S₂ : Summand R deg₂) : Summand R (deg₁ + deg₂) where
  Stmt k := S₁.Stmt k × S₂.Stmt k
  Oracle k := (S₁.Oracle k).sum (S₂.Oracle k)
  poly x o := ⟨(S₁.poly x.1 o.1).val * (S₂.poly x.2 o.2).val, fun j =>
    (degreeOf_mul_le j _ _).trans
      (Nat.add_le_add ((S₁.poly x.1 o.1).property j) ((S₂.poly x.2 o.2).property j))⟩
  fixStmt r x := (S₁.fixStmt r x.1, S₂.fixStmt r x.2)
  fixOracle r := (S₁.fixOracle r).par (S₂.fixOracle r)
  poly_fix r x o :=
    (congrArg₂ (· * ·) (S₁.poly_fix r x.1 o.1) (S₂.poly_fix r x.2 o.2)).trans
      (CMvPolynomial.partialEvalFirst_mul r _ _).symm

variable {d : ℕ} (D : Fin d → R) (S₁ : Summand R deg₁) (S₂ : Summand R deg₂)

/-- A claim `((t, (x₁, x₂)), (o₁, o₂))` about `S₁.mul S₂` holds exactly when the product of the
two summands sums to `t` over the grid `D`. -/
theorem mem_mul_language {k : ℕ} (t : R) (x₁ : S₁.Stmt k) (x₂ : S₂.Stmt k)
    (o₁ : (S₁.Oracle k).Data) (o₂ : (S₂.Oracle k).Data) :
    ((t, (x₁, x₂)), (o₁, o₂)) ∈ (S₁.mul S₂).language D k ↔
      ∑ y : Fin k → Fin d,
        (S₁.poly x₁ o₁).val.eval (D ∘ y) * (S₂.poly x₂ o₂).val.eval (D ∘ y) = t :=
  ((S₁.mul S₂).mem_language D t (x₁, x₂) (o₁, o₂)).trans <| by
    simp only [mul, CMvPolynomial.eval_mul]

end Summand

/-! ### The `eq`-weighted summand -/

section EqWeighted

variable {R : Type} [CommRing R] [DecidableEq R]

namespace Summand

variable {degG : ℕ}

/-- **The summand `G` weighted by `c · eq(τ, ·)`.** The statement with `k` variables left is a
triple `(g, c, τ)` of a statement `g` of `G`, a scalar `c` and the remaining coordinates
`τ : Fin k → R`, and the oracles are those of `G`. The summand is `c · eq(τ, ·) · G.poly g o`
(`CPoly.CMvPolynomial.eqPolynomial`), with degree at most `degG + 1` in each variable. Fixing the
first variable to `r` fixes it in `G` with `G.fixStmt r` and `G.fixOracle r`, multiplies the
scalar by `τ 0 * r + (1 - τ 0) * (1 - r)` and drops the first coordinate of `τ`. After `k` rounds
with challenges `r₁, …, r_k`, starting from the scalar `c`, the scalar is
`c · eq(τ, (r₁, …, r_k))` (`eqWeighted_fixStmts_eq_eval`). The verifier reads `c` and `τ` in the
clear. In each round it updates the one scalar factor `c` by the factor of `eq` at the challenge,
and it never expands the weight polynomial.

The weight is the Boolean `eq`, and the construction is meant for a grid `D` whose entries are
exactly `0` and `1`, as in `![0, 1]` or `![1, 0]`. There, a claim `((t, (g, c, τ)), o)` states
`c · ∑ y ∈ {0, 1}^k, eq(τ, y) G(y) = t` (`mem_eqWeighted_language`), and a zero-check reduces
the claim that `G` vanishes on the cube to this claim with `t = 0`, `c = 1` and a random `τ`. On
another domain the weight does not have this meaning: with one variable, `R = 𝔽₃` and
`D = ![0, 1, 2]`, the sum of `τ y + (1 - τ)(1 - y)` over `D` is `0` for every `τ`. Interpolation
on other nodes needs a weight built from the Lagrange basis of `D`, under the conditions of design
record D14 (section 6, item 1): the nodes are distinct over a field, and more generally their
pairwise differences are units. This file does not provide that weight. -/
def eqWeighted (G : Summand R degG) : Summand R (degG + 1) where
  Stmt k := G.Stmt k × R × (Fin k → R)
  Oracle := G.Oracle
  poly x o := ⟨CMvPolynomial.C x.2.1 * CMvPolynomial.eqPolynomial x.2.2 * (G.poly x.1 o).val,
    fun j => by
    have hc := degreeOf_mul_le j (CMvPolynomial.C x.2.1) (CMvPolynomial.eqPolynomial x.2.2)
    have hτ := CMvPolynomial.degreeOf_eqPolynomial_le x.2.2 j
    have hG := (G.poly x.1 o).property j
    rw [degreeOf_C, zero_add] at hc
    exact (degreeOf_mul_le j _ _).trans (by omega)⟩
  fixStmt r x := (G.fixStmt r x.1, x.2.1 * (x.2.2 0 * r + (1 - x.2.2 0) * (1 - r)),
    Fin.tail x.2.2)
  fixOracle := G.fixOracle
  poly_fix r x o := by
    change CMvPolynomial.C (x.2.1 * (x.2.2 0 * r + (1 - x.2.2 0) * (1 - r))) *
        CMvPolynomial.eqPolynomial (Fin.tail x.2.2) *
          (G.poly (G.fixStmt r x.1) ((G.fixOracle r).f o)).val =
      CMvPolynomial.partialEvalFirst r
        (CMvPolynomial.C x.2.1 * CMvPolynomial.eqPolynomial x.2.2 * (G.poly x.1 o).val)
    rw [CMvPolynomial.partialEvalFirst_mul, CMvPolynomial.partialEvalFirst_mul,
      CMvPolynomial.partialEvalFirst_C, CMvPolynomial.partialEvalFirst_eqPolynomial, G.poly_fix,
      show ∀ a b : R, (CMvPolynomial.C (a * b) : CMvPolynomial _ R) =
        CMvPolynomial.C a * CMvPolynomial.C b from _root_.map_mul CMvPolynomial.CHom]
    ring

variable (G : Summand R degG)

/-- Fixing the first variable of a statement `(g, c, τ)` of `G.eqWeighted` to `r` fixes it in `g`,
multiplies `c` by `τ 0 * r + (1 - τ 0) * (1 - r)` and drops `τ 0`. -/
@[simp]
theorem eqWeighted_fixStmt {k : ℕ} (r : R) (g : G.Stmt (k + 1)) (c : R)
    (τ : Fin (k + 1) → R) :
    G.eqWeighted.fixStmt r (g, c, τ) =
      (G.fixStmt r g, c * (τ 0 * r + (1 - τ 0) * (1 - r)), Fin.tail τ) :=
  rfl

/-- **The statement of `G.eqWeighted` after every variable is fixed.** Fixing the variables of
`(g, c, τ)` to `r 0`, …, `r (k - 1)` in this order fixes them in `g`, multiplies `c` by the
factor `τ i * r i + (1 - τ i) * (1 - r i)` of every variable and leaves no coordinate of `τ`. The
proof is an induction on `k` with `eqWeighted_fixStmt` and `Fin.prod_univ_succ`.
`eqWeighted_fixStmts_eq_eval` writes the product as `eq(τ, r)`. -/
theorem eqWeighted_fixStmts {k : ℕ} (r : Fin k → R) (g : G.Stmt k) (c : R) (τ : Fin k → R) :
    G.eqWeighted.fixStmts r (g, c, τ) =
      (G.fixStmts r g, c * ∏ i, (τ i * r i + (1 - τ i) * (1 - r i)), Fin.elim0) := by
  induction k generalizing c with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact congrArg (fun τ' => (G.fixStmts r g, c, τ')) (Subsingleton.elim _ _)
  | succ k ih =>
    refine (ih (Fin.tail r) (G.fixStmt (r 0) g) _ (Fin.tail τ)).trans ?_
    rw [Fin.prod_univ_succ, mul_assoc]
    rfl

/-- **The scalar after every variable is fixed is `c · eq(τ, r)`.** Fixing the variables of
`(g, c, τ)` to `r 0`, …, `r (k - 1)` in this order leaves the scalar `c` times the value of
`CPoly.CMvPolynomial.eqPolynomial τ` at `r`. This is `eqWeighted_fixStmts` with
`CMvPolynomial.eval_eqPolynomial`. -/
theorem eqWeighted_fixStmts_eq_eval {k : ℕ} (r : Fin k → R) (g : G.Stmt k) (c : R)
    (τ : Fin k → R) :
    G.eqWeighted.fixStmts r (g, c, τ) =
      (G.fixStmts r g, c * (CMvPolynomial.eqPolynomial τ).eval r, Fin.elim0) := by
  rw [eqWeighted_fixStmts, CMvPolynomial.eval_eqPolynomial]

/-- Fixing every variable of the oracles of `G.eqWeighted` fixes them in the oracles of `G`: the
weighted summand has the oracles and the `fixOracle` of `G`. -/
@[simp]
theorem fixOracles_eqWeighted {k : ℕ} (r : Fin k → R) :
    G.eqWeighted.fixOracles r = G.fixOracles r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun m => OracleMap.comp m (G.fixOracle (r 0))) (ih (Fin.tail r))

variable {d : ℕ} (D : Fin d → R)

/-- **The claims about `G.eqWeighted`.** A claim `((t, (g, c, τ)), o)` holds exactly when
`c · ∑ y, eq(τ, D ∘ y) · G(D ∘ y) = t`, with `eq(τ, z) = ∏ i, (τ i z i + (1 - τ i)(1 - z i))`
and `G = G.poly g o`. When the entries of `D` are exactly `0` and `1`, as in `![0, 1]`, and
`0 ≠ 1` in `R`, the point `D ∘ y` runs over the cube `{0, 1}^k` once, and the claim states that
`c` times the multilinear extension of `G` on the cube, evaluated at `τ`, is `t`. -/
theorem mem_eqWeighted_language {k : ℕ} (t : R) (g : G.Stmt k) (c : R) (τ : Fin k → R)
    (o : (G.Oracle k).Data) :
    ((t, (g, c, τ)), o) ∈ G.eqWeighted.language D k ↔
      c * ∑ y : Fin k → Fin d,
        (∏ i, (τ i * D (y i) + (1 - τ i) * (1 - D (y i)))) * (G.poly g o).val.eval (D ∘ y) =
          t :=
  (G.eqWeighted.mem_language D t (g, c, τ) o).trans <| by
    simp only [eqWeighted, CMvPolynomial.eval_mul, CMvPolynomial.eval_C,
      CMvPolynomial.eval_eqPolynomial,
      Function.comp_apply, Finset.mul_sum, mul_assoc]

/-- **Invariants of a weighted summand.** If fixing a variable keeps the invariant `inv` of `G`,
it keeps the invariant of `G.eqWeighted` that asks `inv` of the statement of `G` and the oracle
data. A protocol whose witness is an oracle of `G`, as in Spartan's first Sum-check, uses this to
carry the fact that the witness oracle holds the prover's witness through the rounds. -/
theorem IsFixInvariant.eqWeighted {W : Type}
    {inv : (k : ℕ) → G.Stmt k → (G.Oracle k).Data → W → Prop} (h : G.IsFixInvariant inv) :
    G.eqWeighted.IsFixInvariant fun k x o w => inv k x.1 o w :=
  fun r x o w hw => h r x.1 o w hw

end Summand

end EqWeighted

end Sumcheck.Relative
