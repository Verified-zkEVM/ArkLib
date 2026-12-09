/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Relative.Basic
public import CompPoly.Multivariate.Eval
public import CompPoly.Multivariate.VarsDegrees

/-!
# Summands of relative Sum-check

Sum-check proves a claim `∑ x : Fin k → Fin d, F(D ∘ x) = t` about a polynomial `F`, the
*summand*. In plain Sum-check the verifier has oracle access to `F` itself. In the protocols that
use Sum-check, `F` is usually built from other data. Spartan and zero-checks, for example, sum
`eq(τ, ·)` times a combination of committed polynomials, for a public point `τ`. A `Summand`
records how the summand is presented to the verifier, and the protocol of
`Sumcheck.Relative.Summand.round` and `Sumcheck.Relative.Summand.chain` runs over any summand.

For each number `k` of variables left, a summand `S : Summand R deg` gives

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
security of plain Sum-check: perfect completeness and, over a finite integral domain `R` with
uniform challenges, round-by-round soundness with error `deg / |R|` at each challenge and
soundness with error `k * deg / |R|` over `k` rounds.

## Main definitions

* `Sumcheck.Relative.Summand`: a summand presented by public statements and oracles.
* `Sumcheck.Relative.Summand.language`: the claims about a summand that hold.
* `Sumcheck.Relative.oracleSummand`: plain Sum-check, where the oracle holds the summand itself.
* `Sumcheck.Relative.Summand.recordChallenges`: the same summand, with the challenges drawn so far
  added to the statement.
* `Sumcheck.Relative.Summand.frame`: the same summand inside a larger protocol, with extra public
  data and extra oracles that every round passes on unchanged.
* `Sumcheck.Relative.Summand.relation`, `Sumcheck.Relative.Summand.IsFixInvariant`: the true claims
  together with a prover state that satisfies an invariant, and the condition that fixing a variable
  keeps the invariant. The completeness theorems of `round` and `chain` go between these relations.
  A caller with no private prover state uses the invariant `⊤` (`IsFixInvariant.top`).
* `Sumcheck.Relative.Summand.mul`: the product of two summands with independent oracles.
* `Sumcheck.Relative.eqPolynomial`: the computable equality polynomial `eq(τ, ·)`.
* `Sumcheck.Relative.Summand.eqWeighted`: a summand `G` weighted by `c · eq(τ, ·)`, the summand of
  zero-checks and of Spartan's first Sum-check, for the Boolean domain `![0, 1]`.

## Main results

* `Sumcheck.Relative.Summand.mem_frame_language`: a claim about `S.frame P B` holds exactly when
  its part about `S` holds.
* `Sumcheck.Relative.Summand.frame_fixOracle_impl_inr`: a round answers a query to the extra
  oracles with the same query to the extra oracles before the round.
* `Sumcheck.Relative.Summand.IsFixInvariant.top`: fixing a variable keeps the trivial invariant
  `⊤`, the invariant of a caller with no private prover state.
* `Sumcheck.Relative.Summand.IsFixInvariant.frame`: an invariant of `S` together with a condition
  on the extra data and the prover state is an invariant of `S.frame P B`.
* `Sumcheck.Relative.Summand.mem_mul_language`: a claim about `S₁.mul S₂` holds exactly when the
  product of the two summands sums to the target.
* `Sumcheck.Relative.eval_eqPolynomial`, `Sumcheck.Relative.degreeOf_eqPolynomial_le`,
  `Sumcheck.Relative.partialEvalFirst_eqPolynomial`: the value of `eq(τ, ·)`, its degree bound `1`
  in each variable, and the scalar that fixing its first variable leaves.
* `Sumcheck.Relative.Summand.mem_eqWeighted_language`: a claim `((t, (g, c, τ)), o)` about
  `G.eqWeighted` holds exactly when `c · ∑ y, eq(τ, D ∘ y) · G(D ∘ y) = t`.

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
* **Framing.** A protocol that runs Sum-check between its own stages has data that the summand
  does not read but a later stage needs: public values such as a point `τ` or the instance, other
  oracles such as a committed witness, and the prover's private state. `S.frame P B` adds the
  public data `P` to the statement and the oracles `B` to the oracle bundle, and every round passes
  them on unchanged. The rounds carry the prover's private state, of any type `W`, unchanged as
  well (`Summand.round`). Completeness may need more than the truth of each claim: a later stage
  may need that the extra oracle holds the prover's witness, for example. `S.relation D inv k`
  pairs the true claims with an invariant `inv` of the statement, the oracle data and the prover
  state, and the completeness theorems hold for every invariant that fixing a variable keeps
  (`IsFixInvariant`). Soundness concerns only the claims, and the soundness theorems apply to
  `S.frame P B` as to any summand.
* **Combinators.** `S₁.mul S₂` and `G.eqWeighted` prove `poly_fix` from those of their parts, with
  CompPoly's `CMvPolynomial.partialEvalFirst_mul`, and their degree bounds with
  `CPoly.degreeOf_mul_le`. The weight of `eqWeighted` is the Boolean `eq`: the weighted sum is the
  multilinear extension of `G` on `{0, 1}^k` only for the domain `![0, 1]`. Another domain needs
  a weight from the Lagrange basis of its points, which is not provided here. The factors of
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
oracles. Checking the final claim of `chain` needs that capability in addition to `S`, and for
`oracleSummand` it is one query. -/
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

/-- **Record the challenges in the statement.** The statement of `S.recordChallenges` is a
statement of `S` together with the list of challenges drawn so far, and fixing the first variable
to `r` appends `r` to the list. The summand and the oracles are those of `S`. Starting from the
empty list, the final claim of the `k`-round chain lists the challenges `r₁, …, r_k` in the order
they were drawn. A later stage can read this point from the statement, for example to evaluate a
public polynomial such as `eq(τ, ·)` there. -/
def recordChallenges : Summand R deg where
  Stmt k := S.Stmt k × List R
  Oracle := S.Oracle
  poly x o := S.poly x.1 o
  fixStmt r x := (S.fixStmt r x.1, x.2 ++ [r])
  fixOracle := S.fixOracle
  poly_fix r x o := S.poly_fix r x.1 o

/-! ### Framing -/

/-- **The summand `S` inside a larger protocol, with extra data that the rounds carry.** The
statement with `k` variables left is a statement of `S` with extra public data of type `P`, and the
oracle bundle is that of `S` with the extra oracles `B` on the right (`OracleBundle.sum`). The
summand is `S.poly` of the parts about `S`, and it reads neither the extra data nor the extra
oracles. Fixing the first variable fixes it in the parts about `S` and keeps the extra data. The
extra oracles pass through the identity map (`OracleMap.par` with `OracleMap.id B`). A protocol
that commits to a witness, draws a point `τ` and then runs Sum-check uses this summand to bring
`τ` and the committed oracle to the stage after the Sum-check. -/
def frame (P : Type) (B : OracleBundle) : Summand R deg where
  Stmt k := S.Stmt k × P
  Oracle k := (S.Oracle k).sum B
  poly x o := S.poly x.1 o.1
  fixStmt r x := (S.fixStmt r x.1, x.2)
  fixOracle r := (S.fixOracle r).par (OracleMap.id B)
  poly_fix r x o := S.poly_fix r x.1 o.1

variable (P : Type) (B : OracleBundle)

/-- A claim `((t, (x, p)), (o, b))` about `S.frame P B` holds exactly when its part `((t, x), o)`
about `S` holds. The extra data `p` and `b` play no role. -/
@[simp]
theorem mem_frame_language {k : ℕ} (t : R) (x : S.Stmt k) (p : P) (o : (S.Oracle k).Data)
    (b : B.Data) :
    ((t, (x, p)), (o, b)) ∈ (S.frame P B).language D k ↔ ((t, x), o) ∈ S.language D k :=
  Iff.rfl

/-- Fixing the first variable of a statement of `S.frame P B` fixes it in the statement of `S` and
keeps the extra data. -/
@[simp]
theorem frame_fixStmt {k : ℕ} (r : R) (x : S.Stmt (k + 1)) (p : P) :
    (S.frame P B).fixStmt r (x, p) = (S.fixStmt r x, p) :=
  rfl

/-- Fixing the first variable of the oracle data of `S.frame P B` fixes it in the data of `S` and
keeps the data of the extra oracles. -/
@[simp]
theorem frame_fixOracle_f {k : ℕ} (r : R) (o : (S.Oracle (k + 1)).Data) (b : B.Data) :
    ((S.frame P B).fixOracle r).f (o, b) = ((S.fixOracle r).f o, b) :=
  rfl

/-- **The extra oracles stay as they are.** After a round, a query `q` to the extra oracles `B`
runs as the same query `q` to the extra oracles before the round. Over a chain of rounds, a query
to `B` about the final claim therefore runs as the same query to `B` about the first claim. -/
theorem frame_fixOracle_impl_inr {k : ℕ} (r : R) (q : B.Query) :
    ((S.frame P B).fixOracle (k := k) r).impl (.inr q) =
      liftM (((S.frame P B).Oracle (k + 1)).spec.query
        (Sum.inr q : (S.Oracle (k + 1)).Query ⊕ B.Query)) :=
  simulateQ_spec_query _ q

/-- After a round, a query `q` to the oracles of `S` runs as the queries of `S.fixOracle r` to the
oracles of `S` before the round, and makes no query to `B`. -/
theorem frame_fixOracle_impl_inl {k : ℕ} (r : R) (q : (S.Oracle k).Query) :
    ((S.frame P B).fixOracle r).impl (.inl q) =
      simulateQ (OracleMap.fst (S.Oracle (k + 1)) B).impl ((S.fixOracle r).impl q) :=
  rfl

/-! ### Completeness relations with a prover state -/

/-- **The true claims about `S` with `k` variables left, together with a prover state that
satisfies `inv`**: the pairs `(((t, x), o), w)` with `((t, x), o) ∈ S.language D k` and
`inv k x o w`. The invariant `inv` relates the statement `x`, the oracle data `o` and the prover's
private state `w : W`; it does not read the target. With `W := Unit` and the invariant `⊤`, which
holds everywhere, the relation holds exactly for the true claims. The completeness theorems of
`round` and `chain` go from `S.relation D inv (k + 1)` to `S.relation D inv k` when fixing a
variable keeps `inv` (`IsFixInvariant`). -/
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

/-- **Invariants of a framed summand.** If fixing a variable keeps the invariant `inv` of `S`, it
keeps the invariant of `S.frame P B` that asks `inv` of the parts about `S` and a condition `φ` of
the extra data, the extra oracle data and the prover state. Since the rounds keep all three, `φ`
needs no condition of its own. For example, `φ p b w` can state that the extra oracle `b` holds
the prover's witness `w`. -/
theorem IsFixInvariant.frame {W : Type} {inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop}
    (h : S.IsFixInvariant inv) (φ : P → B.Data → W → Prop) :
    (S.frame P B).IsFixInvariant fun k x o w => inv k x.1 o.1 w ∧ φ x.2 o.2 w :=
  fun r x o w hw => ⟨h r x.1 o.1 w hw.1, hw.2⟩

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

/-- **The equality polynomial** `eq(τ, ·)` in `k` variables, the product over `i` of the affine
polynomials `(1 - τ i) + (2 τ i - 1) X i`. Its value at `y` is
`∏ i, (τ i * y i + (1 - τ i) * (1 - y i))` (`eval_eqPolynomial`). On the Boolean cube it is the
indicator of `τ` when `τ` is Boolean, and in general `∑ y ∈ {0, 1}^k, eq(τ, y) G(y)` is the
multilinear extension of `G` on the cube, evaluated at `τ`. It has degree at most `1` in each
variable (`degreeOf_eqPolynomial_le`), and fixing its first variable to `r` multiplies
`eq(Fin.tail τ, ·)` by the scalar `τ 0 * r + (1 - τ 0) * (1 - r)`
(`partialEvalFirst_eqPolynomial`). It is computable: its monomials are expanded by `#eval`. -/
def eqPolynomial {k : ℕ} (τ : Fin k → R) : CMvPolynomial k R :=
  ∏ i, (CMvPolynomial.C (1 - τ i) + CMvPolynomial.C (2 * τ i - 1) * CMvPolynomial.X i)

/-- The value of `eq(τ, ·)` at `y` is `∏ i, (τ i * y i + (1 - τ i) * (1 - y i))`. -/
theorem eval_eqPolynomial {k : ℕ} (τ y : Fin k → R) :
    (eqPolynomial τ).eval y = ∏ i, (τ i * y i + (1 - τ i) * (1 - y i)) := by
  rw [eqPolynomial, CMvPolynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [CMvPolynomial.eval_add, CMvPolynomial.eval_mul, CMvPolynomial.eval_C,
    CMvPolynomial.eval_X]
  ring

/-- The degree of a finite product in variable `i` is at most the sum of the degrees of the
factors. -/
private theorem degreeOf_prod_le {k : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → CMvPolynomial k R) (i : Fin k) :
    (∏ j ∈ s, f j).degreeOf i ≤ ∑ j ∈ s, (f j).degreeOf i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← map_one (CMvPolynomial.CHom (n := k) (R := R))]
    exact (degreeOf_C (1 : R) i).le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (degreeOf_mul_le i _ _).trans (Nat.add_le_add_left ih _)

/-- `eq(τ, ·)` has degree at most `1` in each variable. -/
theorem degreeOf_eqPolynomial_le [Nontrivial R] {k : ℕ} (τ : Fin k → R) (i : Fin k) :
    (eqPolynomial τ).degreeOf i ≤ 1 := by
  have hfactor : ∀ j, (CMvPolynomial.C (1 - τ j) + CMvPolynomial.C (2 * τ j - 1) *
      CMvPolynomial.X j : CMvPolynomial k R).degreeOf i ≤ if i = j then 1 else 0 := fun j => by
    refine (degreeOf_add_le i _ _).trans (max_le (by rw [degreeOf_C]; exact Nat.zero_le _) ?_)
    refine (degreeOf_mul_le i _ _).trans ?_
    rw [degreeOf_C, degreeOf_X, zero_add]
  calc (eqPolynomial τ).degreeOf i
      ≤ ∑ j, (CMvPolynomial.C (1 - τ j) + CMvPolynomial.C (2 * τ j - 1) *
          CMvPolynomial.X j : CMvPolynomial k R).degreeOf i := degreeOf_prod_le _ _ i
    _ ≤ ∑ j, if i = j then 1 else 0 := Finset.sum_le_sum fun j _ => hfactor j
    _ = 1 := by simp

/-- **Fixing the first variable of `eq(τ, ·)`.** Setting the first variable to `r` turns
`eq(τ, ·)` into the scalar `τ 0 * r + (1 - τ 0) * (1 - r)` times `eq(Fin.tail τ, ·)`. -/
theorem partialEvalFirst_eqPolynomial {k : ℕ} (r : R) (τ : Fin (k + 1) → R) :
    CMvPolynomial.partialEvalFirst r (eqPolynomial τ) =
      CMvPolynomial.C (τ 0 * r + (1 - τ 0) * (1 - r)) * eqPolynomial (Fin.tail τ) := by
  rw [eqPolynomial, Fin.prod_univ_succ, ← CMvPolynomial.partialEvalFirstHom_apply,
    _root_.map_mul, map_prod]
  simp only [CMvPolynomial.partialEvalFirstHom_apply, CMvPolynomial.partialEvalFirst_add,
    CMvPolynomial.partialEvalFirst_mul, CMvPolynomial.partialEvalFirst_C,
    CMvPolynomial.partialEvalFirst_X_zero, CMvPolynomial.partialEvalFirst_X_succ]
  congr 1
  change CMvPolynomial.CHom _ + CMvPolynomial.CHom _ * CMvPolynomial.CHom _ =
    CMvPolynomial.CHom _
  rw [← _root_.map_mul, ← _root_.map_add]
  congr 1
  ring

namespace Summand

variable [Nontrivial R] {degG : ℕ}

/-- **The summand `G` weighted by `c · eq(τ, ·)`.** The statement with `k` variables left is a
triple `(g, c, τ)` of a statement `g` of `G`, a scalar `c` and the remaining coordinates
`τ : Fin k → R`, and the oracles are those of `G`. The summand is `c · eq(τ, ·) · G.poly g o`
(`eqPolynomial`), with degree at most `degG + 1` in each variable. Fixing the first variable to
`r` fixes it in `G` with `G.fixStmt r` and `G.fixOracle r`, multiplies the scalar by
`τ 0 * r + (1 - τ 0) * (1 - r)` and drops the first coordinate of `τ`. After `k` rounds with
challenges `r₁, …, r_k`, starting from the scalar `c`, the scalar is `c · eq(τ, (r₁, …, r_k))`.
The verifier reads `c` and `τ` in the clear and never evaluates `eq`.

The weight is the Boolean `eq`, and the construction is meant for the domain `D = ![0, 1]`. There,
a claim `((t, (g, c, τ)), o)` states `c · ∑ y ∈ {0, 1}^k, eq(τ, y) G(y) = t`
(`mem_eqWeighted_language`), and a zero-check reduces the claim that `G` vanishes on the cube to
this claim with `t = 0`, `c = 1` and a random `τ`. On another domain the weight does not have this
meaning: with one variable, `R = 𝔽₃` and `D = ![0, 1, 2]`, the sum of `τ y + (1 - τ)(1 - y)` over
`D` is `0` for every `τ`. Such a domain needs a weight built from the Lagrange basis of `D`, which
design record D14 describes and this file does not provide. -/
def eqWeighted (G : Summand R degG) : Summand R (degG + 1) where
  Stmt k := G.Stmt k × R × (Fin k → R)
  Oracle := G.Oracle
  poly x o := ⟨CMvPolynomial.C x.2.1 * eqPolynomial x.2.2 * (G.poly x.1 o).val, fun j => by
    have hc := degreeOf_mul_le j (CMvPolynomial.C x.2.1) (eqPolynomial x.2.2)
    have hτ := degreeOf_eqPolynomial_le x.2.2 j
    have hG := (G.poly x.1 o).property j
    rw [degreeOf_C, zero_add] at hc
    exact (degreeOf_mul_le j _ _).trans (by omega)⟩
  fixStmt r x := (G.fixStmt r x.1, x.2.1 * (x.2.2 0 * r + (1 - x.2.2 0) * (1 - r)),
    Fin.tail x.2.2)
  fixOracle := G.fixOracle
  poly_fix r x o := by
    change CMvPolynomial.C (x.2.1 * (x.2.2 0 * r + (1 - x.2.2 0) * (1 - r))) *
        eqPolynomial (Fin.tail x.2.2) * (G.poly (G.fixStmt r x.1) ((G.fixOracle r).f o)).val =
      CMvPolynomial.partialEvalFirst r
        (CMvPolynomial.C x.2.1 * eqPolynomial x.2.2 * (G.poly x.1 o).val)
    rw [CMvPolynomial.partialEvalFirst_mul, CMvPolynomial.partialEvalFirst_mul,
      CMvPolynomial.partialEvalFirst_C, partialEvalFirst_eqPolynomial, G.poly_fix,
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

variable {d : ℕ} (D : Fin d → R)

/-- **The claims about `G.eqWeighted`.** A claim `((t, (g, c, τ)), o)` holds exactly when
`c · ∑ y, eq(τ, D ∘ y) · G(D ∘ y) = t`, with `eq(τ, z) = ∏ i, (τ i z i + (1 - τ i)(1 - z i))`
and `G = G.poly g o`. On the Boolean domain `D = ![0, 1]` the point `D ∘ y` runs over the cube
`{0, 1}^k`, and the claim states that `c` times the multilinear extension of `G` on the cube,
evaluated at `τ`, is `t`. -/
theorem mem_eqWeighted_language {k : ℕ} (t : R) (g : G.Stmt k) (c : R) (τ : Fin k → R)
    (o : (G.Oracle k).Data) :
    ((t, (g, c, τ)), o) ∈ G.eqWeighted.language D k ↔
      c * ∑ y : Fin k → Fin d,
        (∏ i, (τ i * D (y i) + (1 - τ i) * (1 - D (y i)))) * (G.poly g o).val.eval (D ∘ y) =
          t :=
  (G.eqWeighted.mem_language D t (g, c, τ) o).trans <| by
    simp only [eqWeighted, CMvPolynomial.eval_mul, CMvPolynomial.eval_C, eval_eqPolynomial,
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
