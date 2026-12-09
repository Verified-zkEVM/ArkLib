/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Relative.Basic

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

end Summand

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

end Sumcheck.Relative
