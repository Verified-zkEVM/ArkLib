/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: tables in the prover state, both binding orders and any injective nodes
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/ToArkLib/Sumcheck.lean
-/
module

public import ArkLib.ProofSystem.Sumcheck.CodecEvals
public import ArkLib.ProofSystem.Sumcheck.InvariantRound
public import ArkLib.ToCompPoly.Multilinear.Restriction
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Sum-check of a formula in the values of tables

A *table formula* on `n` variables is `m` tables on the Boolean cube and a formula. The tables are
read off the public statement `x`, the oracle data `o` and the prover's state `w`. The formula
gives a *summand* at a point `z`: it takes `x`, `z` and the values at `z` of the multilinear
extensions of the `m` tables (`TableFormula.summand`). The verifier evaluates the formula itself
and never evaluates a table. A factor such as an equality polynomial or a padding product
therefore belongs to the formula.

A weight for each coordinate (`CoordWeights`, the weights of the values `0` and `1`, which may
read `x`) weighs the cube. The claim is `∑_b (∏_a w_a(b_a)) · summand(b) = t`
(`TableFormula.weightedSum`), together with a side condition `side x o w` that Sum-check carries
unchanged. There are two weightings:

* **Plain** (`unitWeights`): the weights are `1`, and the claim is `∑_b summand(b) = t`.
* **Equality-normalized** (`eqWeights pt`): the weights are `(1 - p_a, p_a)` for a point `p = pt x`
  of the statement, and the claim is `∑_b eq(p, b) · summand(b) = t`. The round polynomial is the
  cofactor of the equality factor, and the final check has no equality factor.

## The family of claims

The rounds are the checked rounds of `Sumcheck.InvariantFamily` (`InvariantRound.lean`). The
tables are never part of a statement. The honest round polynomial and the true claim read them
from the prover's state `w`, which `InvariantFamily` passes to `claim` and `poly`. The statement
with `k` variables left is the pair `(x, z)` of the public data and a point `z` of `n`
coordinates. The coordinates already bound hold the challenges, and the others are never read.
With no variable bound, `z` is arbitrary. After all `n` rounds, `z` is the final point in
coordinate order, with no reversal.

*Binding order* (`BindOrder`). With `highFirst`, the round with `k + 1` variables left binds the
highest free coordinate `k`, so the free coordinates are `0, …, k - 1`. This is the convention of
`Sumcheck.reverseVars` and `Summand.recordChallengesRev` in `BindingOrder.lean`: the first
challenge is the highest coordinate, and the list of challenges, newest first, is the point in
coordinate order. With `lowFirst`, the round binds the lowest free coordinate `n - 1 - k`, which is
the order of `Summand.fixStmt`. The claim with `k` variables left (`TableFormula.claim`) is the
weighted sum, over the free coordinates only, of the summand at the point that they complete.

*Interpolation.* The honest round polynomial (`TableFormula.poly`) is the interpolant of the next
claim at the `d + 1` nodes `ν` (`Sumcheck.nodeInterpolate`). Its degree is at most `d` by
construction. It equals the next claim as a function of the round's coordinate exactly when the
summand has degree at most `d` in each variable (`IndividualDegreeLE`). Then the next claim is a
polynomial of degree at most `d`, and `d + 1` distinct nodes determine it
(`Sumcheck.nodeInterpolate_eq_iff`). The nodes are arbitrary and injective. A field of
characteristic two has no nodes `0, 1, …, d`, and nothing here needs them. The wire is the codec
`C`: `Codec.coeffs`, `Codec.evals`, or another lawful codec for the Boolean rule of each round.

The family does not construct a computable summand polynomial from a degree bound on a function.
A function with a degree bound has no executable polynomial. The round polynomial is built
instead from the claim at the nodes, with the proof of its degree inside the message
(`Sumcheck.nodeInterpolate`).

*Restricted tables* (`CompPoly.CMlPolynomialEval.restrictTop`, `restrictBot`). After `j` rounds,
the honest prover holds each table restricted to the `j` bound coordinates, a table with `2 ^ k`
entries for the `k` free coordinates. The claim is the weighted sum, over the Boolean points of the
free coordinates, of the formula at the point and the entries of the restricted tables
(`TableFormula.claim_highFirst_eq_sum_restrictTop`,
`TableFormula.claim_lowFirst_eq_sum_restrictBot`).

## Main definitions

* `Sumcheck.TableFormula`: `m` tables and a formula. `TableFormula.values`, `TableFormula.summand`
  are the values of the tables' extensions at a point, and the formula at them.
* `Sumcheck.CoordWeights`, `Sumcheck.unitWeights`, `Sumcheck.eqWeights`: the weights of the cube.
* `Sumcheck.BindOrder`: the order in which the rounds bind the coordinates.
* `Sumcheck.TableFormula.weightedSum`, `Sumcheck.TableFormula.claim`: the weighted sum over the
  cube, and the running claim.
* `Sumcheck.TableFormula.poly`, `Sumcheck.TableFormula.domain`, `Sumcheck.TableFormula.family`: the
  honest round polynomial, the weighted domain of a round, and the family of claims.
* `Sumcheck.TableFormula.relIn`: the input relation of the sumcheck.
* `Sumcheck.IndividualDegreeLE`: a function of a point has degree at most `d` in each coordinate.
* `Sumcheck.TableFormula.rounds`: the `n` rounds with the codec `C`.

## Main statements

* `Sumcheck.TableFormula.claim_n`, `Sumcheck.TableFormula.claim_zero`,
  `Sumcheck.TableFormula.claim_succ`: the claim with all coordinates free is the weighted sum, with
  none free it is the summand at the point, and binding one coordinate splits it.
* `Sumcheck.TableFormula.claim_highFirst_eq_sum_restrictTop`,
  `Sumcheck.TableFormula.claim_lowFirst_eq_sum_restrictBot`: the partial-sum identity on restricted
  tables.
* `Sumcheck.TableFormula.evaluate_poly`: the honest polynomial takes the next claim at every
  challenge.
* `Sumcheck.TableFormula.family_honest`, `Sumcheck.TableFormula.family_sound`: the family is honest
  and sound, for every injective set of nodes.
* `Sumcheck.TableFormula.rounds_perfectlyComplete`,
  `Sumcheck.TableFormula.rounds_rbrKnowledgeSoundness`: completeness and round-by-round knowledge
  soundness of the rounds, with the named knowledge state function
  `Sumcheck.TableFormula.roundsKnowledgeStateFunction`.
* `Sumcheck.TableFormula.roundsKnowledgeStateFunction_extractAlong`: the extractor returns the
  output state as the input state.

## Implementation notes

* **The prover state is a subsingleton in the security statements.** The extractor keeps the state
  (`roundsKnowledgeStateFunction_extractAlong`), and the knowledge bound needs the state to be
  determined (`[Subsingleton W]`), as in the source. It is not an extractor of an arbitrary
  witness. Completeness holds for every `W`, and the tables may depend on the state.
* **Total claims.** Beyond `n` free coordinates the claim is `0`, and a round with no coordinate
  left has the empty domain. The laws of the family constrain only the rounds `k < n`.

## References

* [Lund, C., Fortnow, L., Karloff, H., and Nisan, N., *Algebraic methods for interactive proof
  systems*][LFKN92]
* [Thaler, J., *Proofs, Arguments, and Zero-Knowledge*][Thaler2023], Section 4.1 and Section 4.2.
* The leanVM Sum-check of a virtual polynomial, the source of the table formula, the weights and
  the claims.
-/

@[expose] public section

namespace Sumcheck

open scoped ENNReal NNReal Polynomial Interactive.Choreo.ProtocolNotation
open CompPoly CMlPolynomialEval Interactive Interaction OracleComp
open Sumcheck.Impl.Representation (Message evaluate)

/-! ### Degree in each coordinate -/

section Degree

variable {F : Type} [Field F] {n : ℕ}

/-- **Degree at most `e` in the coordinate `k`.** Fixing every other coordinate of the point, `f`
is a polynomial of degree at most `e` in coordinate `k`. -/
def DegreeLEAt (f : Vector F n → F) (k e : ℕ) : Prop :=
  ∀ (z : Vector F n) (hk : k < n), ∃ p : F[X], p.natDegree ≤ e ∧ ∀ x, f (z.set k x hk) = p.eval x

/-- **Degree at most `d` in every coordinate.** What Sum-check needs of its summand: the next claim,
a weighted sum of such restrictions, is then a polynomial of degree at most `d` in the round's
coordinate. -/
def IndividualDegreeLE (f : Vector F n → F) (d : ℕ) : Prop :=
  ∀ k, DegreeLEAt f k d

end Degree

/-! ### Tables and formulas -/

/-- **A table formula on `n` variables.** `m` tables on the Boolean cube, read off the public
statement, the oracle data and the prover's state, and a formula giving the summand at a point from
the public statement, the point and the values of the tables' extensions there. The tables are the
prover's: they never appear in a statement. -/
structure TableFormula (F X : Type) [Field F] (In : OracleBundle) (W : Type) (n m : ℕ) where
  /-- The tables, from the statement, the oracle data and the prover's state. -/
  tables : X → In.Data → W → Fin m → CMlPolynomialEval F n
  /-- The formula: the summand from the statement, the point and the tables' values. -/
  formula : X → Vector F n → Vector F m → F

namespace TableFormula

variable {F : Type} [Field F] {X : Type} {In : OracleBundle} {W : Type} {n m : ℕ}
  (T : TableFormula F X In W n m)

/-- **The values of the tables' extensions at the point `z`**, one for each table. -/
def values (x : X) (o : In.Data) (w : W) (z : Vector F n) : Vector F m :=
  Vector.ofFn fun i => evalMle (T.tables x o w i) z

/-- **The summand at the point `z`**: the formula at the point and the tables' values there. -/
def summand (x : X) (o : In.Data) (w : W) (z : Vector F n) : F :=
  T.formula x z (T.values x o w z)

end TableFormula

/-! ### Weights of the cube -/

section Weights

variable (F : Type) [Field F] (X : Type) (n : ℕ)

/-- **The weights of the values `0` and `1` of each coordinate**, from the public statement. -/
abbrev CoordWeights : Type := X → Fin n → F × F

variable {F X n}

/-- **Unit weights**: the plain sum over the cube. -/
def unitWeights : CoordWeights F X n := fun _ _ => (1, 1)

/-- **The weights `(1 - p_a, p_a)` of a point `p` of the statement**: the sum against `eq(p, ·)`. -/
def eqWeights (pt : X → Vector F n) : CoordWeights F X n :=
  fun x a => (1 - (pt x)[a], (pt x)[a])

/-- **The weights of coordinate `i`**, `(0, 0)` beyond the last coordinate. The rounds never read
a coordinate beyond the last. -/
def CoordWeights.at (wt : CoordWeights F X n) (x : X) (i : ℕ) : F × F :=
  if h : i < n then wt x ⟨i, h⟩ else (0, 0)

/-- **The weight of a bit**: `w.1` for the bit `0` and `w.2` for the bit `1`. -/
def bitWeight (w : F × F) (b : Bool) : F := if b then w.2 else w.1

/-- **The value of a bit** as an element of the field: `1` for `true`, `0` for `false`. -/
def bitVal (b : Bool) : F := if b then 1 else 0

end Weights

/-! ### The order in which the coordinates are bound -/

/-- **The order in which the rounds bind the coordinates.** With `highFirst`, the first round binds
the highest coordinate, as `Sumcheck.reverseVars` and `Summand.recordChallengesRev` do
(`BindingOrder.lean`). With `lowFirst`, the first round binds coordinate `0`. -/
inductive BindOrder
  /-- The first round binds the highest coordinate. -/
  | highFirst
  /-- The first round binds the lowest coordinate. -/
  | lowFirst
  deriving DecidableEq, Repr

namespace BindOrder

variable {F : Type} [Field F]

/-- **The coordinate bound by the round with `k + 1` variables left.** It is the highest free
coordinate `k` for `highFirst`, and the lowest free coordinate `n - 1 - k` for `lowFirst`. -/
def bound : BindOrder → (n k : ℕ) → ℕ
  | highFirst, _, k => k
  | lowFirst, n, k => n - 1 - k

/-- **The coordinate of the `a`-th free variable when `k` variables are free.** The free
coordinates are `0, …, k - 1` for `highFirst`, and `n - k, …, n - 1` for `lowFirst`. -/
def free : BindOrder → (n k a : ℕ) → ℕ
  | highFirst, _, _, a => a
  | lowFirst, n, k, a => n - k + a

/-- **The point whose bound coordinates are those of `z` and whose free coordinates are the bits
of `b`**, the free variable `a` taking the bit `a` of `b`. The free coordinates of `z` are never
read. -/
def point (ord : BindOrder) (n k : ℕ) (z : Vector F n) (b : ℕ) : Vector F n :=
  Vector.ofFn fun i =>
    match ord with
    | highFirst => if i.val < k then bitVal (b.testBit i.val) else z[i]
    | lowFirst => if i.val < n - k then z[i] else bitVal (b.testBit (i.val - (n - k)))

/-- **The point `z` after the round with `k + 1` variables left binds its coordinate to `r`.** -/
def bind (ord : BindOrder) (n k : ℕ) (r : F) (z : Vector F n) : Vector F n :=
  Vector.ofFn fun i => if i.val = ord.bound n k then r else z[i]

end BindOrder

/-! ### The claims -/

namespace TableFormula

variable {F : Type} [Field F] {X : Type} {In : OracleBundle} {W : Type} {n m : ℕ}
  (T : TableFormula F X In W n m) (ord : BindOrder) (wt : CoordWeights F X n)

/-- **The weight of the Boolean point `b` of the `k` free coordinates**: the product of the weights
of its bits. -/
def cubeWeight (x : X) (k : ℕ) (b : ℕ) : F :=
  ∏ a : Fin k, bitWeight (wt.at x (ord.free n k a)) (b.testBit a)

/-- **The weighted sum of the summand over the cube**: `∑_b (∏_a w_a(b_a)) · summand(b)`. The input
claim of Sum-check says that this is the target. -/
def weightedSum (x : X) (o : In.Data) (w : W) : F :=
  ∑ b : Fin (2 ^ n), (∏ a : Fin n, bitWeight (wt.at x a) (b.val.testBit a)) *
    T.summand x o w (Vector.ofFn fun a : Fin n => bitVal (b.val.testBit a))

/-- **The running claim with `k` variables left**: the weighted sum, over the Boolean points of the
free coordinates, of the summand at the point that they complete with the bound coordinates of
`z`. It is `0` when `k > n`. -/
def claim (k : ℕ) (x : X) (z : Vector F n) (o : In.Data) (w : W) : F :=
  if k ≤ n then
    ∑ b : Fin (2 ^ k), cubeWeight ord wt x k b * T.summand x o w (ord.point n k z b)
  else 0

/-- **The weighted domain of the round with `k + 1` variables left**: the values `0` and `1` of
the coordinate that the round binds, with their weights. It is empty when no coordinate is left. -/
def domain (k : ℕ) (x : X) : WeightedDomain F :=
  if k < n then
    [(0, (wt.at x (ord.bound n k)).1), (1, (wt.at x (ord.bound n k)).2)]
  else []

variable [DecidableEq F] {d : ℕ} (ν : Fin (d + 1) → F)

/-- **The honest round polynomial with `k + 1` variables left**: the interpolant, at the nodes
`ν`, of the next claim with the round's coordinate set to each node. The message has degree at most
`d` by construction. -/
def poly (k : ℕ) (x : X) (z : Vector F n) (o : In.Data) (w : W) : Message F d :=
  nodeInterpolate (fun i => Node.pt (ν i)) fun i =>
    claim T ord wt k x (ord.bind n k (ν i) z) o w

/-- **The family of claims of the table Sum-check.** The statement with `k` variables left is the
pair `(x, z)` of the public data and the point. The true claim, the honest polynomial and the side
condition read the tables from the oracle data and the prover's state. The side condition is
`side x o w`, which no challenge changes. -/
def family (side : X → In.Data → W → Prop) :
    InvariantFamily F (fun _ => X × Vector F n) In W d where
  claim k s o w := claim T ord wt k s.1 s.2 o w
  poly k s o w := poly T ord wt ν k s.1 s.2 o w
  domain k s := domain ord wt k s.1
  fix k r s := (s.1, ord.bind n k r s.2)
  inv _ s o w := side s.1 o w

/-- **The input relation**: the claimed sum is the weighted sum of the summand over the cube, and
the side condition holds. The point `z` of the statement is not read. -/
def relIn (side : X → In.Data → W → Prop) :
    Set (((F × (X × Vector F n)) × In.Data) × W) :=
  {p | side p.1.1.2.1 p.1.2 p.2 ∧ p.1.1.1 = T.weightedSum wt p.1.1.2.1 p.1.2 p.2}

end TableFormula

/-! ### The partial-sum identities -/

namespace TableFormula

variable {F : Type} [Field F] {X : Type} {In : OracleBundle} {W : Type} {n m : ℕ}
  (T : TableFormula F X In W n m) (ord : BindOrder) (wt : CoordWeights F X n)

/-- **With every coordinate free, the claim is the weighted sum over the cube**, whatever the
point `z`. -/
theorem claim_n (x : X) (z : Vector F n) (o : In.Data) (w : W) :
    T.claim ord wt n x z o w = T.weightedSum wt x o w := by
  sorry

/-- **With no coordinate free, the claim is the summand at the point.** -/
theorem claim_zero (x : X) (z : Vector F n) (o : In.Data) (w : W) :
    T.claim ord wt 0 x z o w = T.summand x o w z := by
  sorry

/-- **Binding one coordinate splits the claim.** With `k + 1` variables left, the claim is the
claims with the round's coordinate set to `0` and to `1`, weighted by that coordinate's weights.
This is the partial-sum identity: the check of the honest round polynomial against the running
claim. -/
theorem claim_succ {k : ℕ} (hk : k < n) (x : X) (z : Vector F n) (o : In.Data) (w : W) :
    T.claim ord wt (k + 1) x z o w =
      (wt.at x (ord.bound n k)).1 * T.claim ord wt k x (ord.bind n k 0 z) o w +
        (wt.at x (ord.bound n k)).2 * T.claim ord wt k x (ord.bind n k 1 z) o w := by
  sorry

/-- **The partial-sum identity on restricted tables, binding the highest coordinate first.** After
`j` rounds, with `k + j = n` coordinates, the claim with `k` free coordinates is the weighted sum,
over the Boolean points `b` of the free coordinates, of the formula at the point and at the entries
`b` of the tables restricted to the challenges. The challenges are the top `j` coordinates of `z`,
the first challenge being the highest. -/
theorem claim_highFirst_eq_sum_restrictTop {k j : ℕ} (hn : k + j = n) (x : X) (z : Vector F n)
    (o : In.Data) (w : W) :
    T.claim .highFirst wt k x z o w =
      ∑ b : Fin (2 ^ k), cubeWeight .highFirst wt x k b *
        T.formula x (BindOrder.point .highFirst n k z b)
          (Vector.ofFn fun i : Fin m =>
            (restrictTop j (CMlPolynomialEval.cast hn.symm (T.tables x o w i))
              (Vector.ofFn fun a : Fin j => z[n - 1 - a.val]'(by have := a.isLt; omega)))[b]) := by
  sorry

/-- **The partial-sum identity on restricted tables, binding the lowest coordinate first.** After
`j` rounds, with `k + j = n` coordinates, the claim with `k` free coordinates is the weighted sum,
over the Boolean points `b` of the free coordinates, of the formula at the point and at the entries
`b` of the tables restricted to the challenges. The challenges are the low `j` coordinates of `z`,
the first challenge being coordinate `0`. -/
theorem claim_lowFirst_eq_sum_restrictBot {k j : ℕ} (hn : k + j = n) (x : X) (z : Vector F n)
    (o : In.Data) (w : W) :
    T.claim .lowFirst wt k x z o w =
      ∑ b : Fin (2 ^ k), cubeWeight .lowFirst wt x k b *
        T.formula x (BindOrder.point .lowFirst n k z b)
          (Vector.ofFn fun i : Fin m =>
            (restrictBot j (CMlPolynomialEval.cast hn.symm (T.tables x o w i))
              (Vector.ofFn fun a : Fin j => z[a.val]'(by have := a.isLt; omega)))[b]) := by
  sorry

/-- **The claim is a polynomial of degree at most `d` in the round's coordinate**, when the summand
has degree at most `d` in each coordinate. The next claim, as a function of the challenge, is then
determined by its values at any `d + 1` distinct nodes. -/
theorem exists_poly_claim {d : ℕ} (hV : ∀ x o w, IndividualDegreeLE (T.summand x o w) d) {k : ℕ}
    (hk : k < n) (x : X) (z : Vector F n) (o : In.Data) (w : W) :
    ∃ P : Polynomial F, P.natDegree ≤ d ∧
      ∀ r, T.claim ord wt k x (ord.bind n k r z) o w = P.eval r := by
  sorry

variable [DecidableEq F] {d : ℕ} (ν : Fin (d + 1) → F)

/-- **The honest polynomial takes the next claim at every challenge.** With the summand of degree
at most `d` in each coordinate and `d + 1` distinct nodes, the interpolant is the polynomial
of degree at most `d` that the next claim is (`Sumcheck.nodeInterpolate_eq_iff`). This holds in
every characteristic: the nodes are any injective list. -/
theorem evaluate_poly (hV : ∀ x o w, IndividualDegreeLE (T.summand x o w) d)
    (hν : Function.Injective ν) {k : ℕ} (hk : k < n) (x : X) (z : Vector F n) (o : In.Data)
    (w : W) (r : F) :
    evaluate F d (T.poly ord wt ν k x z o w) r = T.claim ord wt k x (ord.bind n k r z) o w := by
  sorry

/-- **The honest polynomial passes the check.** Its weighted sum over the round's domain is the
running claim. -/
theorem sum_domain_poly (hV : ∀ x o w, IndividualDegreeLE (T.summand x o w) d)
    (hν : Function.Injective ν) {k : ℕ} (hk : k < n) (x : X) (z : Vector F n) (o : In.Data)
    (w : W) :
    (domain ord wt k x).sum (T.poly ord wt ν k x z o w) = T.claim ord wt (k + 1) x z o w := by
  sorry

/-! ### The laws of the family -/

variable (side : X → In.Data → W → Prop)

/-- **The input relation is the relation of the family** with `n` variables left. -/
theorem rel_n : (T.family ord wt ν side).rel n = T.relIn wt side := by
  sorry

/-- **The relation of the family with no variable left**: the side condition holds, and the claim
is the summand at the final point. -/
theorem mem_rel_zero (p : ((F × (X × Vector F n)) × In.Data) × W) :
    p ∈ (T.family ord wt ν side).rel 0 ↔
      side p.1.1.2.1 p.1.2 p.2 ∧
        p.1.1.1 = T.summand p.1.1.2.1 p.1.2 p.2 p.1.1.2.2 := by
  sorry

/-- **The family is honest** for the `n` rounds, when the summand has degree at most `d` in each
coordinate and the nodes are distinct: the honest polynomial passes the check and takes the next
claim at every challenge, and no challenge changes the side condition. -/
theorem family_honest (hV : ∀ x o w, IndividualDegreeLE (T.summand x o w) d)
    (hν : Function.Injective ν) : (T.family ord wt ν side).Honest n := by
  sorry

/-- **The family is sound** for the `n` rounds, for every side condition: no challenge restores a
side condition that fails, because the side condition does not read the challenges. -/
theorem family_sound [Finite F] : (T.family ord wt ν side).Sound n := by
  sorry

end TableFormula

/-! ### The rounds -/

namespace TableFormula

variable {F : Type} [Field F] [DecidableEq F] {X : Type} {In : OracleBundle} {W : Type}
  {n m d : ℕ} (T : TableFormula F X In W n m) (ord : BindOrder) (wt : CoordWeights F X n)
  (ν : Fin (d + 1) → F) (side : X → In.Data → W → Prop) (C : Codec F d)

/-- **The `n` rounds of the table Sum-check**, with the codec `C`. They reduce a claim about the
weighted sum with `n` variables left to a claim `t = summand(z)` about the final point `z`
(`mem_rel_zero`), by the loop `InvariantFamily.rounds` of the family. -/
abbrev rounds := (T.family ord wt ν side).rounds C n

/-- **Perfect completeness of the rounds**, for every prover state: from a true claim with a
side condition that holds, the honest prover makes the verifier accept, and the output claim is
true. It needs the summand of degree at most `d` in each coordinate, distinct nodes, and a codec
that is lawful for the Boolean rule of every round (`Codec.coeffs_lawful`, `Codec.evals_lawful`). -/
theorem rounds_perfectlyComplete (hV : ∀ x o w, IndividualDegreeLE (T.summand x o w) d)
    (hν : Function.Injective ν)
    (hC : ∀ k < n, ∀ x, C.Lawful ((T.family ord wt ν side).domain k x).toRule) :
    Choreo.PerfectlyComplete (T.rounds ord wt ν side C) (T.relIn wt side)
      ((T.family ord wt ν side).rel 0) := by
  sorry

variable [SampleableType F]

/-- **The knowledge state function of the rounds**: that of `InvariantFamily.rounds`
(`InvariantFamily.roundsKnowledgeStateFunction`), between the input relation and the relation with
no variable left. The state function of a round is that of its message followed by that of its
challenge. -/
def roundsKnowledgeStateFunction :
    (Choreo.oracleVerifier (T.rounds ord wt ν side C)).KnowledgeStateFunction
      (W := fun _ _ => W) (fun c (w : W) => (c, w) ∈ (T.family ord wt ν side).rel n)
      (fun _ _ o (w : W) => (o, w) ∈ (T.family ord wt ν side).rel 0) :=
  (T.family ord wt ν side).roundsKnowledgeStateFunction C n

/-- **The extractor of the rounds keeps the prover state.** Along every transcript, the knowledge
state function of the rounds extracts the output state `w` as the input state `w`. This is the
read-back of the extractor: it returns the witness that the prover holds, and with tables read
from that witness it is the tables themselves. -/
theorem roundsKnowledgeStateFunction_extractAlong (stmt : (F × (X × Vector F n)) × In.Data)
    (tr : OracleTranscript (C.sumcheckProtocolSpec n)) (w : W) :
    (T.roundsKnowledgeStateFunction ord wt ν side C).extractAlong stmt tr w = some w := by
  sorry

variable [Fintype F] [Subsingleton W]

/-- **The knowledge state function of the rounds is locally bounded** at the error
`C.sumcheckRbrError n`, which is at most `d / |F|` at every challenge. -/
theorem roundsKnowledgeStateFunction_locallyBounded
    (hV : ∀ x o w, IndividualDegreeLE (T.summand x o w) d) (hν : Function.Injective ν) :
    (T.roundsKnowledgeStateFunction ord wt ν side C).LocallyBoundedOfNodes
      ⟨Choreo.uniformDraw (C.sumcheckProtocolSpec n)⟩ (C.sumcheckRbrError n) := by
  sorry

/-- **Round-by-round knowledge soundness of the rounds**, at the error `C.sumcheckRbrError n`,
which is at most `d / |F|` at every challenge and sums to at most `n * d / |F|` along every path.
It is the existential form of `roundsKnowledgeStateFunction_locallyBounded`. The prover state is a
subsingleton, as in the source. -/
theorem rounds_rbrKnowledgeSoundness (hV : ∀ x o w, IndividualDegreeLE (T.summand x o w) d)
    (hν : Function.Injective ν) :
    (Choreo.oracleVerifier (T.rounds ord wt ν side C)).rbrKnowledgeSoundnessOfNodes
      (fun c (w : W) => (c, w) ∈ (T.family ord wt ν side).rel n)
      (fun _ _ o (w : W) => (o, w) ∈ (T.family ord wt ν side).rel 0)
      ⟨Choreo.uniformDraw (C.sumcheckProtocolSpec n)⟩ (C.sumcheckRbrError n) := by
  sorry

end TableFormula

end Sumcheck
