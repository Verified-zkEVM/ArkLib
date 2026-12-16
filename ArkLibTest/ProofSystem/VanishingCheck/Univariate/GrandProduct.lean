/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.VanishingCheck.Univariate.GrandProduct
import Mathlib.Algebra.Field.ZMod

/-!
# The grand product over `ZMod 13`

These checks run the grand product `VanishingCheck.Univariate.GrandProduct.grandProduct` over
`ZMod 13` on the subgroup `H = {1, 5, 12, 8}` of the fourth roots of unity, with the primitive
root `ω = 5`. The input oracle holds the numerator, a polynomial of degree at most `1`. The
statement is the denominator, also of degree at most `1`. The frame is `Set.univ`.

For `c ∈ F`, the product of `x + c` over `H` is `c ^ 4 - 1`.

* **Equal products.** The numerator `X + 2` takes the values `3, 7, 1, 10` on `1, 5, 12, 8`, and
  the denominator `5X + 2` takes the values `7, 1, 10, 3`. Both products are `2`. The honest
  accumulator `Z` takes the ratio prefix products `1, 3/7, 3, 3/10`, that is `1, 6, 3, 12`, on
  `1, 5, 12, 8`. It is normalized and satisfies the recurrence `Z(5x) · den(x) = Z(x) · num(x)`
  at all four points.
* **Different products.** The denominator `X + 4` has the product `8`, and it is nonzero on `H`.
  The honest accumulator is still normalized, and the recurrence holds on the rows `1, 5, 12`. It
  fails at the wrap-around row `8`, where `5 · 8 = 1`. There the recurrence asks `Z(1)` to be the
  ratio of the products, `2 / 8 = 10`, and not `1`.
* **The zero accumulator.** `Z = 0` satisfies the recurrence on `H` for every claim but is not
  normalized. The output language therefore keeps `Z(1) = 1`.

The verifier makes no check. It accepts every oracle and outputs the statement with the oracle
data `(num, Z)`.
-/

namespace VanishingCheck.Univariate.GrandProductTest

open CompPoly Interactive Interaction OracleComp OracleSpec

/-- The test field `ZMod 13`. -/
abbrev F := ZMod 13

/-- `13` is prime, which gives `ZMod 13` its field structure. -/
instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- `5` is a primitive fourth root of unity in `ZMod 13`. -/
theorem primitive : IsPrimitiveRoot (5 : F) 4 := by
  apply (IsPrimitiveRoot.iff (by decide)).mpr
  constructor
  · decide
  · intro l hl hlt
    have h : ∀ i : Fin 4, 0 < i.val → (5 : F) ^ i.val ≠ 1 := by decide
    exact h ⟨l, hlt⟩ hl

/-- The input oracle: the numerator, a polynomial of degree at most `1`. -/
abbrev In : OracleBundle :=
  OracleBundle.of (CPolynomial.DegreeLT F 2) CPolynomial.DegreeLT.instOracleInterface

/-- The claim: the numerator is the oracle, and the denominator is the statement. -/
def G : GrandProduct F (CPolynomial.DegreeLT F 2) In 1 1 where
  num _ o := o
  den s _ := s
  frame := Set.univ

/-- The subgroup `H` of the fourth roots of unity. -/
abbrev H : Finset F := rootsOfUnityPoints 5 primitive

/-- Two nodes for interpolation. -/
def nodes : EvaluationDomain F 2 := ⟨![0, 1], by decide⟩

/-- The polynomial `a X + b`. -/
def linear (a b : F) : CPolynomial.DegreeLT F 2 :=
  EvaluationDomain.Computable.interpolateLT nodes ![b, a + b]

/-- The numerator `X + 2`. -/
def num : CPolynomial.DegreeLT F 2 := linear 1 2

/-- The denominator `5X + 2`, with the same product over `H` as `num`. -/
def denEqual : CPolynomial.DegreeLT F 2 := linear 5 2

/-- The denominator `X + 4`, with a different product over `H`. -/
def denOther : CPolynomial.DegreeLT F 2 := linear 1 4

/-- The points of `H` in row order: `ω ^ i` for `i < 4`. -/
def rows : List F := (List.finRange 4).map fun i => (5 : F) ^ i.val

/-- The rows at which the polynomial `Z` satisfies the recurrence
`Z(5x) · den(x) = Z(x) · num(x)` of the claim with denominator `den`. -/
def recurrenceRows (den : CPolynomial.DegreeLT F 2) (Z : CPolynomial.DegreeLT F 4) : List F :=
  rows.filter fun x => Z.val.eval (5 * x) * den.val.eval x == Z.val.eval x * num.val.eval x

/-! ### The claims -/

-- The rows are `1, 5, 12, 8`, and they are the points of `H`.
/-- info: true -/
#guard_msgs in
#eval rows == [1, 5, 12, 8]

/-- info: true -/
#guard_msgs in
#eval H == {1, 5, 12, 8}

-- The values of the numerator and of the two denominators on the rows.
/-- info: true -/
#guard_msgs in
#eval rows.map num.val.eval == [3, 7, 1, 10] && rows.map denEqual.val.eval == [7, 1, 10, 3] &&
  rows.map denOther.val.eval == [5, 9, 3, 12]

-- The products over `H`: `2` for `num` and `denEqual`, `8` for `denOther`.
/-- info: true -/
#guard_msgs in
#eval (∏ x ∈ H, num.val.eval x) == 2 && (∏ x ∈ H, denEqual.val.eval x) == 2 &&
  (∏ x ∈ H, denOther.val.eval x) == 8

-- Both denominators are nonzero on `H`: both claims are honest inputs apart from the products.
/-- info: true -/
#guard_msgs in
#eval decide (∀ x ∈ H, denEqual.val.eval x ≠ 0) && decide (∀ x ∈ H, denOther.val.eval x ≠ 0)

/-! ### The honest accumulator -/

/-- The honest accumulator of the claim with denominator `den`. -/
def honestZ (den : CPolynomial.DegreeLT F 2) : CPolynomial.DegreeLT F 4 :=
  G.honestAccumulator 5 primitive den num

-- On equal products, the accumulator takes the ratio prefix products `1, 3/7, 3, 3/10` on the
-- rows, that is `1, 6, 3, 12` in `ZMod 13`.
/-- info: true -/
#guard_msgs in
#eval rows.map (honestZ denEqual).val.eval == [1, 6, 3, 12]

-- On equal products, the accumulator is normalized and satisfies the recurrence on all of `H`.
/-- info: true -/
#guard_msgs in
#eval (honestZ denEqual).val.eval 1 == 1 && recurrenceRows denEqual (honestZ denEqual) == rows

-- On different products, the accumulator is normalized, and the recurrence fails at the
-- wrap-around row `8` only.
/-- info: true -/
#guard_msgs in
#eval (honestZ denOther).val.eval 1 == 1
/-- info: true -/
#guard_msgs in
#eval recurrenceRows denOther (honestZ denOther) == [1, 5, 12]

-- The zero accumulator satisfies the recurrence on `H` for the claim with different products,
-- but it is not normalized.
/-- info: true -/
#guard_msgs in
#eval recurrenceRows denOther 0 == rows && (0 : CPolynomial.DegreeLT F 4).val.eval 1 != 1

/-! ### Honest runs -/

/-- The challenge handler of the grand product. The protocol has no challenge. -/
def noChallenge : QueryImpl (challengeSpec oracleRoles (grandProductProtocolSpec F 4)) Id where
  toFun c := match c with
    | ⟨.inl ⟨⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, n⟩, _⟩ => n.elim

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the honest prover of the grand product against its verifier, on the claim with
denominator `den` and the numerator oracle `num`. -/
def run (den : CPolynomial.DegreeLT F 2) :=
  simulateQ (coins + noChallenge)
    ((Choreo.oracleReduction (G.grandProduct 5 primitive)).runOutcome den num ())

-- The verifier accepts both honest runs. The output oracle data is the numerator with the
-- honest accumulator. For different products, the accumulator takes the ratio prefix products
-- `1, 3/5, 3/5 · 7/9, 3/5 · 7/9 · 1/3` on the rows, that is `1, 11, 10, 12` in `ZMod 13`.
/-- info: true -/
#guard_msgs in
#eval ((run denEqual).2.2.map fun out => rows.map out.2.2.val.eval) == some [1, 6, 3, 12] &&
  ((run denOther).2.2.map fun out => rows.map out.2.2.val.eval) == some [1, 11, 10, 12]

-- The verifier accepts and outputs the input statement and the input oracle data.
/-- info: true -/
#guard_msgs in
#eval (run denEqual).2.2.any fun out => out.1 == denEqual && out.2.1 == num

/-! ### The verifier -/

-- The verifier makes no check: it accepts the zero accumulator, for which the output claim is
-- false.
/-- info: true -/
#guard_msgs in
#eval ((Choreo.oracleVerifier (G.grandProduct 5 primitive)).decisionOn (denOther, num)
  ⟨(0 : CPolynomial.DegreeLT F 4), ⟨⟩⟩).isSome

-- The security theorems rest on the standard axioms only. The check accepts any subset of them.
run_cmd do
  for decl in [``VanishingCheck.Univariate.grandProduct_perfectlyComplete,
      ``VanishingCheck.Univariate.grandProduct_rbrSoundnessUsing,
      ``VanishingCheck.Univariate.grandProduct_rbrKnowledgeSoundnessUsing] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end VanishingCheck.Univariate.GrandProductTest
