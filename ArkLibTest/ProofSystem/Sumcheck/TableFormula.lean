/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.TableFormula
import CompPoly.Fields.Binary.Tower.Concrete.Basis
import Mathlib.Algebra.Field.ZMod

/-!
# The table formula Sum-check: claims, binding orders and nodes

These checks exercise `Sumcheck.TableFormula` from `ArkLib.ProofSystem.Sumcheck.TableFormula`
and the restriction helpers of `ArkLib.ToCompPoly.Multilinear.Restriction`.

* **Two tables over `ZMod 7`.** The tables are `[1, 2, 3, 4]` and `[2, 0, 1, 5]` on two variables,
  and the summand is their product. The weighted sum is `1 · 2 + 2 · 0 + 3 · 1 + 4 · 5 = 4`.
* **Both binding orders.** The claims at the middle stage differ between `highFirst` and
  `lowFirst`, and the honest round polynomials at the nodes `0, 1, 2` take them. The partial
  sums agree with the sums over the restricted tables.
* **A challenge-dependent invariant.** For one variable and the zero table, the invariant is
  false before the challenge and says `r = 0` after it. A challenge restores it at one value,
  `d = 1`, and the final relation tells `r = 0` from `r = 1`.
* **No variable.** With `n = 0`, the claim is the summand and the weighted sum is the summand at
  the empty point.
* **Characteristic two.** Over `GF(4)` the nodes `0, 1, α` are injective, and the honest
  polynomial at a Boolean pair of coordinates takes the next claim at every point.

## Main definitions

* `T₇`: the product of two tables on two variables over `ZMod 7`.
* `T₁`, `invR`, `Φ₁`: the zero table on one variable, an invariant that reads the challenge, and
  the family of that invariant.
* `T₀`: a table formula with no variable.
* `T₄`: the square of a table on two variables over `GF(4)`.

## Main results

* `ν₄_injective`: the nodes `0, 1, α` are injective in `GF(4)`, and `0, 1, 1 + 1` are not.
* The `#eval` checks of the claims, the polynomials and the restrictions.
* The module's theorems, applied to the instances with the degree bound as a hypothesis.

## References

* `ArkLib.ProofSystem.Sumcheck.TableFormula`: the module under test.
* `ArkLib.ToCompPoly.Multilinear.Restriction`: the restriction helpers.
-/

namespace Sumcheck.TableFormulaTest

open CompPoly CMlPolynomialEval Interactive Interaction Sumcheck TableFormula ConcreteBinaryTower
open Sumcheck.Impl.Representation (Message evaluate)

/-- The test field `ZMod 7`. -/
abbrev F := ZMod 7

/-- `7` is prime, which gives `ZMod 7` its field structure. -/
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### Two tables over `ZMod 7` -/

/-- The first table, `[1, 2, 3, 4]`. The Boolean point `(b₀, b₁)` has the index `b₀ + 2 b₁`, and
its entry is `1 + b₀ + 2 b₁`. -/
def tab₀ : CMlPolynomialEval F 2 := #v[1, 2, 3, 4]

/-- The second table, `[2, 0, 1, 5]`. -/
def tab₁ : CMlPolynomialEval F 2 := #v[2, 0, 1, 5]

/-- **The table formula of the product of two tables.** There is no public statement and no
private state beyond the tables, and the summand is the product of the two values. -/
def T₇ : TableFormula F Unit OracleBundle.empty Unit 2 2 where
  tables _ _ _ i := if i = 0 then tab₀ else tab₁
  formula _ _ v := v[0] * v[1]

/-- The nodes `0, 1, 2` of `ZMod 7`. -/
def ν₇ : Fin 3 → F := ![0, 1, 2]

/-- The point `(3, 5)`, whose coordinates are the challenges of the rounds. -/
def z₇ : Vector F 2 := #v[3, 5]

-- The values of the tables at the Boolean point `(1, 0)` are `tab₀[1] = 2` and `tab₁[1] = 0`, and
-- at `(1, 1)` they are `4` and `5`.
/-- info: true -/
#guard_msgs in
#eval T₇.values () () () #v[1, 0] == #v[2, 0] && T₇.values () () () #v[1, 1] == #v[4, 5]

-- The weighted sum with unit weights is `2 + 0 + 3 + 20 = 25 = 4`, and with the weights of the
-- point `(0, 1)` it is the single entry at `(0, 1)`, which is `3 · 1 = 3`.
/-- info: true -/
#guard_msgs in
#eval T₇.weightedSum unitWeights () () () == 4 &&
  T₇.weightedSum (eqWeights fun _ => #v[0, 1]) () () () == 3

-- With every coordinate free the claim is the weighted sum, for both orders and any point.
/-- info: true -/
#guard_msgs in
#eval [BindOrder.highFirst, .lowFirst].all fun ord =>
  T₇.claim ord unitWeights 2 () z₇ () () == 4

-- With no coordinate free the claim is the summand at the point, the product of the values of the
-- two tables there, for both orders.
/-- info: true -/
#guard_msgs in
#eval [BindOrder.highFirst, .lowFirst].all fun ord =>
  T₇.claim ord unitWeights 0 () z₇ () () == T₇.summand () () () z₇ &&
    T₇.summand () () () z₇ == evalMle tab₀ z₇ * evalMle tab₁ z₇

-- The two orders bind different coordinates, so the middle claim differs. With one variable
-- free, `highFirst` leaves coordinate `0` free and fixes coordinate `1` at `5`, and `lowFirst`
-- leaves coordinate `1` free and fixes coordinate `0` at `3`.
/-- info: true -/
#guard_msgs in
#eval
  let hi := T₇.claim .highFirst unitWeights 1 () z₇ () ()
  let lo := T₇.claim .lowFirst unitWeights 1 () z₇ () ()
  hi == T₇.summand () () () #v[0, 5] + T₇.summand () () () #v[1, 5] &&
    lo == T₇.summand () () () #v[3, 0] + T₇.summand () () () #v[3, 1] && hi != lo

-- The first round binds coordinate `1` for `highFirst` and coordinate `0` for `lowFirst`.
/-- info: true -/
#guard_msgs in
#eval BindOrder.highFirst.bound 2 1 == 1 && BindOrder.highFirst.bound 2 0 == 0 &&
  BindOrder.lowFirst.bound 2 1 == 0 && BindOrder.lowFirst.bound 2 0 == 1 &&
  (BindOrder.highFirst.bind 2 1 (9 : F) z₇ == #v[3, 9]) &&
  (BindOrder.lowFirst.bind 2 1 (9 : F) z₇ == #v[9, 5])

-- The partial-sum identity: the claim with `k + 1` variables left is the claims at `0` and `1`
-- of the bound coordinate, for both orders.
/-- info: true -/
#guard_msgs in
#eval [BindOrder.highFirst, .lowFirst].all fun ord =>
  [0, 1].all fun k =>
    T₇.claim ord unitWeights (k + 1) () z₇ () () ==
      T₇.claim ord unitWeights k () (ord.bind 2 k 0 z₇) () () +
        T₇.claim ord unitWeights k () (ord.bind 2 k 1 z₇) () ()

/-! #### Restricted tables -/

-- Restricting the top coordinate to `5` and reading the entries gives the claim: with one
-- coordinate bound at `5` and the free one summed, `highFirst` sums the formula at the entries
-- of `tab.restrictTop 1 [5]`.
/-- info: true -/
#guard_msgs in
#eval
  let r₀ := restrictTop 1 (k := 1) tab₀ #v[5]
  let r₁ := restrictTop 1 (k := 1) tab₁ #v[5]
  T₇.claim .highFirst unitWeights 1 () z₇ () () == r₀[0] * r₁[0] + r₀[1] * r₁[1]

-- The same for `lowFirst` with `restrictBot` and the challenge `3`.
/-- info: true -/
#guard_msgs in
#eval
  let r₀ := restrictBot 1 (k := 1) tab₀ #v[3]
  let r₁ := restrictBot 1 (k := 1) tab₁ #v[3]
  T₇.claim .lowFirst unitWeights 1 () z₇ () () == r₀[0] * r₁[0] + r₀[1] * r₁[1]

-- Binding the top coordinate of `[1, 2, 3, 4]` at `5` is
-- `(1 - 5) [1, 2] + 5 [3, 4] = [11, 12] = [4, 5]` over `ZMod 7`, and binding the bottom coordinate
-- at `5` is `[(1 - 5) 1 + 5 · 2, (1 - 5) 3 + 5 · 4] = [6, 8] = [6, 1]`. The helper `bindBot` is
-- CompPoly's `evalMleLayer`.
/-- info: true -/
#guard_msgs in
#eval bindTop (n := 1) tab₀ 5 == #v[4, 5] && bindBot (n := 1) tab₀ 5 == #v[6, 1] &&
  bindBot (n := 1) tab₀ 5 == evalMleLayer tab₀ 5

-- The restrictions read the claim of the multilinear extensions: the extension of the top
-- restriction at the free coordinate is the extension at the point with the challenge on top.
/-- info: true -/
#guard_msgs in
#eval evalMle (bindTop (n := 1) tab₀ 5) #v[2] == evalMle tab₀ #v[2, 5] &&
  evalMle (bindBot (n := 1) tab₀ 5) #v[2] == evalMle tab₀ #v[5, 2]

/-! #### Round polynomials at the nodes -/

-- The honest polynomial of the first round is the interpolant, at the nodes `0, 1, 2`, of the
-- next claim, so it takes the next claim at every challenge and its weighted sum over the domain
-- `{0, 1}` is the running claim. Both orders.
/-- info: true -/
#guard_msgs in
#eval [BindOrder.highFirst, .lowFirst].all fun ord =>
  [0, 1].all fun k =>
    let g := T₇.poly ord unitWeights ν₇ k () z₇ () ()
    (List.range 7).all (fun r =>
      evaluate F 2 g (r : F) == T₇.claim ord unitWeights k () (ord.bind 2 k (r : F) z₇) () ()) &&
    ((domain (n := 2) ord unitWeights k ()).sum g == T₇.claim ord unitWeights (k + 1) () z₇ () ())

-- The input claim of the two orders is the same, the weighted sum `4`, but the polynomials of
-- the first round differ: `highFirst` sums over coordinate `0` and binds coordinate `1`, so its
-- polynomial in the bound coordinate is `Σ_{b₀} f(b₀, X)`, and `lowFirst` has `Σ_{b₁} f(X, b₁)`.
/-- info: true -/
#guard_msgs in
#eval
  let hi := T₇.poly .highFirst unitWeights ν₇ 1 () z₇ () ()
  let lo := T₇.poly .lowFirst unitWeights ν₇ 1 () z₇ () ()
  evaluate F 2 hi 4 == T₇.summand () () () #v[0, 4] + T₇.summand () () () #v[1, 4] &&
    evaluate F 2 lo 4 == T₇.summand () () () #v[4, 0] + T₇.summand () () () #v[4, 1] &&
    evaluate F 2 hi 0 + evaluate F 2 hi 1 == 4 && evaluate F 2 lo 0 + evaluate F 2 lo 1 == 4

/-! ### A challenge-dependent invariant -/

section Invariant

/-- **A table formula with one variable and the zero table.** Its summand is `0` everywhere, so
the target `0` is the weighted sum. -/
def T₁ : TableFormula F Unit OracleBundle.empty Unit 1 1 where
  tables _ _ _ _ := #v[0, 0]
  formula _ _ v := v[0]

/-- The nodes `0, 1` of `ZMod 7`, for degree `d = 1`. -/
def ν₁ : Fin 2 → F := ![0, 1]

/-- **An invariant that reads the challenge.** It is false with one variable left, and with none
left it says that the bound coordinate of the point is `0`, the challenge `r = 0`. -/
def invR : (k : ℕ) → Unit × Vector F 1 → OracleBundle.empty.Data → Unit → Prop
  | 0, s, _, _ => s.2[0] = 0
  | _ + 1, _, _, _ => False

/-- The family of the zero table with the invariant `invR`, binding the only coordinate. -/
abbrev Φ₁ := T₁.familyInv .highFirst unitWeights ν₁ invR

-- The round binds coordinate `0`, so the point after the challenge `r` is `(r)`.
/-- info: true -/
#guard_msgs in
#eval (List.range 7).all fun r =>
  (BindOrder.highFirst.bind 1 0 (r : F) #v[5] == #v[(r : F)]) &&
    (BindOrder.lowFirst.bind 1 0 (r : F) #v[5] == #v[(r : F)])

/-- **A challenge restores the invariant at one value at most**, the bound `d = 1`: only `r = 0`
makes the bound coordinate `0`. The invariant fails before the challenge, so no fixed side
condition models this family. -/
theorem Φ₁_sound : Φ₁.Sound 1 := by
  intro k hk x o w _
  obtain rfl : k = 0 := by omega
  have hsub : Subsingleton {r : F // Φ₁.inv 0 (Φ₁.fix 0 r x) o w} :=
    ⟨fun a b => Subtype.ext (by
      have ha : a.val = 0 := by
        simpa [Φ₁, TableFormula.familyInv, invR, BindOrder.bind, BindOrder.bound] using a.2
      have hb : b.val = 0 := by
        simpa [Φ₁, TableFormula.familyInv, invR, BindOrder.bind, BindOrder.bound] using b.2
      rw [ha, hb])⟩
  exact Finite.card_le_one_iff_subsingleton.mpr hsub

/-- **With one variable left, the relation is empty**: the invariant `invR` is false there. -/
theorem Φ₁_rel_one (p : ((F × (Unit × Vector F 1)) × OracleBundle.empty.Data) × Unit) :
    p ∉ Φ₁.rel 1 :=
  fun h => ((T₁.mem_rel_n_inv .highFirst unitWeights ν₁ invR p).mp h).1

/-- **The final relation tells the challenge `r = 0` from `r = 1`.** The claim `0` at the point
`(0)` is in the relation with no variable left. -/
theorem Φ₁_rel_zero_challenge_zero : (((0, ((), #v[0])), ()), ()) ∈ Φ₁.rel 0 := by
  refine (T₁.mem_rel_zero_inv .highFirst unitWeights ν₁ invR _).mpr ⟨by simp [invR], ?_⟩
  decide

/-- The same claim at the point `(1)` is not in the relation: the challenge `r = 1` breaks the
invariant. -/
theorem Φ₁_rel_zero_challenge_one : (((0, ((), #v[1])), ()), ()) ∉ Φ₁.rel 0 := fun h => by
  have := ((T₁.mem_rel_zero_inv .highFirst unitWeights ν₁ invR _).mp h).1
  simp [invR] at this

/-- **The family of `invR` is consistent**, from the degree bound, although the invariant changes
along the rounds. -/
example (hV : ∀ x o w, IndividualDegreeLE (T₁.summand x o w) 1) : Φ₁.Consistent 1 :=
  T₁.familyInv_consistent .highFirst unitWeights ν₁ hV (by decide) invR

end Invariant

/-! ### No variable -/

section NoVariable

/-- **A table formula with no variable**: one table with the single entry `3`, and the summand
`v² + 1`. -/
def T₀ : TableFormula F Unit OracleBundle.empty Unit 0 1 where
  tables _ _ _ _ := #v[3]
  formula _ _ v := v[0] * v[0] + 1

-- The weighted sum is the summand at the empty point, `3² + 1 = 3`, and so is the claim with no
-- coordinate free, for both orders. Both orders have the same single claim.
/-- info: true -/
#guard_msgs in
#eval T₀.weightedSum unitWeights () () () == 3 &&
  [BindOrder.highFirst, .lowFirst].all fun ord =>
    T₀.claim ord unitWeights 0 () #v[] () () == 3 &&
      T₀.summand () () () #v[] == 3 && T₀.claim ord unitWeights 1 () #v[] () () == 0

-- The relation of the input is `t = weightedSum`, with no round between it and the output claim
-- `t = summand`.
/-- info: true -/
#guard_msgs in
#eval decide (T₀.weightedSum unitWeights () () () = T₀.summand () () () #v[])

/-- **With no variable, the input claim is the output claim**: the relation of the family at
`n = 0` is the input relation. -/
example (ν : Fin 2 → F) (side : Unit → OracleBundle.empty.Data → Unit → Prop) :
    (T₀.family .highFirst unitWeights ν side).rel 0 = T₀.relIn unitWeights side :=
  T₀.rel_n .highFirst unitWeights ν side

end NoVariable

/-! ### Characteristic two -/

section CharTwo

/-- The field with four elements, as the first level of the binary tower. -/
abbrev GF4 := ConcreteBTField 1

/-- The generator `α` of `GF(4)`, with `α² = α + 1`. -/
abbrev α : GF4 := Z 1

/-- **A table formula over `GF(4)`**: one table `[1, α, α + 1, 0]` on two variables, with the
summand the square of the value. The square has degree two in each coordinate. -/
def T₄ : TableFormula GF4 Unit OracleBundle.empty Unit 2 1 where
  tables _ _ _ _ := #v[1, α, α + 1, 0]
  formula _ _ v := v[0] * v[0]

/-- The nodes `0, 1, α` of `GF(4)`. The list `0, 1, 2` is not injective in characteristic two,
since `2 = 0`. -/
def ν₄ : Fin 3 → GF4 := ![0, 1, α]

/-- **The nodes `0, 1, α` are injective** in `GF(4)`. -/
theorem ν₄_injective : Function.Injective ν₄ := by decide

/-- The nodes `0, 1, 1 + 1` collide in `GF(4)`. -/
theorem ν₄_naive_not_injective : ¬ Function.Injective (![0, 1, 1 + 1] : Fin 3 → GF4) := by decide

/-- The point `(α, α + 1)`. -/
def z₄ : Vector GF4 2 := #v[α, α + 1]

/-- The four elements of `GF(4)`. -/
def elems₄ : List GF4 := [0, 1, α, α + 1]

-- The honest polynomial at the nodes `0, 1, α` takes the next claim at every point of `GF(4)`,
-- and its sum over the domain `{0, 1}` is the running claim, for both orders.
/-- info: true -/
#guard_msgs in
#eval [BindOrder.highFirst, .lowFirst].all fun ord =>
  [0, 1].all fun k =>
    let g := T₄.poly ord unitWeights ν₄ k () z₄ () ()
    elems₄.all (fun r =>
      evaluate GF4 2 g r == T₄.claim ord unitWeights k () (ord.bind 2 k r z₄) () ()) &&
    ((domain (n := 2) ord unitWeights k ()).sum g == T₄.claim ord unitWeights (k + 1) () z₄ () ())

-- In characteristic two the weighted sum is the sum of the squares of the entries,
-- `1 + α² + (α + 1)² + 0 = 1 + (α + 1) + α = 0`, and the round polynomial is a square in
-- characteristic two.
/-- info: true -/
#guard_msgs in
#eval T₄.weightedSum unitWeights () () () == 0 && α * α == α + 1

end CharTwo

/-! ### The theorems of the module, applied -/

/-- **The family is honest for the product formula, with either order**, from the degree bound
and the injective nodes. -/
example (hV : ∀ x o w, IndividualDegreeLE (T₇.summand x o w) 2)
    (hν : Function.Injective ν₇) (ord : BindOrder) :
    (T₇.family ord unitWeights ν₇ fun _ _ _ => True).Honest 2 :=
  T₇.family_honest ord unitWeights ν₇ _ hV hν

/-- **The honest polynomial over `GF(4)` takes the next claim at every point**, at the
characteristic-two nodes. -/
example (hV : ∀ x o w, IndividualDegreeLE (T₄.summand x o w) 2) (ord : BindOrder) {k : ℕ}
    (hk : k < 2) (r : GF4) :
    evaluate GF4 2 (T₄.poly ord unitWeights ν₄ k () z₄ () ()) r =
      T₄.claim ord unitWeights k () (ord.bind 2 k r z₄) () () :=
  T₄.evaluate_poly ord unitWeights ν₄ hV ν₄_injective hk () z₄ () () r

/-! ### Axioms of the checked theorems -/

/--
info: 'Sumcheck.TableFormulaTest.ν₄_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormulaTest.ν₄_injective

/--
info: 'Sumcheck.TableFormulaTest.Φ₁_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormulaTest.Φ₁_sound

/--
info: 'Sumcheck.TableFormulaTest.Φ₁_rel_zero_challenge_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormulaTest.Φ₁_rel_zero_challenge_zero

/--
info: 'Sumcheck.TableFormula.claim_n' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.claim_n

/--
info: 'Sumcheck.TableFormula.claim_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.claim_zero

/--
info: 'CompPoly.CMlPolynomialEval.evalMle_bindTop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompPoly.CMlPolynomialEval.evalMle_bindTop

/--
info: 'CompPoly.CMlPolynomialEval.evalMle_bindBot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompPoly.CMlPolynomialEval.evalMle_bindBot

/--
info: 'Sumcheck.TableFormula.familyInv_consistent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.familyInv_consistent

/--
info: 'Sumcheck.TableFormula.roundsInv_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.roundsInv_rbrKnowledgeSoundness

/--
info: 'CompPoly.CMlPolynomialEval.evalMle_restrictTop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompPoly.CMlPolynomialEval.evalMle_restrictTop

/--
info: 'CompPoly.CMlPolynomialEval.evalMle_restrictBot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CompPoly.CMlPolynomialEval.evalMle_restrictBot

/--
info: 'Sumcheck.TableFormula.claim_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.claim_succ

/--
info: 'Sumcheck.TableFormula.claim_highFirst_eq_sum_restrictTop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.claim_highFirst_eq_sum_restrictTop

/--
info: 'Sumcheck.TableFormula.claim_lowFirst_eq_sum_restrictBot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.claim_lowFirst_eq_sum_restrictBot

/--
info: 'Sumcheck.TableFormula.evaluate_poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.evaluate_poly

/--
info: 'Sumcheck.TableFormula.family_honest' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.family_honest

/--
info: 'Sumcheck.TableFormula.family_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.family_sound

/--
info: 'Sumcheck.TableFormula.rounds_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.rounds_perfectlyComplete

/--
info: 'Sumcheck.TableFormula.roundsKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.roundsKnowledgeStateFunction_extractAlong

/--
info: 'Sumcheck.TableFormula.rounds_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.rounds_rbrKnowledgeSoundness

/--
info: 'Sumcheck.TableFormula.mem_rel_n_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.mem_rel_n_inv

/--
info: 'Sumcheck.TableFormula.mem_rel_zero_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.mem_rel_zero_inv

/--
info: 'Sumcheck.TableFormula.roundsInvKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.roundsInvKnowledgeStateFunction_extractAlong

/--
info: 'Sumcheck.TableFormula.roundsKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.roundsKnowledgeStateFunction_locallyBounded

/--
info: 'Sumcheck.TableFormula.roundsInvKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.TableFormula.roundsInvKnowledgeStateFunction_locallyBounded

end Sumcheck.TableFormulaTest
