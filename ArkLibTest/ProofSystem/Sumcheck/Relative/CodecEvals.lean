/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.Relative.CodecEvals
import Mathlib.Algebra.Field.ZMod

/-!
# Sum-check rounds with evaluation codecs

These checks exercise `Sumcheck.Relative.Codec.evals` and `Sumcheck.Relative.Codec.evalsOmit`
over `ZMod 7` on the round polynomial `g = 3 + 5X + X²`. Its values are `g(0) = 3`, `g(1) = 2` and
`g(2) = 3`, and its value at `∞` is its coefficient `1` of `X²`.

* **`evals` at `(0, 1, 2)` and at `(0, 1, ∞)`.** The prover sends `(3, 2, 3)` and `(3, 2, 1)`.
  Both decode to `g`, and the decoded polynomial sums to `g(0) + g(1) = 5` over `{0, 1}`.
* **`evalsOmit` with the Boolean rule.** At the nodes `(0, 1, 2)` with the value at `0` omitted,
  the prover sends `(2, 3)`. The Boolean rule's weights on the values are `(1, 1, 0)`, and the
  verifier recovers `g(0) = (5 − 2) / 1 = 3`.
* **`evalsOmit` with Gruen's rule**, `(1 − α) g(0) + α g(1) = t`, at `α = 4`, as Flock uses it. At
  the nodes `(0, 1, ∞)` with the value at `0` omitted, the prover sends `(2, 1)`. The claim is
  `−3 · 3 + 4 · 2 = 6`, the weight on `g(0)` is `1 − α = 4`, and the verifier recovers
  `g(0) = (6 − 4 · 2) / 4 = 3`.
* **`evalsOmit` omitting a later value, with a rule point outside the nodes.** At the nodes
  `(0, ∞, 1)` with the value at `∞` omitted, the prover sends `(3, 2)`. The rule `g(2) = t` has
  weight `2` on the value at `∞`, the claim is `g(2) = 3`, and the verifier recovers `g`.
* **Failure of `Determines` at zero weight** (D21 section 4.3). Over `ZMod 5` at the nodes
  `(0, 1, ∞)` with `deg = 2`, Gruen's rule at `α = 1` puts weight `0` on the omitted value at `0`.
  With the claim `1` and both sent values `0`, the decoder returns `0`, and the check `g(1) = 1`
  fails.
* **The protocol.** The honest prover of the two-round loop of
  `ArkLibTest/ProofSystem/Sumcheck/Relative.lean`, on `f = 1 + 2x₀ + 3x₁ + x₀x₁` with sum `1` over
  `{0, 1}²`, runs with `evals` at `(0, ∞)` and with `evalsOmit` at `(0, 1)` omitting the value at
  `0`. With the challenges `3` and `5` the verifier accepts and outputs `f(3, 5) = 2`.

## Main definitions

* `g`, `nodes012`, `nodes01Infty`, `nodes0Infty1`, `gruen`: the round polynomial, the nodes and
  Gruen's rule.
* `S`, `f`, `runLoop`: the protocol checks.

## Main results

* `injective_nodes012`, `injective_nodes01Infty`, `injective_nodes0Infty1`: the nodes are distinct.
* `nodeWeight_gruen_one`: over `ZMod 5`, Gruen's rule at `α = 1` puts weight `0` on the value at
  `0`, and an `example` concludes that `evalsOmit` does not determine it.
* The `example`s after the protocol runs instantiate completeness of the loop with both codecs,
  and the read-back of a round with `evals` at the grid.
-/

namespace Sumcheck.RelativeCodecEvalsTest

open scoped ENNReal NNReal
open CPoly Interactive Interaction OracleComp OracleSpec Sumcheck.Relative
  Sumcheck.Relative.Summand
open Sumcheck.Impl.Representation (Message evaluate)

/-- The test field `ZMod 7`. -/
abbrev F := ZMod 7

/-- `7` is prime, which gives `ZMod 7` its field structure. -/
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- `5` is prime, which gives `ZMod 5` its field structure. -/
instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Two messages have the same coefficients of `X ^ 0, …, X ^ deg`. -/
def sameCoeffs {K : Type} [Field K] [DecidableEq K] {deg : ℕ} (h g : Message K deg) : Bool :=
  (List.range (deg + 1)).all fun k => h.val.coeff k == g.val.coeff k

/-- **Gruen's rule** at `α`: `(1 − α) g(0) + α g(1) = t`. -/
def gruen {K : Type} [Field K] (α : K) : Rule K 2 :=
  ⟨![.pt 0, .pt 1], ![1 - α, α]⟩

/-- The Boolean grid `{0, 1}`. -/
def D : Fin 2 → F := ![0, 1]

/-- The round polynomial `3 + 5X + X²`. -/
def g : Message F 2 := Message.ofFn ![3, 5, 1]

/-- The nodes `(0, 1, 2)`. -/
def nodes012 : Fin 3 → Node F := ![.pt 0, .pt 1, .pt 2]

/-- The nodes `(0, 1, ∞)`. -/
def nodes01Infty : Fin 3 → Node F := ![.pt 0, .pt 1, .infty]

/-- The nodes `(0, 1, 2)` are distinct. -/
theorem injective_nodes012 : Function.Injective nodes012 := by decide

/-- The nodes `(0, 1, ∞)` are distinct. -/
theorem injective_nodes01Infty : Function.Injective nodes01Infty := by decide

/-! ### `evals` -/

-- At `(0, 1, 2)` the prover sends `(3, 2, 3)`. The message decodes to `g`, and the decoded
-- polynomial sums to `5` over `{0, 1}`.
/-- info: true -/
#guard_msgs in
#eval
  let v := (Codec.evals nodes012).encode g
  let h := (Codec.evals nodes012).decode (Rule.grid D) 5 v
  v 0 == 3 && v 1 == 2 && v 2 == 3 && sameCoeffs h g &&
    (Rule.grid D).apply h == 5 && evaluate F 2 h 0 + evaluate F 2 h 1 == 5

-- At `(0, 1, ∞)` the prover sends `(3, 2, 1)`: the value at `∞` is the coefficient of `X²`. The
-- message decodes to `g`.
/-- info: true -/
#guard_msgs in
#eval
  let v := (Codec.evals nodes01Infty).encode g
  let h := (Codec.evals nodes01Infty).decode (Rule.grid D) 5 v
  v 0 == 3 && v 1 == 2 && v 2 == 1 && sameCoeffs h g && (Rule.grid D).apply h == 5

-- Other values at `(0, 1, ∞)` decode to the polynomial with those values: `(1, 0, 2)` decodes to
-- `a • N + L = 2X (X − 1) + (1 − X) = 1 − 3X + 2X²`, with `N = X (X − 1)` and `L = 1 − X`.
/-- info: true -/
#guard_msgs in
#eval
  let h := (Codec.evals nodes01Infty).decode (Rule.grid D) 0 ![1, 0, 2]
  h.val.coeff 0 == 1 && h.val.coeff 1 == -1 - 2 && h.val.coeff 2 == 2 &&
    evaluate F 2 h 0 == 1 && evaluate F 2 h 1 == 0

/-! ### `evalsOmit` with the Boolean rule -/

-- At `(0, 1, 2)` the Boolean rule's weights on the values are `(1, 1, 0)`. The prover omits
-- `g(0)` and sends `(2, 3)`. The verifier recovers `g(0) = 3` from the claim `5`.
/-- info: true -/
#guard_msgs in
#eval
  let C := Codec.evalsOmit nodes012 0
  let v := C.encode g
  let h := C.decode (Rule.grid D) 5 v
  (Rule.grid D).nodeWeight nodes012 0 == 1 && (Rule.grid D).nodeWeight nodes012 1 == 1 &&
    (Rule.grid D).nodeWeight nodes012 2 == 0 &&
    v 0 == 2 && v 1 == 3 && sameCoeffs h g && (Rule.grid D).apply h == 5

-- On the false claim `6` the same message decodes to the polynomial with `g(0) = 4`, which
-- sums to `6`: the codec determines the Boolean rule.
/-- info: true -/
#guard_msgs in
#eval
  let C := Codec.evalsOmit nodes012 0
  let h := C.decode (Rule.grid D) 6 (C.encode g)
  evaluate F 2 h 0 == 4 && (Rule.grid D).apply h == 6

/-! ### `evalsOmit` with Gruen's rule -/

-- Gruen's rule at `α = 4` at the nodes `(0, 1, ∞)`, with the value at `0` omitted, as in Flock.
-- The prover sends `(g(1), g(∞)) = (2, 1)`. The weight on `g(0)` is `1 − α = 4`, the claim is
-- `6`, and the verifier recovers `g(0) = (6 − 4 · 2) / 4 = 3`.
/-- info: true -/
#guard_msgs in
#eval
  let ρ := gruen (4 : F)
  let C := Codec.evalsOmit nodes01Infty 0
  let v := C.encode g
  let h := C.decode ρ 6 v
  ρ.apply g == 6 && ρ.nodeWeight nodes01Infty 0 == 1 - 4 && ρ.nodeWeight nodes01Infty 2 == 0 &&
    v 0 == 2 && v 1 == 1 && sameCoeffs h g && ρ.apply h == 6

/-! ### `evalsOmit` omitting a later value -/

/-- The nodes `(0, ∞, 1)`, with `∞` at index `1`. -/
def nodes0Infty1 : Fin 3 → Node F := ![.pt 0, .infty, .pt 1]

/-- The nodes `(0, ∞, 1)` are distinct. -/
theorem injective_nodes0Infty1 : Function.Injective nodes0Infty1 := by decide

-- At `(0, ∞, 1)` with the value at `∞` (index `1`) omitted, the prover sends `(g(0), g(1)) =
-- (3, 2)`. The rule `g(2) = t` evaluates at a point outside the nodes. The basis polynomial of
-- the omitted value is `X (X − 1)`, and its weight is its value `2 · 1 = 2` at `2`. The claim is
-- `g(2) = 3`, and the verifier recovers the coefficients `(3, 5, 1)` of `g`.
/-- info: true -/
#guard_msgs in
#eval
  let ρ := Rule.grid (![2] : Fin 1 → F)
  let C := Codec.evalsOmit nodes0Infty1 1
  let v := C.encode g
  let h := C.decode ρ 3 v
  ρ.apply g == 3 && ρ.nodeWeight nodes0Infty1 1 == 2 && v 0 == 3 && v 1 == 2 &&
    sameCoeffs h g && ρ.apply h == 3

/-! ### Failure of `Determines` at zero weight -/

section Determines

/-- The nodes `(0, 1, ∞)` over `ZMod 5`. -/
def nodesF5 : Fin 3 → Node (ZMod 5) := ![.pt 0, .pt 1, .infty]

/-- The nodes `(0, 1, ∞)` over `ZMod 5` are distinct. -/
theorem injective_nodesF5 : Function.Injective nodesF5 := by decide

-- Gruen's rule at `α = 1` is `g(1) = t`. It puts weight `0` on the value at `0`. With the claim
-- `1` and both sent values `0`, the decoder returns `0`, and the check `g(1) = 1` fails.
/-- info: true -/
#guard_msgs in
#eval
  let ρ := gruen (1 : ZMod 5)
  let h := (Codec.evalsOmit nodesF5 0).decode ρ 1 ![0, 0]
  ρ.nodeWeight nodesF5 0 == 0 && sameCoeffs h (Message.ofFn 0) && ρ.apply h == 0 && ρ.apply h != 1

/-- Over `ZMod 5`, Gruen's rule at `α = 1` puts weight `0` on the value at `0`: it is
`0 · L₀(0) + 1 · L₀(1) = 0`. -/
theorem nodeWeight_gruen_one : (gruen (1 : ZMod 5)).nodeWeight nodesF5 0 = 0 := by
  have h1 := evalNode_nodeBasis injective_nodesF5 0 1
  rw [Rule.nodeWeight, Rule.apply, Fin.sum_univ_two]
  change (1 - 1) * _ + 1 * evalNode (nodeBasis nodesF5 0) (nodesF5 1) = 0
  rw [h1]
  simp

/-- **`evalsOmit` at `(0, 1, ∞)` does not determine Gruen's rule at `α = 1`** over `ZMod 5`. -/
example : ¬ (Codec.evalsOmit nodesF5 0).Determines (gruen (1 : ZMod 5)) :=
  fun h => (Codec.evalsOmit_determines_iff nodesF5 0 _).mp h nodeWeight_gruen_one

end Determines

/-! ### The protocol with evaluation codecs -/

section Protocol

/-- Plain Sum-check over `F` with degree bound `1`: the oracle holds the summand. -/
abbrev S : Summand F 1 := oracleSummand F 1

/-- The nodes `(0, ∞)`. -/
def nodes0Infty : Fin 2 → Node F := ![.pt 0, .infty]

/-- The nodes `(0, 1)`. -/
def nodes01 : Fin 2 → Node F := ![.pt 0, .pt 1]

/-- The nodes `(0, ∞)` are distinct. -/
theorem injective_nodes0Infty : Function.Injective nodes0Infty := by decide

/-- The nodes `(0, 1)` are distinct. -/
theorem injective_nodes01 : Function.Injective nodes01 := by decide

/-- The polynomial `1 + 2x₀ + 3x₁ + x₀x₁`, with sum `1` over `{0, 1}²`. -/
def f : Input F 1 2 :=
  ⟨1 + CMvPolynomial.C 2 * CMvPolynomial.X 0 + CMvPolynomial.C 3 * CMvPolynomial.X 1 +
    CMvPolynomial.X 0 * CMvPolynomial.X 1, by decide +kernel⟩

/-- The challenge handler of one round with the codec `C`, which answers `r`. -/
def roundChallenge (C : Codec F 1) (r : F) (c : ChallengeNode oracleRoles C.roundProtocolSpec) :
    Id (challengeSpec oracleRoles C.roundProtocolSpec c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The challenge handler of the two-round loop with the codec `C`, which answers `r₀` and then
`r₁`. -/
def loopChallenges (C : Codec F 1) (r₀ r₁ : F) :
    QueryImpl (challengeSpec oracleRoles (C.sumcheckProtocolSpec 2)) Id where
  toFun := combineDraw oracleRoles C.roundProtocolSpec _ (roundChallenge C r₀) fun _ =>
    combineDraw oracleRoles C.roundProtocolSpec _ (roundChallenge C r₁) fun _ c => nomatch c.val

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the honest prover of the two-round loop with the codec `C` against its verifier on the
claim `t` about `f`, with challenges `3` and `5`. -/
def runLoop (C : Codec F 1) (t : F) :=
  simulateQ (coins + loopChallenges C 3 5)
    ((Choreo.oracleReduction (S.sumcheckWith D C 2)).runOutcome (t, ()) f ())

-- With `evals` at `(0, ∞)`, the first message is `(5, 5)` for `5 + 5X`. The loop accepts and
-- outputs the final claim `f(3, 5) = 2`, the value of the final oracle.
/-- info: true -/
#guard_msgs in
#eval
  match (runLoop (Codec.evals nodes0Infty) 1).2.2 with
  | some ((claim, ()), final) =>
    claim == 2 && claim == f.val.eval ![3, 5] && final.val.eval Fin.elim0 == claim
  | none => false

-- With `evalsOmit` at `(0, 1)` omitting the value at `0`, the first message is `g(1) = 10 = 3`,
-- and the verifier recovers `g(0) = 1 − 3 = 5`. The loop accepts and outputs `f(3, 5) = 2`.
/-- info: true -/
#guard_msgs in
#eval
  match (runLoop (Codec.evalsOmit nodes01 0) 1).2.2 with
  | some ((claim, ()), final) =>
    claim == 2 && claim == f.val.eval ![3, 5] && final.val.eval Fin.elim0 == claim
  | none => false

-- With `evals` at `(0, ∞)`, the false claim `2` fails the first check, and the verifier rejects.
/-- info: true -/
#guard_msgs in
#eval
  match (runLoop (Codec.evals nodes0Infty) 2).2.2 with
  | some _ => false
  | none => true

/-- The Boolean rule puts weight `1` on the value at `0`: it is `L₀(0) + L₀(1) = 1 + 0`. -/
theorem nodeWeight_boolean_zero : (Rule.grid D).nodeWeight nodes01 0 = 1 := by
  have h0 := evalNode_nodeBasis injective_nodes01 0 0
  have h1 := evalNode_nodeBasis injective_nodes01 0 1
  rw [Rule.nodeWeight, Rule.apply_grid, Fin.sum_univ_two]
  change evalNode (nodeBasis nodes01 0) (nodes01 0) + evalNode (nodeBasis nodes01 0) (nodes01 1) = 1
  rw [h0, h1]
  simp

/-- **Completeness of the loop with `evals` at `(0, ∞)`.** -/
example (n : ℕ)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles ((Codec.evals nodes0Infty).sumcheckProtocolSpec n))) :
    (Choreo.oracleReduction (S.sumcheckWith D (Codec.evals nodes0Infty) n)).completeness oracle
      (S.relation D (W := Unit) ⊤ n) (S.relation D ⊤ 0) 0 :=
  S.sumcheckWith_evals_completeness D injective_nodes0Infty n ⊤ IsFixInvariant.top oracle

/-- **Completeness of the loop with `evalsOmit` at `(0, 1)` omitting the value at `0`**: the
Boolean rule's weight on that value is `1`. -/
example (n : ℕ)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles ((Codec.evalsOmit nodes01 0).sumcheckProtocolSpec n))) :
    (Choreo.oracleReduction (S.sumcheckWith D (Codec.evalsOmit nodes01 0) n)).completeness oracle
      (S.relation D (W := Unit) ⊤ n) (S.relation D ⊤ 0) 0 :=
  S.sumcheckWith_evalsOmit_completeness D injective_nodes01 (by rw [nodeWeight_boolean_zero]; simp)
    n ⊤ IsFixInvariant.top oracle

/-- The check of every round with `evalsOmit` at `(0, 1)` omitting the value at `0` passes on
every transcript. -/
example (t r : F) (o : (S.Oracle 2).Data) (msg : Fin 1 → F) :
    ((S.roundWith D (Codec.evalsOmit nodes01 0) 1 Unit (t, ())).eval o ⟨msg, r, ⟨⟩⟩).1 =
      [⟨"sum", true⟩] :=
  S.check_roundWith_evalsOmit D (by rw [nodeWeight_boolean_zero]; simp) 1 Unit t () o msg r

/-- **A round with `evals` at the grid `{0, 1}` checks `v₀ + v₁ = t`.** -/
example (t r : F) (o : (S.Oracle 2).Data) (v : Fin 2 → F) :
    ((S.roundWith D (Codec.evals fun i => .pt (D i)) 1 Unit (t, ())).eval o ⟨v, r, ⟨⟩⟩).1 =
      [⟨"sum", decide (v 0 + v 1 = t)⟩] := by
  rw [eval_roundWith_evals_grid S (D := D) (by decide) 1 Unit t () o v r, Fin.sum_univ_two]

end Protocol

end Sumcheck.RelativeCodecEvalsTest
