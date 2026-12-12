/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.Relative.CodecLoop
import Mathlib.Algebra.Field.ZMod

/-!
# Sum-check rounds with a compressed codec

These checks exercise `Sumcheck.Relative.Codec.omitCoeff` on the Boolean rule, the grid
`{0, 1}`, whose weight on the coefficient `cⱼ` of `X ^ j` is `2` for `j = 0` and `1` for
`j ≥ 1`.

* **Jolt's recovery.** `omitCoeff 1` sends every coefficient but `c₁`, and the verifier recovers
  `c₁ = t − 2c₀ − ∑_{j ≥ 2} cⱼ`. Over `ZMod 7` with `deg = 3`, the polynomial
  `3 + 5X + X² + 4X³` has `g(0) + g(1) = 3 + 13 = 16 = 2`. The prover sends `(3, 1, 4)`, and the
  verifier recovers `c₁ = 2 − 6 − 1 − 4 = −9 = 5`.
* **Binius64's recovery.** `omitCoeff deg` sends every coefficient but the top one. In
  characteristic 2 the verifier recovers `c_deg = t + ∑_{1 ≤ j < deg} cⱼ`, since the weight `2` on
  `c₀` is `0`. Over `ZMod 2` with `deg = 3`, the polynomial `1 + X + X³` has
  `g(0) + g(1) = 1 + 1 = 0`. The prover sends `(1, 1, 0)`, and the verifier recovers
  `c₃ = 0 + 1 + 0 = 1`, and the decoded polynomial sums to the claim over `{0, 1}`.
* **The protocol with `omitCoeff 1`.** The honest prover of the round and of the two-round loop
  with `omitCoeff 1` runs against its verifier over `ZMod 7`, on the polynomial
  `f = 1 + 2x₀ + 3x₁ + x₀x₁` of `ArkLibTest/ProofSystem/Sumcheck/Relative.lean`, with sum `1`
  over `{0, 1}²` and the challenges `3` and `5`. Each message is the one coefficient `c₀`. The
  verifier accepts and outputs the final claim `f(3, 5) = 2`, as the plain loop does. On the false
  claim `2` every check still passes, since `omitCoeff 1` determines the Boolean rule, and the
  loop outputs a final claim that the final oracle does not satisfy.

## Main definitions

* `g` and `omit1`: Jolt's cubic over `ZMod 7` and the codec `omitCoeff 1`.
* `g₂` and `omitTop`: Binius64's cubic over `ZMod 2` and the codec `omitCoeff 3`.
* `S`, `C`, `f`, `runRound` and `runLoop`: the protocol checks with `omitCoeff 1`.

## Main results

* Two `example`s state Jolt's recovery over every commutative ring and Binius64's recovery in
  characteristic 2, for every degree bound `deg ≥ 1`.
* `coeffWeight_one`: the Boolean rule puts weight `1` on `c₁`.
* The last three `example`s instantiate completeness and soundness of the loop with
  `omitCoeff 1`, and the check of one round with `omitCoeff 1` that always passes.
-/

namespace Sumcheck.RelativeCodecTest

open scoped ENNReal NNReal
open CPoly Interactive Interaction OracleComp OracleSpec Sumcheck.Relative
  Sumcheck.Relative.Summand
open Sumcheck.Impl.Representation (Message evaluate)

/-! ### Jolt's recovery: `omitCoeff 1` -/

section Jolt

/-- The test field `ZMod 7`. -/
abbrev F := ZMod 7

/-- `7` is prime, which gives `ZMod 7` its field structure. -/
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The Boolean grid `{0, 1}`. -/
def D : Fin 2 → F := ![0, 1]

/-- The round polynomial `3 + 5X + X² + 4X³`. -/
def g : Message F 3 := Message.ofFn ![3, 5, 1, 4]

/-- The codec that omits `c₁`, as in Jolt and WHIR. -/
abbrev omit1 : Codec F 3 := Codec.omitCoeff 1

-- The prover sends `(c₀, c₂, c₃) = (3, 1, 4)`.
/-- info: true -/
#guard_msgs in
#eval omit1.encode g 0 == 3 && omit1.encode g 1 == 1 && omit1.encode g 2 == 4

-- The claim is `g(0) + g(1) = 2`. The verifier recovers `c₁ = 5` and the other coefficients, and
-- the decoded polynomial sums to the claim over `{0, 1}`.
/-- info: true -/
#guard_msgs in
#eval
  let h := omit1.decode (Rule.grid D) 2 (omit1.encode g)
  (List.range 4).all (fun j => h.val.coeff j == g.val.coeff j) &&
    h.val.coeff 1 == 5 && evaluate F 3 h 0 + evaluate F 3 h 1 == 2

-- A claim that is off by one decodes to a different `c₁`, and the decoded polynomial sums to that
-- claim: `omitCoeff 1` determines the Boolean rule.
/-- info: true -/
#guard_msgs in
#eval
  let h := omit1.decode (Rule.grid D) 3 (omit1.encode g)
  h.val.coeff 1 == 6 && evaluate F 3 h 0 + evaluate F 3 h 1 == 3

end Jolt

/-- **Jolt's recovery over every commutative ring**, for every degree bound `deg = n + 1`: from the
claim `t` and the sent coefficients `msg = (c₀, c₂, …, c_deg)`, the verifier recovers
`c₁ = t − 2c₀ − ∑_{j ≥ 2} cⱼ`. At `deg = 1` the last sum is empty. -/
example {R : Type} [CommRing R] [DecidableEq R] (n : ℕ) (t : R) (msg : Fin (n + 1) → R) :
    ((Codec.omitCoeff (deg := n + 1) 1).decode (Rule.grid ![(0 : R), 1]) t msg).val.coeff 1 =
      t - 2 * msg 0 - ∑ i : Fin n, msg i.succ := by
  have h := Codec.omitCoeff_decode_coeff_self (deg := n + 1) 1 (Rule.grid ![(0 : R), 1]) t msg
  rw [Fin.val_one] at h
  rw [h, Fin.sum_univ_succ, Fin.one_succAbove_zero, Rule.coeffWeight_boolean_zero]
  simp only [Fin.one_succAbove_succ,
    Rule.coeffWeight_boolean_of_ne_zero (Fin.succ_ne_zero _), mul_one]
  ring

/-! ### Binius64's recovery: `omitCoeff deg` in characteristic 2 -/

section Binius

/-- The round polynomial `1 + X + X³` over `ZMod 2`. -/
def g₂ : Message (ZMod 2) 3 := Message.ofFn ![1, 1, 0, 1]

/-- The codec that omits the top coefficient `c₃`, as in Binius64. -/
abbrev omitTop : Codec (ZMod 2) 3 := Codec.omitCoeff (Fin.last 3)

-- The prover sends `(c₀, c₁, c₂) = (1, 1, 0)`. The claim is `g(0) + g(1) = 0`, and the verifier
-- recovers `c₃ = 0 + 1 + 0 = 1`.
/-- info: true -/
#guard_msgs in
#eval
  let h := omitTop.decode (Rule.grid ![0, 1]) 0 (omitTop.encode g₂)
  (List.range 4).all (fun j => h.val.coeff j == g₂.val.coeff j) && h.val.coeff 3 == 1 &&
    evaluate (ZMod 2) 3 h 0 + evaluate (ZMod 2) 3 h 1 == 0

-- On the claim `1` the same message decodes to `c₃ = 0`, and the decoded polynomial sums to `1`:
-- `omitCoeff 3` determines the Boolean rule.
/-- info: true -/
#guard_msgs in
#eval
  let h := omitTop.decode (Rule.grid ![0, 1]) 1 (omitTop.encode g₂)
  h.val.coeff 3 == 0 && evaluate (ZMod 2) 3 h 0 + evaluate (ZMod 2) 3 h 1 == 1

end Binius

/-- **Binius64's recovery in characteristic 2**, for every degree bound `deg = n + 1`: from the
claim `t` and the sent coefficients `msg = (c₀, …, c_n)`, the verifier recovers
`c_deg = t + ∑_{1 ≤ j < deg} cⱼ`. The weight `2` on `c₀` is `0`, and at `deg = 1` the sum is
empty. -/
example {R : Type} [CommRing R] [DecidableEq R] [CharP R 2] (n : ℕ) (t : R)
    (msg : Fin (n + 1) → R) :
    ((Codec.omitCoeff (deg := n + 1) (Fin.last (n + 1))).decode (Rule.grid ![(0 : R), 1]) t
      msg).val.coeff (n + 1) = t + ∑ i : Fin n, msg i.succ := by
  have h := Codec.omitCoeff_decode_coeff_self (deg := n + 1) (Fin.last (n + 1))
    (Rule.grid ![(0 : R), 1]) t msg
  rw [Fin.val_last] at h
  rw [h, Fin.sum_univ_succ, Fin.succAbove_last_apply, Fin.castSucc_zero,
    Rule.coeffWeight_boolean_zero]
  simp only [Fin.succAbove_last_apply,
    Rule.coeffWeight_boolean_of_ne_zero (Fin.castSucc_ne_zero_iff.mpr (Fin.succ_ne_zero _)),
    mul_one]
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  linear_combination (-(msg 0 + ∑ i : Fin n, msg i.succ)) * h2

/-! ### The protocol with `omitCoeff 1` -/

section Protocol

/-- Plain Sum-check over `F` with degree bound `1`: the oracle holds the summand. -/
abbrev S : Summand F 1 := oracleSummand F 1

/-- The codec of the protocol checks: with `deg = 1`, the prover sends `c₀` only. -/
abbrev C : Codec F 1 := Codec.omitCoeff 1

/-- The polynomial `1 + 2x₀ + 3x₁ + x₀x₁`, with sum `1` over `{0, 1}²`. -/
def f : Input F 1 2 :=
  ⟨1 + CMvPolynomial.C 2 * CMvPolynomial.X 0 + CMvPolynomial.C 3 * CMvPolynomial.X 1 +
    CMvPolynomial.X 0 * CMvPolynomial.X 1, by decide +kernel⟩

/-- The challenge handler of one round with the codec `C`, which answers `r`. -/
def roundChallenge (r : F) (c : ChallengeNode oracleRoles C.roundProtocolSpec) :
    Id (challengeSpec oracleRoles C.roundProtocolSpec c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The challenge handler of the two-round loop with the codec `C`, which answers `r₀` and then
`r₁`. -/
def loopChallenges (r₀ r₁ : F) :
    QueryImpl (challengeSpec oracleRoles (C.sumcheckProtocolSpec 2)) Id where
  toFun := combineDraw oracleRoles C.roundProtocolSpec _ (roundChallenge r₀) fun _ =>
    combineDraw oracleRoles C.roundProtocolSpec _ (roundChallenge r₁) fun _ c => nomatch c.val

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the honest prover of one round with the codec `C` against its verifier on the claim `t`
about `f`, with challenge `r`. -/
def runRound (t r : F) :=
  simulateQ (coins + (⟨roundChallenge r⟩ :
      QueryImpl (challengeSpec oracleRoles C.roundProtocolSpec) Id))
    ((Choreo.oracleReduction (S.roundWith D C 1)).runOutcome (t, ()) f ())

/-- Run the honest prover of the two-round loop with the codec `C` against its verifier on the
claim `t` about `f`, with challenges `3` and `5`. -/
def runLoop (t : F) :=
  simulateQ (coins + loopChallenges 3 5)
    ((Choreo.oracleReduction (S.sumcheckWith D C 2)).runOutcome (t, ()) f ())

-- The honest prover sends `c₀ = 5` of the round polynomial `5 + 5X`. The verifier recovers
-- `c₁ = 1 − 2 · 5 = 5`, accepts, and outputs the claim `6` about `f(3, ·)`, whose sum over
-- `{0, 1}` is `6`.
/-- info: true -/
#guard_msgs in
#eval
  match (runRound 1 3).2.2 with
  | some ((claim, ()), next) =>
    claim == 6 && (∑ y : Fin 2, next.val.eval ![D y]) == claim
  | none => false

-- The loop accepts, and the final claim is `f(3, 5) = 2`, the value of the final oracle.
/-- info: true -/
#guard_msgs in
#eval
  match (runLoop 1).2.2 with
  | some ((claim, ()), final) =>
    claim == 2 && claim == f.val.eval ![3, 5] && final.val.eval Fin.elim0 == claim
  | none => false

-- The verifier makes no check that can fail, since `omitCoeff 1` determines the Boolean rule. On
-- the false claim `2`, the decoded polynomials still pass the checks, and the loop outputs a
-- final claim that the oracle does not satisfy.
/-- info: true -/
#guard_msgs in
#eval
  match (runLoop 2).2.2 with
  | some ((claim, ()), final) => final.val.eval Fin.elim0 != claim
  | none => false

/-- The Boolean rule puts weight `1` on `c₁`. -/
theorem coeffWeight_one : (Rule.grid D).coeffWeight (deg := 1) 1 = 1 :=
  Rule.coeffWeight_boolean_of_ne_zero (by decide)

/-- **Completeness of the loop with `omitCoeff 1`**: the codec is lawful for the Boolean rule
(`Codec.omitCoeff_lawful_iff`). -/
example (n : ℕ)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (C.sumcheckProtocolSpec n))) :
    (Choreo.oracleReduction (S.sumcheckWith D C n)).completeness oracle
      (S.relation D (W := Unit) ⊤ n) (S.relation D ⊤ 0) 0 :=
  S.sumcheckWith_completeness D C ((Codec.omitCoeff_lawful_iff 1 _).mpr coeffWeight_one) n ⊤
    IsFixInvariant.top oracle

/-- **Soundness of the loop with `omitCoeff 1`**, with error `n * 1 / 7`, which needs nothing of
the codec. -/
example (n : ℕ) :
    (Choreo.oracleVerifier (S.sumcheckWith D C n)).soundness
      (.ofStateless ⟨Choreo.uniformDraw (C.sumcheckProtocolSpec n)⟩) (S.language D n)
      (S.language D 0) ((n : ℝ≥0∞) * (((1 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)) := by
  exact_mod_cast S.sumcheckWith_soundness D C n

/-- The check of every round with `omitCoeff 1` passes on every transcript. -/
example (t r : F) (o : (S.Oracle 2).Data) (msg : C.Msg) :
    ((S.roundWith D C 1 Unit (t, ())).eval o ⟨msg, r, ⟨⟩⟩).1 = [⟨"sum", true⟩] :=
  S.check_roundWith_of_determines D C ((Codec.omitCoeff_determines_iff 1 _).mpr coeffWeight_one)
    1 Unit t () o msg r

end Protocol

end Sumcheck.RelativeCodecTest
