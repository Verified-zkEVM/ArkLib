/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.ZeroCheckGruen
import Mathlib.Algebra.Field.ZMod

/-!
# Weighted rounds and the zero-check with Gruen's rounds

These checks run the honest provers of the weighted round
(`Sumcheck.WeightedSummand.roundWith`), the weighted loop
(`Sumcheck.WeightedSummand.sumcheckWith`) and the zero-check with Gruen's rounds
(`Sumcheck.Summand.gruenZeroCheck`) against their verifiers, over the Gruen summand
`G.eqFactored` of the oracle summand `G = oracleSummand K 2`. Each runs with the plain codec and
with `omitCoeff 0`, which leaves out the constant coefficient `c₀` of every round polynomial.

**Over `ZMod 7`**, the checks run the round and the loop directly. Take
`f = 1 + 2x₀ + 3x₁ + x₀x₁` and `τ = (3, 4)`. Since `f` is multilinear, the claim
`∑ y, eq(τ, y) f(y)` is `f(τ) = f(3, 4) = 1 + 6 + 12 + 12 = 31 ≡ 3`. The first round polynomial
is `h(X) = f(X, 4) = 13 + 6X ≡ 6 + 6X`, and Gruen's rule at `τ₀ = 3` reads
`(1 − 3) h(0) + 3 h(1) = −12 + 36 = 24 ≡ 3`. With `omitCoeff 0` the prover sends
`(c₁, c₂) = (6, 0)`, and the verifier recovers `c₀ = 3 − 3 · (6 + 0) = −15 ≡ 6`. With the
challenge `2`, the next claim is `h(2) = 18 ≡ 4`. The second round polynomial is
`f(2, X) = 5 + 5X`, the prover sends `(5, 0)`, and Gruen's rule at `4` recovers
`c₀ = 4 − 4 · 5 = −16 ≡ 5`. The two-round loop with the challenges `2` and `5` ends at the claim
`f(2, 5) = 30 ≡ 2`, the value of the final oracle.

* `decodeTranscript` decodes the compressed transcript `((6, 0), 2, (5, 0), 5)` to the honest
  plain transcript, with constant coefficients `6` and `5`. The second constant needs the second
  round's target `4` and rule at `4`: the first round's target and rule would give `2`. The loop
  with `omitCoeff 0` makes the checks and outputs that the plain loop makes on the decoded
  transcript (`eval_sumcheckWith`).
* On that plain transcript with the false initial target `4`, the log is `[false, true]`
  (`eval_sumcheckWith_checks`), and the final target is still `2`.

* The plain round rejects the false claim `4`: Gruen's rule gives `3`.
* The round with `omitCoeff 0` accepts the false claim `4`, since the codec determines the rule.
  The loop then outputs a final claim that the final oracle does not satisfy.
* `g = x₀ (1 − x₀) + x₁ (x₁ − 1)` vanishes on the cube. The zero-check with Gruen's rounds accepts
  it with `τ = (3, 5)` and the challenges `2` and `5`, and the reduction ends at the claim
  `g(2, 5) = −2 + 20 = 18 ≡ 4`.
* `x₀ x₁` is `1` at `(1, 1)`. The zero-check claim `∑ y, eq(τ, y) x₀x₁(y) = τ₀ τ₁` is `15 ≡ 1` for
  `τ = (3, 5)`, and the zero-check rejects with both codecs: the plain codec at the first round,
  `omitCoeff 0` at the final check. With `τ = (0, 5)`, a root of `τ₀ τ₁`, it accepts the false
  claim: this is the bad event of the draw of `τ`.

**Over `ZMod 2`.** Gruen's rule at `α = 1` reads `h(1) = t`. The standalone recovery check
builds the polynomial `1 + X + X²`, which has `h(1) = 1`. With `omitCoeff 0` the prover sends
`(1, 1)`, and the verifier recovers `c₀ = 1 − 1 · (1 + 1) = 1`. The round and the loop also run
directly, on `f₂ = 1 + x₀ + x₀x₁` with `τ = (1, 1)`: the claim is `f₂(1, 1) = 3 ≡ 1`, the honest
round accepts it with both codecs, the plain round rejects `0`, and the loop with the challenges
`1` and `0` ends at `f₂(1, 0) = 2 ≡ 0`. The zero-check accepts `g` with `τ = (1, 0)`, rejects
`x₀ x₁` with `τ = (1, 1)`, where `τ₀ τ₁ = 1`, and accepts it with `τ = (1, 0)`, where
`τ₀ τ₁ = 0`. There the zero-check runs the round and the loop inside it.

The last checks instantiate completeness and soundness of the zero-check with Gruen's rounds over
`ZMod 7`, with error `2 / 7 + 2 · 2 / 7`, the check of a weighted round with `omitCoeff 0`, which
always passes, and the log of the weighted loop over the Gruen summand.

## Main definitions

* `roundChallenge`, `loopChallenges`, `tauChallenge`, `reductionChallenges`,
  `zeroCheckChallenges`: challenge handlers that answer fixed challenges.
* `runRound`, `runLoop`, `runReduction`, `runZeroCheck`: honest runs of the weighted round, the
  weighted loop, the reduction and the zero-check over `(oracleSummand K 2).eqFactored`.
* `f`, `g`, `corner` over `ZMod 7`, and `f₂`, `g₂`, `corner₂` over `ZMod 2`: the test inputs.

## Main results

* `#guard_msgs` checks of the honest runs, the recovered constant coefficients, the decoded
  transcript and the rejected claims.
* `eval_sumcheckWith_checks_eqFactored`: the log of the weighted loop over the Gruen summand with
  the plain codec, round `i` checking `(1 − τᵢ) gᵢ(0) + τᵢ gᵢ(1)` against its target.
* `example`s instantiating completeness and soundness of the zero-check with `omitCoeff 0`, the
  completeness of a weighted round, and the check that always passes.
-/

namespace Sumcheck.WeightedTest

open scoped ENNReal NNReal
open CPoly Interactive Interaction OracleComp OracleSpec Sumcheck
  Sumcheck.Summand
open Sumcheck.Impl.Representation (Message evaluate)

/-! ### Challenge handlers and runners -/

section Runners

variable {K : Type} [CommRing K] [DecidableEq K] [Nontrivial K]

/-- The challenge handler of one round with the codec `C`, which answers `r`. -/
def roundChallenge (C : Codec K 2) (r : K) (c : ChallengeNode oracleRoles C.roundProtocolSpec) :
    Id (challengeSpec oracleRoles C.roundProtocolSpec c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The challenge handler of the two-round loop with the codec `C`, which answers `r₀` and then
`r₁`. -/
def loopChallenges (C : Codec K 2) (r₀ r₁ : K) :
    QueryImpl (challengeSpec oracleRoles (C.sumcheckProtocolSpec 2)) Id where
  toFun := combineDraw oracleRoles C.roundProtocolSpec _ (roundChallenge C r₀) fun _ =>
    combineDraw oracleRoles C.roundProtocolSpec _ (roundChallenge C r₁) fun _ c => nomatch c.val

/-- The challenge handler of the draw of `τ`, which answers `τ`. -/
def tauChallenge (τ : Fin 2 → K) (c : ChallengeNode oracleRoles (eqPointProtocolSpec K 2)) :
    Id (challengeSpec oracleRoles (eqPointProtocolSpec K 2) c) :=
  match c with
  | ⟨.inl _, _⟩ => pure τ
  | ⟨.inr ⟨_, c⟩, _⟩ => nomatch c

/-- The challenge handler of the zero-check reduction with Gruen's rounds and two variables, which
answers `τ`, then `r₀` and `r₁`. -/
def reductionChallenges (C : Codec K 2) (τ : Fin 2 → K) (r₀ r₁ : K) :
    QueryImpl (challengeSpec oracleRoles (C.gruenZeroCheckReductionProtocolSpec 2)) Id where
  toFun := combineDraw oracleRoles (eqPointProtocolSpec K 2) _ (tauChallenge τ) fun _ =>
    loopChallenges C r₀ r₁

/-- The challenge handler of the zero-check with Gruen's rounds and two variables: that of the
reduction. The final check draws no challenge. -/
def zeroCheckChallenges (C : Codec K 2) (τ : Fin 2 → K) (r₀ r₁ : K) :
    QueryImpl (challengeSpec oracleRoles (C.gruenZeroCheckProtocolSpec 2)) Id where
  toFun := combineDraw oracleRoles (C.gruenZeroCheckReductionProtocolSpec 2) _
    (reductionChallenges C τ r₀ r₁) fun _ c => c.val.elim

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the honest prover of the first weighted round over `(oracleSummand K 2).eqFactored` with
the codec `C` against its verifier, on the claim `t` with the point `τ` about the oracle
polynomial `p`, with challenge `r`. The result is the output claim, or `none` on rejection. -/
def runRound (C : Codec K 2) (t : K) (τ : Fin 2 → K) (p : Input K 2 2) (r : K) :
    Option ((K × (oracleSummand K 2).eqFactored.Stmt 1) ×
      ((oracleSummand K 2).eqFactored.Oracle 1).Data) :=
  (simulateQ (coins + (⟨roundChallenge C r⟩ :
      QueryImpl (challengeSpec oracleRoles C.roundProtocolSpec) Id))
    ((Choreo.oracleReduction ((oracleSummand K 2).eqFactored.roundWith C 1)).runOutcome
      (t, ((), τ)) p ())).2.2

/-- Run the honest prover of the two-round weighted loop over `(oracleSummand K 2).eqFactored`
with the codec `C` against its verifier, on the claim `t` with the point `τ` about `p`, with the
challenges `r₀` and `r₁`. -/
def runLoop (C : Codec K 2) (t : K) (τ : Fin 2 → K) (p : Input K 2 2) (r₀ r₁ : K) :
    Option ((K × (oracleSummand K 2).eqFactored.Stmt 0) ×
      ((oracleSummand K 2).eqFactored.Oracle 0).Data) :=
  (simulateQ (coins + loopChallenges C r₀ r₁)
    ((Choreo.oracleReduction ((oracleSummand K 2).eqFactored.sumcheckWith C 2)).runOutcome
      (t, ((), τ)) p ())).2.2

/-- Run the honest prover of the zero-check reduction with Gruen's rounds and the codec `C` on the
claim that `p` vanishes on the cube, with the point `τ` and the challenges `r₀` and `r₁`. -/
def runReduction (C : Codec K 2) (τ : Fin 2 → K) (r₀ r₁ : K) (p : Input K 2 2) :
    Option ((K × (oracleSummand K 2).eqFactored.Stmt 0) ×
      ((oracleSummand K 2).eqFactored.Oracle 0).Data) :=
  (simulateQ (coins + reductionChallenges C τ r₀ r₁)
    ((Choreo.oracleReduction ((oracleSummand K 2).gruenZeroCheckReduction C 2)).runOutcome
      () p ())).2.2

/-- Run the honest prover of the zero-check with Gruen's rounds and the codec `C` on the claim that
`p` vanishes on the cube, with the point `τ` and the challenges `r₀` and `r₁`. The result is
`true` when the verifier accepts. -/
def runZeroCheck (C : Codec K 2) (τ : Fin 2 → K) (r₀ r₁ : K) (p : Input K 2 2) : Bool :=
  (simulateQ (coins + zeroCheckChallenges C τ r₀ r₁)
    ((Choreo.oracleReduction ((oracleSummand K 2).gruenZeroCheck C
      (FinalEval.oracleSummand 2) 2)).runOutcome () p ())).2.2.isSome

end Runners

/-! ### Over `ZMod 7` -/

section Seven

/-- The test field `ZMod 7`. -/
abbrev F := ZMod 7

/-- `7` is prime, which gives `ZMod 7` its field structure. The instance is local to this
section. -/
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The oracle summand over `F` with degree bound `2`. -/
abbrev G : Summand F 2 := oracleSummand F 2

/-- The final check of `G`: one query to the final oracle. -/
abbrev E : G.FinalEval := FinalEval.oracleSummand 2

/-- The plain codec, which sends every coefficient. -/
abbrev plain : Codec F 2 := .plain

/-- The codec that omits `c₀`. D21's survey reports this wire format for Binius64's MLE-check and
leanVM's eq rounds. -/
abbrev omit0 : Codec F 2 := Codec.omitCoeff 0

/-- `f = 1 + 2x₀ + 3x₁ + x₀x₁`. -/
def f : Input F 2 2 :=
  ⟨1 + CMvPolynomial.C 2 * CMvPolynomial.X 0 + CMvPolynomial.C 3 * CMvPolynomial.X 1 +
    CMvPolynomial.X 0 * CMvPolynomial.X 1, by decide +kernel⟩

/-- `g = x₀ (1 − x₀) + x₁ (x₁ − 1)`, which vanishes on `{0, 1}²` and is not zero. -/
def g : Input F 2 2 :=
  ⟨CMvPolynomial.X 0 * (1 - CMvPolynomial.X 0) + CMvPolynomial.X 1 * (CMvPolynomial.X 1 - 1),
    by decide +kernel⟩

/-- `x₀ x₁`, which is `1` at `(1, 1)` and `0` at the other points of `{0, 1}²`. -/
def corner : Input F 2 2 :=
  ⟨CMvPolynomial.X 0 * CMvPolynomial.X 1, by decide +kernel⟩

-- The claim about `f` with `τ = (3, 4)` is `3`: the weighted sum of `f` over the cube is `f(3, 4)`.
/-- info: true -/
#guard_msgs in
#eval
  (∑ y : Fin 2 → Fin 2, (∏ j, ![1 - (![3, 4] : Fin 2 → F) j, (![3, 4] : Fin 2 → F) j] (y j)) *
    f.val.eval ((![0, 1] : Fin 2 → F) ∘ y)) == 3 && f.val.eval ![3, 4] == 3

-- The honest message of the first round is `h(X) = 6 + 6X`, and it satisfies Gruen's rule at
-- `τ₀ = 3` on the claim `3`.
/-- info: true -/
#guard_msgs in
#eval
  let h := G.eqFactored.honestMessage ((), ![3, 4]) f
  h.val.coeff 0 == 6 && h.val.coeff 1 == 6 && h.val.coeff 2 == 0 &&
    (Rule.gruen (3 : F)).apply h == 3

-- With `omitCoeff 0` the prover sends `(6, 0)`, and the verifier recovers `c₀ = 6` from the claim
-- `3`, the constant coefficient of the honest message.
/-- info: true -/
#guard_msgs in
#eval
  let h := G.eqFactored.honestMessage ((), ![3, 4]) f
  let msg := omit0.encode h
  let h' := omit0.decode (G.eqFactored.rule ((), ![3, 4])) 3 msg
  msg 0 == 6 && msg 1 == 0 && h'.val.coeff 0 == 6 && h'.val.coeff 0 == h.val.coeff 0 &&
    (List.range 3).all fun j => h'.val.coeff j == h.val.coeff j

-- The honest round accepts the claim `3` with both codecs. With the challenge `2`, it outputs the
-- claim `h(2) = 4` with the point `(4)`, and that claim holds for the oracle `f(2, ·)`.
/-- info: true -/
#guard_msgs in
#eval
  [plain, omit0].all fun C =>
    match runRound C 3 ![3, 4] f 2 with
    | some ((t, ((), τ)), o) =>
      t == 4 && τ 0 == 4 &&
        (∑ y : Fin 2, ![1 - τ 0, τ 0] y * o.val.eval ![(![0, 1] : Fin 2 → F) y]) == t
    | none => false

-- The plain round rejects the false claim `4`. The round with `omitCoeff 0` accepts it, since the
-- codec determines Gruen's rule.
/-- info: true -/
#guard_msgs in
#eval (runRound plain 4 ![3, 4] f 2).isNone && (runRound omit0 4 ![3, 4] f 2).isSome

-- The honest loop accepts the claim `3` with both codecs and ends at the claim `f(2, 5) = 2`, the
-- value of the final oracle.
/-- info: true -/
#guard_msgs in
#eval
  [plain, omit0].all fun C =>
    match runLoop C 3 ![3, 4] f 2 5 with
    | some ((t, _), o) => t == 2 && t == f.val.eval ![2, 5] && o.val.eval Fin.elim0 == t
    | none => false

-- On the false claim `4`, the plain loop rejects. The loop with `omitCoeff 0` accepts and ends at
-- a final claim that the final oracle does not satisfy.
/-- info: true -/
#guard_msgs in
#eval
  (runLoop plain 4 ![3, 4] f 2 5).isNone &&
    match runLoop omit0 4 ![3, 4] f 2 5 with
    | some ((t, _), o) => o.val.eval Fin.elim0 != t
    | none => false

-- `g` vanishes on the cube. The zero-check reduction with Gruen's rounds ends at the claim
-- `g(2, 5) = 4` with both codecs, and the zero-check accepts.
/-- info: true -/
#guard_msgs in
#eval
  [plain, omit0].all fun C =>
    runZeroCheck C ![3, 5] 2 5 g &&
      match runReduction C ![3, 5] 2 5 g with
      | some ((t, _), o) => t == 4 && t == g.val.eval ![2, 5] && o.val.eval Fin.elim0 == t
      | none => false

-- `x₀ x₁` does not vanish on the cube. With `τ = (3, 5)` the zero-check rejects with both codecs:
-- the plain reduction rejects at the first round, and the reduction with `omitCoeff 0` accepts
-- but its final claim is false. With `τ = (0, 5)`, a root of `τ₀ τ₁`, the zero-check accepts.
/-- info: true -/
#guard_msgs in
#eval
  !runZeroCheck plain ![3, 5] 2 5 corner && !runZeroCheck omit0 ![3, 5] 2 5 corner &&
    (runReduction plain ![3, 5] 2 5 corner).isNone &&
    (runReduction omit0 ![3, 5] 2 5 corner).isSome &&
    runZeroCheck plain ![0, 5] 2 5 corner && runZeroCheck omit0 ![0, 5] 2 5 corner

/-! #### The transcript decoder and the read-back theorems -/

/-- The compressed transcript of the two-round loop with `omitCoeff 0` on `f` from the claim `3`
with `τ = (3, 4)`: the messages `(6, 0)` and `(5, 0)` and the challenges `2` and `5`. -/
def compressed : OracleTranscript (omit0.sumcheckProtocolSpec 2) :=
  ⟨![6, 0], (2 : F), ![5, 0], (5 : F), ⟨⟩⟩

/-- The plain transcript that `compressed` decodes to. -/
def decoded : OracleTranscript (sumcheckProtocolSpec F 2 2) :=
  G.eqFactored.decodeTranscript omit0 2 (3, ((), ![3, 4])) compressed

-- The decoder recovers the constant coefficients `6` and `5`, the decoded messages are the honest
-- `6 + 6X` and `5 + 5X`, and the challenges stay `2` and `5`.
/-- info: true -/
#guard_msgs in
#eval
  let g₀ := sumcheckMessages F 2 2 decoded 0
  let g₁ := sumcheckMessages F 2 2 decoded 1
  g₀.val.coeff 0 == 6 && g₀.val.coeff 1 == 6 && g₀.val.coeff 2 == 0 &&
    g₁.val.coeff 0 == 5 && g₁.val.coeff 1 == 5 && g₁.val.coeff 2 == 0 &&
    List.ofFn (sumcheckChallenges F 2 2 decoded) == [2, 5]

-- The loop with `omitCoeff 0` on the compressed transcript and the plain loop on the decoded
-- transcript make the same checks and output the same target and statement (`eval_sumcheckWith`).
-- Both accept, and the target is `2`.
/-- info: true -/
#guard_msgs in
#eval
  let a := (G.eqFactored.sumcheckWith omit0 2 Unit (3, ((), ![3, 4]))).eval f compressed
  let b := (G.eqFactored.sumcheckWith .plain 2 Unit (3, ((), ![3, 4]))).eval f decoded
  a.1 == b.1 && a.2.1.1 == b.2.1.1 && a.1.map (·.holds) == [true, true] && a.2.1.1 == 2 &&
    a.2.2.val.eval Fin.elim0 == b.2.2.val.eval Fin.elim0

-- On the decoded transcript with the false initial target `4`, the first check fails and the
-- second passes, and the final target is still `2`, as `eval_sumcheckWith_checks` and
-- `eval_sumcheckWith_target` state.
/-- info: true -/
#guard_msgs in
#eval
  let b := (G.eqFactored.sumcheckWith .plain 2 Unit (4, ((), ![3, 4]))).eval f decoded
  b.1.map (·.holds) == [false, true] && b.2.1.1 == 2 && sumcheckTarget F 2 2 4 decoded == 2

/-! #### Security -/

/-- **Completeness of the zero-check with `omitCoeff 0`** over `G` with two variables. -/
example (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (omit0.gruenZeroCheckProtocolSpec 2))) :
    (Choreo.oracleReduction (G.gruenZeroCheck omit0 E 2)).completenessWithOracle oracle
      {q | q.1 ∈ G.zeroCheckLanguage 2} Set.univ 0 :=
  G.gruenZeroCheck_omitCoeff_zero_completeness E 2 oracle

/-- Naming the uniform sampler keeps the instance term small for the zero-check. -/
local instance : Choreo.HasUniformChallenges (omit0.gruenZeroCheckProtocolSpec 2) :=
  inferInstance

/-- **Soundness of the zero-check with `omitCoeff 0`** over `G` with two variables, with error
`2 / 7 + 2 · 2 / 7`: `2 / 7` for the draw of `τ` and `2 / 7` for each round. -/
example :
    (Choreo.oracleVerifier (G.gruenZeroCheck omit0 E 2)).nonAdaptiveSoundness
      (G.zeroCheckLanguage 2) Set.univ
      ((((2 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) +
        (2 : ℝ≥0∞) * (((2 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)) := by
  exact_mod_cast G.gruenZeroCheck_nonAdaptiveSoundness omit0 E 2

/-- **Completeness of a weighted round of the Gruen summand with `omitCoeff 0`**: the codec is
lawful for the rule of every round (`eqFactored_omitCoeff_zero_lawful`). -/
example (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles omit0.roundProtocolSpec)) :
    (Choreo.oracleReduction (G.eqFactored.roundWith omit0 1)).completenessWithOracle oracle
      (G.eqFactored.relation (W := Unit) ⊤ 2) (G.eqFactored.relation ⊤ 1) 0 :=
  G.eqFactored.roundWith_completeness omit0 1 G.eqFactored_omitCoeff_zero_lawful ⊤
    IsFixInvariant.top oracle

/-- The check of every weighted round of the Gruen summand with `omitCoeff 0` passes on every
transcript, since the codec determines Gruen's rule. -/
example (t r : F) (τ : Fin 2 → F) (o : (G.Oracle 2).Data) (msg : omit0.Msg) :
    ((G.eqFactored.roundWith omit0 1 Unit (t, ((), τ))).eval o ⟨msg, r, ⟨⟩⟩).1 =
      [⟨"sum", true⟩] :=
  G.eqFactored.check_roundWith_of_determines omit0 1 Unit t ((), τ)
    (G.eqFactored_omitCoeff_zero_determines _) o msg r

end Seven

/-- **The constant coefficient that `omitCoeff 0` recovers under Gruen's rule**, at degree bound
`2`: `c₀ = t − α (c₁ + c₂)`. -/
example {R : Type} [CommRing R] [DecidableEq R] (α t : R) (msg : Fin 2 → R) :
    ((Codec.omitCoeff 0 : Codec R 2).decode (Rule.gruen α) t msg).val.coeff 0 =
      t - α * (msg 0 + msg 1) := by
  rw [Codec.omitCoeff_zero_decode_gruen_coeff_zero, Fin.sum_univ_two]

/-- **The log of the weighted loop over the Gruen summand.** With the plain codec, on every
transcript, round `i` checks `(1 − τᵢ) gᵢ(0) + τᵢ gᵢ(1)` against its target, where `τ` is the
point of the input statement. It is `WeightedSummand.eval_sumcheckWith_checks` with the grid and
the weights of `G.eqFactored`. -/
theorem eval_sumcheckWith_checks_eqFactored {R : Type} [CommRing R] [DecidableEq R]
    [Nontrivial R] {degG : ℕ} (G : Summand R degG) (n : ℕ) (W : Type) (t : R) (g : G.Stmt n)
    (τ : Fin n → R) (o : (G.Oracle n).Data)
    (tr : OracleTranscript (sumcheckProtocolSpec R degG n)) :
    ((G.eqFactored.sumcheckWith .plain n W (t, (g, τ))).eval o tr).1 =
      List.ofFn fun i => ⟨"sum", decide
        ((1 - τ i) * evaluate R degG (sumcheckMessages R degG n tr i) 0 +
            τ i * evaluate R degG (sumcheckMessages R degG n tr i) 1 =
          sumcheckRoundTargets R degG n t tr i)⟩ := by
  erw [WeightedSummand.eval_sumcheckWith_checks]
  simp only [eqFactored_weight, eqFactored_grid, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]

/-! ### Over `ZMod 2` -/

section Two

/-- The plain codec over `ZMod 2`. -/
abbrev plain₂ : Codec (ZMod 2) 2 := .plain

/-- The codec over `ZMod 2` that omits `c₀`. -/
abbrev omit0₂ : Codec (ZMod 2) 2 := Codec.omitCoeff 0

/-- `x₀ (1 − x₀) + x₁ (x₁ − 1)` over `ZMod 2`, which vanishes on `{0, 1}²`. -/
def g₂ : Input (ZMod 2) 2 2 :=
  ⟨CMvPolynomial.X 0 * (1 - CMvPolynomial.X 0) + CMvPolynomial.X 1 * (CMvPolynomial.X 1 - 1),
    by decide +kernel⟩

/-- `x₀ x₁` over `ZMod 2`. -/
def corner₂ : Input (ZMod 2) 2 2 :=
  ⟨CMvPolynomial.X 0 * CMvPolynomial.X 1, by decide +kernel⟩

/-- `f₂ = 1 + x₀ + x₀ x₁` over `ZMod 2`. -/
def f₂ : Input (ZMod 2) 2 2 :=
  ⟨1 + CMvPolynomial.X 0 + CMvPolynomial.X 0 * CMvPolynomial.X 1, by decide +kernel⟩

-- With `τ = (1, 1)` the claim is `f₂(1, 1) ≡ 1`. The honest round accepts it with both codecs
-- and the challenge `1`, and outputs the claim `1`. The plain round rejects the false claim `0`,
-- and the round with `omitCoeff 0` accepts it.
/-- info: true -/
#guard_msgs in
#eval
  f₂.val.eval ![1, 1] == 1 &&
    ([plain₂, omit0₂].all fun C =>
      match runRound C 1 ![1, 1] f₂ 1 with
      | some ((t, _), _) => t == 1
      | none => false) &&
    (runRound plain₂ 0 ![1, 1] f₂ 1).isNone && (runRound omit0₂ 0 ![1, 1] f₂ 1).isSome

-- The honest loop with the challenges `1` and `0` accepts with both codecs and ends at the claim
-- `f₂(1, 0) ≡ 0`, the value of the final oracle.
/-- info: true -/
#guard_msgs in
#eval
  [plain₂, omit0₂].all fun C =>
    match runLoop C 1 ![1, 1] f₂ 1 0 with
    | some ((t, _), o) => t == 0 && t == f₂.val.eval ![1, 0] && o.val.eval Fin.elim0 == t
    | none => false

-- Gruen's rule at `α = 1` reads `h(1) = t`. For `h = 1 + X + X²`, the prover sends `(1, 1)` with
-- `omitCoeff 0`, and the verifier recovers `c₀ = 1 − 1 · (1 + 1) = 1` from the claim `1`.
/-- info: true -/
#guard_msgs in
#eval
  let h : Message (ZMod 2) 2 := Message.ofFn ![1, 1, 1]
  let msg := omit0₂.encode h
  let h' := omit0₂.decode (Rule.gruen 1) 1 msg
  (Rule.gruen (1 : ZMod 2)).apply h == 1 && msg 0 == 1 && msg 1 == 1 && h'.val.coeff 0 == 1

-- The zero-check accepts `g₂` with `τ = (1, 0)` and both codecs. It rejects `x₀ x₁` with
-- `τ = (1, 1)`, where `τ₀ τ₁ = 1`, and accepts it with `τ = (1, 0)`, where `τ₀ τ₁ = 0`.
/-- info: true -/
#guard_msgs in
#eval
  [plain₂, omit0₂].all fun C =>
    runZeroCheck C ![1, 0] 1 1 g₂ && !runZeroCheck C ![1, 1] 1 1 corner₂ &&
      runZeroCheck C ![1, 0] 1 1 corner₂

end Two

end Sumcheck.WeightedTest
