/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.Relative.CodecSubsetLoop
import Mathlib.Algebra.Field.ZMod

/-!
# Sum-check rounds with challenges from a subset

These checks exercise `Sumcheck.Relative.Summand.roundWithSubset` and
`Sumcheck.Relative.Summand.sumcheckWithSubset` over `ZMod 7`, with challenges from the
three-element subset `{1, 2, 4}`, the nonzero squares of `ZMod 7`. The challenge type is `Fin 3`,
and the injection `ι` sends `0, 1, 2` to `1, 2, 4`.

* **The round.** The honest prover of one round with the plain codec runs against its verifier on
  the polynomial `f = 1 + 2x₀ + 3x₁ + x₀x₁` of `ArkLibTest/ProofSystem/Sumcheck/Relative.lean`,
  with sum `1` over `{0, 1}²`. The round polynomial is `5 + 5X`. At the challenge `0 : Fin 3` the
  verifier uses `ι 0 = 1` and outputs the claim `h(1) = 10 = 3` about `f(1, ·)`. On the false claim
  `2` the sum check fails and the verifier rejects.
* **The loop.** The two-round loop at the challenges `1` and `2` of `Fin 3` uses the points `2`
  and `4`, accepts, and outputs the final claim `f(2, 4) = 25 = 4`.
* **The error.** With `Ch = Fin 3` the soundness error of the loop is `n * 1 / 3`. At `Ch = R`
  and the identity the subset theorems state PR 1's: the error function is
  `C.sumcheckRbrError n` by definition, and `sumcheckWithSubset_soundness` proves the statement of
  `sumcheckWith_soundness`.

## Main definitions

* `F`, `ι`, `S`, `C` and `f`: the field, the subset, the summand, the codec and the polynomial.
* `runRound` and `runLoop`: runs of the honest prover against the verifier.
-/

namespace Sumcheck.RelativeChallengeTest

open scoped ENNReal NNReal
open CPoly Interactive Interaction OracleComp OracleSpec Sumcheck.Relative
  Sumcheck.Relative.Summand
open Sumcheck.Impl.Representation (Message evaluate)

/-- The test field `ZMod 7`. -/
abbrev F := ZMod 7

/-- `7` is prime, which gives `ZMod 7` its field structure. -/
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The challenge subset `{1, 2, 4}` of `ZMod 7`, the nonzero squares, indexed by `Fin 3`. -/
def ι : Fin 3 ↪ F := ⟨![1, 2, 4], by decide⟩

-- The injection lists the nonzero squares of `ZMod 7`.
/-- info: true -/
#guard_msgs in
#eval (List.finRange 3).map ι == [1, 2, 4] &&
  (List.finRange 3).all fun c => (List.finRange 7).any fun y => ((y : F) ^ 2 == ι c)

/-- The Boolean grid `{0, 1}`. -/
def D : Fin 2 → F := ![0, 1]

/-- Plain Sum-check over `F` with degree bound `1`: the oracle holds the summand. -/
abbrev S : Summand F 1 := oracleSummand F 1

/-- The plain codec: the prover sends the round polynomial's coefficients. -/
abbrev C : Codec F 1 := Codec.plain

/-- The polynomial `1 + 2x₀ + 3x₁ + x₀x₁`, with sum `1` over `{0, 1}²`. -/
def f : Input F 1 2 :=
  ⟨1 + CMvPolynomial.C 2 * CMvPolynomial.X 0 + CMvPolynomial.C 3 * CMvPolynomial.X 1 +
    CMvPolynomial.X 0 * CMvPolynomial.X 1, by decide +kernel⟩

/-! ### Runs of the round and the loop -/

/-- The challenge handler of one round with challenges in `Fin 3`, which answers `c`. -/
def roundChallenge (c : Fin 3) (q : ChallengeNode oracleRoles (C.subsetRoundProtocol (Fin 3))) :
    Id (challengeSpec oracleRoles (C.subsetRoundProtocol (Fin 3)) q) :=
  match q with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure c
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The challenge handler of the two-round loop with challenges in `Fin 3`, which answers `c₀`
and then `c₁`. -/
def loopChallenges (c₀ c₁ : Fin 3) :
    QueryImpl (challengeSpec oracleRoles (C.subsetSumcheckProtocol (Fin 3) 2)) Id where
  toFun := combineDraw oracleRoles (C.subsetRoundProtocol (Fin 3)) _ (roundChallenge c₀) fun _ =>
    combineDraw oracleRoles (C.subsetRoundProtocol (Fin 3)) _ (roundChallenge c₁)
      fun _ c => nomatch c.val

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the honest prover of one round with challenges in `Fin 3` against its verifier on the
claim `t` about `f`, with challenge `c`. -/
def runRound (t : F) (c : Fin 3) :=
  simulateQ (coins + (⟨roundChallenge c⟩ :
      QueryImpl (challengeSpec oracleRoles (C.subsetRoundProtocol (Fin 3))) Id))
    ((Choreo.oracleReduction (S.roundWithSubset D C ι 1)).runOutcome (t, ()) f ())

/-- Run the honest prover of the two-round loop with challenges in `Fin 3` against its verifier
on the claim `t` about `f`, with challenges `c₀` and `c₁`. -/
def runLoop (t : F) (c₀ c₁ : Fin 3) :=
  simulateQ (coins + loopChallenges c₀ c₁)
    ((Choreo.oracleReduction (S.sumcheckWithSubset D C ι 2)).runOutcome (t, ()) f ())

-- The honest round polynomial is `5 + 5X`. At the challenge `0` the verifier uses `ι 0 = 1`,
-- accepts, and outputs the claim `3` about `f(1, ·)`, whose sum over `{0, 1}` is `3`.
/-- info: true -/
#guard_msgs in
#eval
  match (runRound 1 0).2.2 with
  | some ((claim, ()), next) =>
    claim == 3 && (∑ y : Fin 2, next.val.eval ![D y]) == claim
  | none => false

-- On the false claim `2` the sum check fails, and the verifier rejects.
/-- info: true -/
#guard_msgs in
#eval (runRound 2 0).2.2.isNone

-- The loop at the challenges `1` and `2` uses the points `2` and `4`. It accepts, and the final
-- claim is `f(2, 4) = 4`, the value of the final oracle.
/-- info: true -/
#guard_msgs in
#eval
  match (runLoop 1 1 2).2.2 with
  | some ((claim, ()), final) =>
    claim == 4 && claim == f.val.eval ![2, 4] && final.val.eval Fin.elim0 == claim
  | none => false

-- On the false claim `2` the first check fails, and the loop rejects.
/-- info: true -/
#guard_msgs in
#eval (runLoop 2 1 2).2.2.isNone

/-! ### Read-back and security statements -/

/-- The round with challenges from `ι` checks and outputs what the plain round does at the
point `ι c`. -/
example (t : F) (o : (S.Oracle 2).Data) (msg : C.Msg) (c : Fin 3) :
    (S.roundWithSubset D C ι 1 Unit (t, ())).eval o ⟨msg, c, ⟨⟩⟩ =
      (S.round D 1 Unit (t, ())).eval o ⟨msg, ι c, ⟨⟩⟩ :=
  S.eval_roundWithSubset D C ι 1 Unit t () o msg c

/-- **Completeness of the loop with challenges from `ι`**: the plain codec is lawful for every
rule. -/
example (n : ℕ) (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (C.subsetSumcheckProtocol (Fin 3) n))) :
    (Choreo.oracleReduction (S.sumcheckWithSubset D C ι n)).completeness oracle
      (S.relation D (W := Unit) ⊤ n) (S.relation D ⊤ 0) 0 :=
  S.sumcheckWithSubset_completeness D C ι (Codec.plain_lawful _) n ⊤ IsFixInvariant.top oracle

/-- **Soundness of the loop with challenges from `ι`**, with error `n * 1 / 3`. -/
example (n : ℕ) :
    (Choreo.oracleVerifier (S.sumcheckWithSubset D C ι n)).soundness
      (.ofStateless ⟨Choreo.uniformDraw (C.subsetSumcheckProtocol (Fin 3) n)⟩) (S.language D n)
      (S.language D 0) ((n : ℝ≥0∞) * (((1 : ℝ≥0) / 3 : ℝ≥0) : ℝ≥0∞)) := by
  simpa only [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat] using
    S.sumcheckWithSubset_soundness D C ι n

/-- **At `Ch = R` the error function is PR 1's**, by definition. -/
example (n : ℕ) : C.subsetSumcheckRbrError F n = C.sumcheckRbrError n :=
  Codec.subsetSumcheckRbrError_self C n

/-- **At `Ch = R` and the identity, the subset soundness theorem proves PR 1's**: the statement of
`sumcheckWith_soundness`, with error `n * deg / |R|`. -/
example (n : ℕ) :
    (Choreo.oracleVerifier (S.sumcheckWith D C n)).soundness
      (.ofStateless ⟨Choreo.uniformDraw (C.sumcheckProtocol n)⟩) (S.language D n)
      (S.language D 0) ((n : ℝ≥0∞) * ((((1 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)) :=
  S.sumcheckWithSubset_soundness D C (Function.Embedding.refl F) n

end Sumcheck.RelativeChallengeTest
