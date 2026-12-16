/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.CodecSubsetLoop
import Mathlib.Algebra.Field.ZMod

/-!
# Sum-check rounds with challenges from a subset

These checks exercise `Sumcheck.Summand.roundWithSubset` and
`Sumcheck.Summand.sumcheckWithSubset` over `ZMod 7`, with challenges from the
three-element subset `{1, 2, 4}`, the nonzero squares of `ZMod 7`. The challenge type is `Fin 3`,
and the injection `ι` sends `0, 1, 2` to `1, 2, 4`. The summand is the polynomial
`f = 1 + 2x₀ + 3x₁ + x₀x₁` of `ArkLibTest/ProofSystem/Sumcheck/Summand.lean`, with sum `1` over
`{0, 1}²`.

## Main definitions

* `F`, `ι`, `S`, `C` and `f`: the field, the subset, the summand, the plain codec and the
  polynomial.
* `runRound` and `runLoop`: runs of the honest prover against the verifier with the plain codec.
* `C₁`, `compressedTranscript` and `decodedTranscript`: a transcript of the two-round loop with
  `omitCoeff 1`, and the transcript of the plain loop that it reads back as.
* `inImage`: the invariant that every recorded challenge lies in the image of `ι`.

## Main results

* **The round.** The round polynomial is `5 + 5X`. At the challenge `0 : Fin 3` the verifier uses
  `ι 0 = 1` and outputs the claim `h(1) = 10 = 3` about `f(1, ·)`. On the false claim `2` the sum
  check fails and the verifier rejects.
* **The loop.** The two-round loop at the challenges `1` and `2` of `Fin 3` uses the points `2`
  and `4`, accepts, and outputs the final claim `f(2, 4) = 25 = 4`. On the false claim `2` it
  rejects.
* **Read-back with a compressed codec.** The transcript of the loop with `omitCoeff 1` that sends
  the constants `5` and `3` at the challenges `0` and `2` reads back as the plain transcript with
  the points `1` and `4` and the targets `3` and `5`
  (`Summand.eval_sumcheckWithSubset_eq_sumcheck`). The second message decodes against the target
  `3` that the first round passes on: against the initial target `1` it would give `4` instead
  of `5`.
* **Completeness with a subset invariant.** `inImage` is kept by fixing a variable at the points
  of the image of `ι` (`inImage_isFixInvariantOn`) and not at all points of `F`
  (`not_inImage_isFixInvariant`). The loop over `S.recordChallenges` is complete for it.
* **The error.** With `Ch = Fin 3` the soundness error of the loop is `n * 1 / 3`. At `Ch = R`
  and the identity the subset theorems state PR 1's: the error function is
  `C.sumcheckRbrError n` by definition, and `sumcheckWithSubset_nonAdaptiveSoundness` proves the
  statement of `sumcheckWith_nonAdaptiveSoundness`.
-/

namespace Sumcheck.ChallengeTest

open scoped ENNReal NNReal
open CPoly Interactive Interaction OracleComp OracleSpec Sumcheck
  Sumcheck.Summand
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
def roundChallenge (c : Fin 3) (q : ChallengeNode oracleRoles (C.subsetRoundProtocolSpec (Fin 3))) :
    Id (challengeSpec oracleRoles (C.subsetRoundProtocolSpec (Fin 3)) q) :=
  match q with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure c
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The challenge handler of the two-round loop with challenges in `Fin 3`, which answers `c₀`
and then `c₁`. -/
def loopChallenges (c₀ c₁ : Fin 3) :
    QueryImpl (challengeSpec oracleRoles (C.subsetSumcheckProtocolSpec (Fin 3) 2)) Id where
  toFun := combineDraw oracleRoles (C.subsetRoundProtocolSpec (Fin 3)) _ (roundChallenge c₀)
    fun _ =>
    combineDraw oracleRoles (C.subsetRoundProtocolSpec (Fin 3)) _ (roundChallenge c₁)
      fun _ c => nomatch c.val

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the honest prover of one round with challenges in `Fin 3` against its verifier on the
claim `t` about `f`, with challenge `c`. -/
def runRound (t : F) (c : Fin 3) :=
  simulateQ (coins + (⟨roundChallenge c⟩ :
      QueryImpl (challengeSpec oracleRoles (C.subsetRoundProtocolSpec (Fin 3))) Id))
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

/-! ### Read-back with a compressed codec -/

/-- The codec that omits `c₁`: with `deg = 1`, the prover sends `c₀` only. -/
abbrev C₁ : Codec F 1 := Codec.omitCoeff 1

/-- A transcript of the two-round loop with `omitCoeff 1` and challenges in `Fin 3`: the
constant `5`, the challenge `0`, the constant `3` and the challenge `2`. -/
def compressedTranscript : OracleTranscript (C₁.subsetSumcheckProtocolSpec (Fin 3) 2) :=
  ⟨![5], (0 : Fin 3), ![3], (2 : Fin 3), ⟨⟩⟩

/-- The transcript of the plain loop that `compressedTranscript` reads back as from the target
`1`: every challenge `c` becomes `ι c`, and every message decodes against the target of its
round. -/
def decodedTranscript : OracleTranscript (sumcheckProtocolSpec F 1 2) :=
  C₁.decodeTranscript D 2 1 (C₁.embedChallenges ι 2 compressedTranscript)

-- The first message decodes against `1` to `5 + 5X`, whose value at `ι 0 = 1` is the target `3`.
-- The second decodes against `3` to `3 + 4X`, whose value at `ι 2 = 4` is `5`. Both decoded
-- polynomials sum to their targets over `{0, 1}`.
/-- info: true -/
#guard_msgs in
#eval
  match decodedTranscript with
  | ⟨g₀, r₀, g₁, r₁, _⟩ =>
    let r₀ : F := r₀
    let r₁ : F := r₁
    r₀ == 1 && r₁ == 4 && evaluate F 1 g₀ 0 + evaluate F 1 g₀ 1 == 1 &&
      evaluate F 1 g₀ r₀ == 3 && evaluate F 1 g₁ 0 + evaluate F 1 g₁ 1 == 3 &&
      evaluate F 1 g₁ r₁ == 5

-- Decoding the second message against the initial target `1` instead would give `3 + 2X`, whose
-- value at `4` is `4`, not `5`.
/-- info: true -/
#guard_msgs in
#eval evaluate F 1 (C₁.decode (Rule.grid D) 1 ![3]) 4 == 4

/-- **The loop with `omitCoeff 1` and challenges from `ι` reads back as the plain loop** on
`decodedTranscript`. -/
example (o : (S.Oracle 2).Data) :
    (S.sumcheckWithSubset D C₁ ι 2 Unit (1, ())).eval o compressedTranscript =
      (S.sumcheck D 2 Unit (1, ())).eval o decodedTranscript :=
  S.eval_sumcheckWithSubset_eq_sumcheck D C₁ ι 2 Unit (1, ()) o compressedTranscript

/-! ### Completeness with an invariant on the image of `ι` -/

/-- The invariant that every challenge recorded in the statement of `S.recordChallenges` lies in
the image of `ι`. -/
def inImage (k : ℕ) (x : S.recordChallenges.Stmt k) (_ : (S.recordChallenges.Oracle k).Data)
    (_ : Unit) : Prop :=
  ∀ r ∈ x.2, r ∈ Set.range ι

/-- Fixing a variable at a point of the image of `ι` keeps `inImage`. -/
theorem inImage_isFixInvariantOn : S.recordChallenges.IsFixInvariantOn ι inImage := by
  intro k c x o w h r hr
  simp only [recordChallenges, List.mem_append, List.mem_singleton] at hr
  rcases hr with hr | rfl
  · exact h r hr
  · exact ⟨c, rfl⟩

/-- Fixing a variable at the point `0`, outside the image of `ι`, breaks `inImage`. -/
theorem not_inImage_isFixInvariant : ¬ S.recordChallenges.IsFixInvariant inImage := by
  intro h
  have h0 : ∀ c : Fin 3, ι c ≠ 0 := by decide
  obtain ⟨c, hc⟩ := h (k := 1) 0 ((), []) f () (by simp [inImage]) 0
    (by simp [recordChallenges])
  exact h0 c hc

/-- **Completeness of the loop over `S.recordChallenges` with the invariant `inImage`**, which
fixing a variable keeps only at the points of the image of `ι`. -/
example (n : ℕ) (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (C.subsetSumcheckProtocolSpec (Fin 3) n))) :
    (Choreo.oracleReduction (S.recordChallenges.sumcheckWithSubset D C ι n)).completeness oracle
      (S.recordChallenges.relation D inImage n) (S.recordChallenges.relation D inImage 0) 0 :=
  S.recordChallenges.sumcheckWithSubset_completeness D C ι (Codec.plain_lawful _) n inImage
    inImage_isFixInvariantOn oracle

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
      (challengeSpec oracleRoles (C.subsetSumcheckProtocolSpec (Fin 3) n))) :
    (Choreo.oracleReduction (S.sumcheckWithSubset D C ι n)).completeness oracle
      (S.relation D (W := Unit) ⊤ n) (S.relation D ⊤ 0) 0 :=
  S.sumcheckWithSubset_completeness D C ι (Codec.plain_lawful _) n ⊤
    (IsFixInvariant.top.isFixInvariantOn ι) oracle

/-- **Soundness of the loop with challenges from `ι`**, with error `n * 1 / 3`. -/
example (n : ℕ) :
    (Choreo.oracleVerifier (S.sumcheckWithSubset D C ι n)).nonAdaptiveSoundness
      (.ofStateless ⟨Choreo.uniformDraw (C.subsetSumcheckProtocolSpec (Fin 3) n)⟩) (S.language D n)
      (S.language D 0) ((n : ℝ≥0∞) * (((1 : ℝ≥0) / 3 : ℝ≥0) : ℝ≥0∞)) := by
  simpa only [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat] using
    S.sumcheckWithSubset_nonAdaptiveSoundness D C ι n

/-- **At `Ch = R` the error function is PR 1's**, by definition. -/
example (n : ℕ) : C.subsetSumcheckRbrError F n = C.sumcheckRbrError n :=
  Codec.subsetSumcheckRbrError_self C n

/-- **At `Ch = R` and the identity, the subset soundness theorem proves PR 1's**: the statement of
`sumcheckWith_nonAdaptiveSoundness`, with error `n * deg / |R|`. -/
example (n : ℕ) :
    (Choreo.oracleVerifier (S.sumcheckWith D C n)).nonAdaptiveSoundness
      (.ofStateless ⟨Choreo.uniformDraw (C.sumcheckProtocolSpec n)⟩) (S.language D n)
      (S.language D 0) ((n : ℝ≥0∞) * ((((1 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)) :=
  S.sumcheckWithSubset_nonAdaptiveSoundness D C (Function.Embedding.refl F) n

end Sumcheck.ChallengeTest
