/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.Batch
import ArkLibTest.ProofSystem.Sumcheck.Checked

/-!
# Batched Sum-check over `ZMod 17`

These checks run the honest prover of `Sumcheck.Summand.batchedSumcheck` against its verifier over
`ZMod 17` and the Boolean domain `{0, 1}`. The family has two members, both plain Sum-check with
degree bound `1` (`oracleSummand F 1`), with the oracle polynomials of
`ArkLibTest/ProofSystem/Sumcheck/FinalEval.lean`:

* member `0` holds `f = 1 + 2x₀ + 3x₁ + x₀x₁`, with values `1, 3, 4, 7` on the cube and sum `15`;
* member `1` holds `h = 2 + x₀ + 4x₁`, with values `2, 3, 6, 7` on the cube and sum `18 = 1`.

The weights are the powers `(1, σ)` of one seed (`powerBatchGenerator F 2`), and the loop's
challenges are `2` and `7`.

* With the seed `3`, the true family `(15, 1)` is combined into the claim `15 + 3 · 1 = 1` about
  `f + 3h`. The run accepts, and its final claim has the target `f(2, 7) + 3 h(2, 7) = 6 + 3 · 15 =
  0`, the weights `(1, 3)` and the final oracles `6` and `15`.
* The run accepts the true family at every seed.
* The false family `(15, 2)` has the error vector `(0, 1)`. The combined target `15 + 2σ` is the
  true combined value `15 + σ` only at the seed `0`, and the run accepts the false family exactly
  there: the error `(2 - 1) / 17` of the powers generator is attained.
-/

namespace Sumcheck.BatchTest

open scoped ENNReal NNReal
open CPoly Interactive Interaction OracleComp OracleSpec CoreDefinitions Sumcheck
  Sumcheck.Summand Sumcheck.FinalEvalTest Sumcheck.CheckedTest

/-- The two members, both plain Sum-check with degree bound `1`. -/
abbrev members : Fin 2 → Summand F 1 := fun _ => S

/-- The oracle data of the members: `f` for member `0` and `h` for member `1`. -/
def data : Fin 2 → Input F 1 2 := ![f, h]

/-- The challenge handler of `combineClaims`, which answers the seed `σ`. -/
def seedChallenge (σ : F)
    (c : ChallengeNode oracleRoles (Batching.combineClaimsProtocolSpec F)) :
    Id (challengeSpec oracleRoles (Batching.combineClaimsProtocolSpec F) c) :=
  match c with
  | ⟨.inl _, _⟩ => pure σ
  | ⟨.inr ⟨_, c⟩, _⟩ => nomatch c

/-- The challenge handler of the batched block, which answers the seed `σ`, then `2` and `7` in
the loop. -/
def batchChallenges (σ : F) :
    QueryImpl (challengeSpec oracleRoles (batchedSumcheckProtocolSpec F 1 F 2)) Id where
  toFun := combineDraw oracleRoles (Batching.combineClaimsProtocolSpec F) _ (seedChallenge σ)
    fun _ => loopChallenges 1 2 7

/-- Run the honest prover of the batched block with the powers generator against its verifier, on
the claims with targets `targets` about `f` and `h`, with the seed `σ`. The result is the final
claim, or `none` on rejection. -/
def runBatched (σ : F) (targets : Fin 2 → F) :=
  (simulateQ (coins + batchChallenges σ)
    ((Choreo.oracleReduction
      (batchedSumcheck members D (powerBatchGenerator F 2) 2)).runOutcome
      (fun i => (targets i, ())) data ())).2.2

/-- The `17` field elements. -/
def elements : List F := (List.finRange 17).map fun a => (a.val : F)

/-! ### Grid sums -/

-- The true values of the two member claims are the sums `15` and `1` of `f` and `h` on the cube.
/-- info: (15, 1) -/
#guard_msgs in
#eval (gridSum members D 2 0 () data, gridSum members D 2 1 () data)

/-! ### The honest run -/

-- With the seed `3`, the run accepts the true family. The final claim has the target
-- `f(2, 7) + 3 h(2, 7) = 0`, the weights `(1, 3)`, and the final oracles hold `f(2, 7) = 6` and
-- `h(2, 7) = 15`.
/-- info: true -/
#guard_msgs in
#eval
  match runBatched 3 ![15, 1] with
  | some ((t, (a, _)), o) =>
    t == 0 && a 0 == 1 && a 1 == 3 &&
      (o 0).val.eval Fin.elim0 == 6 && (o 1).val.eval Fin.elim0 == 15 &&
      t == a 0 * f.val.eval ![2, 7] + a 1 * h.val.eval ![2, 7]
  | none => false

-- The run accepts the true family at all `17` seeds.
/-- info: true -/
#guard_msgs in
#eval elements.all fun σ => (runBatched σ ![15, 1]).isSome

-- The run rejects the false family `(15, 2)` at every seed but `0`, whose weights `(1, 0)` hide
-- the false claim about `h`.
/-- info: [0] -/
#guard_msgs in
#eval elements.filter fun σ => (runBatched σ ![15, 2]).isSome

/-! ### Security -/

/-- Perfect completeness of the batched block on the family of `f` and `h`. -/
example (oracle : StatefulOracle unifSpec
    (challengeSpec oracleRoles (batchedSumcheckProtocolSpec F 1 F 2))) :
    (Choreo.oracleReduction
      (batchedSumcheck members D (powerBatchGenerator F 2) 2)).completenessWithOracle
      oracle {q | q.1 ∈ Batching.claimsLanguage (gridSum members D 2)}
      {q | q.1 ∈ (sumOf members).language D 0} 0 :=
  batchedSumcheck_completeness members D _ 2 oracle

/-- The uniform sampler covers the batching seed and both rounds of the loop. -/
local instance : Choreo.HasUniformChallenges (batchedSumcheckProtocolSpec F 1 F 2) :=
  inferInstance

/-- Soundness of the batched block with the powers generator: the zero-evasion error
`(2 - 1) / 17` of the powers at the seed, capped at one, and `1 / 17` at each of the two rounds. -/
example :
    (Choreo.oracleVerifier
      (batchedSumcheck members D (powerBatchGenerator F 2) 2)).nonAdaptiveSoundness
      (Batching.claimsLanguage (gridSum members D 2)) ((sumOf members).language D 0)
      (ENNReal.ofReal (cappedError ((2 - 1 : ℕ) / Fintype.card F : ℝ≥0)) +
        (2 : ℝ≥0∞) * (((1 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)) := by
  exact_mod_cast batchedSumcheck_nonAdaptiveSoundness members D _ 2
    (isZeroEvadingGenerator_powerBatchGenerator 2).prob_le

-- The theorems of the block rest on the standard axioms only.
run_cmd do
  for decl in [``Sumcheck.Summand.combinedLanguage_gridSum,
      ``Sumcheck.Summand.batchedSumcheck_perfectlyComplete,
      ``Sumcheck.Summand.batchedSumcheck_rbrSoundness,
      ``Sumcheck.Summand.batchedSumcheck_nonAdaptiveSoundness,
      ``Sumcheck.Summand.batchedSumcheck_rbrKnowledgeSoundness,
      ``Sumcheck.Summand.eval_sumOf_fixStmts_fixOracles] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end Sumcheck.BatchTest
