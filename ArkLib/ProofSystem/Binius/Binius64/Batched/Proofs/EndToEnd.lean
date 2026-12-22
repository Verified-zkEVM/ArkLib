/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.Correctness
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.FirstFoldHonest
public import ArkLib.ProofSystem.Binius.Binius64.Encoding.BatchTrace
import ArkLib.ProofSystem.Binius.Binius64.Batched.BatchEncoding
import ArkLib.ProofSystem.Binius.Binius64.Encoding.Evaluation

/-!
# Correctness of the executable Binius64 batched opening

The first FRI word fixes the mask, oracle-index, and later lane coordinates in
that order. The remaining FRI challenges evaluate the resulting coefficient table.

## Main statements

* `evalMle_contracted_weighted_eq_witnessTable`
* `verify_prove_eq_evalTable`
* `exists_encode_prove_verify`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Batched

open CompPoly Encoding
open AdditiveFri.Batch (Config oracleWeight)
open RingSwitching.Packing.ProductSumcheck.Computable (evalTable)

/-- Evaluating the contracted, weighted coefficients at the Reed–Solomon suffix
equals evaluating the batched witness at the sumcheck challenges. -/
theorem evalMle_contracted_weighted_eq_witnessTable (config : Config)
    (oracles : Array (RoundOracle Ghash)) (gamma : Option Ghash) (challenges : Array Ghash)
    (hGamma : gamma.toArray.size = config.maxEarly)
    (hSize : challenges.size = sumcheckChallengeCount config)
    (hOracles : oracles.size = config.oracles.size) :
    let friChallenges := gamma.toArray ++ challenges
    let firstChallenges := friChallenges.extract 0 config.firstChallengeCount
    let zeta := firstChallenges.extract config.maxEarly (config.maxEarly + config.logOracleCount)
    let later := laterChallenges config firstChallenges
    let weighted := weightedLiftedMessageBuffer config (fun i => oracleWeight zeta i.val)
      (fun i => foldedMessage gamma (oracles[i.val]'(hOracles.symm ▸ i.isLt)))
    CMlPolynomialEval.evalMle
      (Vector.ofFn (contractLanes config.logDimension weighted later))
      (Vector.ofFn fun i : Fin config.logDimension =>
        friChallenges[config.firstChallengeCount + i.val]?.getD 0) =
      evalTable (witnessTable config oracles gamma) (fun i => challenges[i.val]?.getD 0) := by
  dsimp only
  let zeta := challenges.extract 0 config.logOracleCount
  let later := challenges.extract config.logOracleCount (config.logOracleCount + config.maxLater)
  let rho := challenges.extract config.logOracleCount challenges.size
  let start := config.logOracleCount + config.maxLater
  let rs := challenges.extract start challenges.size
  have hZ : config.logOracleCount ≤ challenges.size := by rw [hSize]; exact Nat.le_add_right _ _
  have hStart : start ≤ challenges.size := by
    simp [start, hSize, sumcheckChallengeCount, xVariableCount]
  have hZeta : zeta.size = config.logOracleCount := by simp [zeta, Array.size_extract_of_le hZ]
  have hRho : rho.size = xVariableCount config := by
    simp [rho, Array.size_extract, hSize, sumcheckChallengeCount]
  have hRs : rs.size = config.logDimension := by
    simp only [rs, Array.size_extract, min_self, start, hSize, sumcheckChallengeCount,
      xVariableCount]; omega
  have hZetaSplit : zeta ++ rho = challenges := by
    simp [zeta, rho, Array.extract_append_extract, Nat.max_eq_right hZ]
  have hRhoSplit : later ++ rs = rho := by
    simp [later, rs, rho, start, Array.extract_append_extract, Nat.max_eq_right hStart]
  have hZetaSlice : (((gamma.toArray ++ challenges).extract 0 config.firstChallengeCount).extract
      config.maxEarly (config.maxEarly + config.logOracleCount)) = zeta := by
    simp [zeta, hGamma, Config.firstChallengeCount]
  have hLaterSlice : laterChallenges config
      ((gamma.toArray ++ challenges).extract 0 config.firstChallengeCount) = later := by
    simp only [laterChallenges, Array.extract_extract, Nat.zero_add, min_self,
      Array.extract_append, hGamma, Config.firstChallengeCount]
    have hStartEarly : gamma.toArray.size ≤ config.maxEarly + config.logOracleCount := by
      rw [hGamma]; exact Nat.le_add_right _ _
    have hStop : config.maxEarly + config.logOracleCount + config.maxLater - config.maxEarly =
        config.logOracleCount + config.maxLater := by omega
    simp [later, Array.extract_empty_of_size_le_start hStartEarly, hStop]
  have hSuffix : (Vector.ofFn fun i : Fin config.logDimension =>
      (gamma.toArray ++ challenges)[config.firstChallengeCount + i.val]?.getD 0) =
        (⟨rs, hRs⟩ : Vector Ghash config.logDimension) := by
    apply Vector.ext
    intro i hi
    have hIdx : config.firstChallengeCount + i < (gamma.toArray ++ challenges).size := by
      simp only [Config.firstChallengeCount, hGamma, Array.size_append, hSize,
        sumcheckChallengeCount, xVariableCount]; omega
    have hPrefix : gamma.toArray.size ≤ config.firstChallengeCount + i := by
      simp only [hGamma, Config.firstChallengeCount]; omega
    rw [Vector.getElem_ofFn hi,
      getElem?_pos (gamma.toArray ++ challenges) (config.firstChallengeCount + i) hIdx,
      Option.getD_some,
      Array.getElem_append_right hPrefix, Vector.getElem_mk, Array.getElem_extract]
    congr 1
    simp only [Config.firstChallengeCount, hGamma, start]; omega
  rw [hZetaSlice, hLaterSlice, hSuffix, evalMle_contractLanes_eq_evalMle _ _ _ ⟨rho, hRho⟩]
  · rw [evalMle_weighted_lifted_eq_witnessTable _ _ _ _ _ hZeta hRho hOracles, hZetaSplit]
    simp only [Array.getD_eq_getD_getElem?]
  · simpa using congrArg Array.toList hRhoSplit.symm

/-- For an honestly encoded batch, the executable opening accepts for every prescribed
challenge tuple and every in-domain query tuple, returning the combined witness evaluation. -/
theorem verify_prove_eq_evalTable (config : Config) (oracles : Array (RoundOracle Ghash))
    (codewords : Array (Array Ghash)) (gamma : Option Ghash) (challenges : Array Ghash)
    (queries : Array Nat) (hDomain : config.toFri.logLength < 128)
    (hEncode : encode config oracles = some codewords)
    (hChallenges : challengesMatch config gamma challenges = true)
    (hQueryCount : queries.size = config.queryCount)
    (hQueries : ∀ q ∈ queries, q < 2 ^ config.toFri.logLength) :
    ∃ proof, prove config gaoMateerTwiddle oracles codewords gamma challenges = some proof ∧
      verify config gaoMateerTwiddle (honestClaim oracles)
        (evaluateMultiplier config (oracles.map (·.transparent)))
        codewords gamma challenges proof queries =
        some (evalTable (witnessTable config oracles gamma)
          (fun i => challenges[i.val]?.getD 0)) := by
  obtain ⟨hProfile, hInputs⟩ := encode_conditions config oracles hEncode
  have hValid : config.isValid = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hProfile).1).1
  let friChallenges := gamma.toArray ++ challenges
  have hGamma := gamma_size_eq_maxEarly config hProfile gamma challenges hChallenges
  have hSize : challenges.size = sumcheckChallengeCount config :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp hChallenges).2
  have hCount : friChallenges.size = config.toFri.challengeCount := by
    change (gamma.toArray ++ challenges).size = _
    rw [Array.size_append, hGamma, hSize, fri_challengeCount]
  obtain ⟨folds, hProve⟩ :=
    AdditiveFri.Batch.exists_prove config gaoMateerTwiddle codewords friChallenges hValid
      (encode_inputSizesMatch config oracles hEncode) hCount
  obtain ⟨_, first, hFirst, _⟩ := AdditiveFri.Batch.firstWord_of_prove config gaoMateerTwiddle
    codewords friChallenges folds hProve
  have hEncoded (i : Fin (2 ^ config.toFri.logLength)) :=
    getD_firstWord_eq_encodeLane_of_encode config hDomain hProfile oracles hInputs gamma
      challenges hChallenges hEncode hFirst i
  have hEvaluate := verify_batch_eq_evalMle_of_encoded_firstWord config codewords friChallenges
    first folds queries hDomain _ hFirst hEncoded hQueryCount hQueries hProve
  rw [evalMle_contracted_weighted_eq_witnessTable config oracles gamma challenges hGamma hSize
    (inputsMatch_shapes config oracles hInputs).1] at hEvaluate
  exact prove_verify_of_batch_fri_evaluation config gaoMateerTwiddle oracles codewords gamma
    challenges folds queries hProfile hInputs hChallenges hProve hEvaluate

/-- The complete encode, prove, and verify pipeline succeeds for every valid opening input. -/
theorem exists_encode_prove_verify (config : Config) (oracles : Array (RoundOracle Ghash))
    (gamma : Option Ghash) (challenges : Array Ghash) (queries : Array Nat)
    (hProfile : hasOpeningProfile config = true) (hInputs : inputsMatch config oracles = true)
    (hDomain : config.toFri.logLength < 128)
    (hNonempty : ∀ i : Fin config.oracles.size,
      0 < config.logDimension - config.oracles[i].logLift + config.logInvRate)
    (hChallenges : challengesMatch config gamma challenges = true)
    (hQueryCount : queries.size = config.queryCount)
    (hQueries : ∀ q ∈ queries, q < 2 ^ config.toFri.logLength) :
    ∃ codewords proof, encode config oracles = some codewords ∧
      prove config gaoMateerTwiddle oracles codewords gamma challenges = some proof ∧
      verify config gaoMateerTwiddle (honestClaim oracles)
        (evaluateMultiplier config (oracles.map (·.transparent)))
        codewords gamma challenges proof queries =
        some (evalTable (witnessTable config oracles gamma)
          (fun i => challenges[i.val]?.getD 0)) := by
  obtain ⟨codewords, hEncode⟩ := exists_encode config oracles hProfile hInputs hDomain hNonempty
  obtain ⟨proof, hProve, hVerify⟩ := verify_prove_eq_evalTable config oracles codewords gamma
    challenges queries hDomain hEncode hChallenges hQueryCount hQueries
  exact ⟨codewords, proof, hEncode, hProve, hVerify⟩

end Binius.Binius64.Batched
