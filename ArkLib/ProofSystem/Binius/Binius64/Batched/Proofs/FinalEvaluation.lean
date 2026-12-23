/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.EndToEnd
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.VirtualLaneSoundness
public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri.DecodedTrace
import ArkLib.ProofSystem.Binius.Binius64.Batched.BatchEncoding

/-!
# Terminal evaluation of a compliant batched opening

A compatible decoding of the first folded word agrees with the contraction of the witness
encoding. Compliance then propagates this decoding to the exact terminal word.

## Main statements

* `terminal_repetition_eq_evalTable_of_compliant`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Batched

open CompPoly AdditiveNTT BinaryBasefold Encoding AdditiveFri
open AdditiveFri.Batch (inputSizesMatch virtualColumns virtualInterleavedWord)
open RingSwitching.Packing.ProductSumcheck.Computable (evalTable)
open scoped Binius.Binius64

local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
local instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
local instance : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
  ⟨linearIndependent_gaoMateerBasis⟩
local instance : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩

/-- The terminal decision on a compliant batched trace returns the evaluation of the
weighted witness, provided the first decoded word is compatible with the contracted input. -/
theorem terminal_repetition_eq_evalTable_of_compliant (config : AdditiveFri.Batch.Config)
    [NeZero config.toFri.logInvRate] (hDomain : config.toFri.logLength < 128)
    (domain : Fin (2 ^ config.toFri.logLength) ↪ Ghash)
    (oracles : Array (RoundOracle Ghash)) {inputs codewords : Array (Array Ghash)}
    (hEncode : encode config oracles = some codewords)
    (hInputs : inputSizesMatch config inputs = true)
    (hNear : LaneCompatible domain (2 ^ config.logDimension)
      (virtualColumns config inputs) (virtualColumns config codewords))
    (gamma : Option Ghash) (challenges : Array Ghash)
    (hChallenges : challengesMatch config gamma challenges = true)
    (first terminal : GaoMateerOracle (dim := config.toFri.logDimension)
      (invRate := config.toFri.logInvRate) hDomain) (hFirstLevel : first.level.val = 0)
    (hFirstNear : LaneCompatible domain (2 ^ config.logDimension)
      (residualLaneWord config.toFri (virtualInterleavedWord config inputs)
        ((gamma.toArray ++ challenges).extract 0 config.firstChallengeCount) 0)
      (firstDecodedLaneWord (config := config.toFri) hDomain first hFirstLevel))
    {read : ℕ → ℕ → Option Ghash} {round : ℕ}
    (path : CompliantQueryPath hDomain read (gamma.toArray ++ challenges) config.foldArities
      round config.firstChallengeCount first terminal)
    (terminalArray : Array Ghash)
    (hTerminalSize : terminalArray.size = 2 ^ (config.toFri.logLength - terminal.level.val))
    (hIndexed : ∀ index, terminal.word (terminal.point index) = terminalArray.getD index.val 0)
    (hExact : terminal.word ∈ code (ZMod 2) gaoMateerBasis
      (h_ℓ_add_R_rate := hDomain) terminal.level) :
    terminalRepetitionDecision config.toFri gaoMateerTwiddle terminalArray
        (gamma.toArray ++ challenges) =
      some (evalTable (witnessTable config oracles gamma)
        (fun i => challenges[i.val]?.getD 0)) := by
  obtain ⟨hProfile, hOracles⟩ := encode_conditions config oracles hEncode
  have hConfig : config.isValid = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hProfile).1).1
  have hFri : config.toFri.isValid = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hConfig).1).2
  let allChallenges := gamma.toArray ++ challenges
  let lanes := allChallenges.extract 0 config.firstChallengeCount
  have hGamma := gamma_size_eq_maxEarly config hProfile gamma challenges hChallenges
  have hSize : challenges.size = sumcheckChallengeCount config :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp hChallenges).2
  have hCount : allChallenges.size = config.toFri.challengeCount := by
    change (gamma.toArray ++ challenges).size = _
    rw [Array.size_append, hGamma, hSize, fri_challengeCount]
  have hLaneBudget : config.firstChallengeCount ≤ allChallenges.size := by
    rw [hCount]
    exact Nat.le_add_right _ _
  have hLaneCount : lanes.size = config.firstChallengeCount := by
    rw [Array.size_extract_of_le hLaneBudget, Nat.sub_zero]
  have hInputResidual := residual_virtual_lane_word_eq_pointwiseClaim config inputs
    hConfig hInputs lanes hLaneCount
  have hFirstNear' := hFirstNear
  change LaneCompatible domain (2 ^ config.logDimension)
    (residualLaneWord config.toFri (virtualInterleavedWord config inputs) lanes 0) _
    at hFirstNear'
  rw [hInputResidual] at hFirstNear'
  have hDecoded := virtual_lane_residual_unique config domain inputs codewords
    hConfig hInputs hNear lanes hLaneCount hFirstNear'
  have hCodewordSizes := encode_inputSizesMatch config oracles hEncode
  let honestFirst := foldInterleaved config.toFri.logLength
    (virtualInterleavedWord config codewords) lanes
  have hHonestFirst : AdditiveFri.Batch.firstWord config codewords lanes = some honestFirst :=
    AdditiveFri.Batch.firstWord_eq_some_foldInterleaved_virtual config codewords lanes
      hConfig hCodewordSizes hLaneCount
  have hFirstMatches (i : Fin (2 ^ config.toFri.logLength)) :
      first.decodedArray.getD i.val 0 = honestFirst.getD i.val 0 := by
    have hRead := getD_first_decodedArray_eq_lane_word hDomain first hFirstLevel i
    have hContracted := residualLaneWord_full config.toFri
      (virtualInterleavedWord config codewords) lanes
      (AdditiveFri.Batch.size_virtualInterleavedWord config codewords) hLaneCount i
    exact hRead.trans ((congrFun (congrFun hDecoded i) 0).symm.trans hContracted)
  have hFirstEncoded (i : Fin (2 ^ config.toFri.logLength)) :=
    (hFirstMatches i).trans (getD_firstWord_eq_encodeLane_of_encode config hDomain
      hProfile oracles hOracles gamma challenges hChallenges hEncode hHonestFirst i)
  have hFinal := terminal.decodedArray_eq_of_exact terminalArray hTerminalSize hIndexed hExact
  have hTrace := path.decoded_foldTrace_last hDomain
  rw [hFirstLevel, Nat.sub_zero, hFinal] at hTrace
  have hEval := terminal_repetition_of_encoded_firstWord config.toFri allChallenges
    first.decodedArray terminalArray hDomain hFri hCount _ hFirstEncoded hTrace
  have hSuffix :
      (⟨allChallenges.extract config.toFri.logBatchSize allChallenges.size,
        by simp [hCount, AdditiveFri.Config.challengeCount]⟩ :
        Vector Ghash config.toFri.logDimension) =
      Vector.ofFn (fun i : Fin config.toFri.logDimension =>
        allChallenges[config.firstChallengeCount + i.val]?.getD 0) := by
    apply Vector.ext
    intro i hi
    have hBound : config.firstChallengeCount + i < allChallenges.size := by
      rw [hCount]
      exact Nat.add_lt_add_left hi _
    rw [Vector.getElem_ofFn hi, Vector.getElem_mk, Array.getElem_extract,
      getElem?_pos allChallenges _ hBound]
    rfl
  refine hEval.trans (congrArg some ?_)
  exact (congrArg (CMlPolynomialEval.evalMle _) hSuffix).trans
    (evalMle_contracted_weighted_eq_witnessTable config oracles gamma challenges
      hGamma hSize (inputsMatch_shapes config oracles hOracles).1)

end Binius.Binius64.Batched
