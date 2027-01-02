/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Lift.LaneSoundness
public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Fri.QueryRejection

/-!
# The first Reed–Solomon query after lane contraction

The initial query reads the scalar residual word of the interleaved input. A mismatch
with the first decoded Reed–Solomon word cannot pass a compliant suffix with an exact
terminal word. If that decoded word is not compatible with the contracted input, at
least half the initial code distance many starting indices reject.

## Main definitions

* `firstLevelIndex`
* `firstDecodedLaneWord`

## Main statements

* `initial_claimM_run_eq_residualLaneWord`
* `firstDecodedLaneWord_mem_code`
* `checkQuery_eq_none_of_first_decoded_disagreement`
* `exists_rejectedIndices_of_first_decoded_not_compatible`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.AdditiveFri

open AdditiveNTT Encoding
open scoped Binius.Binius64

/-- The executable initial query reads the sole remaining lane at its chosen index. -/
theorem initial_claimM_run_eq_residualLaneWord (config : Config)
    (read : Nat → Nat → Option Ghash) (input laneChallenges : Array Ghash)
    (hSize : input.size = 2 ^ config.logInputLength)
    (hChallenges : laneChallenges.size = config.logBatchSize)
    (hRead : ∀ i, read 0 i = input[i]?) (index : Fin (2 ^ config.logLength)) :
    (initialClaimM (m := Id) read config.logLength laneChallenges index.val).run =
      some (index.val, residualLaneWord config input laneChallenges 0 index 0) := by
  have hShape : input.size = 2 ^ config.logLength * 2 ^ laneChallenges.size := by
    rw [hSize, Config.logInputLength, hChallenges, pow_add]
  have hClaim := initial_claimM_eq_foldInterleaved (m := Id) read config.logLength index.val
    input laneChallenges hShape index.isLt (fun i => hRead i)
  rw [hClaim, residualLaneWord_full config input laneChallenges hSize hChallenges index,
    Array.getD_eq_getD_getElem?]
  rfl

local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
local instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
local instance : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
  ⟨linearIndependent_gaoMateerBasis⟩
local instance : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩

variable {config : Config} [NeZero config.logInvRate]

/-- Reindex a first-level position to the underlying domain length. -/
def firstLevelIndex (hDomain : config.logLength < 128)
    (first : GaoMateerOracle (dim := config.logDimension) (invRate := config.logInvRate) hDomain)
    (hFirst : first.level.val = 0) (index : Fin (2 ^ config.logLength)) :
    Fin (2 ^ (config.logDimension + config.logInvRate - first.level.val)) :=
  Fin.cast (by rw [Config.logLength, hFirst, Nat.sub_zero]) index

/-- The first decoded Reed–Solomon word in lane-column coordinates, with one lane. -/
noncomputable def firstDecodedLaneWord (hDomain : config.logLength < 128)
    (first : GaoMateerOracle (dim := config.logDimension) (invRate := config.logInvRate) hDomain)
    (hFirst : first.level.val = 0) : Fin (2 ^ config.logLength) → Fin (2 ^ (0 : Nat)) → Ghash :=
  fun i _ => first.decoded (first.point (firstLevelIndex hDomain first hFirst i))

/-- Decoding the first committed oracle gives a Reed–Solomon codeword on the same
indexed domain as the scalar residual word. -/
theorem firstDecodedLaneWord_mem_code (hDomain : config.logLength < 128)
    (first : GaoMateerOracle (dim := config.logDimension) (invRate := config.logInvRate) hDomain)
    (hFirst : first.level.val = 0) (domain : Fin (2 ^ config.logLength) ↪ Ghash)
    (hPoints : ∀ i, domain i = gaoMateerPoint config.logLength i.val) :
    ∀ j, (fun i => firstDecodedLaneWord hDomain first hFirst i j) ∈
      ReedSolomon.code domain (2 ^ config.logDimension) := by
  classical
  have hCode := BinaryBasefold.uniqueDecodingCodeword_mem_code (ZMod 2) gaoMateerBasis
    first.level first.level_le first.word first.close
  obtain ⟨p, hEval⟩ := BinaryBasefold.exists_polynomial_of_mem_code (ZMod 2) gaoMateerBasis
    first.level ⟨first.decoded, hCode⟩
  intro j
  refine ReedSolomon.mem_code_iff_eval.mpr ⟨p.val, ?_, fun i => ?_⟩
  · simpa only [hFirst, Nat.sub_zero] using Polynomial.mem_degreeLT.mp p.property
  · let i' := firstLevelIndex hDomain first hFirst i
    have hPoint := finToSDomain_val_eq_gaoMateerPoint hDomain first.level
      (BinaryBasefold.lt_rounds_add_rate_of_le_rounds first.level_le) i'
    have hWidth : config.logDimension + config.logInvRate - first.level.val =
        config.logLength := by rw [hFirst, Nat.sub_zero, Config.logLength]
    have hCoordinates : (first.point i').val = domain i := by
      calc
        _ = gaoMateerPoint (config.logDimension + config.logInvRate - first.level.val) i'.val :=
          hPoint
        _ = gaoMateerPoint config.logLength i.val := congrArg₂ gaoMateerPoint hWidth rfl
        _ = _ := (hPoints i).symm
    have hSymbol := congrFun hEval (first.point i')
    change p.val.eval (first.point i').val = first.decoded (first.point i') at hSymbol
    rw [hCoordinates] at hSymbol
    exact hSymbol

/-- A disagreement at the first query cannot be repaired by a compliant suffix. -/
theorem checkQuery_eq_none_of_first_decoded_disagreement (hDomain : config.logLength < 128)
    {read : Nat → Nat → Option Ghash} {challenges : Array Ghash}
    {first terminal : GaoMateerOracle (dim := config.logDimension)
      (invRate := config.logInvRate) hDomain}
    (hFirst : first.level.val = 0)
    (path : CompliantQueryPath hDomain read challenges config.foldArities 1 config.logBatchSize
      first terminal)
    (input terminalArray : Array Ghash) (hSize : input.size = 2 ^ config.logInputLength)
    (hRead : ∀ i, read 0 i = input[i]?)
    (hChallenges : challenges.size = config.challengeCount)
    (hTerminalSize : terminalArray.size =
      2 ^ (config.logDimension + config.logInvRate - terminal.level.val))
    (hTerminalIndexed : ∀ index, terminal.word (terminal.point index) =
      terminalArray.getD index.val 0)
    (hTerminalExact : terminal.word ∈ BinaryBasefold.code (ZMod 2) gaoMateerBasis
      (h_ℓ_add_R_rate := hDomain) terminal.level)
    (index : Fin (2 ^ config.logLength))
    (hDifferent :
      residualLaneWord config input (challenges.extract 0 config.logBatchSize) 0 index 0 ≠
        firstDecodedLaneWord hDomain first hFirst index 0) :
    checkQuery config gaoMateerTwiddle read terminalArray challenges index.val = none := by
  let laneChallenges := challenges.extract 0 config.logBatchSize
  have hLanes : laneChallenges.size = config.logBatchSize := by
    simp only [laneChallenges, Array.size_extract, Nat.sub_zero, hChallenges,
      Config.challengeCount, min_eq_left (Nat.le_add_right _ _)]
  let value := residualLaneWord config input laneChallenges 0 index 0
  let start := firstLevelIndex hDomain first hFirst index
  have hMismatch : value ≠ first.decoded (first.point start) := hDifferent
  have hInitial := initial_claimM_run_eq_residualLaneWord config read input laneChallenges
    hSize hLanes hRead index
  have hTerminal := path.terminal_check_eq_none hDomain terminalArray hTerminalSize
    hTerminalIndexed hTerminalExact start value hMismatch
  have hWidth : config.logDimension + config.logInvRate - first.level.val =
      config.logLength := by rw [hFirst, Nat.sub_zero, Config.logLength]
  have hStart : start.val = index.val := rfl
  rw [hStart, hWidth] at hTerminal
  unfold checkQuery
  rw [hInitial]
  exact hTerminal

/-- If the first decoded word is not compatible with the contracted input, at least
half the initial Reed–Solomon distance many actual starting indices reject. -/
theorem exists_rejectedIndices_of_first_decoded_not_compatible (hDomain : config.logLength < 128)
    {read : Nat → Nat → Option Ghash} {challenges : Array Ghash}
    {first terminal : GaoMateerOracle (dim := config.logDimension)
      (invRate := config.logInvRate) hDomain}
    (hFirst : first.level.val = 0)
    (path : CompliantQueryPath hDomain read challenges config.foldArities 1 config.logBatchSize
      first terminal)
    (input terminalArray : Array Ghash) (hSize : input.size = 2 ^ config.logInputLength)
    (hRead : ∀ i, read 0 i = input[i]?)
    (hChallenges : challenges.size = config.challengeCount)
    (hTerminalSize : terminalArray.size =
      2 ^ (config.logDimension + config.logInvRate - terminal.level.val))
    (hTerminalIndexed : ∀ index, terminal.word (terminal.point index) =
      terminalArray.getD index.val 0)
    (hTerminalExact : terminal.word ∈ BinaryBasefold.code (ZMod 2) gaoMateerBasis
      (h_ℓ_add_R_rate := hDomain) terminal.level)
    (domain : Fin (2 ^ config.logLength) ↪ Ghash)
    (hPoints : ∀ i, domain i = gaoMateerPoint config.logLength i.val)
    (hIncompatible : ¬ LaneCompatible domain (2 ^ config.logDimension)
      (residualLaneWord config input (challenges.extract 0 config.logBatchSize) 0)
      (firstDecodedLaneWord hDomain first hFirst)) :
    ∃ bad : Finset (Fin (2 ^ config.logLength)),
      2 ^ config.logLength - 2 ^ config.logDimension + 1 ≤ 2 * bad.card ∧
      ∀ index ∈ bad, checkQuery config gaoMateerTwiddle read terminalArray challenges index.val =
        none := by
  classical
  let u := residualLaneWord config input (challenges.extract 0 config.logBatchSize) 0
  let d := firstDecodedLaneWord hDomain first hFirst
  let bad := Finset.univ.filter (fun i => u i 0 ≠ d i 0)
  have hDist : hammingDist u d = bad.card := Code.hammingDist_fin_one
  refine ⟨bad, ?_, fun index hBad => ?_⟩
  · by_contra! hSmall
    apply hIncompatible
    refine ⟨firstDecodedLaneWord_mem_code hDomain first hFirst domain hPoints, ?_⟩
    simpa only [Fintype.card_fin, ← hDist] using hSmall
  · exact checkQuery_eq_none_of_first_decoded_disagreement hDomain hFirst path input
      terminalArray hSize hRead hChallenges hTerminalSize hTerminalIndexed hTerminalExact index
      (Finset.mem_filter.mp hBad).2

end Binius.Binius64.AdditiveFri
