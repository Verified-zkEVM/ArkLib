/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.BinaryBasefold.Soundness.Terminal
public import ArkLib.ProofSystem.Binius.Binius64.Domain.TypedFold

/-!
# Terminal repetition soundness for Binius64 FRI

The executable terminal repetition test agrees with typed folding over the Gao–Mateer
domain. This transfers the exact source-code membership and final-challenge error bound
from `BinaryBasefold.Soundness.Terminal` to the array implementation.

## Main definitions

* `TerminalNoBad`

## Main statements

* `check_repetition_foldWord_eq_some_iff`
* `mem_code_of_check_repetition_foldWord_of_not_badEvent`
* `terminal_word_mem_code_of_decision`
* `prob_check_repetition_foldWord_le_of_not_incremental_badEvent`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.AdditiveFri

open AdditiveNTT BinaryBasefold OracleSpec OracleComp ProbabilityTheory Probability
open scoped Binius.Binius64 ENNReal

local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
local instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
local instance : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
  ⟨linearIndependent_gaoMateerBasis⟩
local instance : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩

variable {dim invRate : ℕ} [NeZero invRate]

/-- The executable terminal test returns `value` exactly when the typed fold is
constant with that value. The source array is read in Gao–Mateer domain order. -/
theorem check_repetition_foldWord_eq_some_iff (hDomain : dim + invRate < 128)
    (source : Fin 128) (hSourceLe : source.val ≤ dim) {target : Fin 128}
    (hTargetLe : target.val ≤ dim) (word : sDomain (ZMod 2) gaoMateerBasis hDomain source → Ghash)
    (sourceArray challenges : Array Ghash) (hTarget : target.val = source.val + challenges.size)
    (hIndexed : ∀ index : Fin (2 ^ (dim + invRate - source.val)),
      word (finToSDomain (ZMod 2) gaoMateerBasis hDomain source
        (lt_rounds_add_rate_of_le_rounds hSourceLe) index) =
          sourceArray.getD index.val 0)
    (value : Ghash) :
    checkRepetitionWord (foldWord gaoMateerTwiddle (dim + invRate - source.val)
        sourceArray challenges) = some value ↔
      iteratedFold (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain) source
        challenges.size hTarget hTargetLe word (fun j => challenges.getD j.val 0) =
        fun _ => value := by
  let output := foldWord gaoMateerTwiddle (dim + invRate - source.val) sourceArray challenges
  let dest := sDomainFinEquiv (ZMod 2) gaoMateerBasis hDomain target
    (lt_rounds_add_rate_of_le_rounds hTargetLe)
  have hSize : output.size = 2 ^ (dim + invRate - target.val) := by
    have hWidth : dim + invRate - source.val - challenges.size = dim + invRate - target.val :=
      by omega
    simp only [output, size_foldWord, hWidth]
  have hSymbol (index : Fin (2 ^ (dim + invRate - target.val))) :
      iteratedFold (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain) source
        challenges.size hTarget hTargetLe word (fun j => challenges.getD j.val 0)
        (dest.symm index) = output[index.val]'(hSize.symm ▸ index.isLt) := by
    have hFold := iteratedFold_finToSDomain_eq_getD_foldWord hDomain
      source hSourceLe word sourceArray challenges hIndexed
      target hTarget hTargetLe index
    change _ = output.getD index.val 0 at hFold
    have hi : index.val < output.size := hSize.symm ▸ index.isLt
    simpa [dest, sDomainFinEquiv, Array.getD_eq_getD_getElem?, hi] using hFold
  change checkRepetitionWord output = some value ↔ _
  rw [checkRepetitionWord_eq_some_iff]
  constructor
  · rintro ⟨_, hAll⟩
    funext x
    obtain ⟨index, rfl⟩ := dest.symm.surjective x
    rw [hSymbol index]
    exact hAll _ (Array.mem_iff_getElem.mpr ⟨_, _, rfl⟩)
  · intro hRepeat
    have hElem (i : Nat) (hi : i < output.size) : output[i] = value := by
      rw [← hSymbol (⟨i, hSize ▸ hi⟩ : Fin (2 ^ (dim + invRate - target.val))), hRepeat]
    have hZero : 0 < output.size := by rw [hSize]; positivity
    refine ⟨?_, ?_⟩
    · rw [getElem?_pos output 0 hZero, hElem 0 hZero]
    · intro symbol hMem
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hMem
      exact hElem i hi

/-- An accepted executable terminal repetition test certifies exact membership of the
source word in the Gao–Mateer Reed–Solomon code outside the completed folding bad event. -/
theorem mem_code_of_check_repetition_foldWord_of_not_badEvent (hDomain : dim + invRate < 128)
    (source : Fin 128) (hSourceLe : source.val ≤ dim) {target : Fin 128}
    (hTargetLe : target.val ≤ dim) (word : sDomain (ZMod 2) gaoMateerBasis hDomain source → Ghash)
    (sourceArray challenges : Array Ghash) (hTarget : target.val = source.val + challenges.size)
    (hIndexed : ∀ index : Fin (2 ^ (dim + invRate - source.val)),
      word (finToSDomain (ZMod 2) gaoMateerBasis hDomain source
        (lt_rounds_add_rate_of_le_rounds hSourceLe) index) =
          sourceArray.getD index.val 0)
    {value : Ghash}
    (hCheck : checkRepetitionWord (foldWord gaoMateerTwiddle (dim + invRate - source.val)
      sourceArray challenges) = some value)
    (hNoBad : ¬ FoldingBadEvent (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
      source challenges.size hTarget hTargetLe word
        (fun j => challenges.getD j.val 0)) :
    word ∈ code (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain) source := by
  have hRepeat := (check_repetition_foldWord_eq_some_iff hDomain source hSourceLe hTargetLe
    word sourceArray challenges hTarget hIndexed value).mp hCheck
  by_cases hBefore : source.val < dim
  · exact mem_code_of_iteratedFold_eq_const_of_not_badEvent (ZMod 2) gaoMateerBasis
      ⟨source.val, hBefore⟩ challenges.size hTarget hTargetLe word _ value hRepeat hNoBad
  · have hSame : target = source := Fin.ext (by omega)
    subst target
    have hEmpty : challenges = #[] := Array.eq_empty_of_size_eq_zero (by omega)
    subst challenges
    have hFun : iteratedFold (ZMod 2) gaoMateerBasis source 0 rfl hTargetLe word
        (fun j : Fin 0 => #[].getD j.val 0) = fun _ => value := hRepeat
    rw [iteratedFold_zero_steps] at hFun
    simp only [cast_eq] at hFun
    rw [show word = fun _ => value from hFun]
    exact const_mem_code (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain) value

/-- No folding bad event occurs during the residual fold of the terminal word. -/
abbrev TerminalNoBad (config : Config) [NeZero config.logInvRate]
    (hDomain : config.logLength < 128) (level : Fin 128)
    (word : sDomain (ZMod 2) gaoMateerBasis hDomain level → Ghash)
    (challenges : Array Ghash) : Prop :=
  let batch := challenges.extract (config.logBatchSize + config.foldArities.sum) challenges.size
  ∀ hFinal : config.logDimension = level.val + batch.size,
    ¬ FoldingBadEvent (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
      level (destIdx := ⟨config.logDimension, by unfold Config.logLength at hDomain; omega⟩)
      batch.size hFinal (Nat.le_refl _) word (fun j => batch.getD j.val 0)

/-- The terminal word of an accepted fixed trace is an exact codeword unless a folding
bad event occurs in the residual block. -/
theorem terminal_word_mem_code_of_decision (config : Config) [NeZero config.logInvRate]
    (hDomain : config.logLength < 128) (level : Fin 128)
    (hLevel : level.val = config.foldArities.sum) (hLe : level.val ≤ config.logDimension)
    (word : sDomain (ZMod 2) gaoMateerBasis hDomain level → Ghash)
    (terminal challenges : Array Ghash) (hChallenges : challenges.size = config.challengeCount)
    (hIndexed : ∀ i, word (finToSDomain (ZMod 2) gaoMateerBasis hDomain level
      (lt_rounds_add_rate_of_le_rounds hLe) i) = terminal.getD i.val 0)
    (hNoBad : TerminalNoBad config hDomain level word challenges)
    {value : Ghash}
    (hRepeat : terminalRepetitionDecision config gaoMateerTwiddle terminal challenges =
      some value) :
    word ∈ code (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain) level := by
  let batch := challenges.extract (config.logBatchSize + config.foldArities.sum) challenges.size
  have hWidth : config.logTerminalLength = config.logLength - level.val := by
    rw [Config.logTerminalLength, hLevel]
  have hFinal : config.logDimension = level.val + batch.size := by
    have hCount : challenges.size = config.logBatchSize + config.logDimension := hChallenges
    simp only [batch, Array.size_extract_of_le (Nat.le_refl challenges.size)]
    omega
  have hCheck : checkRepetitionWord (foldWord gaoMateerTwiddle
      (config.logLength - level.val) terminal batch) = some value := by
    simpa only [terminalRepetitionDecision, batch, hWidth] using hRepeat
  exact mem_code_of_check_repetition_foldWord_of_not_badEvent hDomain level hLe
    (target := ⟨config.logDimension, by unfold Config.logLength at hDomain; omega⟩)
    (Nat.le_refl _) word terminal batch hFinal hIndexed hCheck (hNoBad hFinal)

private theorem push_challenge_eq_snoc (earlier : Array Ghash) (ρ : Ghash) :
    (fun j : Fin (earlier.size + 1) => (earlier.push ρ).getD j.val 0) =
      Fin.snoc (fun j : Fin earlier.size => earlier.getD j.val 0) ρ := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [Array.getD_eq_getD_getElem?]
  · simp [Array.getD_eq_getD_getElem?, Array.getElem_push_lt i.isLt]

/-- At the last challenge, the executable terminal repetition test on a fixed
noncodeword accepts with probability at most the destination-domain size divided by
the field size, provided the preceding folding prefix is not bad. -/
theorem prob_check_repetition_foldWord_le_of_not_incremental_badEvent
    (sampling : SampleableType Ghash)
    (hDomain : dim + invRate < 128) (source : Fin dim) {mid target : Fin 128}
    (hTargetLe : target.val ≤ dim)
    (word : sDomain (ZMod 2) gaoMateerBasis hDomain ⟨source.val, by omega⟩ → Ghash)
    (sourceArray earlier : Array Ghash)
    (hMid : mid.val = source.val + earlier.size)
    (hTarget : target.val = source.val + (earlier.size + 1))
    (hIndexed : ∀ index : Fin (2 ^ (dim + invRate - source.val)),
      word (finToSDomain (ZMod 2) gaoMateerBasis hDomain ⟨source.val, by omega⟩
        (Nat.lt_of_lt_of_le source.isLt (Nat.le_add_right _ _)) index) =
          sourceArray.getD index.val 0)
    (hOutside : word ∉ code (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
      ⟨source.val, by omega⟩)
    (hPrefix : ¬ IncrementalFoldingBadEvent (ZMod 2) gaoMateerBasis
      (h_ℓ_add_R_rate := hDomain) (block_start_idx := ⟨source.val, by omega⟩)
      (ϑ := earlier.size + 1) (midIdx := mid) earlier.size (by omega) hMid hTarget hTargetLe word
      (fun j => earlier.getD j.val 0)) :
    let := sampling
    Pr{let ρ ← $ᵗ Ghash}[
      ∃ value, checkRepetitionWord (foldWord gaoMateerTwiddle (dim + invRate - source.val)
        sourceArray (earlier.push ρ)) = some value] ≤
      (Fintype.card (sDomain (ZMod 2) gaoMateerBasis hDomain target) : ℝ≥0∞) /
        Fintype.card Ghash := by
  let := sampling
  refine (prEvent_mono ($ᵗ Ghash) _ _ ?_).trans
    (prob_terminal_repetition_le_of_not_incremental_badEvent (ZMod 2) gaoMateerBasis
      source earlier.size hMid hTarget hTargetLe word (fun j => earlier.getD j.val 0)
      hOutside hPrefix)
  intro ρ
  rintro ⟨value, hCheck⟩
  have hPushed : target.val = source.val + (earlier.push ρ).size := by simpa using hTarget
  have hRepeat := (check_repetition_foldWord_eq_some_iff hDomain ⟨source.val, by omega⟩
    source.isLt.le hTargetLe word sourceArray (earlier.push ρ) hPushed hIndexed value).mp hCheck
  refine ⟨value, ?_⟩
  rw [← push_challenge_eq_snoc]
  have hSize : (earlier.push ρ).size = earlier.size + 1 := Array.size_push ρ
  generalize (earlier.push ρ).size = steps at hPushed hRepeat hSize
  subst steps
  exact hRepeat

end Binius.Binius64.AdditiveFri
