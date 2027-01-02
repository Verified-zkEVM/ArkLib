/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Fri.QueryRejection
public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Fri.TerminalSoundness

/-!
# The FRI query bound for a noncompliant block

The executable quotient drops the low bits belonging to the fiber. Each position at
a fixed destination level therefore represents the same number of initial query indices.
Combined with the destination distance bound, this counts the initial indices whose
suffix disagrees with the decoded word after a noncompliant block. The actual repeated
query test rejects those indices when later blocks are compliant and no folding bad event
occurs at the selected block or in its suffix.

## Main definitions

* `Config.queryError`

## Main statements

* `card_filter_querySuffixIndex_mem`
* `codeDistance_mul_le_two_mul_card_bad_querySuffixIndices`
* `prob_verifyQueries_le_of_half_distance_rejected`
* `prob_verifyQueries_le_of_noncompliant_block`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.AdditiveFri

open AdditiveNTT BinaryBasefold Finset OracleSpec OracleComp Probability
open scoped Binius.Binius64 ENNReal NNReal

/-- The repeated-query error bound for words separated by at least half the code distance. -/
noncomputable def Config.queryError (config : Config) : ℝ≥0∞ :=
  ((1 / 2 : ℝ≥0∞) + 1 / (2 * 2 ^ config.logInvRate)) ^ config.queryCount

/-- Each destination symbol is the suffix of exactly `2 ^ level` query indices. -/
theorem card_filter_querySuffixIndex_mem {logLength level : Nat} (hLevel : level ≤ logLength)
    (bad : Finset (Fin (2 ^ (logLength - level)))) :
    (Finset.univ.filter (fun index : Fin (2 ^ logLength) =>
      querySuffixIndex hLevel index ∈ bad)).card = bad.card * 2 ^ level := by
  let e : Fin (2 ^ (logLength - level)) × Fin (2 ^ level) ≃ Fin (2 ^ logLength) :=
    finProdFinEquiv.trans (finCongr (by rw [← pow_add, Nat.sub_add_cancel hLevel]))
  have hMap : (bad ×ˢ (Finset.univ : Finset (Fin (2 ^ level)))).map e.toEmbedding =
      Finset.univ.filter (fun index => querySuffixIndex hLevel index ∈ bad) := by
    ext i
    rw [Finset.mem_map_equiv, Finset.mem_product, Finset.mem_filter]
    have hSuffix : (e.symm i).1 = querySuffixIndex hLevel i := rfl
    simp [hSuffix]
  rw [← hMap, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin]

local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
local instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
local instance : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
  ⟨linearIndependent_gaoMateerBasis⟩
local instance : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩

variable {dim invRate : Nat} [NeZero invRate]

/-- Starting indices whose suffix reveals disagreement at a selected noncompliant block.
This counts every starting index over a mismatching destination symbol. -/
theorem codeDistance_mul_le_two_mul_card_bad_querySuffixIndices
    (hDomain : dim + invRate < 128) (source : Fin dim) (next : GaoMateerOracle hDomain)
    (sourceWord : sDomain (ZMod 2) gaoMateerBasis hDomain ⟨source.val, by omega⟩ → Ghash)
    (sourceArray challenges : Array Ghash)
    (hLevel : next.level.val = source.val + challenges.size)
    (hIndexed : ∀ index : Fin (2 ^ (dim + invRate - source.val)),
      sourceWord (finToSDomain (ZMod 2) gaoMateerBasis hDomain
        ⟨source.val, by omega⟩ (lt_rounds_add_rate_of_le_rounds source.isLt.le) index) =
          sourceArray.getD index.val 0)
    (hNoncompliant : ¬ IsCompliant (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
      ⟨source.val, by omega⟩ challenges.size hLevel next.level_le sourceWord next.word
      (fun j => challenges.getD j.val 0))
    (hNoBad : ¬ FoldingBadEvent (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
      ⟨source.val, by omega⟩ challenges.size hLevel next.level_le sourceWord
      (fun j => challenges.getD j.val 0)) :
    let fold := foldWord gaoMateerTwiddle (dim + invRate - source.val) sourceArray challenges
    let mismatch := fun index : Fin (2 ^ (dim + invRate)) =>
      let q := querySuffixIndex (next.level_le.trans (Nat.le_add_right _ _)) index
      fold.getD q.val 0 ≠ next.decoded (next.point q)
    codeDistance (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain) next.level *
      2 ^ next.level.val ≤
      2 * (Finset.univ.filter mismatch).card := by
  intro fold mismatch
  let bad : Finset (Fin (2 ^ (dim + invRate - next.level.val))) :=
    Finset.univ.filter (fun i => fold.getD i.val 0 ≠ next.decoded (next.point i))
  have hCount := card_filter_querySuffixIndex_mem (next.level_le.trans (Nat.le_add_right _ _)) bad
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hCount
  change (Finset.univ.filter mismatch).card = _ at hCount
  have hDist := codeDistance_le_two_mul_hammingDist_fold_of_not_isCompliant hDomain source next
    sourceWord sourceArray challenges hLevel hIndexed hNoncompliant hNoBad
  change _ ≤ 2 * bad.card at hDist
  rw [hCount, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hDist

private theorem query_density_le_of_bad_count (dim invRate bad : Nat)
    (hCount : 2 ^ (dim + invRate) - 2 ^ dim ≤ 2 * bad) (hBad : bad ≤ 2 ^ (dim + invRate)) :
    (((2 ^ (dim + invRate) - bad : Nat) : ℝ≥0∞) / (2 ^ (dim + invRate) : ℝ≥0∞)) ≤
      (1 / 2 : ℝ≥0∞) + 1 / (2 * 2 ^ invRate) := by
  let n : Nat := 2 ^ (dim + invRate)
  let k : Nat := 2 ^ dim
  let p : ℝ≥0 := 2 ^ invRate
  have hn : 0 < n := by positivity
  have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hp : p ≠ 0 := by positivity
  have h2p : 2 * p ≠ 0 := mul_ne_zero (by norm_num) hp
  have hn_mul : (n : ℝ≥0) = (k : ℝ≥0) * p := by simp [n, k, p, pow_add]
  have hCard : 2 * (n - bad) ≤ n + k := by
    change n - k ≤ 2 * bad at hCount
    change bad ≤ n at hBad
    omega
  have hDensity : (((n - bad : Nat) : ℝ≥0) / (n : ℝ≥0)) ≤ 1 / 2 + 1 / (2 * p) := by
    apply (div_le_iff₀ (by exact_mod_cast hn)).2
    have heq : (1 / 2 + 1 / (2 * p)) * (n : ℝ≥0) = ((n : ℝ≥0) + (k : ℝ≥0)) / 2 := by
      rw [hn_mul]
      field_simp
    rw [heq]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)).2
    exact_mod_cast (show (n - bad) * 2 ≤ n + k by omega)
  have hExtended := ENNReal.coe_le_coe.mpr hDensity
  have hInv : (2 * 2 ^ invRate : ℝ≥0∞)⁻¹ = (2 ^ invRate)⁻¹ * 2⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl (by simp)) (by simp), mul_comm]
  simp only [one_div, hInv]
  simpa [n, p, ENNReal.coe_div hn', ENNReal.coe_div h2p, ENNReal.coe_div (by norm_num :
    (2 : ℝ≥0) ≠ 0)] using hExtended

/-! ### Query rejection probability bounds -/
/-- Rejection on at least half the designed distance of initial query indices gives
the common scheduled FRI query error bound. -/
theorem prob_verifyQueries_le_of_half_distance_rejected {F : Type} [CommRing F] [DecidableEq F]
    (config : Config) (twiddle : Nat → Nat → F) (read : Nat → Nat → Option F)
    (terminal challenges : Array F) (hConfig : config.isValid = true)
    (hChallenges : challenges.size = config.challengeCount)
    (hTerminal : terminal.size = 2 ^ config.logTerminalLength)
    (bad : Finset (Fin (2 ^ config.logLength)))
    (hReject : ∀ i ∈ bad, checkQuery config twiddle read terminal challenges i.val = none)
    (hBadCount : 2 ^ config.logLength - 2 ^ config.logDimension ≤ 2 * bad.card) :
    Pr{let qs ← $ᵗ (Fin config.queryCount → Fin (2 ^ config.logLength))}[
      (verifyQueries config twiddle read terminal challenges
        (Array.ofFn (fun i => (qs i).val))).isSome] ≤ config.queryError := by
  apply (prob_verifyQueries_le_of_rejectedIndices config twiddle read terminal challenges
    hConfig hChallenges hTerminal bad hReject).trans
  split
  · unfold Config.queryError
    gcongr
    have hBadLe : bad.card ≤ Fintype.card (Fin (2 ^ config.logLength)) := Finset.card_le_univ bad
    rw [Fintype.card_fin] at hBadLe
    exact query_density_le_of_bad_count config.logDimension config.logInvRate bad.card hBadCount
      hBadLe
  · exact bot_le

/-- A selected noncompliant folding block bounds the acceptance of the actual repeated
query test by `((1 + 2⁻ʳ) / 2)^γ`, with `r = config.logInvRate` and `γ = config.queryCount`.
The blocks after the selection must form a compliant path. The selected and terminal
folds must avoid their folding bad events. In particular, the theorem does not assume
an exact terminal codeword: one is forced by acceptance of the repetition test. -/
theorem prob_verifyQueries_le_of_noncompliant_block (config : Config) [NeZero config.logInvRate]
    (hDomain : config.logDimension + config.logInvRate < 128) (hConfig : config.isValid = true)
    (read : Nat → Nat → Option Ghash) (challenges : Array Ghash)
    (hChallenges : challenges.size = config.challengeCount)
    (before after : List Nat) (arity : Nat)
    (hSchedule : config.foldArities = before ++ arity :: after)
    (hBudget : config.logBatchSize + before.sum + arity ≤ challenges.size)
    (source : Fin config.logDimension) (hSource : source.val = before.sum)
    (sourceWord : sDomain (ZMod 2) gaoMateerBasis hDomain ⟨source.val, by omega⟩ → Ghash)
    (sourceArray terminalArray : Array Ghash) (next terminal : GaoMateerOracle hDomain)
    (hSourceSize : sourceArray.size = 2 ^ (config.logLength - before.sum))
    (hSourceIndexed : ∀ i : Fin (2 ^ (config.logLength - source.val)),
      sourceWord (finToSDomain (ZMod 2) gaoMateerBasis hDomain
        ⟨source.val, by omega⟩ (lt_rounds_add_rate_of_le_rounds source.isLt.le) i) =
          sourceArray.getD i.val 0)
    (hRead : ∀ i, read (1 + before.length) i = sourceArray[i]?)
    (hBlockLevel : next.level.val = source.val +
      (challenges.extract (config.logBatchSize + before.sum)
        (config.logBatchSize + before.sum + arity)).size)
    (hNoncompliant :
      let block := challenges.extract (config.logBatchSize + before.sum)
        (config.logBatchSize + before.sum + arity)
      ¬ IsCompliant (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
        ⟨source.val, by omega⟩ block.size hBlockLevel next.level_le sourceWord next.word
        (fun j => block.getD j.val 0))
    (hNoBad :
      let block := challenges.extract (config.logBatchSize + before.sum)
        (config.logBatchSize + before.sum + arity)
      ¬ FoldingBadEvent (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
        ⟨source.val, by omega⟩ block.size hBlockLevel next.level_le sourceWord
        (fun j => block.getD j.val 0))
    (hSuffix : CompliantQueryPath hDomain read challenges after (1 + before.length + 1)
      (config.logBatchSize + before.sum + arity) next terminal)
    (hTerminalSize : terminalArray.size = 2 ^ config.logTerminalLength)
    (hTerminalIndexed : ∀ i, terminal.word (terminal.point i) = terminalArray.getD i.val 0)
    (hTerminalNoBad : TerminalNoBad config hDomain terminal.level terminal.word challenges) :
    Pr{let qs ← $ᵗ (Fin config.queryCount → Fin (2 ^ config.logLength))}[
      (verifyQueries config gaoMateerTwiddle read terminalArray challenges
        (Array.ofFn (fun i => (qs i).val))).isSome] ≤ config.queryError := by
  let batch := challenges.extract (config.logBatchSize + before.sum)
    (config.logBatchSize + before.sum + arity)
  have hBatch : batch.size = arity := by simp [batch, Array.size_extract_of_le hBudget]
  have hNext : next.level.val = before.sum + arity := by
    change next.level.val = source.val + batch.size at hBlockLevel
    omega
  have hLast : terminal.level.val = config.foldArities.sum := by
    rw [hSuffix.level_eq_add_sum hDomain, hNext, hSchedule, List.sum_append, List.sum_cons]
    omega
  have hWidth : config.logTerminalLength = config.logLength - terminal.level.val :=
    congrArg (config.logLength - ·) hLast.symm
  have hTerminalSize' : terminalArray.size = 2 ^ (config.logLength - terminal.level.val) := by
    simpa only [hWidth] using hTerminalSize
  cases hRepeat : terminalRepetitionDecision config gaoMateerTwiddle terminalArray challenges with
  | none =>
    rw [prob_verifyQueries config gaoMateerTwiddle read terminalArray challenges hConfig
      hChallenges hTerminalSize, hRepeat]
    simp
  | some value =>
    have hTerminalExact := terminal_word_mem_code_of_decision config hDomain terminal.level hLast
      terminal.level_le terminal.word terminalArray challenges hChallenges hTerminalIndexed
      hTerminalNoBad hRepeat
    let fold := foldWord gaoMateerTwiddle (config.logLength - source.val) sourceArray batch
    let bad : Finset (Fin (2 ^ config.logLength)) := Finset.univ.filter (fun i =>
      let q := querySuffixIndex (next.level_le.trans (Nat.le_add_right _ _)) i
      fold.getD q.val 0 ≠ next.decoded (next.point q))
    have hReject : ∀ i ∈ bad, checkQuery config gaoMateerTwiddle read terminalArray challenges
        i.val = none := by
      intro i hi
      have hDiff := (Finset.mem_filter.mp hi).2
      apply checkQuery_eq_none_of_querySuffix_disagreement hDomain config rfl read challenges
        before after arity hSchedule hBudget sourceArray terminalArray next terminal hNext
        hSourceSize hRead hSuffix hTerminalSize' hTerminalIndexed hTerminalExact i
      simpa only [fold, batch, hSource] using hDiff
    have hCount := codeDistance_mul_le_two_mul_card_bad_querySuffixIndices hDomain source next
      sourceWord sourceArray batch hBlockLevel hSourceIndexed hNoncompliant hNoBad
    change codeDistance (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain) next.level *
      2 ^ next.level.val ≤ 2 * bad.card at hCount
    have hLength : 2 ^ (config.logLength - next.level.val) * 2 ^ next.level.val =
        2 ^ config.logLength := by
      rw [Config.logLength, ← pow_add,
        Nat.sub_add_cancel (next.level_le.trans (Nat.le_add_right _ _))]
    have hDim : 2 ^ (config.logDimension - next.level.val) * 2 ^ next.level.val =
        2 ^ config.logDimension := by
      rw [← pow_add, Nat.sub_add_cancel next.level_le]
    have hBadCount : 2 ^ config.logLength - 2 ^ config.logDimension ≤ 2 * bad.card := by
      calc
        2 ^ config.logLength - 2 ^ config.logDimension =
            (2 ^ (config.logLength - next.level.val) -
              2 ^ (config.logDimension - next.level.val)) * 2 ^ next.level.val := by
          rw [Nat.sub_mul, hLength, hDim]
        _ ≤ codeDistance (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain) next.level *
            2 ^ next.level.val := by
          rw [codeDistance_eq (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
            next.level next.level_le]
          exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        _ ≤ 2 * bad.card := hCount
    exact prob_verifyQueries_le_of_half_distance_rejected config gaoMateerTwiddle read
      terminalArray challenges hConfig hChallenges hTerminalSize bad hReject hBadCount

end Binius.Binius64.AdditiveFri
