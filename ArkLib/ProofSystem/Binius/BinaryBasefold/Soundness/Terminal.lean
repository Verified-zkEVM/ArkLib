/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao
-/
module

public import ArkLib.ProofSystem.Binius.BinaryBasefold.Soundness.FoldDistance
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Soundness.Incremental

/-!
# Exact code membership after a successful terminal fold

Outside the completed folding bad event, a fold that reaches the destination code
must start in the source code. In particular, a terminal repetition test cannot accept
an out-of-code terminal word outside that event. For the last challenge, the incremental
folding bound therefore also bounds the probability of a terminal repetition.

## Main statements

* `Binius.BinaryBasefold.mem_code_of_iteratedFold_mem_code_of_not_badEvent`: outside
  `FoldingBadEvent`, a fold landing in the destination code must originate from a source codeword.
* `Binius.BinaryBasefold.mem_code_of_iteratedFold_eq_const_of_not_badEvent`: specialization to a
  constant (repetition) terminal word.
* `Binius.BinaryBasefold.prob_terminal_repetition_le_of_not_incremental_badEvent`: probability
  bound `|sDomain j| / |L|` for an out-of-code word folding to a repetition word on the final
  challenge.

## References

* [Diamond, B. E. and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.BinaryBasefold

open AdditiveNTT Code Finset OracleSpec OracleComp ProbabilityTheory Probability
open scoped ENNReal

variable {r : ℕ} [NeZero r]
variable {L : Type} [Field L] [Fintype L] [DecidableEq L]
variable (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q] [Fact (Fintype.card 𝔽q = 2)]
  [Algebra 𝔽q L]
variable (β : Fin r → L) [Fact (LinearIndependent 𝔽q β)] [Fact (β 0 = 1)]
variable {ℓ 𝓡 : ℕ} [NeZero 𝓡]
variable {hRate : ℓ + 𝓡 < r}

omit [Fintype 𝔽q] in
local instance [Finite 𝔽q] : Fact (Nat.Prime (ringChar 𝔽q)) := ⟨CharP.prime_ringChar 𝔽q⟩

/-- A fold reaching a codeword outside the completed bad event must start from a codeword. -/
theorem mem_code_of_iteratedFold_mem_code_of_not_badEvent (i : Fin ℓ) (steps : ℕ)
    {j : Fin r} (hj : j.val = i.val + steps) (hjLe : j ≤ ℓ)
    (f : OracleFunction 𝔽q β (h_ℓ_add_R_rate := hRate) ⟨i.val, by omega⟩)
    (challenges : Fin steps → L)
    (hFold : iteratedFold 𝔽q β ⟨i.val, by omega⟩ steps hj hjLe f challenges ∈
      code 𝔽q β (h_ℓ_add_R_rate := hRate) j)
    (hNoBad : ¬ FoldingBadEvent 𝔽q β ⟨i.val, by omega⟩ steps hj hjLe f challenges) :
    f ∈ code 𝔽q β (h_ℓ_add_R_rate := hRate) ⟨i.val, by omega⟩ := by
  classical
  let start : Fin r := ⟨i.val, by omega⟩
  let ff := iteratedFold 𝔽q β start steps hj hjLe f challenges
  by_cases hClose : FiberwiseClose 𝔽q β start steps hj hjLe f
  · obtain ⟨g, ⟨hg, hDist, hDecode⟩, _⟩ :=
      exists_unique_codeword_of_fiberwiseClose 𝔽q β start steps hj hjLe f hClose
    let fg := iteratedFold 𝔽q β start steps hj hjLe g challenges
    have hgFold : fg ∈ code 𝔽q β (h_ℓ_add_R_rate := hRate) j :=
      iteratedFold_mem_code 𝔽q β start steps hj hjLe ⟨g, hg⟩ challenges
    have hCard : 2 * pairFiberwiseDistance 𝔽q β start steps hj hjLe f g <
        codeDistance 𝔽q β (h_ℓ_add_R_rate := hRate) j := by
      rw [← hDist]
      unfold FiberwiseClose at hClose
      exact_mod_cast hClose
    have hDistLe : hammingDist ff fg ≤ pairFiberwiseDistance 𝔽q β start steps hj hjLe f g :=
      Finset.card_le_card (disagreementSet_iteratedFold_subset_fiberwiseDisagreementSet
        𝔽q β i steps hj hjLe f g challenges)
    have hEq : ff = fg := by
      apply Code.eq_of_lt_dist hFold hgFold
      change hammingDist ff fg < codeDistance 𝔽q β (h_ℓ_add_R_rate := hRate) j
      omega
    have hPreserves : fiberwiseDisagreementSet 𝔽q β start steps hj hjLe f g ⊆
        disagreementSet 𝔽q β j rfl ff fg := by
      unfold FoldingBadEvent at hNoBad
      simp only [show FiberwiseClose 𝔽q β (h_ℓ_add_R_rate := hRate)
        ⟨i.val, by omega⟩ steps hj hjLe f from hClose, ↓reduceDIte,
        not_not] at hNoBad
      rw [← hDecode] at hNoBad
      exact hNoBad
    have hSource : f = g := by
      funext x
      by_contra hDiff
      let y := iteratedQuotientMap 𝔽q β hRate (i := start) (k := steps) hj hjLe x
      have hy : y ∈ fiberwiseDisagreementSet 𝔽q β start steps hj hjLe f g :=
        (mem_fiberwiseDisagreementSet_iff 𝔽q β start steps hj hjLe f g y).2 ⟨x, rfl, hDiff⟩
      have hFoldedDiff := hPreserves hy
      simp [disagreementSet, hEq] at hFoldedDiff
    rw [hSource]
    exact hg
  · exfalso
    apply hNoBad
    unfold FoldingBadEvent
    rw [dite_eq_right (show ¬ FiberwiseClose 𝔽q β (h_ℓ_add_R_rate := hRate)
      ⟨i.val, by omega⟩ steps hj hjLe f from hClose)]
    unfold UniqueDecodingClose
    rw [Code.distFromCode_of_mem _ hFold, mul_zero]
    exact_mod_cast codeDistance_pos 𝔽q β (h_ℓ_add_R_rate := hRate) j

/-- If the terminal fold is a repetition word, the terminal oracle was an exact
Reed–Solomon codeword unless the completed folding bad event occurred. -/
theorem mem_code_of_iteratedFold_eq_const_of_not_badEvent (i : Fin ℓ) (steps : ℕ)
    {j : Fin r} (hj : j.val = i.val + steps) (hjLe : j ≤ ℓ)
    (f : OracleFunction 𝔽q β (h_ℓ_add_R_rate := hRate) ⟨i.val, by omega⟩)
    (challenges : Fin steps → L) (value : L)
    (hRepeat : iteratedFold 𝔽q β ⟨i.val, by omega⟩ steps hj hjLe f challenges =
      fun _ => value)
    (hNoBad : ¬ FoldingBadEvent 𝔽q β ⟨i.val, by omega⟩ steps hj hjLe f challenges) :
    f ∈ code 𝔽q β (h_ℓ_add_R_rate := hRate) ⟨i.val, by omega⟩ := by
  apply mem_code_of_iteratedFold_mem_code_of_not_badEvent 𝔽q β i steps hj hjLe f challenges
    _ hNoBad
  rw [hRepeat]
  exact const_mem_code 𝔽q β (h_ℓ_add_R_rate := hRate) value

variable [SampleableType L] in
/-- At the final challenge of a terminal folding block, a fixed noncodeword can fold to a
repetition word with probability at most the destination-domain size divided by the field
size, provided the preceding prefix did not already incur a folding bad event. -/
theorem prob_terminal_repetition_le_of_not_incremental_badEvent (i : Fin ℓ) (k : ℕ)
    {mid j : Fin r} (hMid : mid.val = i.val + k) (hj : j.val = i.val + (k + 1))
    (hjLe : j ≤ ℓ)
    (f : OracleFunction 𝔽q β (h_ℓ_add_R_rate := hRate) ⟨i.val, by omega⟩)
    (rPrefix : Fin k → L)
    (hOutside : f ∉ code 𝔽q β (h_ℓ_add_R_rate := hRate) ⟨i.val, by omega⟩)
    (hPrefix : ¬ IncrementalFoldingBadEvent 𝔽q β
      (block_start_idx := ⟨i.val, by omega⟩) (ϑ := k + 1) (midIdx := mid)
      k (by omega) hMid hj hjLe f rPrefix) :
    Pr{let ρ ← $ᵗ L}[
      ∃ value, iteratedFold 𝔽q β ⟨i.val, by omega⟩ (k + 1) hj hjLe f
        (Fin.snoc rPrefix ρ) = fun _ => value] ≤
      (Fintype.card (sDomain 𝔽q β hRate j) : ℝ≥0∞) / Fintype.card L := by
  refine (prEvent_mono ($ᵗ L) _ _ ?_).trans
    (prob_incrementalFoldingBadEvent_fresh_le 𝔽q β
      (h_ℓ_add_R_rate := hRate) (ϑ := k + 1) ⟨i.val, by omega⟩ (midIdx_i := mid)
      (midIdx_i_succ := j) (destIdx := j) k (by omega) hMid (by omega) hj hjLe f rPrefix)
  intro ρ
  rintro ⟨value, hRepeat⟩
  refine ⟨hPrefix, ?_⟩
  by_contra hNoFresh
  have hNoBad : ¬ FoldingBadEvent 𝔽q β ⟨i.val, by omega⟩ (k + 1) hj hjLe f
      (Fin.snoc rPrefix ρ) := fun h =>
    hNoFresh ((incrementalFoldingBadEvent_full_iff 𝔽q β
      ⟨i.val, by omega⟩ rfl hj hjLe f (Fin.snoc rPrefix ρ)).mpr h)
  exact hOutside (mem_code_of_iteratedFold_eq_const_of_not_badEvent
    𝔽q β i (k + 1) hj hjLe f (Fin.snoc rPrefix ρ) value hRepeat hNoBad)

end Binius.BinaryBasefold
