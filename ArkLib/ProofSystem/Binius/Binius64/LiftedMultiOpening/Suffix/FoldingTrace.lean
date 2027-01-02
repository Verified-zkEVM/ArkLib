/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Suffix.FoldingState
public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Suffix.QueryTrace

/-!
# Folding bad events on the committed trace

At the query draw, the incremental event for each completed RS block agrees with
the event in the typed FRI query trace.

## Main definitions

* `SuffixPrefix.Reachable.scalarFoldBlockAt`
* `SuffixPrefix.Reachable.terminalScalarFoldBlock`

## Main statements

* `SuffixPrefix.Reachable.blockBadEvent_iff_scalarFoldBlockAt_bad`
* `SuffixPrefix.Reachable.terminalNoBad_iff`
* `SuffixPrefix.Reachable.not_blockBadEvent_of_not_foldingBad`
* `SuffixPrefix.Reachable.terminalNoBad_of_not_foldingBad`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.LiftedMultiOpening.Suffix

open AdditiveNTT BinaryBasefold
open scoped Binius.Binius64

local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
local instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
local instance : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
  ⟨linearIndependent_gaoMateerBasis⟩
local instance : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩

variable {config : AdditiveFri.Config} {p : SuffixPrefix Ghash}

private theorem committed_word_index (h : SuffixPrefix.Reachable Ghash config [] p)
    (hValid : config.isValid = true) (i : ℕ) (hi : i ≤ config.foldArities.length) :
    i < p.words.size := by
  have hCount := h.wordArrays_size hValid
  rw [SuffixPrefix.wordArrays, Array.size_map] at hCount
  omega

/-- Use a scheduled commitment as the fixed input to a scalar block, including the
residual terminal block when the index is the last commitment. -/
@[no_expose]
def SuffixPrefix.Reachable.scalarFoldBlockAt (h : Reachable Ghash config [] p)
    (hValid : config.isValid = true) (i : ℕ) (hi : i ≤ config.foldArities.length)
    (width : ℕ) (hEnd : (config.foldArities.take i).sum + width ≤ config.logDimension) :
    ScalarFoldBlock config :=
  let j : Fin p.words.size := ⟨i, committed_word_index h hValid i hi⟩
  ScalarFoldBlock.ofPrefix p j (config.foldArities.take i).sum width hEnd
    (h.wordLogLength_at hValid j)

private theorem scalarFoldBlockAt_eq_lookup (h : SuffixPrefix.Reachable Ghash config [] p)
    (hValid : config.isValid = true) (i : ℕ) (hi : i ≤ config.foldArities.length)
    (width : ℕ) (hWidth : blockWidthAt config i = width)
    (hEnd : (config.foldArities.take i).sum + width ≤ config.logDimension) :
    p.scalarBlockAt hValid i = some (h.scalarFoldBlockAt hValid i hi width hEnd) := by
  subst width
  let j : Fin p.words.size := ⟨i, committed_word_index h hValid i hi⟩
  exact p.scalarBlockAt_eq_ofPrefix hValid j hi (h.wordLogLength_at hValid j)

variable [NeZero config.logInvRate]

omit [NeZero config.logInvRate] in
private theorem indexedWord_symbols (h : SuffixPrefix.Reachable Ghash config [] p)
    (hValid : config.isValid = true) (hDomain : config.logLength < 128)
    (i : ℕ) (hi : i ≤ config.foldArities.length) :
    (h.indexedWord hValid hDomain i hi).symbols =
      Array.ofFn (p.words[i]'(committed_word_index h hValid i hi)).2 := by
  rw [h.indexedWord_symbols hValid hDomain i hi]
  unfold SuffixPrefix.wordArrays
  rw [Array.getElem?_map, getElem?_pos p.words i (committed_word_index h hValid i hi)]
  rfl

private theorem point_eq_getD {n m : ℕ} (word : Word Ghash n) (h : m = n)
    (j : Fin (2 ^ m)) :
    word (Fin.cast (congrArg (2 ^ ·) h) j) = (Array.ofFn word).getD j.val 0 := by
  subst m
  have hj : j.val < (Array.ofFn word).size := by simp
  rw [Array.getD_eq_getD_getElem?, getElem?_pos (Array.ofFn word) j.val hj, Option.getD_some,
    Array.getElem_ofFn]
  rfl

private theorem scalarFoldBlockAt_typedWord (h : SuffixPrefix.Reachable Ghash config [] p)
    (hValid : config.isValid = true) (hDomain : config.logLength < 128)
    (i : ℕ) (hi : i ≤ config.foldArities.length)
    (width : ℕ) (hEnd : (config.foldArities.take i).sum + width ≤ config.logDimension) :
    (h.scalarFoldBlockAt hValid i hi width hEnd).typedWord hDomain =
      (h.indexedWord hValid hDomain i hi).word hDomain := by
  unfold ScalarFoldBlock.typedWord AdditiveFri.IndexedGaoMateerWord.word
  simp only [indexedWord_symbols h hValid hDomain i hi]
  funext x
  exact point_eq_getD _
    (h.wordLogLength_at hValid ⟨i, committed_word_index h hValid i hi⟩).symm _

private theorem scalarFoldBlockAt_bad_iff (h : SuffixPrefix.Reachable Ghash config [] p)
    (hValid : config.isValid = true) (hDomain : config.logLength < 128)
    (i : ℕ) (hi : i ≤ config.foldArities.length)
    (width : ℕ) (hEnd : (config.foldArities.take i).sum + width ≤ config.logDimension) :
    let scalar := h.scalarFoldBlockAt hValid i hi width hEnd
    let source := h.indexedWord hValid hDomain i hi
    let cs := scalar.challenges p.challenges
    ∀ (dest : Fin 128) (hDest : dest.val = source.level.val + cs.size)
      (hDestLe : dest.val ≤ config.logDimension),
      scalar.bad hDomain p.challenges ↔
        FoldingBadEvent (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
          source.level cs.size hDest hDestLe (source.word hDomain) (fun j => cs.getD j.val 0) := by
  intro scalar source cs dest hDest hDestLe
  have hCount : p.challenges.size = config.challengeCount := by simpa using h.field_count
  have hBudget : config.logBatchSize + (config.foldArities.take i).sum + width ≤
      p.challenges.size := by
    rw [hCount, AdditiveFri.Config.challengeCount]
    omega
  have hFull : cs.size = scalar.width := by
    change (p.challenges.extract (config.logBatchSize + (config.foldArities.take i).sum)
      (config.logBatchSize + (config.foldArities.take i).sum + width)).size = width
    rw [Array.size_extract_of_le hBudget, Nat.add_sub_cancel_left]
  let fullDest : Fin 128 := ⟨scalar.start + scalar.width,
    (scalar.end_le.trans (Nat.le_add_right _ _)).trans_lt hDomain⟩
  have hStart : source.level.val = scalar.start := rfl
  have hEq : dest = fullDest := Fin.ext (by simpa [hFull, hStart, fullDest] using hDest)
  subst dest
  have hFullIff (k : ℕ) (hk : k = scalar.width) (hWidth : k ≤ scalar.width)
      (hLevel : fullDest.val = source.level.val + k) :
      scalar.badAt hDomain k hWidth (fun j => cs.getD j.val 0) ↔
        FoldingBadEvent (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
          source.level k hLevel hDestLe (source.word hDomain) (fun j => cs.getD j.val 0) := by
    subst k
    have hTyped := scalarFoldBlockAt_typedWord h hValid hDomain i hi width hEnd
    change scalar.typedWord hDomain = source.word hDomain at hTyped
    rw [← hTyped]
    exact scalar.badAt_full_iff hDomain (fun j => cs.getD j.val 0)
  exact hFullIff cs.size hFull hFull.le hDest

/-! ### Block bad-event equivalence -/
/-- The completed incremental event and the event used by the query trace refer to
the same source word, destination, and challenge slice. -/
theorem SuffixPrefix.Reachable.blockBadEvent_iff_scalarFoldBlockAt_bad
    (h : Reachable Ghash config [] p) (hValid : config.isValid = true)
    (hDomain : config.logLength < 128) (i : Fin config.foldArities.length)
    (hEnd : (config.foldArities.take i.val).sum + config.foldArities[i] ≤ config.logDimension) :
    h.blockBadEvent hValid hDomain i ↔
      (h.scalarFoldBlockAt hValid i.val (Nat.le_of_lt i.isLt)
        config.foldArities[i] hEnd).bad hDomain p.challenges := by
  exact (scalarFoldBlockAt_bad_iff h hValid hDomain i.val (Nat.le_of_lt i.isLt)
    config.foldArities[i] hEnd (h.indexedWord hValid hDomain (i.val + 1) i.isLt).level
    (indexedWord_step h hValid hDomain i.val i.isLt)
    (h.indexedWord hValid hDomain (i.val + 1) i.isLt).level_le).symm

omit [NeZero config.logInvRate] in
private theorem terminalEnd_le (hValid : config.isValid = true) :
    (config.foldArities.take config.foldArities.length).sum +
      (config.logDimension - config.foldArities.sum) ≤ config.logDimension := by
  have hSum := prefix_level_le hValid config.foldArities.length
  rw [List.take_length] at hSum ⊢
  omega

/-- The last commitment is the input to the residual fold to the repetition code. -/
@[no_expose]
def SuffixPrefix.Reachable.terminalScalarFoldBlock (h : Reachable Ghash config [] p)
    (hValid : config.isValid = true) : ScalarFoldBlock config :=
  h.scalarFoldBlockAt hValid config.foldArities.length le_rfl
    (config.logDimension - config.foldArities.sum) (terminalEnd_le hValid)

/-- The completed residual scalar block has no bad event exactly when the terminal
condition used by the FRI query analysis holds for the last committed word. -/
theorem SuffixPrefix.Reachable.terminalNoBad_iff (h : Reachable Ghash config [] p)
    (hValid : config.isValid = true) (hDomain : config.logLength < 128) :
    let terminal := h.indexedWord hValid hDomain config.foldArities.length le_rfl
    AdditiveFri.TerminalNoBad config hDomain terminal.level (terminal.word hDomain) p.challenges ↔
      ¬ (h.terminalScalarFoldBlock hValid).bad hDomain p.challenges := by
  intro terminal
  let scalar := h.terminalScalarFoldBlock hValid
  let dest : Fin 128 := ⟨config.logDimension, (Nat.le_add_right _ _).trans_lt hDomain⟩
  let batch := p.challenges.extract (config.logBatchSize + config.foldArities.sum)
    p.challenges.size
  have hCount : p.challenges.size = config.challengeCount := by simpa using h.field_count
  have hSum := prefix_level_le hValid config.foldArities.length
  rw [List.take_length] at hSum
  have hBatch : scalar.challenges p.challenges = batch := by
    change p.challenges.extract
        (config.logBatchSize + (config.foldArities.take config.foldArities.length).sum)
        (config.logBatchSize + (config.foldArities.take config.foldArities.length).sum +
          (config.logDimension - config.foldArities.sum)) = _
    rw [List.take_length]
    change p.challenges.extract _ _ = p.challenges.extract _ p.challenges.size
    congr 1
    rw [hCount, AdditiveFri.Config.challengeCount]
    omega
  have hFinal : config.logDimension = terminal.level.val + batch.size := by
    change config.logDimension = (config.foldArities.take config.foldArities.length).sum +
      (p.challenges.extract (config.logBatchSize + config.foldArities.sum) p.challenges.size).size
    rw [List.take_length, Array.size_extract_of_le le_rfl, hCount,
      AdditiveFri.Config.challengeCount]
    omega
  have hIff : ∀ hEnd : dest.val = terminal.level.val + (scalar.challenges p.challenges).size,
      scalar.bad hDomain p.challenges ↔
        FoldingBadEvent (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
          terminal.level (destIdx := dest) _ hEnd le_rfl (terminal.word hDomain)
          (fun j => (scalar.challenges p.challenges).getD j.val 0) :=
    fun hEnd => scalarFoldBlockAt_bad_iff h hValid hDomain config.foldArities.length le_rfl
      (config.logDimension - config.foldArities.sum) (terminalEnd_le hValid) dest hEnd le_rfl
  rw [hBatch] at hIff
  exact ⟨fun hNone hBad => hNone hFinal ((hIff hFinal).mp hBad),
    fun hNone hEnd hBad => hNone ((hIff hEnd).mpr hBad)⟩

/-- If no bad event is recorded at the query draw, none of the completed committed blocks
has a bad event in the typed FRI trace. -/
theorem SuffixPrefix.Reachable.not_blockBadEvent_of_not_foldingBad
    (h : Reachable Ghash config [] p) (hValid : config.isValid = true)
    (hDomain : config.logLength < 128) (input : Word Ghash config.logInputLength)
    (hGood : ¬ p.foldingBad hValid hDomain input) (i : Fin config.foldArities.length) :
    ¬ h.blockBadEvent hValid hDomain i := by
  have hi := Nat.le_of_lt i.isLt
  let j : Fin p.words.size := ⟨i.val, committed_word_index h hValid i.val hi⟩
  have hWidth : blockWidthAt config i.val = config.foldArities[i] := by
    simp [blockWidthAt]
  have hEnd : (config.foldArities.take i.val).sum + config.foldArities[i] ≤
      config.logDimension := by
    rw [← hWidth]
    exact commitLevel_add_width_le_dimension config hValid i.val hi
  intro hBad
  exact hGood (Or.inr ⟨j, _, scalarFoldBlockAt_eq_lookup h hValid i.val hi _ hWidth hEnd,
    (h.blockBadEvent_iff_scalarFoldBlockAt_bad hValid hDomain i hEnd).mp hBad⟩)

/-- If no bad event is recorded at the query draw, the committed terminal word has no
folding bad event in its residual block. -/
theorem SuffixPrefix.Reachable.terminalNoBad_of_not_foldingBad
    (h : Reachable Ghash config [] p) (hValid : config.isValid = true)
    (hDomain : config.logLength < 128) (input : Word Ghash config.logInputLength)
    (hGood : ¬ p.foldingBad hValid hDomain input) :
    let terminal := h.indexedWord hValid hDomain config.foldArities.length le_rfl
    AdditiveFri.TerminalNoBad config hDomain terminal.level (terminal.word hDomain)
      p.challenges := by
  apply (h.terminalNoBad_iff hValid hDomain).mpr
  let i := config.foldArities.length
  let j : Fin p.words.size := ⟨i, committed_word_index h hValid i le_rfl⟩
  have hWidth : blockWidthAt config i = config.logDimension - config.foldArities.sum := by
    simp [i, blockWidthAt]
  intro hBad
  exact hGood (Or.inr ⟨j, h.terminalScalarFoldBlock hValid,
    scalarFoldBlockAt_eq_lookup h hValid i le_rfl _ hWidth (terminalEnd_le hValid), hBad⟩)

end Binius.Binius64.LiftedMultiOpening.Suffix
