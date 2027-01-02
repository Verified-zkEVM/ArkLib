/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Fri.QuerySelection
public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Suffix.FriTrace

/-!
# The oracle query trace

The pre-query prefix fixes the oracle words and the challenges used by each block.
With no folding bad event in the committed blocks, these data instantiate the FRI
query trace used in the last-noncompliant-block argument.

## Main definitions

* `SuffixPrefix.Reachable.indexedWord`
* `consumed`
* `SuffixPrefix.Reachable.blockBadEvent`

## Main statements

* `prefix_level_le`
* `prefix_level_lt`
* `wordArray_getD_size`
* `SuffixPrefix.Reachable.indexedWord_level`
* `SuffixPrefix.Reachable.indexedWord_symbols`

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

private theorem take_sum_le (xs : List ℕ) (i : ℕ) : (xs.take i).sum ≤ xs.sum := by
  have hSum := congrArg List.sum (List.take_append_drop i xs)
  simp only [List.sum_append] at hSum
  omega

/-- Each scheduled prefix folding depth does not exceed the log dimension. -/
theorem prefix_level_le (hValid : config.isValid = true) (i : ℕ) :
    (config.foldArities.take i).sum ≤ config.logDimension :=
  (take_sum_le config.foldArities i).trans (of_decide_eq_true (Bool.and_eq_true_iff.mp hValid).2)

/-- Each scheduled prefix folding depth stays below the `128`-bit GHASH domain bound. -/
theorem prefix_level_lt (hValid : config.isValid = true)
    (hDomain : config.logLength < 128) (i : ℕ) :
    (config.foldArities.take i).sum < 128 := by
  have hLevel := prefix_level_le hValid i
  have hDim : config.logDimension ≤ config.logLength := Nat.le_add_right _ _
  omega

/-- Size of the `i`-th committed word array in terms of the remaining domain exponent. -/
theorem wordArray_getD_size (h : SuffixPrefix.Reachable Ghash config [] p)
    (hValid : config.isValid = true) (i : ℕ) (hi : i ≤ config.foldArities.length) :
    (p.wordArrays[i]?.getD #[]).size =
      2 ^ (config.logDimension + config.logInvRate - (config.foldArities.take i).sum) := by
  obtain ⟨word, hGet, hSize⟩ := h.wordArray_size_at hValid i hi
  simpa [hGet, AdditiveFri.Config.logLength] using hSize

/-- Interpret the `i`-th commitment as a word on the corresponding Gao–Mateer domain. -/
def SuffixPrefix.Reachable.indexedWord (h : Reachable Ghash config [] p)
    (hValid : config.isValid = true) (hDomain : config.logLength < 128)
    (i : ℕ) (hi : i ≤ config.foldArities.length) :
    AdditiveFri.IndexedGaoMateerWord config.logDimension config.logInvRate where
  level := ⟨(config.foldArities.take i).sum, prefix_level_lt hValid hDomain i⟩
  level_le := prefix_level_le hValid i
  symbols := p.wordArrays[i]?.getD #[]
  size_eq := wordArray_getD_size h hValid i hi

/-- The level of a committed word counts exactly the scheduled RS folds so far. -/
theorem SuffixPrefix.Reachable.indexedWord_level (h : Reachable Ghash config [] p)
    (hValid : config.isValid = true) (hDomain : config.logLength < 128)
    (i : ℕ) (hi : i ≤ config.foldArities.length) :
    (h.indexedWord hValid hDomain i hi).level.val = (config.foldArities.take i).sum := by
  unfold indexedWord
  rfl

/-- The symbols stored in an indexed word are those of the corresponding prefix word array. -/
theorem SuffixPrefix.Reachable.indexedWord_symbols (h : Reachable Ghash config [] p)
    (hValid : config.isValid = true) (hDomain : config.logLength < 128)
    (i : ℕ) (hi : i ≤ config.foldArities.length) :
    (h.indexedWord hValid hDomain i hi).symbols = p.wordArrays[i]?.getD #[] := by
  unfold indexedWord
  rfl

/-- Words used by the typed FRI analysis answer the same reads as the oracle. -/
theorem SuffixPrefix.Reachable.read_indexedWord (h : Reachable Ghash config [] p)
    (hValid : config.isValid = true) (hDomain : config.logLength < 128)
    (input : Word Ghash config.logInputLength) (i : ℕ) (hi : i ≤ config.foldArities.length)
    (j : ℕ) :
    p.reader input (i + 1) j = (h.indexedWord hValid hDomain i hi).symbols[j]? := by
  obtain ⟨word, hGet, _, hRead⟩ := h.word_at hValid input i hi
  simpa [indexedWord, hGet] using hRead j

/-- The last word in the indexed trace is the one read in full by the verifier. -/
theorem SuffixPrefix.Reachable.indexedWord_last (h : Reachable Ghash config [] p)
    (hValid : config.isValid = true) (hDomain : config.logLength < 128) :
    p.wordArrays.back? =
      some (h.indexedWord hValid hDomain config.foldArities.length le_rfl).symbols := by
  obtain ⟨word, hGet, _⟩ := h.wordArray_size_at hValid config.foldArities.length le_rfl
  rw [Array.back?_eq_getElem?, h.wordArrays_size hValid, Nat.add_sub_cancel]
  simp [indexedWord, hGet]

/-- Number of field challenges consumed before the `i`-th commitment. -/
def consumed (config : AdditiveFri.Config) (i : ℕ) : ℕ :=
  config.logBatchSize + (config.foldArities.take i).sum

private theorem consumed_succ (i : ℕ) (hi : i < config.foldArities.length) :
    consumed config (i + 1) = consumed config i + config.foldArities[i] := by
  unfold consumed
  rw [List.take_succ_eq_append_getElem hi, List.sum_append, List.sum_singleton, Nat.add_assoc]

private theorem consumed_budget (h : SuffixPrefix.Reachable Ghash config [] p)
    (hValid : config.isValid = true) (i : ℕ) : consumed config i ≤ p.challenges.size := by
  have hCount : p.challenges.size = config.challengeCount := by simpa using h.field_count
  rw [hCount, AdditiveFri.Config.challengeCount]
  exact Nat.add_le_add_left (prefix_level_le hValid i) _

/-- Each committed word step advances the domain level by the scheduled block arity. -/
theorem indexedWord_step (h : SuffixPrefix.Reachable Ghash config [] p)
    (hValid : config.isValid = true) (hDomain : config.logLength < 128)
    (i : ℕ) (hi : i < config.foldArities.length) :
    (h.indexedWord hValid hDomain (i + 1) hi).level.val =
      (h.indexedWord hValid hDomain i (Nat.le_of_lt hi)).level.val +
        (p.challenges.extract (consumed config i)
          (consumed config i + config.foldArities[i])).size := by
  have hBudget := consumed_budget h hValid (i + 1)
  rw [consumed_succ i hi] at hBudget
  rw [Array.size_extract_of_le hBudget, Nat.add_sub_cancel_left]
  change (config.foldArities.take (i + 1)).sum =
    (config.foldArities.take i).sum + config.foldArities[i]
  rw [List.take_succ_eq_append_getElem hi, List.sum_append, List.sum_singleton]

variable [NeZero config.logInvRate]

/-- The folding bad event of committed block `i`, using the oracle-layer source word and
the field challenges sampled between its commitment and the next commitment. -/
noncomputable def SuffixPrefix.Reachable.blockBadEvent (h : Reachable Ghash config [] p)
    (hValid : config.isValid = true) (hDomain : config.logLength < 128)
    (i : Fin config.foldArities.length) : Prop :=
  let source := h.indexedWord hValid hDomain i.val (Nat.le_of_lt i.isLt)
  let next := h.indexedWord hValid hDomain (i.val + 1) i.isLt
  let block := p.challenges.extract (consumed config i.val)
    (consumed config i.val + config.foldArities[i])
  FoldingBadEvent (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
    source.level block.size (indexedWord_step h hValid hDomain i.val i.isLt)
    next.level_le (source.word hDomain) (fun j => block.getD j.val 0)

private theorem queryTrace_drop (h : SuffixPrefix.Reachable Ghash config [] p)
    (hValid : config.isValid = true) (hDomain : config.logLength < 128)
    (input : Word Ghash config.logInputLength)
    (hNoBad : ∀ i, ¬ h.blockBadEvent hValid hDomain i) (rest : List ℕ)
    (i : ℕ) (hi : i ≤ config.foldArities.length) (hDrop : config.foldArities.drop i = rest) :
    AdditiveFri.QueryTrace hDomain (p.reader input) p.challenges rest (i + 1) (consumed config i)
      (h.indexedWord hValid hDomain i hi)
      (h.indexedWord hValid hDomain config.foldArities.length le_rfl) := by
  induction rest generalizing i with
  | nil =>
    have hLen := congrArg List.length hDrop
    simp only [List.length_drop, List.length_nil] at hLen
    have hEq : i = config.foldArities.length := by omega
    subst i
    exact .nil _ _ _
  | cons arity rest ih =>
    have hLen := congrArg List.length hDrop
    simp only [List.length_drop, List.length_cons] at hLen
    have hi' : i < config.foldArities.length := by omega
    rw [List.drop_eq_getElem_cons hi'] at hDrop
    obtain ⟨hArity, hDrop'⟩ := List.cons.inj hDrop
    subst arity
    have hPos := (Bool.and_eq_true_iff.mp hValid).1
    have hPositive : 0 < config.foldArities[i] := by
      have h := List.all_eq_true.mp hPos _ (List.getElem_mem hi')
      exact of_decide_eq_true h
    have hTail := ih (i + 1) hi' hDrop'
    have hBudget := consumed_budget h hValid (i + 1)
    rw [consumed_succ i hi'] at hTail hBudget
    exact .cons hPositive hBudget (indexedWord_step h hValid hDomain i hi')
      (h.read_indexedWord hValid hDomain input i hi) (hNoBad ⟨i, hi'⟩) hTail

/-- With no folding bad event in the committed RS blocks, the reachable prefix gives
the typed FRI query trace, including its actual reader and challenge slices. -/
theorem SuffixPrefix.Reachable.queryTrace (h : Reachable Ghash config [] p)
    (hValid : config.isValid = true) (hDomain : config.logLength < 128)
    (input : Word Ghash config.logInputLength) (hNoBad : ∀ i, ¬ h.blockBadEvent hValid hDomain i) :
    AdditiveFri.QueryTrace hDomain (p.reader input) p.challenges config.foldArities 1
      config.logBatchSize
      (h.indexedWord hValid hDomain 0 (Nat.zero_le _))
      (h.indexedWord hValid hDomain config.foldArities.length le_rfl) := by
  simpa only [consumed, List.take_zero, List.sum_nil, Nat.add_zero] using
    queryTrace_drop h hValid hDomain input hNoBad config.foldArities 0 (Nat.zero_le _) rfl

end Binius.Binius64.LiftedMultiOpening.Suffix
