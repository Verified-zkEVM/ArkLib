/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

import ArkLib.Data.Probability.Distinct

/-!
# Checks for uniform subsets

Two distinct probes of a four-point domain must fail if only one position passes.

Parts of this file were produced with OpenAI Codex.
-/

open OracleComp Finset
open scoped ENNReal

-- Sampling a pair with replacement would give 1/4 and 1/16 in these two cases.
local instance : Nonempty {s : Finset (Fin 4) // s.card = 2} := ⟨⟨{0, 1}, by decide⟩⟩

example : Pr{let s ← $ᵗ {s : Finset (Fin 4) // s.card = 2}}[s.val ⊆ {0, 1}] =
    (1 / 6 : ℝ≥0∞) := by
  rw [Probability.prob_uniform_subset]
  norm_num [Nat.choose]

example : Pr{let s ← $ᵗ {s : Finset (Fin 4) // s.card = 2}}[s.val ⊆ {0}] = 0 := by
  rw [Probability.prob_uniform_subset]
  norm_num [Nat.choose]

-- Exactly one successful unordered pair, compared with four of the sixteen ordered pairs.
example : Pr{let s ← $ᵗ {s : Finset (Fin 4) // s.card = 2}}[s.val ⊆ {0, 1}] <
    Pr{let xs ← $ᵗ (Fin 2 → Fin 4)}[∀ i, xs i ∈ ({0, 1} : Finset (Fin 4))] := by
  rw [Probability.prob_uniform_subset, Probability.prob_uniform_pi_mem_finset_eq]
  norm_num [Nat.choose]
  by_contra! h
  have h' := ENNReal.toReal_mono (by finiteness) h
  norm_num at h'

-- The empty sample always passes.
local instance : Nonempty {s : Finset (Fin 4) // s.card = 0} := ⟨⟨∅, rfl⟩⟩

example : Pr{let s ← $ᵗ {s : Finset (Fin 4) // s.card = 0}}[s.val ⊆ ∅] = 1 := by
  rw [Probability.prob_uniform_subset]
  simp
