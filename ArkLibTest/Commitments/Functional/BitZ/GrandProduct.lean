/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/
import ArkLib.Commitments.Functional.BitZ.GrandProduct.Soundness
import Mathlib.Data.ZMod.Basic

/-!
# Acceptance tests for BitZ Construction 6.2 and Lemma 6.3

1. Concrete instance `r₁ = 2, r₂ = 1` over `ZMod 17` (`g₀ = 3`, order `16`) with computable `#eval`
   checks of the layer tree, sharp `[K01]` bridge (where `∑ γ_b = 27 ≥ 16` and `f(1, c) = 5` at
   `γ(1) = 0`), and honest round count `totalRounds 2 1 = 6`.
2. Upstream prose round-count discrepancy check at `r₁ = 1, r₂ = 1` (`4 ≠ 3`).
3. False instance detecting the first mismatched layer in the binary product tree (`some 1`).
4. Nontrivial `< 1` soundness error checks over `GF(2)`, `GF(3)`, `ZMod 17`, and `GF(256)`.
5. Axiom check confirming only standard Lean axioms.
-/

namespace ArkLibTest.BitZ.GrandProduct

open _root_.BitZ.GrandProduct

/-- Concrete `r₁ = 2, r₂ = 1` instance over `ZMod 17` with generator `g₀ = 3` (order `16`). -/
private def g0 : ZMod 17 := 3

/-- Exponents `γ = (15, 0, 9, 3)` with `∑ γ_b = 27 ≥ 16`. -/
private def γ : (Fin 2 → Fin 2) → ℕ
  | b => match (b 0).val, (b 1).val with
    | 0, 0 => 15
    | 0, 1 => 0
    | 1, 0 => 9
    | _, _ => 3

/-- Matrix `f(b, c)` with a non-bit entry `5` in row `(0, 1)` where `γ = 0`. -/
private def fMat : (Fin 2 → Fin 2) → (Fin 1 → Fin 2) → ℕ
  | b, c =>
    match (b 0).val, (b 1).val, (c 0).val with
    | 0, 0, 0 => 1
    | 0, 1, 0 => 5
    | 1, 0, 0 => 0
    | 1, 1, 0 => 0
    | 0, 0, _ => 0
    | 0, 1, _ => 2
    | 1, 0, _ => 1
    | _, _, _ => 1

/-- Check the sharp `[K01]` hypothesis holds even though `∑ γ = 27 ≥ 16`. -/
private example : ∀ b c, fMat b c ≤ 1 ∨ γ b = 0 := by
  intro b c
  have h0 : b 0 = 0 ∨ b 0 = 1 := by omega
  have h1 : b 1 = 0 ∨ b 1 = 1 := by omega
  have hc : c 0 = 0 ∨ c 0 = 1 := by omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases hc with hc | hc <;>
    simp [fMat, γ, h0, h1, hc]

/-- Check every column sum stays strictly below `16 = orderOf 3`. -/
private example : ∀ c : Fin 1 → Fin 2, ∑ b : Fin 2 → Fin 2, γ b * fMat b c < 16 := by
  intro c
  have hc : c = (fun _ => c 0) := funext fun j => congrArg c (Subsingleton.elim j 0)
  rw [hc]
  generalize c 0 = c0
  fin_cases c0 <;> decide

/-- Concrete `r₁ = 2, r₂ = 1` leaf table over `ZMod 17`. -/
private def leaf17 : (Fin (2 + 1) → Fin 2) → ZMod 17 :=
  bitzLeaf (fun b => g0 ^ γ b) (fun z => (fMat (splitLeft z) (splitRight z) : ZMod 17))

/-- Computable column product check at `L₀`. -/
private def colProd (c : Fin 1 → Fin 2) : ZMod 17 :=
  prefixLayer leaf17 0 (by omega) (castIdx (Nat.zero_add 1).symm c)

#eval (colProd (fun _ => 0) == g0 ^ 15, colProd (fun _ => 1) == g0 ^ 12)
#eval (totalRounds 1 1, 1 + 1 * 1 + ∑ i ∈ Finset.range 1, (i + 1 + 1), totalRounds 2 1)

example : totalRounds 2 1 = 6 := by decide
example : sumcheckRounds 2 1 = 3 := by decide
example : 1 + 1 * 1 + ∑ i ∈ Finset.range 1, (i + 1 + 1) ≠ totalRounds 1 1 := by decide

/-- Enumerate all Boolean vectors of length `n` computably. -/
private def allBoolVecs : (n : ℕ) → List (Fin n → Fin 2)
  | 0 => [Fin.elim0]
  | n + 1 =>
    (allBoolVecs n).flatMap fun v => [Fin.cons 0 v, Fin.cons 1 v]

/-- Find the first layer where a claimed layer function differs from the true `prefixLayer`. -/
private def firstMismatchedLayer {K : Type*} [CommRing K] [DecidableEq K] {r₁ r₂ : ℕ}
    (leaf : (Fin (r₁ + r₂) → Fin 2) → K)
    (claimed : ∀ i : Fin (r₁ + 1), (Fin (i.val + r₂) → Fin 2) → K) : Option ℕ :=
  (List.range (r₁ + 1)).find? fun i =>
    if h : i ≤ r₁ then
      !((allBoolVecs (i + r₂)).all fun z =>
        claimed ⟨i, Nat.lt_succ_of_le h⟩ z == prefixLayer leaf i h z)
    else false

/-- A forged table matching `L₀` and `L₂` but corrupting `L₁` is caught at layer `1`. -/
private def badLayers (i : Fin (2 + 1)) (z : Fin (i.val + 1) → Fin 2) : ZMod 17 :=
  if i.val == 1 then prefixLayer leaf17 i.val (Nat.le_of_lt_succ i.isLt) z + 1
  else prefixLayer leaf17 i.val (Nat.le_of_lt_succ i.isLt) z

#eval firstMismatchedLayer leaf17 badLayers

example : firstMismatchedLayer leaf17 badLayers = some 1 := by decide

/-- Nontrivial `< 1` soundness errors across `GF(2)`, `GF(3)`, `ZMod 17`, and `GF(256)`. -/
example : soundnessErrorSeq 2 2 1 = 63 / 64 ∧ soundnessErrorSeq 2 2 1 < 1 := by
  refine ⟨?_, soundnessErrorSeq_lt_one (by omega) 2 1⟩
  norm_num [soundnessErrorSeq, sumcheckStepError, sumcheckRounds, Finset.sum_range_succ]

example : soundnessErrorSeq 3 2 1 = 721 / 729 ∧ soundnessErrorSeq 3 2 1 < 1 := by
  refine ⟨?_, soundnessErrorSeq_lt_one (by omega) 2 1⟩
  norm_num [soundnessErrorSeq, sumcheckStepError, sumcheckRounds, Finset.sum_range_succ]

example : soundnessErrorSeq 17 2 1 < 12 / 17 ∧ soundnessErrorSeq 17 2 1 < 1 := by
  refine ⟨?_, soundnessErrorSeq_lt_one (by omega) 2 1⟩
  norm_num [soundnessErrorSeq, sumcheckStepError, sumcheckRounds, Finset.sum_range_succ]

example : soundnessErrorSeq 256 4 3 < 1 :=
  soundnessErrorSeq_lt_one (by omega) 4 3

#print axioms BitZ.GrandProduct.bitz_bridge_iff
#print axioms BitZ.GrandProduct.honest_bitz_final_linear
#print axioms BitZ.GrandProduct.card_roots_le_min_three_pred
#print axioms BitZ.GrandProduct.batching_zero_fraction_le
#print axioms BitZ.GrandProduct.soundnessErrorSeq_lt_one
#print axioms BitZ.GrandProduct.soundnessErrorSeq_le_add

end ArkLibTest.BitZ.GrandProduct
