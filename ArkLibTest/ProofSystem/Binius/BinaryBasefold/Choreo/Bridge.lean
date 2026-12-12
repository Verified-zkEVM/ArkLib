/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Binius.BinaryBasefold.Choreo.BridgeQuery
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Acceptance tests for the bridge to the legacy Basefold domains

These tests instantiate the bridge of `ArkLib.ProofSystem.Binius.BinaryBasefold.Choreo.Bridge` and
`ArkLib.ProofSystem.Binius.BinaryBasefold.Choreo.BridgeQuery` at concrete parameters: the field
`L = GF(16)` over `𝔽q = ZMod 2`, a basis `β'` of `L` with `β' 0 = 1`, the folding factor `ϑ = 1`,
`k + 1 = 2` blocks (so `ℓ = 2`), the rate parameter `R = 1` and `d = 4`.

1. **The hypotheses are inhabited.** `Fact (LinearIndependent (ZMod 2) β')`, `Fact (β' 0 = 1)`, the
   agreement `hb` of the sequence `β` with `β'`, and the strict range `h : ℓ + R < d`.
2. **A rejected query.** With the words `w₀ = 0` and `w₁ = 1`, the challenges `r' = 0` and the
   final constant `c = 1`, the consistency check of block `0` fails at every query vector `v`.
   Through `logicalCheckSingleRepetition_iff_all_queryChecks`, the legacy logical check rejects at
   the point of `v` in `S⁽⁰⁾`.
3. **The coordinate order.** At level `1` the suffix `u = (1, 0)` has two different bits.
   `sDomainFinEquiv` sends its point to the index `1`, not `2`: bit `j` of the index is `u j`.
4. **The error bound.** At `R = 1` the bound of `prob_all_queryChecks_le` on one repetition is
   `1/2 + 1/4 = 3/4`.
-/

open AdditiveNTT Binius.BinaryBasefold Binius.BinaryBasefold.Choreo
open Binius.BinaryBasefold.QueryPhase
open Interactive.Choreo (VerifierCheck)
open scoped NNReal ProbabilityTheory

noncomputable section

namespace Binius.BinaryBasefold.ChoreoBridgeTest

/-! ### The parameters -/

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- The test field `GF(16)`. -/
abbrev L := GaloisField 2 4

local instance : Fintype L := Fintype.ofFinite L
local instance : DecidableEq L := Classical.decEq L
local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨by simp⟩
local instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar (ZMod 2)⟩

/-- A basis of `GF(16)` over `ZMod 2`, from its dimension `4`. -/
def rawBasis : Module.Basis (Fin 4) (ZMod 2) L :=
  Module.finBasisOfFinrankEq (ZMod 2) L (GaloisField.finrank 2 (by decide))

/-- The normalized basis obtained by dividing each element of `rawBasis` by its first element. -/
def basis : Module.Basis (Fin 4) (ZMod 2) L :=
  rawBasis.map ((Units.mk0 (rawBasis 0) (rawBasis.ne_zero 0)).mulLeftLinearEquiv
    (ZMod 2) L).symm

/-- The family `β'` of the legacy domains. -/
abbrev β' : Fin 4 → L := basis

/-- The sequence `β` of the new protocol: `β'` below `4`, and `0` from `4` on. -/
def β (j : ℕ) : L := if hj : j < 4 then β' ⟨j, hj⟩ else 0

/-! ### 1. The hypotheses -/

theorem basis_zero : β' 0 = 1 := by
  change ((Units.mk0 (rawBasis 0) (rawBasis.ne_zero 0)).mulLeftLinearEquiv
    (ZMod 2) L).symm (rawBasis 0) = 1
  rw [Units.symm_mulLeftLinearEquiv_apply]
  simp [rawBasis.ne_zero]

instance : Fact (LinearIndependent (ZMod 2) β') := ⟨basis.linearIndependent⟩
instance : Fact (β' 0 = 1) := ⟨basis_zero⟩

theorem hb : ∀ j : Fin 4, β j = β' j := fun j => by simp [β, j.isLt]

/-- The strict range `ℓ + R < d` for `ℓ = ϑ · (k + 1) = 2`, `R = 1` and `d = 4`. -/
theorem h : 1 * (1 + 1) + 1 < 4 := by decide

theorem hβ₀ : β 0 = 1 := (hb 0).trans basis_zero

-- The basis hypothesis of completeness, `Wⱼ(βⱼ) ≠ 0` below the dimension, holds.
example (j : ℕ) (hj : j < 4) : subspaceVanishing β j (β j) ≠ 0 :=
  subspaceVanishing_self_ne_zero (ZMod 2) hb hj

/-! ### 2. A rejected query -/

/-- The words `w₀ = 0` and `w₁ = 1`. -/
def w : Fin 2 → L → L := ![fun _ => 0, fun _ => 1]

/-- The challenges `r' = 0`. -/
def r' : Fin (1 * (1 + 1)) → L := 0

/-- The value folded from the zero word is `0`, whatever the point and the challenges. -/
theorem blockFold_w_zero (v : Fin (1 * (1 + 1) + 1) → Fin 2) :
    blockFold β (ϑ := 1) w r' v 0 = 0 := by
  simp [blockFold, Choreo.iteratedFold, foldFiber, w]

-- The checks of the query phase fail at every query vector: block `0` folds to `0`, and word `1`
-- is `1` at the next point.
theorem queryChecks_rejects (v : Fin (1 * (1 + 1) + 1) → Fin 2) :
    (queryChecks β (ϑ := 1) w r' 1 v).all VerifierCheck.holds = false := by
  rw [Bool.eq_false_iff, ne_eq, all_queryChecks_iff]
  rintro ⟨H, -⟩
  have h0 := H 0
  rw [Fin.castSucc_zero, blockFold_w_zero] at h0
  simp [w] at h0

-- The legacy logical check rejects at the point of `v` in `S⁽⁰⁾`, through the bridge.
example (v : Fin (1 * (1 + 1) + 1) → Fin 2) (s : L) :
    ¬ LogicalCheckSingleRepetition (ZMod 2) β' (h_ℓ_add_R_rate := h) (𝓡 := 1)
      (legacyOracles (ZMod 2) h w) (sDomainPoint (ZMod 2) hb h 0 v)
      (legacyFinalStatement r' s 1) 1 := by
  rw [logicalCheckSingleRepetition_iff_all_queryChecks (ZMod 2) hb h w r' s 1 v,
    queryChecks_rejects]
  decide

-- A concrete query vector, `v = (0, 1, 1)`.
example : (queryChecks β (ϑ := 1) w r' 1 ![0, 1, 1]).all VerifierCheck.holds = false :=
  queryChecks_rejects _

-- The level-`0` statements share the index `0 : Fin 4` and compose by rewriting.
example (s c : L) :
    Pr{let v ← $ᵗ (Fin (1 * (1 + 1) + 1) → Fin 2)}[
        (queryChecks β (ϑ := 1) w r' c v).all VerifierCheck.holds = true] =
      Pr{let y ← $ᵗ sDomain (ZMod 2) β' h 0}[
        LogicalCheckSingleRepetition (ZMod 2) β' (h_ℓ_add_R_rate := h) (𝓡 := 1)
          (legacyOracles (ZMod 2) h w) y (legacyFinalStatement r' s c) c] := by
  simp_rw [← logicalCheckSingleRepetition_iff_all_queryChecks (ZMod 2) hb h w r' s c]
  exact prob_sDomainPoint_zero (ZMod 2) hb h fun y =>
    LogicalCheckSingleRepetition (ZMod 2) β' (h_ℓ_add_R_rate := h) (𝓡 := 1)
      (legacyOracles (ZMod 2) h w) y (legacyFinalStatement r' s c) c

/-! ### 3. The coordinate order -/

/-- The suffix `(1, 0)` at level `1`: coordinate `1` of the full vector is `1`, coordinate `2`
is `0`. -/
def u : Fin (1 * (1 + 1) + 1 - 1) → Fin 2 := ![1, 0]

theorem prependZeros_u : prependZeros 1 u = ![0, 1, 0] := by
  funext k
  fin_cases k <;> rfl

-- `sDomainFinEquiv` reads the coordinates little-endian: the index of the point of `u` is
-- `u 0 + 2 · u 1 = 1`.
example : sDomainFinEquiv (ZMod 2) β' h 1 (by decide)
    (sDomainPoint (ZMod 2) hb h 1 (prependZeros 1 u)) = 1 :=
  (sDomainFinEquiv_sDomainPoint_prependZeros (ZMod 2) hb h (i := 1) _ u).trans (by decide)

-- The point of the swapped suffix `(0, 1)` has the index `2`.
example : sDomainFinEquiv (ZMod 2) β' h 1 (by decide)
    (sDomainPoint (ZMod 2) hb h 1 (prependZeros 1 ![0, 1])) = 2 :=
  (sDomainFinEquiv_sDomainPoint_prependZeros (ZMod 2) hb h (i := 1) _ ![0, 1]).trans (by decide)

/-! ### 4. The error bound -/

theorem queryError_one : queryRbrKnowledgeErrorSingleRepetition (𝓡 := 1) = 3 / 4 := by
  norm_num [queryRbrKnowledgeErrorSingleRepetition]

-- `prob_all_queryChecks_le` at these parameters bounds one repetition by `3/4`.
example (w : Fin 2 → L → L) (r' : Fin (1 * (1 + 1)) → L) (s c : L)
    (h_not_consistent : ¬ FinalSumcheckOracleConsistent (ZMod 2) β' (h_ℓ_add_R_rate := h)
      (stmtOut := legacyFinalStatement r' s c) (oStmtOut := legacyOracles (ZMod 2) h w))
    (h_no_bad : ¬ HasBlockBadEvent (ZMod 2) β' (h_ℓ_add_R_rate := h) (stmtIdx := Fin.last _)
      (oracleIdx := OracleFrontierIndex.mkFromStmtIdx (Fin.last _))
      (oStmt := legacyOracles (ZMod 2) h w)
      (challenges := (legacyFinalStatement r' s c).challenges)) :
    Pr{let v ← $ᵗ (Fin (1 * (1 + 1) + 1) → Fin 2)}[
        (queryChecks β (ϑ := 1) w r' c v).all VerifierCheck.holds = true] ≤ 3 / 4 := by
  refine (prob_all_queryChecks_le (ZMod 2) hb h w r' s c h_not_consistent h_no_bad).trans ?_
  rw [queryError_one]
  norm_num

end Binius.BinaryBasefold.ChoreoBridgeTest
