/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Whir.Claim
import ArkLib.ProofSystem.Whir.Constrained
import Mathlib.Algebra.Field.ZMod

/-! Small-field checks of WHIR's linear claims and of their reading as constrained Reed–Solomon
codes, over `ZMod 17`. -/

namespace WhirClaimTest

open Whir

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The field of the checks. -/
abbrev F := ZMod 17

/-- A message of length `2 ^ 2`. -/
def msg : Fin (2 ^ 2) → F := ![3, 1, 4, 1]

/-! ## Batching linear claims -/

/-- The claim that entry `0` of the message is `a`, read through the equality weight. -/
def entry0 (a : F) : LinearClaim F 2 := ⟨EvaluableWeight.eq ![0, 0], a⟩

/-- The claim that entry `1` of the message is `a`, read through the equality weight. -/
def entry1 (a : F) : LinearClaim F 2 := ⟨EvaluableWeight.eq ![1, 0], a⟩

/-- The batching coefficients. -/
def γ : Fin 2 → F := ![2, 3]

/-- Two true claims on `msg`: entry `0` is `3` and entry `1` is `1`. -/
def trueClaims : Fin 2 → LinearClaim F 2 := ![entry0 3, entry1 1]

/-- A true claim and a false one: entry `1` of `msg` is `1`, not `2`. -/
def falseClaims : Fin 2 → LinearClaim F 2 := ![entry0 3, entry1 2]

-- Both claims hold, so the batch holds: its value is `2 * 3 + 3 * 1 = 9`, with error `0`.
/-- info: (true, 9, 0) -/
#guard_msgs in
#eval (decide ((LinearClaim.combine γ trueClaims).Holds msg),
  (LinearClaim.combine γ trueClaims).value, (LinearClaim.combine γ trueClaims).error msg)

-- The second claim is off by `-1`, so the batch is off by `3 * -1`: its value is
-- `2 * 3 + 3 * 2 = 12`, the inner product is `9`, and the error is `9 - 12 = -3 = 14`.
/-- info: (false, 12, 14) -/
#guard_msgs in
#eval (decide ((LinearClaim.combine γ falseClaims).Holds msg),
  (LinearClaim.combine γ falseClaims).value, (LinearClaim.combine γ falseClaims).error msg)

-- The error of the batch is the batch of the errors (`error_combine`).
/-- info: true -/
#guard_msgs in
#eval decide ((LinearClaim.combine γ falseClaims).error msg =
  ∑ i, γ i * (falseClaims i).error msg)

/-! ## Linear claims as constrained Reed–Solomon codes -/

/-- A generator of the eight-element subgroup of `(ZMod 17)ˣ`. -/
private def root : (ZMod 17)ˣ := ⟨2, 9, by decide, by decide⟩

/-- The eight-point subgroup `{2 ^ i}` of `ZMod 17`, as a smooth domain. -/
private def domain : Domain.SmoothCosetFftDomain 3 F where
  subgroupDomain :=
    { toFun := fun i ↦ root ^ i.toAdd.val
      map_one' := by decide
      map_mul' := by decide }
  subgroupDomain_inj := by decide
  cosetGenerator := 1

/-- The `powMultilinear` codeword of `msg` on the eight-point domain. -/
def word : Fin (2 ^ 3) → F :=
  (ProductEncoding.powMultilinear (domain : Fin (2 ^ 3) ↪ F) 2).toEvaluableCode.enc msg

/-- The weight `powEq 1` reads the last entry of the message, which is `1`. -/
theorem inner_powEq_one : (EvaluableWeight.powEq (1 : F)).inner msg = 1 := by decide

/-- The word lies in the constrained code of the true claim `⟪powEq 1, msg⟫ = 1`. -/
example : word ∈ ReedSolomon.constrainedCode domain 2
    (linearWeightPoly (EvaluableWeight.powEq (1 : F))) 1 :=
  (mem_constrainedCode_iff domain (by decide) _ _ _).mpr ⟨msg, rfl, inner_powEq_one⟩

/-- The word does not lie in the constrained code of the false claim `⟪powEq 1, msg⟫ = 2`. The
domain has `8 ≥ 2 ^ 2` points, so the encoder is injective and `msg` is the only message of the
word. -/
example : word ∉ ReedSolomon.constrainedCode domain 2
    (linearWeightPoly (EvaluableWeight.powEq (1 : F))) 2 := by
  rw [mem_constrainedCode_iff domain (by decide)]
  rintro ⟨m, hm, hσ⟩
  have h := (ProductEncoding.powMultilinear (domain : Fin (2 ^ 3) ↪ F) 2).enc_injective
    (by simp) hm
  subst h
  rw [inner_powEq_one] at hσ
  exact absurd hσ (by decide)

end WhirClaimTest
