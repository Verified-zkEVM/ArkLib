/-
Copyright (c) 2027 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao
-/
import ArkLib.ProofSystem.Binius.BinaryBasefold.KnowledgeSoundness
import ArkLibTest.ProofSystem.Binius.BinaryBasefold.Protocol
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Tests for the knowledge soundness of Binary Basefold

These tests instantiate `Binius.BinaryBasefold.basefold_nonAdaptiveKnowledgeSoundness` at the
parameters of `ArkLibTest/ProofSystem/Binius/BinaryBasefold/Protocol.lean`: `ϑ = 1` with three
blocks (`ℓ = 3`) and `ϑ = 2` with two blocks (`ℓ = 4`), both with rate `R = 1` and `γ = 2` query
repetitions, over a field with `256` elements. Numbered references are to the May 2026 revision of
[DP24] (ePrint 2024/504).

1. **Axioms.** The new theorems depend only on the standard axioms.
2. **The closed-form error.** With `|L| = 256`, the error
   `2ℓ / |L| + ϑ / (2^ϑ - 1) · 2 ^ (ℓ + R) / |L| + (1/2 + 1/(2 · 2^R))^γ` is
   `6/256 + 16/256 + 9/16 = 83/128` for `ϑ = 1` (where `foldingBlockFactor 1 = 1`) and
   `8/256 + 2/3 · 32/256 + 9/16 = 65/96` for `ϑ = 2`.
3. **The test field of `Protocol.lean`.** Over `GF(2^8)` as CompPoly's `BT8`, with the basis
   `β_k = 2^k` of the protocol tests and the elements counted through `ProtocolTest.bt8Equiv`,
   the verifier of `basefold` is knowledge sound with error `83/128` and `65/96`. CompPoly does
   not prove that the bits of `BT8` are linearly independent over `GF(2)`, so the tests take the
   field `𝔽q` with two elements, its action on `BT8`, and the family `β'` that `β` agrees with as
   hypotheses.
4. **Every hypothesis discharged.** Over `GF(2^8)` as Mathlib's `GaloisField 2 8`, with a basis
   normalized to `β' 0 = 1` (as in `Bridge.lean`), the same two statements hold with no
   hypotheses.

## References

* [Diamond, B. E. and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary Towers*][DP24]

Parts of this file were produced with Claude (Anthropic).
-/

/--
info: 'Binius.BinaryBasefold.sum_two_pow_sub_le' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.sum_two_pow_sub_le

/--
info: 'Binius.BinaryBasefold.sum_foldingError_le' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.sum_foldingError_le

/--
info: 'Binius.BinaryBasefold.sum_challengeNodesOn_basefoldKnowledgeError_le_closedForm' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.sum_challengeNodesOn_basefoldKnowledgeError_le_closedForm

/--
info: 'Binius.BinaryBasefold.basefold_nonAdaptiveKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.basefold_nonAdaptiveKnowledgeSoundness

/--
info: 'Binius.BinaryBasefold.basefold_nonAdaptiveKnowledgeSoundness_unit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.BinaryBasefold.basefold_nonAdaptiveKnowledgeSoundness_unit

namespace Binius.BinaryBasefold.KnowledgeSoundnessTest

open Interactive Interactive.Choreo
open scoped NNReal ENNReal

/-! ### The closed-form error over a field with `256` elements -/

section ClosedForm

variable {F : Type} [Fintype F]

/-- For `ϑ = 1`, `k = 2` (`ℓ = 3`), `R = 1` and `γ = 2`, over a field with `256` elements, the
closed-form error is `6/256 + 16/256 + 9/16 = 83/128`. -/
theorem closedForm_one (hcard : Fintype.card F = 256) :
    closedFormKnowledgeError F 1 2 1 2 = 83 / 128 := by
  norm_num [closedFormKnowledgeError, hcard]

/-- For `ϑ = 2`, `k = 1` (`ℓ = 4`), `R = 1` and `γ = 2`, over a field with `256` elements, the
closed-form error is `8/256 + 2/3 · 32/256 + 9/16 = 65/96`. -/
theorem closedForm_two (hcard : Fintype.card F = 256) :
    closedFormKnowledgeError F 2 1 1 2 = 65 / 96 := by
  have hsub : (4 : ℝ≥0) - 1 = 3 := tsub_eq_of_eq_add (by norm_num)
  norm_num [closedFormKnowledgeError, foldingBlockFactor, hcard, hsub]

-- Both errors are below one.
example (hcard : Fintype.card F = 256) :
    closedFormKnowledgeError F 1 2 1 2 < 1 ∧ closedFormKnowledgeError F 2 1 1 2 < 1 := by
  rw [closedForm_one hcard, closedForm_two hcard]
  norm_num

end ClosedForm

/-! ### The test field of `Protocol.lean` -/

section ProtocolField

open ProtocolTest (L β)

/-- The elements of `BT8` as the numbers below `256`, through `ProtocolTest.bt8Equiv`. -/
local instance : Fintype L := Fintype.ofEquiv (Fin 256) ProtocolTest.bt8Equiv

theorem card_L : Fintype.card L = 256 :=
  (Fintype.card_congr ProtocolTest.bt8Equiv).symm.trans (Fintype.card_fin 256)

variable (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q] [Fact (Fintype.card 𝔽q = 2)] [Algebra 𝔽q L]
  (β' : Fin 8 → L) [Fact (LinearIndependent 𝔽q β')] [Fact (β' 0 = 1)]
  (hbasis : ∀ j : Fin 8, β j = β' j)

-- `ϑ = 1`, three blocks (`ℓ = 3`), `R = 1`, `γ = 2`: error `83/128`.
example {ProverOut : OracleTranscript (basefoldProtocolSpec L 1 2 1 2) → Type} :
    (oracleVerifier (basefold β (ϑ := 1) (k := 2) 1 2)).nonAdaptiveKnowledgeSoundness
      (knowledgeRel 𝔽q β' (by decide : 1 * (2 + 1) + 1 < 8) β) Set.univ.unitRelation
      (Extractor.OutputDecoder.unit (ProverOut := ProverOut)) ((83 / 128 : ℝ≥0) : ℝ≥0∞) := by
  rw [← closedForm_one card_L]
  exact basefold_nonAdaptiveKnowledgeSoundness_unit 𝔽q β' _ β hbasis 2

-- `ϑ = 2`, two blocks (`ℓ = 4`), `R = 1`, `γ = 2`: error `65/96`.
example {ProverOut : OracleTranscript (basefoldProtocolSpec L 2 1 1 2) → Type} :
    (oracleVerifier (basefold β (ϑ := 2) (k := 1) 1 2)).nonAdaptiveKnowledgeSoundness
      (knowledgeRel 𝔽q β' (by decide : 2 * (1 + 1) + 1 < 8) β) Set.univ.unitRelation
      (Extractor.OutputDecoder.unit (ProverOut := ProverOut)) ((65 / 96 : ℝ≥0) : ℝ≥0∞) := by
  rw [← closedForm_two card_L]
  exact basefold_nonAdaptiveKnowledgeSoundness_unit 𝔽q β' _ β hbasis 2

-- Any output decoder, at `ϑ = 2`.
example {ProverOut : OracleTranscript (basefoldProtocolSpec L 2 1 1 2) → Type}
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (OracleVerifier.Output Unit OracleBundle.empty) Unit) :
    (oracleVerifier (basefold β (ϑ := 2) (k := 1) 1 2)).nonAdaptiveKnowledgeSoundness
      (knowledgeRel 𝔽q β' (by decide : 2 * (1 + 1) + 1 < 8) β) Set.univ.unitRelation D
      ((65 / 96 : ℝ≥0) : ℝ≥0∞) := by
  rw [← closedForm_two card_L]
  exact basefold_nonAdaptiveKnowledgeSoundness 𝔽q β' _ β hbasis 2 D

end ProtocolField

/-! ### Every hypothesis discharged -/

noncomputable section Discharged

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- `GF(2^8)` as Mathlib's Galois field. -/
abbrev G := GaloisField 2 8

local instance : Fintype G := Fintype.ofFinite G
local instance : DecidableEq G := Classical.decEq G
local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨by simp⟩

theorem card_G : Fintype.card G = 256 := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 8 (by decide)

/-- The uniform sampler of `G`, through a bijection with the numbers below `256`. -/
local instance : SampleableType G :=
  SampleableType.ofEquiv (Fintype.equivFinOfCardEq card_G).symm

/-- A basis of `GF(2^8)` over `ZMod 2`, from its dimension `8`. -/
def rawBasis : Module.Basis (Fin 8) (ZMod 2) G :=
  Module.finBasisOfFinrankEq (ZMod 2) G (GaloisField.finrank 2 (by decide))

/-- The basis obtained by dividing each element of `rawBasis` by its first element, so that its
first element is `1`. -/
def basis : Module.Basis (Fin 8) (ZMod 2) G :=
  rawBasis.map ((Units.mk0 (rawBasis 0) (rawBasis.ne_zero 0)).mulLeftLinearEquiv
    (ZMod 2) G).symm

/-- The family `β'` that the protocol's basis agrees with. -/
abbrev β' : Fin 8 → G := basis

/-- The basis of the protocol: `β'` below `8`, and `0` from `8` on. -/
def β (j : ℕ) : G := if hj : j < 8 then β' ⟨j, hj⟩ else 0

theorem basis_zero : β' 0 = 1 := by
  change ((Units.mk0 (rawBasis 0) (rawBasis.ne_zero 0)).mulLeftLinearEquiv
    (ZMod 2) G).symm (rawBasis 0) = 1
  rw [Units.symm_mulLeftLinearEquiv_apply]
  simp [rawBasis.ne_zero]

local instance : Fact (LinearIndependent (ZMod 2) β') := ⟨basis.linearIndependent⟩
local instance : Fact (β' 0 = 1) := ⟨basis_zero⟩

theorem hbasis : ∀ j : Fin 8, β j = β' j := fun j => by simp [β, j.isLt]

-- `ϑ = 1`, three blocks (`ℓ = 3`), `R = 1`, `γ = 2`: error `83/128`, with no hypotheses.
example {ProverOut : OracleTranscript (basefoldProtocolSpec G 1 2 1 2) → Type} :
    (oracleVerifier (basefold β (ϑ := 1) (k := 2) 1 2)).nonAdaptiveKnowledgeSoundness
      (knowledgeRel (ZMod 2) β' (by decide : 1 * (2 + 1) + 1 < 8) β) Set.univ.unitRelation
      (Extractor.OutputDecoder.unit (ProverOut := ProverOut)) ((83 / 128 : ℝ≥0) : ℝ≥0∞) := by
  rw [← closedForm_one card_G]
  exact basefold_nonAdaptiveKnowledgeSoundness_unit (ZMod 2) β' _ β hbasis 2

-- `ϑ = 2`, two blocks (`ℓ = 4`), `R = 1`, `γ = 2`: error `65/96`, with no hypotheses.
example {ProverOut : OracleTranscript (basefoldProtocolSpec G 2 1 1 2) → Type} :
    (oracleVerifier (basefold β (ϑ := 2) (k := 1) 1 2)).nonAdaptiveKnowledgeSoundness
      (knowledgeRel (ZMod 2) β' (by decide : 2 * (1 + 1) + 1 < 8) β) Set.univ.unitRelation
      (Extractor.OutputDecoder.unit (ProverOut := ProverOut)) ((65 / 96 : ℝ≥0) : ℝ≥0∞) := by
  rw [← closedForm_two card_G]
  exact basefold_nonAdaptiveKnowledgeSoundness_unit (ZMod 2) β' _ β hbasis 2

end Discharged

end Binius.BinaryBasefold.KnowledgeSoundnessTest
