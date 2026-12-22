/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import ArkLib.ProofSystem.Fri.Spec.Extraction.DriverCost
public import ArkLib.ProofSystem.Fri.Spec.Extraction.SetupCost
public import ArkLib.ProofSystem.Fri.Spec.Extraction.ExtractCost

/-!
# Full extractor profiles

The bounds refer to the exact instruction program defining retained-history extraction and cover
all histories, including final polynomials rejected before coefficient traversal. Counts concern
algebraic primitives and designated accesses or control ticks, rather than machine runtime.
-/

@[expose] public section

namespace Fri.Spec.Extractor
open Domain OracleComp OracleSpec CompPoly
variable {F : Type} [NonBinaryField F] [DecidableEq F]
variable {n k : ℕ} {ω : SmoothCosetFftDomain n F}
variable (s : Fin (k + 1) → ℕ+) (o : ∀ j, FinalOracleStatement s ω j)
variable (α : FinalStatement F k)

/-- Budget of final interpolation at the cubic cost of the Lagrange-basis `Arithmetic.interpolate`,
plus one degree metadata check. `finalNodalProfileBound` is the tighter budget of the routine that
the extractor runs. -/
def finalInterpolationProfileBound (D : ℕ) (kind : CostKind) : ℕ :=
  embedArithmeticCost (Arithmetic.interpolationProfileBound D) kind +
    if kind = .inl .metadata then 1 else 0

/-- Budget of final interpolation by `Arithmetic.interpolateNodal`, plus one degree metadata
check. From four nodes onward its interpolation term is quadratic in the number of nodes. -/
def finalNodalProfileBound (D : ℕ) (kind : CostKind) : ℕ :=
  embedArithmeticCost (Arithmetic.nodalInterpolationProfileBound D) kind +
    if kind = .inl .metadata then 1 else 0

/-- `finalNodalProfileBound` is at most `finalInterpolationProfileBound` in every
coordinate. -/
theorem finalNodalProfileBound_le (D : ℕ) (kind : CostKind) :
    finalNodalProfileBound D kind ≤ finalInterpolationProfileBound D kind := by
  cases kind with
  | inl kind =>
    exact Nat.add_le_add_right (Arithmetic.nodalInterpolationProfileBound_le D kind) _
  | inr kind => rfl

/-- Every final interpolation branch fits `finalNodalProfileBound`. -/
theorem profile_interpolateSelection_nodal_le (d : ℕ+)
    (state : Selection s o (foldingDegree s d 0)) (kind : CostKind) :
    (profile s o α (interpolateSelection s d o α state)).2 kind ≤
      finalNodalProfileBound (foldingDegree s d 0) kind := by
  unfold interpolateSelection finalNodalProfileBound
  by_cases hc : foldingDegree s d 0 ≤ state.count
  · simp only [hc, dite_true]
    refine profile_bind_apply_le s o α _ _ kind _ _ ?_ ?_
    · exact profile_liftComp_apply_le s o α _ _
        (Arithmetic.profileArithmetic_interpolateNodal_le state.nodes state.values
          (foldingDegree s d 0)) kind
    intro p
    refine profile_bind_apply_le s o α _ _ kind
      (if kind = .inl .metadata then 1 else 0) 0 ?_ ?_
    · cases kind with
      | inl kind => cases kind <;> simp [instructionCost, AccessOp.costKind]
      | inr kind => simp [instructionCost, AccessOp.costKind]
    intro degree
    split_ifs <;> simp
  · simp [hc]

/-- Every final interpolation branch fits `finalInterpolationProfileBound`. -/
theorem profile_interpolateSelection_apply_le (d : ℕ+)
    (state : Selection s o (foldingDegree s d 0)) (kind : CostKind) :
    (profile s o α (interpolateSelection s d o α state)).2 kind ≤
      finalInterpolationProfileBound (foldingDegree s d 0) kind :=
  (profile_interpolateSelection_nodal_le s o α d state kind).trans
    (finalNodalProfileBound_le (foldingDegree s d 0) kind)

/-- Budget of the complete extractor: initialization, the complete scan, and final interpolation
charged by `finalInterpolationProfileBound`. `extractorNodalProfileBound` is at most this budget in
every coordinate. -/
def extractorProfileBound (n : ℕ) {r : ℕ} (s : Fin (r + 1) → ℕ+) (d : ℕ+)
    (kind : CostKind) : ℕ :=
  initializationBound n s d.val kind +
    2 ^ n * scanCellProfileBound n (positionProfileBound s d.val) kind +
    (if kind = .inl .metadata then 1 else 0) +
    finalInterpolationProfileBound (foldingDegree s d 0) kind

/-- Budget of the complete extractor with final interpolation charged by
`finalNodalProfileBound`. Its initialization and scan terms are those of
`extractorProfileBound`. -/
def extractorNodalProfileBound (n : ℕ) {r : ℕ}
    (s : Fin (r + 1) → ℕ+) (d : ℕ+) (kind : CostKind) : ℕ :=
  initializationBound n s d.val kind +
    2 ^ n * scanCellProfileBound n (positionProfileBound s d.val) kind +
    (if kind = .inl .metadata then 1 else 0) +
    finalNodalProfileBound (foldingDegree s d 0) kind

/-- `extractorNodalProfileBound` is at most `extractorProfileBound` in every
coordinate. -/
theorem extractorNodalProfileBound_le (n : ℕ) {r : ℕ}
    (s : Fin (r + 1) → ℕ+) (d : ℕ+) :
    extractorNodalProfileBound n s d ≤ extractorProfileBound n s d := by
  intro kind
  exact Nat.add_le_add_left (finalNodalProfileBound_le (foldingDegree s d 0) kind) _

/-- The complete measured extractor fits `extractorNodalProfileBound`. -/
theorem profile_extractProgram_nodal_le (d : ℕ+) (hs : (∑ j, (s j).val) ≤ n)
    (kind : CostKind) :
    (profile s o α (extractProgram s d hs o α)).2 kind ≤
      extractorNodalProfileBound n s d kind := by
  have hprep := profile_prepareInputs_apply_le s o α d kind
  unfold extractProgram
  rw [profile_bind]
  cases hi : (profile s o α (prepareInputs s o α d)).1 with
  | none =>
    simp only [hi, profile_pure, Pi.add_apply, Pi.zero_apply, add_zero]
    exact hprep.trans (by unfold extractorNodalProfileBound; omega)
  | some input =>
    have hscan := profile_scan_apply_le s o α hs input.generator
      (checkPosition s o α hs input) (positionProfileBound s d.val)
      (profile_checkPosition_apply_le s o α hs input) (foldingDegree s d 0) kind
    let state := (profile s o α (scan s o α hs input.generator
      (checkPosition s o α hs input) (foldingDegree s d 0))).1
    have hfinal := profile_interpolateSelection_nodal_le s o α d state.val kind
    simp only [hi, profile_bind, Pi.add_apply]
    dsimp only [state] at hfinal
    unfold extractorNodalProfileBound
    omega

/-- The complete measured extractor fits `extractorProfileBound`. -/
theorem profile_extractProgram_apply_le (d : ℕ+) (hs : (∑ j, (s j).val) ≤ n)
    (kind : CostKind) :
    (profile s o α (extractProgram s d hs o α)).2 kind ≤ extractorProfileBound n s d kind :=
  (profile_extractProgram_nodal_le s o α d hs kind).trans
    (extractorNodalProfileBound_le n s d kind)

/-- Inversion counts include setup, the folding checks, and final reconstruction. -/
theorem profile_extractProgram_inv_le (d : ℕ+) (hs : (∑ j, (s j).val) ≤ n) :
    (profile s o α (extractProgram s d hs o α)).2 (.inl .inv) ≤
      1 + 2 ^ n * (∑ i, 2 ^ (s i).val * (2 ^ (s i).val - 1)) +
        foldingDegree s d 0 * (foldingDegree s d 0 - 1) := by
  simpa [extractorProfileBound, initializationBound, scanCellProfileBound,
    initialPointProfileBound, positionProfileBound, roundProfileBound,
    blockNodesProfileBound, blockValuesProfileBound,
    nextValueProfileBound,
    finalInterpolationProfileBound, Arithmetic.interpolationProfileBound,
    Arithmetic.evaluationProfileBound, embedArithmeticCost] using
      profile_extractProgram_apply_le s o α d hs (.inl .inv)

/-- Extraction uses at most two original-domain accesses, both during initialization. -/
theorem profile_extractProgram_domainRead_le (d : ℕ+) (hs : (∑ j, (s j).val) ≤ n) :
    (profile s o α (extractProgram s d hs o α)).2 (.inr .domainRead) ≤ 2 := by
  simpa [extractorProfileBound, initializationBound, scanCellProfileBound,
    initialPointProfileBound, positionProfileBound, roundProfileBound,
    blockNodesProfileBound, blockValuesProfileBound,
    nextValueProfileBound,
    finalInterpolationProfileBound, embedArithmeticCost] using
      profile_extractProgram_apply_le s o α d hs (.inr .domainRead)

/-- Each folding challenge is read at most once during initialization. -/
theorem profile_extractProgram_challengeRead_le (d : ℕ+) (hs : (∑ j, (s j).val) ≤ n) :
    (profile s o α (extractProgram s d hs o α)).2 (.inr .challengeRead) ≤ k + 1 := by
  simpa [extractorProfileBound, initializationBound, scanCellProfileBound,
    initialPointProfileBound, positionProfileBound, roundProfileBound,
    blockNodesProfileBound, blockValuesProfileBound,
    nextValueProfileBound,
    finalInterpolationProfileBound, embedArithmeticCost] using
      profile_extractProgram_apply_le s o α d hs (.inr .challengeRead)

/-- The final polynomial token contributes at most one immutable-input access. -/
theorem profile_extractProgram_finalPolynomialRead_le (d : ℕ+)
    (hs : (∑ j, (s j).val) ≤ n) :
    (profile s o α (extractProgram s d hs o α)).2 (.inr .finalPolynomialRead) ≤ 1 := by
  simpa [extractorProfileBound, initializationBound, scanCellProfileBound,
    initialPointProfileBound, positionProfileBound, roundProfileBound,
    blockNodesProfileBound, blockValuesProfileBound,
    nextValueProfileBound,
    finalInterpolationProfileBound, embedArithmeticCost] using
      profile_extractProgram_apply_le s o α d hs (.inr .finalPolynomialRead)

/-- Exactly one final-polynomial token is retrieved on every input, including early rejection. -/
theorem profile_extractProgram_finalPolynomialRead (d : ℕ+)
    (hs : (∑ j, (s j).val) ≤ n) :
    (profile s o α (extractProgram s d hs o α)).2 (.inr .finalPolynomialRead) = 1 := by
  apply Nat.le_antisymm (profile_extractProgram_finalPolynomialRead_le s o α d hs)
  have hprep : 1 ≤ (profile s o α (prepareInputs s o α d)).2
      (.inr .finalPolynomialRead) := by
    unfold prepareInputs
    rw [profile_bind, profile_readFinalPolynomial]
    change 1 ≤ 1 + _
    omega
  have hfirst : (profile s o α (prepareInputs s o α d)).2 (.inr .finalPolynomialRead) ≤
      (profile s o α (extractProgram s d hs o α)).2 (.inr .finalPolynomialRead) := by
    unfold extractProgram
    rw [profile_bind]
    exact Nat.le_add_right _ _
  exact hprep.trans hfirst

end Fri.Spec.Extractor
