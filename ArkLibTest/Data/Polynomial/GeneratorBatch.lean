/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Data.Polynomial.GeneratorBatch
import ArkLib.Data.CodingTheory.ProximityGenerator.ZeroEvading
import ArkLib.Relation.OracleInterface.CPolynomial
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Executable generator batching over a prime field

Over `ZMod 5`, the honest batch vanishes on `{0, 1}` for every seed. Power weights hide the
false family `[-1, 0, 1]` at exactly two seeds, realizing the `2/5` bound. We also check an empty
batch and the oracle answer for a family at cutoff zero.
-/

open CompPoly FiniteDomainQuotient CoreDefinitions OracleComp OracleSpec
open scoped ENNReal ProbabilityTheory

namespace ArkLibTest.GeneratorBatch

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev F := ZMod 5

private def points : Finset F := {0, 1}

private def honestFamily (_ : Fin 3) : _root_.GeneratorBatch.Poly F 3 :=
  ⟨nodal points, by
    rw [CPolynomial.degreeLT_toPoly, Polynomial.mem_degreeLT, nodal_toPoly, Lagrange.degree_nodal]
    exact_mod_cast (show points.card < 3 by decide)⟩

private def falseFamily (i : Fin 3) : _root_.GeneratorBatch.Poly F 3 :=
  ⟨CPolynomial.C (![(-1 : F), 0, 1] i), by
    rw [CPolynomial.degreeLT_toPoly, CPolynomial.C_toPoly, Polynomial.mem_degreeLT]
    exact Polynomial.degree_C_le.trans_lt (by decide)⟩

private def hidingChallenges : Finset F :=
  Finset.univ.filter fun α =>
    ∀ z ∈ points, eval (_root_.GeneratorBatch.batch
      falseFamily (powerBatchGenerator F 3 α)) z = 0

example : ∀ α : F, ∀ z ∈ points,
    eval (_root_.GeneratorBatch.batch
      honestFamily (powerBatchGenerator F 3 α)) z = 0 := by
  decide +kernel

example : hidingChallenges = {1, -1} := by decide +kernel

example : hidingChallenges.card = 2 := by decide +kernel

example : eval (_root_.GeneratorBatch.batch
    falseFamily (powerBatchGenerator F 3 0)) 0 = -1 := by
  decide +kernel

run_cmd do
  for a in List.finRange 5 do
    let α : F := a.val
    for z in [(0 : F), 1] do
      unless eval (_root_.GeneratorBatch.batch
          honestFamily (powerBatchGenerator F 3 α)) z == 0 do
        throwError "An honest batch must vanish on the domain."
  unless hidingChallenges == {1, -1} do
    throwError "The false family must have exactly two hiding challenges."
  unless eval (_root_.GeneratorBatch.batch
      falseFamily (powerBatchGenerator F 3 0)) 0 == -1 do
    throwError "Challenge zero must expose the false constant family."
  unless eval (_root_.GeneratorBatch.batch
      falseFamily (powerBatchGenerator F 3 2)) 3 == 3 do
    throwError "Virtual evaluation must compute minus one plus the challenge squared."

example :
    Pr{let α ← $ᵗ F}[Polynomial.ZeroOn points
      (Polynomial.powerBatch (fun i => (falseFamily i).val.toPoly) α)] ≤
      (2 : ℝ≥0∞) / 5 := by
  have hfalse : ¬ ∀ i, Polynomial.ZeroOn points (falseFamily i).val.toPoly := by
    intro h
    have hzero := h 0 0 (by decide)
    simp [falseFamily] at hzero
  have h := Polynomial.prob_zeroOn_generatorBatch_le (powerBatchGenerator F 3)
    (isZeroEvadingGenerator_powerBatchGenerator 3) hfalse
  change Pr{let α ← $ᵗ F}[Polynomial.ZeroOn points
    (Polynomial.powerBatch (fun i => (falseFamily i).val.toPoly) α)] ≤ _ at h
  norm_num [F, cappedError, ENNReal.ofReal_div_of_pos] at h
  exact h

example (α : F) :
    eval (_root_.GeneratorBatch.batch (d := 1)
      (fun i : Fin 0 => Fin.elim0 i) (powerBatchGenerator F 0 α)) 0 = 0 := by
  simp [eval, CPolynomial.eval_horner_eq_eval,
    CPolynomial.eval_toPoly]

/-- The one-element family at cutoff `0`. The carrier `GeneratorBatch.Poly F 0` contains only the
zero polynomial. -/
private def zeroCutoffFamily (_ : Fin 1) : _root_.GeneratorBatch.Poly F 0 := 0

/-- The oracle answer of a batch at cutoff `0`, through the `DegreeLT` instance. -/
private def zeroCutoffAnswer (α z : F) : F :=
  OracleInterface.answer
    (_root_.GeneratorBatch.batch zeroCutoffFamily (powerBatchGenerator F 1 α)) z

example : ∀ α z : F, zeroCutoffAnswer α z = 0 := by decide +kernel

run_cmd do
  for a in List.finRange 5 do
    for z in List.finRange 5 do
      unless zeroCutoffAnswer (a.val : F) (z.val : F) == 0 do
        throwError "A batch at cutoff zero must answer zero."

end ArkLibTest.GeneratorBatch
