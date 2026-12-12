/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Plonk.Relation.PermutationFingerprint
public import ArkLib.ProofSystem.Plonk.Encoding.Basic
public import ArkLib.Data.Polynomial.CyclicAccumulator
public import ArkLib.Data.Polynomial.AffineFactorBadChallenge
public import Mathlib.Algebra.Polynomial.BigOperators

/-! # Cyclic Plonk accumulators

The numerator and denominator encode the two labeled products of the Plonk permutation argument.
Their products over the domain differ by the permutation fingerprint. A normalized accumulator
(`CyclicAccumulator.AccumulatorRelation`) forces the products to agree, even when factors vanish,
and therefore forces the fingerprint to vanish.
-/

@[expose] public section

namespace Plonk

open Polynomial CyclicAccumulator
open scoped BigOperators

variable {F : Type} [Field F] {m n : ℕ}

/-- The numerator product, using Mathlib's noncomputable polynomial arithmetic. -/
noncomputable def accumulatorNumerator (a : Fin 3 → degreeLT F n)
    (k : Fin 3 → F) (β γ : F) : F[X] :=
  ∏ c, ((a c).val + C (β * k c) * X + C γ)

/-- The denominator product, using Mathlib's noncomputable polynomial arithmetic. -/
noncomputable def accumulatorDenominator (a s : Fin 3 → degreeLT F n)
    (β γ : F) : F[X] :=
  ∏ c, ((a c).val + C β * (s c).val + C γ)

@[simp]
theorem eval_accumulatorNumerator (a : Fin 3 → degreeLT F n)
    (k : Fin 3 → F) (β γ x : F) :
    (accumulatorNumerator a k β γ).eval x =
      ∏ c, ((a c).val.eval x + β * k c * x + γ) := by
  simp [accumulatorNumerator, eval_prod]

@[simp]
theorem eval_accumulatorDenominator (a s : Fin 3 → degreeLT F n) (β γ x : F) :
    (accumulatorDenominator a s β γ).eval x =
      ∏ c, ((a c).val.eval x + β * (s c).val.eval x + γ) := by
  simp [accumulatorDenominator, eval_prod]

/-- The difference of the domain products is the labeled permutation fingerprint. -/
theorem accumulator_products_sub_eq_fingerprint (D : EvaluationDomain F n)
    (cs : ConstraintSystem F m n) (L : CosetLabels D)
    (a : Fin 3 → degreeLT F n) (β γ : F) :
    (∏ i, (accumulatorNumerator a L.multiplier β γ).eval (D.node i)) -
      (∏ i, (accumulatorDenominator a (permutationPolynomials D cs L.label)
        β γ).eval (D.node i)) =
      PermutationFingerprint.fingerprint (polynomialOccurrences D a)
        L.labelEmbedding cs.perm β γ := by
  have reindex (f : Fin (3 * n) → F) :
      (∏ i : Fin n, ∏ c : Fin 3, f (finProdFinEquiv (c, i))) = ∏ p, f p := by
    rw [Finset.prod_comm]
    calc
      _ = ∏ p : Fin 3 × Fin n, f (finProdFinEquiv p) :=
        (Fintype.prod_prod_type _).symm
      _ = _ := Equiv.prod_comp finProdFinEquiv f
  unfold PermutationFingerprint.fingerprint
  congr 1
  · rw [← reindex]
    apply Finset.prod_congr rfl
    intro i _
    simp [CosetLabels.columnLabel, mul_assoc]
  · rw [← reindex]
    apply Finset.prod_congr rfl
    intro i _
    simp

/-- Copy constraints give equality of the numerator and denominator domain products. -/
theorem accumulator_products_eq_of_copy (D : EvaluationDomain F n)
    (cs : ConstraintSystem F m n) (L : CosetLabels D)
    (a : Fin 3 → degreeLT F n)
    (ha : cs.CopyConstraintsSatisfied (polynomialOccurrences D a)) (β γ : F) :
    (∏ i, (accumulatorNumerator a L.multiplier β γ).eval (D.node i)) =
      ∏ i, (accumulatorDenominator a (permutationPolynomials D cs L.label)
        β γ).eval (D.node i) := by
  apply sub_eq_zero.mp
  rw [accumulator_products_sub_eq_fingerprint]
  exact cs.fingerprint_eq_zero_of_copyConstraints L _ ha β γ

/-- Any normalized accumulator makes the permutation fingerprint vanish. -/
theorem fingerprint_eq_zero_of_accumulator (ω : F) (hω : IsPrimitiveRoot ω n)
    (cs : ConstraintSystem F m n) (L : CosetLabels (EvaluationDomain.primitiveRoot ω hω))
    (a : Fin 3 → degreeLT F n) (β γ : F) (Z : F[X])
    (hZ : AccumulatorRelation (EvaluationDomain.primitiveRoot ω hω) ω
      (accumulatorNumerator a L.multiplier β γ)
      (accumulatorDenominator a
        (permutationPolynomials (EvaluationDomain.primitiveRoot ω hω) cs L.label) β γ) Z) :
    PermutationFingerprint.fingerprint
      (polynomialOccurrences (EvaluationDomain.primitiveRoot ω hω) a)
      L.labelEmbedding cs.perm β γ = 0 := by
  rw [← accumulator_products_sub_eq_fingerprint]
  exact sub_eq_zero.mpr (accumulator_products_eq ω hω _ _ _ hZ)

/-- The denominator has a zero column factor at some row. -/
def BadChallenge (D : EvaluationDomain F n) (a s : Fin 3 → degreeLT F n)
    (β γ : F) : Prop :=
  ∃ c i, (a c).val.eval (D.node i) + β * (s c).val.eval (D.node i) + γ = 0

/-- Outside the explicit bad set every row denominator is nonzero. -/
theorem accumulatorDenominator_ne_zero (D : EvaluationDomain F n)
    (a s : Fin 3 → degreeLT F n) (β γ : F) (hgood : ¬ BadChallenge D a s β γ)
    (i : Fin n) : (accumulatorDenominator a s β γ).eval (D.node i) ≠ 0 := by
  rw [eval_accumulatorDenominator]
  apply Finset.prod_ne_zero_iff.mpr
  intro c _ hc
  exact hgood ⟨c, i, hc⟩

open scoped ProbabilityTheory NNReal in
/-- At most `3n / |F|` of joint uniform challenges have a zero denominator factor. -/
theorem prob_badChallenge_le [Fintype F] [SampleableType F]
    (D : EvaluationDomain F n) (a s : Fin 3 → degreeLT F n) :
    Pr{let r ← $ᵗ (F × F)}[BadChallenge D a s r.1 r.2] ≤
      (((3 * n : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) := by
  have h := AffineFactorBadChallenge.prob_badChallenge_le
    (fun p : Fin 3 × Fin n => (a p.1).val.eval (D.node p.2))
    (fun p : Fin 3 × Fin n => (s p.1).val.eval (D.node p.2))
  simpa [AffineFactorBadChallenge.BadChallenge, BadChallenge] using h

/-- Copy-consistent columns admit the honest accumulator outside the zero-factor bad set. -/
theorem honestAccumulator_relation_of_copy (ω : F) (hω : IsPrimitiveRoot ω n)
    (hn : 0 < n) (cs : ConstraintSystem F m n)
    (L : CosetLabels (EvaluationDomain.primitiveRoot ω hω))
    (a : Fin 3 → degreeLT F n) (β γ : F)
    (ha : cs.CopyConstraintsSatisfied
      (polynomialOccurrences (EvaluationDomain.primitiveRoot ω hω) a))
    (hgood : ¬ BadChallenge (EvaluationDomain.primitiveRoot ω hω) a
      (permutationPolynomials (EvaluationDomain.primitiveRoot ω hω) cs L.label) β γ) :
    let N := accumulatorNumerator a L.multiplier β γ
    let Q := accumulatorDenominator a
      (permutationPolynomials (EvaluationDomain.primitiveRoot ω hω) cs L.label) β γ
    AccumulatorRelation (EvaluationDomain.primitiveRoot ω hω) ω N Q
      (honestAccumulator ω hω N Q).val := by
  apply honestAccumulator_relation ω hω hn
  · exact accumulatorDenominator_ne_zero _ _ _ β γ hgood
  · exact accumulator_products_eq_of_copy _ cs L a ha β γ

end Plonk
