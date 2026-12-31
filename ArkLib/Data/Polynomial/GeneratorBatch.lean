/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Data.Polynomial.FiniteDomainQuotient
public import ArkLib.Data.CodingTheory.ProximityGenerator.Basic

/-!
# Polynomial batching by zero-evading generators

A weighted sum preserves a family's common degree budget and vanishing domain. If one member
fails to vanish, its evaluations at a failing domain point form a nonzero vector. Vanishing of
the batch implies that the weights are orthogonal to this vector, so a zero-evading generator
bounds the probability of a false batch vanishing by its zero-evasion error.

`GeneratorBatch.batch` and `GeneratorBatch.batchLT` compute the weighted sum with computable
polynomials. `batch` returns the carrier of the quotient zero test, one cutoff above its inputs.
`batchLT` stays in the inputs' carrier `CPolynomial.DegreeLT F n`.
-/

@[expose] public section

namespace Polynomial

variable {F : Type*} [Field F] {k d : ℕ}

/-- Combine a polynomial family with a vector of scalar weights.
`GeneratorBatch.batch` implements the same operation with computable polynomials. -/
noncomputable abbrev generatorBatch (f : Fin k → F[X]) (w : Fin k → F) : F[X] :=
  ∑ i, w i • f i

/-- Evaluation of a batch is the weighted sum of the original evaluations. -/
theorem generatorBatch_eval (f : Fin k → F[X]) (w : Fin k → F) (ζ : F) :
    (generatorBatch f w).eval ζ = ∑ i, w i * (f i).eval ζ := by
  simp [generatorBatch, eval_finsetSum, eval_smul, smul_eq_mul]

/-- Mapping a batch maps its polynomials and its scalar weights. -/
theorem generatorBatch_map {E : Type*} [Field E] (f : Fin k → F[X]) (φ : F →+* E)
    (w : Fin k → F) :
    (generatorBatch f w).map φ = generatorBatch (fun i => (f i).map φ) (φ ∘ w) := by
  simp [generatorBatch, smul_eq_C_mul, Polynomial.map_sum]

/-- A weighted sum preserves a strict degree budget. -/
theorem degree_generatorBatch_lt (f : Fin k → F[X]) (w : Fin k → F) (d : ℕ)
    (hf : ∀ i, (f i).degree < d) : (generatorBatch f w).degree < d := by
  rw [← mem_degreeLT]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem_degreeLT.mpr (hf i))

/-- Every weighted sum of polynomials vanishing on a domain also vanishes there. -/
theorem zeroOn_generatorBatch {H : Finset F} {f : Fin k → F[X]}
    (hf : ∀ i, ZeroOn H (f i)) (w : Fin k → F) : ZeroOn H (generatorBatch f w) := by
  intro ζ hζ
  simp [generatorBatch_eval, fun i => hf i ζ hζ]

/-- A weighted sum preserves an inclusive natural-degree budget. -/
theorem natDegree_generatorBatch_le {f : Fin k → F[X]} (w : Fin k → F)
    (hf : ∀ i, (f i).natDegree ≤ d) : (generatorBatch f w).natDegree ≤ d := by
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_smul_le _ _).trans (hf i)

/-- A weighted sum preserves a positive strict natural-degree budget, even for an empty family. -/
theorem natDegree_generatorBatch_lt {f : Fin k → F[X]} (hd : 0 < d) (w : Fin k → F)
    (hf : ∀ i, (f i).natDegree < d) : (generatorBatch f w).natDegree < d := by
  exact lt_of_le_of_lt (natDegree_generatorBatch_le w (fun i => Nat.le_pred_of_lt (hf i)))
    (Nat.pred_lt hd.ne')

/-- Vanishing of the batch forces its weights to be orthogonal to the evaluation vector
at each point of the vanishing domain. -/
theorem zeroOn_generatorBatch_dotProduct {H : Finset F} {f : Fin k → F[X]}
    {w : Fin k → F} {ζ : F} (hζ : ζ ∈ H) (h : ZeroOn H (generatorBatch f w)) :
    dotProduct w (fun i => (f i).eval ζ) = 0 := by
  simpa only [generatorBatch_eval, dotProduct] using h ζ hζ

/-- **The error vector of a false family.** Suppose some polynomial of the family `f` does not
vanish on `H`. Then a nonzero vector `v` is orthogonal to every vector of weights `w` whose batch
vanishes on `H`. The vector `v` holds the values of the family at a point of `H` where some
polynomial of the family is nonzero (`zeroOn_generatorBatch_dotProduct`). -/
theorem exists_ne_zero_forall_zeroOn_generatorBatch_dotProduct {H : Finset F} {f : Fin k → F[X]}
    (hf : ¬ ∀ i, ZeroOn H (f i)) :
    ∃ v : Fin k → F, v ≠ 0 ∧ ∀ w, ZeroOn H (generatorBatch f w) → w ⬝ᵥ v = 0 := by
  simp only [ZeroOn, not_forall] at hf
  obtain ⟨i, ζ, hmem, hne⟩ := hf
  exact ⟨fun j => (f j).eval ζ, fun h => hne (congrFun h i),
    fun w hw => zeroOn_generatorBatch_dotProduct hmem hw⟩

open ProbabilityTheory
open scoped ProbabilityTheory ENNReal

/-- A pointwise zero-evasion bound bounds the probability that a false family vanishes
when batched. The family is fixed before the uniform seed is drawn. -/
theorem prob_zeroOn_generatorBatch_le_of_pointwise {F S : Type} [Field F]
    [SampleableType S] {k : ℕ}
    (G : CoreDefinitions.Generator S (Fin k) F) {ε : ℝ≥0∞}
    (hG : ∀ v : Fin k → F, v ≠ 0 →
      Pr{let s ← $ᵗ S}[dotProduct (G s) v = 0] ≤ ε)
    {H : Finset F} {f : Fin k → F[X]} (hf : ¬ ∀ i, ZeroOn H (f i)) :
    Pr{let s ← $ᵗ S}[ZeroOn H (generatorBatch f (G s))] ≤ ε := by
  obtain ⟨v, hv, horthogonal⟩ := exists_ne_zero_forall_zeroOn_generatorBatch_dotProduct hf
  exact (prEvent_mono ($ᵗ S) _ _ fun s hs => horthogonal (G s) hs).trans (hG v hv)

/-- A zero-evading generator batches any fixed false family with error at most its
zero-evasion error. -/
theorem prob_zeroOn_generatorBatch_le {F S : Type} [Field F]
    [SampleableType S] {k : ℕ}
    (G : CoreDefinitions.Generator S (Fin k) F) {ε : unitInterval}
    (hG : CoreDefinitions.IsZeroEvadingGenerator G ε)
    {H : Finset F} {f : Fin k → F[X]} (hf : ¬ ∀ i, ZeroOn H (f i)) :
    Pr{let s ← $ᵗ S}[ZeroOn H (generatorBatch f (G s))] ≤ ENNReal.ofReal ε := by
  refine prob_zeroOn_generatorBatch_le_of_pointwise G (fun v hv => ?_) hf
  unfold CoreDefinitions.IsZeroEvadingGenerator at hG
  exact le_trans (le_sSup (show Pr{let s ← $ᵗ S}[dotProduct (G s) v = 0] ∈
    {y | ∃ u : Fin k → F, u ≠ 0 ∧ y = Pr{let s ← $ᵗ S}[dotProduct (G s) u = 0]} from
      ⟨v, hv, rfl⟩)) hG

/-! ## Power weights -/

/-- Combine a polynomial family using successive powers of a scalar challenge.
Mathlib polynomial arithmetic is noncomputable; `GeneratorBatch.batch` gives an executable model. -/
noncomputable def powerBatch (f : Fin k → F[X]) (α : F) : F[X] :=
  generatorBatch f (fun i => α ^ i.val)

/-- The virtual evaluation of a batch is the corresponding weighted sum. -/
theorem powerBatch_eval (f : Fin k → F[X]) (α ζ : F) :
    (powerBatch f α).eval ζ = ∑ i, α ^ i.val * (f i).eval ζ := by
  exact generatorBatch_eval f _ ζ

/-- Mapping a batch batches the mapped polynomials at the mapped challenge. -/
theorem powerBatch_map {E : Type*} [Field E] (f : Fin k → F[X]) (φ : F →+* E) (α : F) :
    (powerBatch f α).map φ = powerBatch (fun i => (f i).map φ) (φ α) := by
  simpa only [powerBatch, Function.comp_def, map_pow] using
    generatorBatch_map f φ (fun i => α ^ i.val)

/-- Batching preserves a strict degree budget, including the zero budget and empty family. -/
theorem degree_powerBatch_lt (f : Fin k → F[X]) (α : F) (d : ℕ)
    (hf : ∀ i, (f i).degree < d) : (powerBatch f α).degree < d := by
  exact degree_generatorBatch_lt f _ d hf

/-- Batching preserves vanishing on a finite domain for every challenge. -/
theorem zeroOn_powerBatch {S : Finset F} {f : Fin k → F[X]}
    (hf : ∀ i, ZeroOn S (f i)) (α : F) : ZeroOn S (powerBatch f α) := by
  exact zeroOn_generatorBatch hf _

/-- Batching preserves an inclusive natural-degree budget. -/
theorem natDegree_powerBatch_le {f : Fin k → F[X]} (α : F)
    (hf : ∀ i, (f i).natDegree ≤ d) : (powerBatch f α).natDegree ≤ d := by
  exact natDegree_generatorBatch_le _ hf

/-- Batching preserves a positive strict natural-degree budget, including for an empty family. -/
theorem natDegree_powerBatch_lt {f : Fin k → F[X]} (hd : 0 < d) (α : F)
    (hf : ∀ i, (f i).natDegree < d) : (powerBatch f α).natDegree < d := by
  exact natDegree_generatorBatch_lt hd _ hf

end Polynomial

namespace GeneratorBatch

open CompPoly

variable (F : Type*) [Field F] [BEq F] [LawfulBEq F]

/-- A computable polynomial of degree less than `d`, the carrier of the polynomials that a
generator batch combines. It is `CPolynomial.DegreeLT F d`.

The cutoff bounds the degree, not the natural degree. At `d = 0` the carrier contains the zero
polynomial, whereas no polynomial satisfies `p.toPoly.natDegree < 0`. For `d ≥ 1` the two bounds
agree. -/
abbrev Poly (d : ℕ) := CPolynomial.DegreeLT F d

variable {F} {d k : ℕ}

/-- A polynomial in `Poly F d` has natural degree less than `d`, for a positive cutoff `d`. -/
theorem natDegree_toPoly_lt (hd : 0 < d) (p : Poly F d) : p.val.toPoly.natDegree < d := by
  by_cases h0 : p.val.toPoly = 0
  · rw [h0, Polynomial.natDegree_zero]
    exact hd
  · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
      (Polynomial.mem_degreeLT.mp (CPolynomial.degreeLT_toPoly.mp p.property))

/-- A weighted sum of polynomials of degree less than `d` has degree less than `d`. -/
theorem sum_smul_mem_degreeLT (f : Fin k → Poly F d) (w : Fin k → F) :
    ∑ i, w i • (f i).val ∈ CPolynomial.degreeLT (R := F) d := by
  rw [CPolynomial.degreeLT_toPoly, Polynomial.mem_degreeLT, CPolynomial.toPoly_sum]
  simp only [CPolynomial.toPoly_smul]
  exact Polynomial.degree_generatorBatch_lt _ w d fun i =>
    Polynomial.mem_degreeLT.mp (CPolynomial.degreeLT_toPoly.mp (f i).property)

/-- The weighted sum `∑ i, w i • f i` of polynomials of degree less than `d`, computed with
computable polynomials. It lies in the carrier of the quotient zero test, whose polynomials have
degree at most `d`. `Polynomial.generatorBatch` is the same operation on Mathlib polynomials. -/
abbrev batch (f : Fin k → Poly F d) (w : Fin k → F) : FiniteDomainQuotient.Poly F d :=
  CPolynomial.DegreeLT.castLE d.le_succ ⟨∑ i, w i • (f i).val, sum_smul_mem_degreeLT f w⟩

/-- The executable batch represents the mathematical weighted batch. -/
theorem batch_toPoly (f : Fin k → Poly F d) (w : Fin k → F) :
    (batch f w).val.toPoly = Polynomial.generatorBatch (fun i => (f i).val.toPoly) w := by
  simp [Polynomial.generatorBatch]

/-- For a positive cutoff `d`, the executable batch has `natDegree` less than `d`, the same strict
bound as its inputs. The hypothesis `0 < d` is needed: at `d = 0` the batch is the zero polynomial,
whose `natDegree` is `0`. -/
theorem batch_natDegree_lt (hd : 0 < d) (f : Fin k → Poly F d) (w : Fin k → F) :
    (batch f w).val.toPoly.natDegree < d := by
  rw [batch_toPoly]
  exact Polynomial.natDegree_generatorBatch_lt hd w fun i => natDegree_toPoly_lt hd (f i)

variable {n : ℕ}

/-- The weighted sum `∑ i, w i • f i` of a family of polynomials of degree less than `n`, in the
same carrier `CPolynomial.DegreeLT F n`. It uses the addition and scalar multiplication of the
carrier, and is computable. `batch` instead returns the carrier of the quotient zero test, one
cutoff higher. -/
def batchLT (w : Fin k → F) (f : Fin k → CPolynomial.DegreeLT F n) : CPolynomial.DegreeLT F n :=
  ∑ i, w i • f i

/-- The batch in the inputs' carrier represents the mathematical weighted batch. The value of a
sum in `CPolynomial.DegreeLT F n` is the sum of the values, by definition of `+` and `•` there. -/
theorem batchLT_toPoly (w : Fin k → F) (f : Fin k → CPolynomial.DegreeLT F n) :
    (batchLT w f).val.toPoly = Polynomial.generatorBatch (fun i => (f i).val.toPoly) w := by
  have hval : (batchLT w f).val = ∑ i, w i • (f i).val :=
    map_sum (AddMonoidHom.mk' (Subtype.val : CPolynomial.DegreeLT F n → CPolynomial F)
      fun _ _ => rfl) _ _
  rw [hval, CPolynomial.toPoly_sum]
  simp only [CPolynomial.toPoly_smul, Polynomial.generatorBatch]

end GeneratorBatch
