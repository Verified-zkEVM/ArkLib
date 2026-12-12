/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Data.CodingTheory.ProximityGenerator.MultilinearBasic
public import ArkLib.Data.MvPolynomial.Multilinear
public import Mathlib.Algebra.Polynomial.OfFn

/-!
# Zero evasion for batching generators

A generator `G : Generator S ℓ F` sends a seed `σ : S` to a vector of weights `G σ : ℓ → F`. It is
zero-evading with error `ε` when, for every fixed nonzero vector `v`, the weights of a uniform seed
are orthogonal to `v` (`G σ ⬝ᵥ v = 0`) with probability at most `ε`. A protocol that batches
claims with the weights `G σ` uses this bound as the soundness error of the seed.

This file proves zero evasion for five generators:

* the powers `1, α, …, α ^ (k - 1)` of one field element, with error `(k - 1) / |F|`;
* the affine coordinates `(1, r₁, …, rₙ)`, with error `1 / |F|`;
* the independent generator `ρ ↦ ρ`, whose seed is the vector of weights, with error `1 / |F|`;
* the tensor products of affine lines (the squarefree monomials in `m` variables), with error
  `m / |F|`;
* the eq generator on the Boolean cube `{0, 1}^k`, whose weight at `y` is `eq(τ, y)`, with error
  `k / |F|`.

The last three are instances of one bound for polynomial generators: the generator evaluates a
linearly independent family of polynomials of total degree at most `d` at a uniform point, and
its error is `d / |F|` by the Schwartz–Zippel lemma.

## Main definitions

* `CoreDefinitions.powerBatchGenerator F k`: the powers of one field element, as `k` weights.
* `CoreDefinitions.independentGenerator ℓ R`: the seed `ρ : ℓ → R` is the vector of weights.
* `CoreDefinitions.eqGenerator R k`: the seed is a point `τ : Fin k → R`, and the weight of the
  cube point `y : Fin k → Fin 2` is `eq(τ, y) = ∏ i, (τ i * y i + (1 - τ i) * (1 - y i))`.
* `CoreDefinitions.cappedError ε`: the unit-interval error `min 1 ε`.

## Main statements

* `CoreDefinitions.IsZeroEvadingGenerator.prob_le`: zero evasion bounds the probability at each
  fixed nonzero vector.
* `CoreDefinitions.isZeroEvadingGenerator_of_prob_le`: pointwise bounds give zero evasion, with
  the error capped at one.
* `CoreDefinitions.prob_dotProduct_polynomialGenerator_eq_zero_le`: a linearly independent family
  of polynomials of total degree at most `d` over a finite integral domain gives a generator with
  error `d / |F|`.
* `CoreDefinitions.prob_dotProduct_independentGenerator_eq_zero`: the independent generator fails
  at a fixed nonzero vector with probability exactly `1 / |F|`.
* `CoreDefinitions.dotProduct_eqGenerator`: the batch `eqGenerator R k τ ⬝ᵥ v` is the multilinear
  extension of `v` evaluated at `τ`.
* `CoreDefinitions.prob_dotProduct_eqGenerator_eq_zero_le`: the eq generator over a finite
  integral domain has error `k / |F|`.
* `CoreDefinitions.isZeroEvadingGenerator_powerBatchGenerator`,
  `CoreDefinitions.isZeroEvadingGenerator_affineSpaceGenerator`,
  `CoreDefinitions.isZeroEvadingGenerator_independentGenerator`,
  `CoreDefinitions.isZeroEvadingGenerator_multilinearGenerator`,
  `CoreDefinitions.isZeroEvadingGenerator_eqGenerator`: the zero-evasion statements.

## Implementation notes

* **Two forms of each bound.** The pointwise bounds (`prob_dotProduct_…_le`) hold even when the
  ratio exceeds one, and their errors are extended nonnegative reals. A protocol states its
  soundness error with them. `IsZeroEvadingGenerator` takes a unit-interval error, and the
  zero-evasion statements cap the ratio at one (`cappedError`).
* **Integral domains.** The bounds for polynomial generators and for the eq generator need only a
  finite integral domain, as the Sum-check zero-check does. The zero-evasion statements take a
  field, as `IsZeroEvadingGenerator` does.
* **Computable generators.** The generators are computable: the eq generator is the explicit
  product, not `MvPolynomial.eqTilde`. `eqGenerator_eq_eval` and `dotProduct_eqGenerator` read it
  back as a polynomial evaluation for the analysis.

## References

* [Setty, S., *Spartan: Efficient and general-purpose zkSNARKs without trusted setup*][spartan],
  for the independent and eq generators.
* [Gabizon, A., Williamson, Z. J., and Ciobotaru, O., *PLONK: Permutations over Lagrange-bases
  for Oecumenical Noninteractive arguments of Knowledge*][GWZC19], for power batching.
-/

@[expose] public section

namespace CoreDefinitions

open scoped ProbabilityTheory ENNReal NNReal BigOperators
open ProbabilityTheory Probability unitInterval

variable {F : Type} [Field F] [Fintype F] [SampleableType F]

omit [Fintype F] [SampleableType F] in
/-- Zero evasion bounds the failure probability at each fixed nonzero vector. -/
theorem IsZeroEvadingGenerator.prob_le {S ℓ : Type}
    [SampleableType S] [Fintype ℓ] {G : Generator S ℓ F} {ε : I}
    (hG : IsZeroEvadingGenerator G ε) (v : ℓ → F) (hv : v ≠ 0) :
    Pr{let s ← $ᵗ S}[dotProduct (G s) v = 0] ≤ ENNReal.ofReal ε := by
  apply le_trans (le_sSup ?_) hG
  exact ⟨v, hv, rfl⟩

/-- Restrict the powers curve to exactly `k` coordinates, including the empty family. -/
abbrev powerBatchGenerator (F : Type) [Field F] (k : ℕ) : Generator F (Fin k) F :=
  fun a i => univariatePowersGenerator F k a i.castSucc

/-- A nonzero vector annihilates a uniformly sampled powers curve with probability at most
`(k - 1) / |F|`. -/
theorem prob_dotProduct_powerBatchGenerator_eq_zero_le {k : ℕ} (v : Fin k → F) (hv : v ≠ 0) :
    Pr{let a ← $ᵗ F}[dotProduct (powerBatchGenerator F k a) v = 0] ≤
      ((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  classical
  have hp : Polynomial.ofFn k v ≠ 0 := by
    intro h
    apply hv
    funext i
    simpa [i.isLt] using congrArg (fun p : Polynomial F => p.coeff i.val) h
  have hk : 1 ≤ k := by
    by_contra h
    have : k = 0 := by omega
    subst k
    exact hv (Subsingleton.elim _ _)
  have hd := Nat.le_pred_of_lt (Polynomial.ofFn_natDegree_lt hk v)
  simpa [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, dotProduct, powerBatchGenerator, univariatePowersGenerator,
    mul_comm] using prob_polynomial_eval_eq_le hp hd
      (show (0 : Polynomial F).natDegree ≤ k - 1 by simp)

/-- Turn a nonnegative probability bound into a unit-interval error. -/
def cappedError (ε : ℝ≥0) : I :=
  ⟨min 1 (ε : ℝ), by constructor <;> simp⟩

omit [Fintype F] [SampleableType F] in
/-- Pointwise bounds on all nonzero vectors give zero evasion, capped at probability one. -/
theorem isZeroEvadingGenerator_of_prob_le {S ℓ : Type}
    [SampleableType S] [Fintype ℓ] (G : Generator S ℓ F) (ε : ℝ≥0)
    (hG : ∀ v : ℓ → F, v ≠ 0 →
      Pr{let s ← $ᵗ S}[dotProduct (G s) v = 0] ≤ (ε : ℝ≥0∞)) :
    IsZeroEvadingGenerator G (cappedError ε) := by
  classical
  unfold IsZeroEvadingGenerator
  refine sSup_le ?_
  rintro y ⟨v, hv, rfl⟩
  change _ ≤ ENNReal.ofReal (min 1 (ε : ℝ))
  rw [ENNReal.ofReal_min]
  simpa using le_min (prEvent_le_one _) (hG v hv)

/-- The powers curve has zero-evasion error `(k - 1) / |F|`, capped at one. -/
theorem isZeroEvadingGenerator_powerBatchGenerator (k : ℕ) :
    IsZeroEvadingGenerator (powerBatchGenerator F k)
      (cappedError ((k - 1 : ℕ) / Fintype.card F : ℝ≥0)) := by
  apply isZeroEvadingGenerator_of_prob_le
  intro v hv
  simpa only [ENNReal.coe_div (by exact_mod_cast Fintype.card_ne_zero :
    (Fintype.card F : ℝ≥0) ≠ 0), ENNReal.coe_natCast] using
    prob_dotProduct_powerBatchGenerator_eq_zero_le v hv

/-! ### Polynomial generators -/

/-- **Zero evasion of polynomial generators.** Let `P` be a linearly independent family of
polynomials in the variables `ι` over a finite integral domain `R`, each of total degree at most
`d`. The generator evaluates the family at a uniform point `r : ι → R`. Its weights are orthogonal
to a fixed nonzero vector `v` with probability at most `d / |R|`. The product of the weights
with `v` is the value at `r` of the polynomial `∑ i, v i • P i`, which is nonzero by linear
independence and has total degree at most `d`. The Schwartz–Zippel lemma
(`prEvent_eval_eq_zero_univ_le_div`) bounds the probability that it vanishes. -/
theorem prob_dotProduct_polynomialGenerator_eq_zero_le {R ι ℓ : Type} [CommRing R] [IsDomain R]
    [Fintype R] [Finite ι] [SampleableType (ι → R)] [Fintype ℓ] {d : ℕ}
    (P : ℓ → MvPolynomial ι R) (hP : LinearIndependent R P)
    (hd : ∀ i, (P i).totalDegree ≤ d) (v : ℓ → R) (hv : v ≠ 0) :
    Pr{let r ← $ᵗ (ι → R)}[(fun i => MvPolynomial.eval r (P i)) ⬝ᵥ v = 0] ≤
      (d : ℝ≥0∞) / Fintype.card R := by
  let combination : MvPolynomial ι R := ∑ i, v i • P i
  have hnonzero : combination ≠ 0 := fun h =>
    hv (funext (Fintype.linearIndependent_iff.mp hP v h))
  have hdegree : combination.totalDegree ≤ d :=
    (MvPolynomial.totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun i _ => (MvPolynomial.totalDegree_smul_le _ _).trans (hd i))
  have heval (r : ι → R) :
      (fun i => MvPolynomial.eval r (P i)) ⬝ᵥ v = MvPolynomial.eval r combination := by
    simp [combination, dotProduct, MvPolynomial.smul_eval, mul_comm]
  simpa only [heval] using prEvent_eval_eq_zero_univ_le_div combination hnonzero hdegree

/-- Monomials with distinct exponent vectors form a zero-evading polynomial generator. -/
theorem prob_dotProduct_monomialGenerator_eq_zero_le {s d : ℕ} {ℓ : Type} [Fintype ℓ]
    (e : ℓ → (Fin s →₀ ℕ)) (he : Function.Injective e)
    (hd : ∀ i, (e i).sum (fun _ n => n) ≤ d) (v : ℓ → F) (hv : v ≠ 0) :
    Pr{let r ← $ᵗ (Fin s → F)}[
      dotProduct (fun i => MvPolynomial.eval r (MvPolynomial.monomial (e i) (1 : F))) v = 0] ≤
      (d : ℝ≥0∞) / Fintype.card F := by
  have hP : LinearIndependent F fun i => MvPolynomial.monomial (e i) (1 : F) := by
    simpa only [Function.comp_def, MvPolynomial.coe_basisMonomials] using
      (MvPolynomial.basisMonomials (Fin s) F).linearIndependent.comp e he
  exact prob_dotProduct_polynomialGenerator_eq_zero_le _ hP
    (fun i => (MvPolynomial.totalDegree_monomial_le _ _).trans (hd i)) v hv

/-- Exponents for the constant monomial followed by the individual variables. -/
noncomputable def affineExponents (n : ℕ) : Fin (n + 1) → (Fin n →₀ ℕ) :=
  Fin.cases 0 (fun i => Finsupp.single i 1)

lemma affineExponents_injective (n : ℕ) : Function.Injective (affineExponents n) := by
  intro i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · intro _; rfl
  · intro h
    have hh := congrArg (fun e : Fin n →₀ ℕ => e b) h
    simp [affineExponents] at hh
  · intro h
    have hh := congrArg (fun e : Fin n →₀ ℕ => e a) h
    simp [affineExponents] at hh
  · simp only [affineExponents, Fin.cases_succ, Finsupp.single_eq_single_iff]
    intro h
    exact congrArg Fin.succ (h.resolve_right (by simp)).1

/-- A nonzero affine form vanishes with probability at most `1 / |F|`. -/
theorem prob_dotProduct_affineSpaceGenerator_eq_zero_le (n : ℕ)
    (v : Fin (n + 1) → F) (hv : v ≠ 0) :
    Pr{let r ← $ᵗ (Fin n → F)}[dotProduct (AffineSpaceGenerator F n r) v = 0] ≤
      (1 : ℝ≥0∞) / Fintype.card F := by
  have heval (r : Fin n → F) (i : Fin (n + 1)) :
      MvPolynomial.eval r (MvPolynomial.monomial (affineExponents n i) (1 : F)) =
        AffineSpaceGenerator F n r i := by
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [affineExponents, AffineSpaceGenerator, MvPolynomial.eval_monomial]
  have hd (i : Fin (n + 1)) : (affineExponents n i).sum (fun _ a => a) ≤ 1 := by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [affineExponents]
  simpa only [heval, Nat.cast_one] using
    prob_dotProduct_monomialGenerator_eq_zero_le (affineExponents n)
      (affineExponents_injective n) hd v hv

/-- Affine coordinates have zero-evasion error `1 / |F|`. -/
theorem isZeroEvadingGenerator_affineSpaceGenerator (n : ℕ) :
    IsZeroEvadingGenerator (AffineSpaceGenerator F n)
      (cappedError (1 / Fintype.card F : ℝ≥0)) := by
  apply isZeroEvadingGenerator_of_prob_le
  intro v hv
  simpa only [ENNReal.coe_div (by exact_mod_cast Fintype.card_ne_zero :
    (Fintype.card F : ℝ≥0) ≠ 0), ENNReal.coe_one, ENNReal.coe_natCast] using
    prob_dotProduct_affineSpaceGenerator_eq_zero_le n v hv

/-! ### The independent generator -/

/-- **The independent generator.** The seed `ρ : ℓ → R` is the vector of weights itself. A uniform
seed gives independent uniform weights. Spartan batches its three row claims with it. -/
def independentGenerator (ℓ R : Type) : Generator (ℓ → R) ℓ R :=
  fun ρ => ρ

omit [SampleableType F] in
/-- **The error of the independent generator.** Uniform weights `ρ : ℓ → F` are orthogonal to a
fixed nonzero vector `v` with probability exactly `1 / |F|`: the linear form `ρ ↦ v ⬝ᵥ ρ` is
onto `F`, and each of its fibres has the same size
(`Probability.prob_dotProduct_eq_zero_eq_inv_card`). -/
theorem prob_dotProduct_independentGenerator_eq_zero {ℓ : Type} [Fintype ℓ]
    [SampleableType (ℓ → F)] (v : ℓ → F) (hv : v ≠ 0) :
    Pr{let ρ ← $ᵗ (ℓ → F)}[independentGenerator ℓ F ρ ⬝ᵥ v = 0] =
      (1 : ℝ≥0∞) / Fintype.card F := by
  simp_rw [independentGenerator, dotProduct_comm _ v, one_div]
  exact Probability.prob_dotProduct_eq_zero_eq_inv_card v hv

omit [SampleableType F] in
/-- The independent generator has zero-evasion error `1 / |F|`. -/
theorem isZeroEvadingGenerator_independentGenerator (ℓ : Type) [Fintype ℓ]
    [SampleableType (ℓ → F)] :
    IsZeroEvadingGenerator (independentGenerator ℓ F)
      (cappedError (1 / Fintype.card F : ℝ≥0)) := by
  apply isZeroEvadingGenerator_of_prob_le
  intro v hv
  rw [ENNReal.coe_div (by exact_mod_cast Fintype.card_ne_zero), ENNReal.coe_one,
    ENNReal.coe_natCast]
  exact (prob_dotProduct_independentGenerator_eq_zero v hv).le

/-- The recursive monomial ordering as binary exponent vectors. -/
def multilinearBinaryIndex : (m : ℕ) → Fin (2 ^ m) ≃ (Fin m → Fin 2)
  | 0 =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => 0
      left_inv := fun i => (Fin.eq_zero i).symm
      right_inv := fun _ => Subsingleton.elim _ _ }
  | m + 1 => ((multilinearIndex m).symm.trans
      ((Equiv.refl (Fin 2)).prodCongr (multilinearBinaryIndex m))).trans
        (Fin.consEquiv (fun _ : Fin (m + 1) => Fin 2))

omit [Fintype F] [SampleableType F] in
/-- Each tensor coordinate is the squarefree monomial indexed by its binary vector. -/
theorem multilinearGenerator_eq_prod (m : ℕ) (r : Fin m → F) (i : Fin (2 ^ m)) :
    multilinearGenerator F m r i = ∏ j, r j ^ (multilinearBinaryIndex m i j).val := by
  induction m with
  | zero => simp [multilinearGenerator]
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    change AffineLineGenerator F (r 0) ((multilinearIndex m).symm i).1 *
      multilinearGenerator F m (fun j => r j.succ) ((multilinearIndex m).symm i).2 = _
    rw [ih]
    change AffineLineGenerator F (r 0) ((multilinearIndex m).symm i).1 * _ =
      r 0 ^ ((multilinearIndex m).symm i).1.val * _
    congr 1
    generalize ((multilinearIndex m).symm i).1 = a
    fin_cases a <;> simp [AffineLineGenerator]

/-- The exponent vector of a binary monomial. This is a mathematical polynomial index. -/
noncomputable def binaryExponents {m : ℕ} (b : Fin m → Fin 2) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (b j).val)

lemma binaryExponents_injective (m : ℕ) :
    Function.Injective (binaryExponents : (Fin m → Fin 2) → (Fin m →₀ ℕ)) := by
  intro a b h
  funext j
  apply Fin.ext
  exact congrArg (fun e : Fin m →₀ ℕ => e j) h

/-- A nonzero multilinear form in `m` seeds vanishes with probability at most `m / |F|`. -/
theorem prob_dotProduct_multilinearGenerator_eq_zero_le (m : ℕ)
    (v : Fin (2 ^ m) → F) (hv : v ≠ 0) :
    Pr{let r ← $ᵗ (Fin m → F)}[dotProduct (multilinearGenerator F m r) v = 0] ≤
      (m : ℝ≥0∞) / Fintype.card F := by
  classical
  let e : Fin (2 ^ m) → (Fin m →₀ ℕ) := fun i =>
    binaryExponents (multilinearBinaryIndex m i)
  have he : Function.Injective e :=
    (binaryExponents_injective m).comp (multilinearBinaryIndex m).injective
  have hd (i : Fin (2 ^ m)) : (e i).sum (fun _ a => a) ≤ m := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ j : Fin m, (multilinearBinaryIndex m i j).val) ≤ m
    calc _ ≤ ∑ _j : Fin m, 1 :=
          Finset.sum_le_sum fun j _ => Nat.le_of_lt_succ (multilinearBinaryIndex m i j).isLt
      _ = m := by simp
  have heval (r : Fin m → F) (i : Fin (2 ^ m)) :
      MvPolynomial.eval r (MvPolynomial.monomial (e i) (1 : F)) =
        multilinearGenerator F m r i := by
    rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (by simp)]
    exact (multilinearGenerator_eq_prod _ _ _).symm
  simpa only [heval] using prob_dotProduct_monomialGenerator_eq_zero_le e he hd v hv

/-- Tensor products of affine lines have zero-evasion error `m / |F|`, capped at one. -/
theorem isZeroEvadingGenerator_multilinearGenerator (m : ℕ) :
    IsZeroEvadingGenerator (multilinearGenerator F m)
      (cappedError (m / Fintype.card F : ℝ≥0)) := by
  apply isZeroEvadingGenerator_of_prob_le
  intro v hv
  simpa only [ENNReal.coe_div (by exact_mod_cast Fintype.card_ne_zero :
    (Fintype.card F : ℝ≥0) ≠ 0), ENNReal.coe_natCast] using
    prob_dotProduct_multilinearGenerator_eq_zero_le m v hv

/-! ### The eq generator on the Boolean cube -/

/-- **The eq generator on the Boolean cube** `{0, 1}^k`. The seed is a point `τ : Fin k → R`, and
the weight of the cube point `y : Fin k → Fin 2` is
`eq(τ, y) = ∏ i, (τ i * y i + (1 - τ i) * (1 - y i))`. On the cube, `eq(·, y)` is the indicator
of `y`. The Sum-check zero-check batches the claims `G(y) = 0` at the cube points with these
weights. -/
def eqGenerator (R : Type) [CommRing R] (k : ℕ) : Generator (Fin k → R) (Fin k → Fin 2) R :=
  fun τ y => ∏ i, (τ i * (y i : R) + (1 - τ i) * (1 - (y i : R)))

section EqGenerator

variable {R : Type} [CommRing R] {k : ℕ}

/-- The weight `eq(τ, y)` is the value at `τ` of the equality polynomial of the cube point `y`
(`MvPolynomial.eqPolynomial`). -/
theorem eqGenerator_eq_eval (τ : Fin k → R) (y : Fin k → Fin 2) :
    eqGenerator R k τ y = MvPolynomial.eval τ (MvPolynomial.eqPolynomial (y : Fin k → R)) := by
  simp only [eqGenerator, MvPolynomial.eqPolynomial_expanded, map_prod, map_add, map_mul,
    map_sub, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X]
  exact Finset.prod_congr rfl fun i _ => by ring

/-- **The batch of the eq generator is a multilinear extension.** The weights `eq(τ, ·)` combine
the values `v : (Fin k → Fin 2) → R` on the cube into `∑ y, eq(τ, y) * v y`, the multilinear
extension of `v` evaluated at `τ` (`MvPolynomial.MLE_eval`). -/
theorem dotProduct_eqGenerator (τ : Fin k → R) (v : (Fin k → Fin 2) → R) :
    eqGenerator R k τ ⬝ᵥ v = MvPolynomial.eval τ (MvPolynomial.MLE v) := by
  simp only [MvPolynomial.MLE_eval, MvPolynomial.eqTilde, dotProduct, eqGenerator_eq_eval]

/-- **The error of the eq generator.** Over a finite integral domain `R`, the weights `eq(τ, ·)`
of a uniform point `τ` are orthogonal to a fixed nonzero vector `v` with probability at most
`k / |R|`. The equality polynomials of the cube points are linearly independent
(`MvPolynomial.linearIndependent_eqPolynomial_zeroOne`), and each has total degree at most `k`
(`prob_dotProduct_polynomialGenerator_eq_zero_le`). -/
theorem prob_dotProduct_eqGenerator_eq_zero_le [IsDomain R] [Fintype R] [SampleableType R]
    (v : (Fin k → Fin 2) → R) (hv : v ≠ 0) :
    Pr{let τ ← $ᵗ (Fin k → R)}[eqGenerator R k τ ⬝ᵥ v = 0] ≤ (k : ℝ≥0∞) / Fintype.card R := by
  have hdegree (y : Fin k → Fin 2) :
      (MvPolynomial.eqPolynomial (y : Fin k → R)).totalDegree ≤ k := by
    simpa using MvPolynomial.totalDegree_le_of_degreeOf_lt (d := 2) _ fun i =>
      (MvPolynomial.eqPolynomial_degreeOf _ i).trans_lt one_lt_two
  have heq (τ : Fin k → R) : eqGenerator R k τ =
      fun y : Fin k → Fin 2 => MvPolynomial.eval τ (MvPolynomial.eqPolynomial (y : Fin k → R)) :=
    funext (eqGenerator_eq_eval τ)
  simpa only [heq] using prob_dotProduct_polynomialGenerator_eq_zero_le _
    MvPolynomial.linearIndependent_eqPolynomial_zeroOne hdegree v hv

end EqGenerator

/-- The eq generator on `{0, 1}^k` has zero-evasion error `k / |F|`, capped at one. -/
theorem isZeroEvadingGenerator_eqGenerator (k : ℕ) :
    IsZeroEvadingGenerator (eqGenerator F k) (cappedError (k / Fintype.card F : ℝ≥0)) := by
  apply isZeroEvadingGenerator_of_prob_le
  intro v hv
  simpa only [ENNReal.coe_div (by exact_mod_cast Fintype.card_ne_zero :
    (Fintype.card F : ℝ≥0) ≠ 0), ENNReal.coe_natCast] using
    prob_dotProduct_eqGenerator_eq_zero_le v hv

end CoreDefinitions
