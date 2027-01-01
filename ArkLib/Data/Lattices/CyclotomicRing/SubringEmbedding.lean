/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import ArkLib.Data.Lattices.CyclotomicRing.Galois.Automorphism
public import ArkLib.Data.Lattices.CyclotomicRing.NormBounds.Basic
public import ArkLib.Data.Lattices.CyclotomicRing.Subfield.Basis

/-!
# The Subring Embedding Between Power-of-Two Cyclotomic Rings

For $\beta \le \alpha$ and a coefficient field `R`, the substitution
$Y \mapsto X^{2^{\alpha-\beta}}$ maps $R[Y]/(Y^{2^\beta}+1)$ into $R[X]/(X^{2^\alpha}+1)$. It is
well defined because $(X^{2^{\alpha-\beta}})^{2^\beta} = X^{2^\alpha} = -1$. On reduced
representatives, `subringEmbedding β α` moves coefficient $k$ to position
$k \cdot 2^{\alpha-\beta}$ and puts zeros at every other position. It is an injective ring
homomorphism, so it maps units to units, and it preserves the centered $\ell_1$, squared $\ell_2$
and $\ell_\infty$ norms over `ZMod q`.

`extendScalars f β` extends scalars along a field homomorphism `f : R →+* E`: it maps
$R[Y]/(Y^{2^\beta}+1)$ to $E[Y]/(Y^{2^\beta}+1)$ by applying `f` to each coefficient. It is an
injective ring homomorphism, so it also maps units to units, and it commutes with the subring
embedding.

The map is computable: like `galoisAut`, it reduces a finite sum of monomials. Its bundled form
`subringEmbeddingHom` is computable too. Multiplicativity is proved in the semantic quotient
`CyclotomicRing`, where the image of `c` is the class of `Polynomial.aeval (X ^ 2 ^ (α - β))`
applied to the polynomial of `c`.

This is the challenge-subring embedding of [DBKVBGLZT26], Section 4.4, equation (38), with
challenge-ring dimension $2^\beta$, larger ring dimension $2^\alpha$ and stride $2^{\alpha-\beta}$
for the paper's $k h_{car}$. Part (1) of Lemma 4.2 there is `isUnit_subringEmbedding`. The
lemma's last sentence, that a unit of the challenge subring $S$ stays a unit after extending
scalars to $S_E$, is `isUnit_extendScalars` at the inclusion of the coefficient field into $E$.
Part (2) is the three norm identities. Part (3), that multiplication by $c$ in $S$ and by its
image in the larger ring have the same Euclidean operator norm, is `Rq.mulOpNorm_subringEmbedding`.
It is proved in `NormBounds.MultiplicationNorm`, which imports this file, so that this file does not
depend on Mathlib's matrix analysis. See [the paper page](../../../../docs/kb/papers/DBKVBGLZT26.md)
for the correspondence.

## Main definitions

* `CyclotomicModulus.subringEmbedding β α`: the map
  `Rq (powTwoCyclotomic β) → Rq (powTwoCyclotomic α)` given by $Y \mapsto X^{2^{\alpha-\beta}}$.
* `CyclotomicModulus.subringEmbeddingHom`: the same map as a ring homomorphism, for
  $\beta \le \alpha$.
* `CyclotomicModulus.extendScalars f β` and `CyclotomicModulus.extendScalarsHom f β`: the map
  `Rq (powTwoCyclotomic (R := R) β) → Rq (powTwoCyclotomic (R := E) β)` that applies a field
  homomorphism `f : R →+* E` to each coefficient, and the same map as a ring homomorphism.

## Main statements

* `subringEmbedding_coeff`: coefficient $j$ of the image is coefficient $j / 2^{\alpha-\beta}$ of
  the argument when $2^{\alpha-\beta}$ divides $j$, and zero otherwise.
* `subringEmbedding_injective` and `subringEmbedding_self` (the identity for $\beta = \alpha$).
* `isUnit_subringEmbedding`: the image of a unit is a unit.
* `extendScalars_coeff`, `extendScalars_injective`, `isUnit_extendScalars` (scalar extension maps
  units to units) and `subringEmbedding_extendScalars` (scalar extension commutes with the
  subring embedding).
* `Rq.l1Norm_subringEmbedding`, `Rq.l2NormSq_subringEmbedding`, `Rq.lInftyNorm_subringEmbedding`:
  the centered norms of the image equal those of the argument.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M., Liu, F.,
    Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial Commitment
    Scheme*][DBKVBGLZT26]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

open Polynomial CompPoly CompPoly.CPolynomial Finset

namespace ArkLib.Lattices.CyclotomicModulus

section Embedding

variable {R : Type*} [Field R] [BEq R] [LawfulBEq R] [DecidableEq R]

/-- The **subring embedding** $Y \mapsto X^{2^{\alpha-\beta}}$ from $R[Y]/(Y^{2^\beta}+1)$ into
$R[X]/(X^{2^\alpha}+1)$. On a reduced representative $c = \sum_{k<2^\beta} c_k Y^k$ it forms
$\sum_k c_k X^{k \cdot 2^{\alpha-\beta}}$ and reduces modulo $X^{2^\alpha}+1$. For
$\beta \le \alpha$ no reduction occurs (`subringEmbedding_coeff`) and the map is a ring
homomorphism (`subringEmbeddingHom`). For $\beta > \alpha$ the truncated subtraction
$\alpha - \beta = 0$ gives stride $1$: the map sends $Y$ to $X$ and reduces modulo
$X^{2^\alpha}+1$, which in general does not preserve products. -/
def subringEmbedding (β α : ℕ) (c : Rq (powTwoCyclotomic (R := R) β)) :
    Rq (powTwoCyclotomic (R := R) α) :=
  Rq.mk _ (∑ k ∈ range (powTwoCyclotomic (R := R) β).φ.natDegree,
    CPolynomial.monomial (k * 2 ^ (α - β)) (c.val.coeff k))

variable {β α : ℕ}

/-- In the semantic quotient, the image of $c$ is the class of $c(X^{2^{\alpha-\beta}})$. -/
private theorem toQuotient_subringEmbedding (c : Rq (powTwoCyclotomic (R := R) β)) :
    (subringEmbedding β α c).toQuotient = Ideal.Quotient.mk _
      (Polynomial.aeval (Polynomial.X ^ 2 ^ (α - β) : Polynomial R) c.val.toPoly) := by
  rw [subringEmbedding, Rq.toQuotient_mk, quotientHom_apply, galoisAut_sum_toPoly_eq_aeval]

omit [DecidableEq R] in
/-- For $\beta \le \alpha$, substituting $X^{2^{\alpha-\beta}}$ maps the ideal generated by
$X^{2^\beta}+1$ into the ideal generated by $X^{2^\alpha}+1$, since it maps $X^{2^\beta}+1$ to
$X^{2^\alpha}+1$. -/
private theorem aeval_mem_modIdeal (h : β ≤ α) {p : Polynomial R}
    (hp : p ∈ (powTwoCyclotomic (R := R) β).modIdeal) :
    Polynomial.aeval (Polynomial.X ^ 2 ^ (α - β) : Polynomial R) p
      ∈ (powTwoCyclotomic (R := R) α).modIdeal := by
  simp only [modIdeal, Ideal.mem_span_singleton] at hp ⊢
  obtain ⟨c, rfl⟩ := hp
  rw [map_mul, powTwoCyclotomic_toPoly, powTwoCyclotomic_toPoly, map_add, map_pow, map_one,
    Polynomial.aeval_X, ← pow_mul, ← pow_add, Nat.sub_add_cancel h]
  exact dvd_mul_right _ _

/-- The subring embedding maps $0$ to $0$. -/
theorem subringEmbedding_zero : subringEmbedding (R := R) β α 0 = 0 := by
  apply Rq.toQuotient_injective (powTwoCyclotomic (R := R) α)
  rw [toQuotient_subringEmbedding, Rq.zero_val, CPolynomial.toPoly_zero, map_zero, map_zero]
  exact (map_zero (Rq.toQuotientHom _)).symm

/-- The subring embedding is additive. -/
theorem subringEmbedding_add (a b : Rq (powTwoCyclotomic (R := R) β)) :
    subringEmbedding β α (a + b) = subringEmbedding β α a + subringEmbedding β α b := by
  apply Rq.toQuotient_injective (powTwoCyclotomic (R := R) α)
  rw [show (subringEmbedding β α a + subringEmbedding β α b).toQuotient
      = (subringEmbedding β α a).toQuotient + (subringEmbedding β α b).toQuotient from
    map_add (Rq.toQuotientHom _) _ _]
  simp only [toQuotient_subringEmbedding, Rq.add_val, CPolynomial.toPoly_add, map_add]

omit [DecidableEq R] in
/-- The reduced representative of $1$ is the polynomial $1$. -/
private theorem one_val_toPoly (β : ℕ) :
    (1 : Rq (powTwoCyclotomic (R := R) β)).val.toPoly = 1 := by
  have h2 : 0 < 2 ^ β := by positivity
  change ((powTwoCyclotomic (R := R) β).reduce 1).toPoly = 1
  rw [reduce_toPoly, CPolynomial.toPoly_one]
  refine (Polynomial.modByMonic_eq_self_iff
    (IsCyclotomic.monic (Φ := powTwoCyclotomic (R := R) β))).mpr ?_
  rw [Polynomial.degree_one, powTwoCyclotomic_toPoly, ← Polynomial.C_1,
    Polynomial.degree_X_pow_add_C h2]
  exact_mod_cast h2

/-- The subring embedding maps $1$ to $1$. -/
theorem subringEmbedding_one : subringEmbedding (R := R) β α 1 = 1 := by
  apply Rq.toQuotient_injective (powTwoCyclotomic (R := R) α)
  rw [toQuotient_subringEmbedding, one_val_toPoly, map_one, map_one]
  exact (map_one (Rq.toQuotientHom _)).symm

/-- For $\beta \le \alpha$, the subring embedding is multiplicative. -/
theorem subringEmbedding_mul (h : β ≤ α) (a b : Rq (powTwoCyclotomic (R := R) β)) :
    subringEmbedding β α (a * b) = subringEmbedding β α a * subringEmbedding β α b := by
  have hmul : ∀ {γ : ℕ} (x y : Rq (powTwoCyclotomic (R := R) γ)),
      (x * y).toQuotient = x.toQuotient * y.toQuotient :=
    fun x y => map_mul (Rq.toQuotientHom _) x y
  have hab : (a * b).val.toPoly - a.val.toPoly * b.val.toPoly
      ∈ (powTwoCyclotomic (R := R) β).modIdeal := by
    rw [← Ideal.Quotient.eq, map_mul]
    simpa only [Rq.toQuotient, quotientHom_apply] using hmul a b
  apply Rq.toQuotient_injective (powTwoCyclotomic (R := R) α)
  rw [hmul, toQuotient_subringEmbedding, toQuotient_subringEmbedding, toQuotient_subringEmbedding,
    ← map_mul, ← map_mul, Ideal.Quotient.eq, ← map_sub]
  exact aeval_mem_modIdeal h hab

/-- The subring embedding $Y \mapsto X^{2^{\alpha-\beta}}$ as a ring homomorphism, for
$\beta \le \alpha$. -/
def subringEmbeddingHom (h : β ≤ α) :
    Rq (powTwoCyclotomic (R := R) β) →+* Rq (powTwoCyclotomic (R := R) α) where
  toFun := subringEmbedding β α
  map_one' := subringEmbedding_one
  map_mul' := subringEmbedding_mul h
  map_zero' := subringEmbedding_zero
  map_add' := subringEmbedding_add

/-- The ring homomorphism `subringEmbeddingHom` applies `subringEmbedding`. -/
@[simp] theorem subringEmbeddingHom_apply (h : β ≤ α) (c : Rq (powTwoCyclotomic (R := R) β)) :
    subringEmbeddingHom h c = subringEmbedding β α c := rfl

/-- For $\beta \le \alpha$, coefficient $j$ of the image of $c$ is coefficient
$j / 2^{\alpha-\beta}$ of $c$ when $2^{\alpha-\beta}$ divides $j$, and zero otherwise. -/
theorem subringEmbedding_coeff (h : β ≤ α) (c : Rq (powTwoCyclotomic (R := R) β)) (j : ℕ) :
    (subringEmbedding β α c).val.coeff j =
      if 2 ^ (α - β) ∣ j then c.val.coeff (j / 2 ^ (α - β)) else 0 := by
  have hs : 0 < 2 ^ (α - β) := by positivity
  have hα : 2 ^ β * 2 ^ (α - β) = 2 ^ α := pow_mul_pow_sub 2 h
  set P : CPolynomial R := ∑ k ∈ range (powTwoCyclotomic (R := R) β).φ.natDegree,
    CPolynomial.monomial (k * 2 ^ (α - β)) (c.val.coeff k) with hP
  have hPc : ∀ i, P.coeff i = if 2 ^ (α - β) ∣ i then c.val.coeff (i / 2 ^ (α - β)) else 0 := by
    intro i
    rw [CPolynomial.coeff_toPoly, hP, galoisAut_sum_toPoly_eq_aeval, CPolynomial.coeff_toPoly]
    exact Polynomial.coeff_expand hs c.val.toPoly i
  have hred : (powTwoCyclotomic (R := R) α).reduce P = P := by
    refine (powTwoCyclotomic (R := R) α).reduce_eq_self_of_degree_lt ?_
    rw [Polynomial.degree_eq_natDegree
        (IsCyclotomic.monic (Φ := powTwoCyclotomic (R := R) α)).ne_zero,
      ← CPolynomial.natDegree_toPoly, powTwoCyclotomic_natDegree,
      Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [← CPolynomial.coeff_toPoly, hPc]
    split_ifs
    · refine Rq.coeff_eq_zero_of_natDegree_le _ c ?_
      rw [powTwoCyclotomic_natDegree, Nat.le_div_iff_mul_le hs, hα]
      exact hm
    · rfl
  rw [subringEmbedding, Rq.mk_val, ← hP, hred, hPc]

/-- For $\beta \le \alpha$, coefficient $k \cdot 2^{\alpha-\beta}$ of the image of $c$ is
coefficient $k$ of $c$. -/
theorem subringEmbedding_coeff_mul_pow (h : β ≤ α) (c : Rq (powTwoCyclotomic (R := R) β))
    (k : ℕ) :
    (subringEmbedding β α c).val.coeff (k * 2 ^ (α - β)) = c.val.coeff k := by
  rw [subringEmbedding_coeff h, ite_eq_left (dvd_mul_left _ _),
    Nat.mul_div_cancel _ (by positivity)]

/-- For $\beta \le \alpha$, the subring embedding is injective. -/
theorem subringEmbedding_injective (h : β ≤ α) :
    Function.Injective (subringEmbedding (R := R) β α) := by
  intro a b hab
  apply Subtype.ext
  rw [CPolynomial.eq_iff_coeff]
  intro k
  rw [← subringEmbedding_coeff_mul_pow h a k, hab, subringEmbedding_coeff_mul_pow h b k]

/-- For $\beta = \alpha$ the subring embedding is the identity. -/
@[simp] theorem subringEmbedding_self (c : Rq (powTwoCyclotomic (R := R) α)) :
    subringEmbedding α α c = c := by
  apply Subtype.ext
  rw [CPolynomial.eq_iff_coeff]
  intro j
  rw [subringEmbedding_coeff le_rfl, Nat.sub_self, pow_zero, ite_eq_left (one_dvd j), Nat.div_one]

/-- For $\beta \le \alpha$, the subring embedding maps units to units. -/
theorem isUnit_subringEmbedding (h : β ≤ α) {c : Rq (powTwoCyclotomic (R := R) β)}
    (hc : IsUnit c) : IsUnit (subringEmbedding β α c) :=
  hc.map (subringEmbeddingHom h)

/-- Summing a function that vanishes at zero over the coefficients of the image gives its sum over
the coefficients of the argument: the image has the same nonzero coefficients. -/
private theorem sum_range_subringEmbedding_coeff {M : Type*} [AddCommMonoid M] (h : β ≤ α)
    (c : Rq (powTwoCyclotomic (R := R) β)) (g : R → M) (hg : g 0 = 0) :
    ∑ j ∈ range (2 ^ α), g ((subringEmbedding β α c).val.coeff j)
      = ∑ k ∈ range (2 ^ β), g (c.val.coeff k) := by
  have hs : 0 < 2 ^ (α - β) := by positivity
  have hα : 2 ^ β * 2 ^ (α - β) = 2 ^ α := pow_mul_pow_sub 2 h
  let e : ℕ ↪ ℕ := ⟨(· * 2 ^ (α - β)), fun a b hab => Nat.eq_of_mul_eq_mul_right hs hab⟩
  symm
  calc ∑ k ∈ range (2 ^ β), g (c.val.coeff k)
      = ∑ k ∈ range (2 ^ β), g ((subringEmbedding β α c).val.coeff (e k)) :=
        Finset.sum_congr rfl fun k _ => congrArg g (subringEmbedding_coeff_mul_pow h c k).symm
    _ = ∑ j ∈ (range (2 ^ β)).map e, g ((subringEmbedding β α c).val.coeff j) :=
        (Finset.sum_map _ e fun j => g ((subringEmbedding β α c).val.coeff j)).symm
    _ = ∑ j ∈ range (2 ^ α), g ((subringEmbedding β α c).val.coeff j) := by
        refine Finset.sum_subset (fun j hj => ?_) (fun j hj hnot => ?_)
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
          rw [mem_range, ← hα]
          exact Nat.mul_lt_mul_of_pos_right (mem_range.mp hk) hs
        · rw [subringEmbedding_coeff h, ite_eq_right, hg]
          intro hdvd
          refine hnot (Finset.mem_map.mpr ⟨j / 2 ^ (α - β), mem_range.mpr ?_,
            Nat.div_mul_cancel hdvd⟩)
          rw [Nat.div_lt_iff_lt_mul hs, hα]
          exact mem_range.mp hj

/-- The supremum of a function that vanishes at zero over the coefficients of the image equals its
supremum over the coefficients of the argument. -/
private theorem sup_range_subringEmbedding_coeff (h : β ≤ α)
    (c : Rq (powTwoCyclotomic (R := R) β)) (g : R → ℕ) (hg : g 0 = 0) :
    (range (2 ^ α)).sup (fun j => g ((subringEmbedding β α c).val.coeff j))
      = (range (2 ^ β)).sup (fun k => g (c.val.coeff k)) := by
  have hs : 0 < 2 ^ (α - β) := by positivity
  have hα : 2 ^ β * 2 ^ (α - β) = 2 ^ α := pow_mul_pow_sub 2 h
  refine le_antisymm (Finset.sup_le fun j hj => ?_) (Finset.sup_le fun k hk => ?_)
  · rw [subringEmbedding_coeff h]
    split_ifs
    · refine Finset.le_sup (f := fun k => g (c.val.coeff k)) (mem_range.mpr ?_)
      rw [Nat.div_lt_iff_lt_mul hs, hα]
      exact mem_range.mp hj
    · rw [hg]
      exact Nat.zero_le _
  · rw [← subringEmbedding_coeff_mul_pow h c k]
    refine Finset.le_sup (f := fun j => g ((subringEmbedding β α c).val.coeff j))
      (mem_range.mpr ?_)
    rw [← hα]
    exact Nat.mul_lt_mul_of_pos_right (mem_range.mp hk) hs

end Embedding

/-! ### Scalar extension -/

section ScalarExtension

variable {R E : Type*} [Field R] [BEq R] [LawfulBEq R] [Field E] [BEq E] [LawfulBEq E]
  [DecidableEq E]

/-- **Scalar extension** along a field homomorphism `f : R →+* E`: the map from
$R[Y]/(Y^{2^\beta}+1)$ to $E[Y]/(Y^{2^\beta}+1)$ that applies `f` to each coefficient of the
reduced representative. It is a ring homomorphism (`extendScalarsHom`). -/
def extendScalars (f : R →+* E) (β : ℕ) (c : Rq (powTwoCyclotomic (R := R) β)) :
    Rq (powTwoCyclotomic (R := E) β) :=
  (Rq.powTwoCoeffEquiv β).symm fun i => f (c.val.coeff i)

variable {β α : ℕ}

/-- Coefficient $k$ of the scalar extension of $c$ is `f` applied to coefficient $k$ of $c$. -/
theorem extendScalars_coeff (f : R →+* E) (c : Rq (powTwoCyclotomic (R := R) β)) (k : ℕ) :
    (extendScalars f β c).val.coeff k = f (c.val.coeff k) := by
  by_cases hk : k < 2 ^ β
  · exact congrFun ((Rq.powTwoCoeffEquiv β).apply_symm_apply _) ⟨k, hk⟩
  · rw [coeff_eq_zero_of_le β _ (Nat.not_lt.mp hk), coeff_eq_zero_of_le β c (Nat.not_lt.mp hk),
      map_zero]

/-- The polynomial of the scalar extension of $c$ is the polynomial of $c$ mapped by `f`. -/
private theorem extendScalars_toPoly (f : R →+* E) (c : Rq (powTwoCyclotomic (R := R) β)) :
    (extendScalars f β c).val.toPoly = Polynomial.map f c.val.toPoly := by
  ext k
  rw [Polynomial.coeff_map, ← CPolynomial.coeff_toPoly, ← CPolynomial.coeff_toPoly,
    extendScalars_coeff]

/-- In the semantic quotient, the scalar extension of $c$ is the class of the polynomial of $c$
mapped by `f`. -/
private theorem toQuotient_extendScalars (f : R →+* E) (c : Rq (powTwoCyclotomic (R := R) β)) :
    (extendScalars f β c).toQuotient = Ideal.Quotient.mk _ (Polynomial.map f c.val.toPoly) := by
  rw [Rq.toQuotient, quotientHom_apply, extendScalars_toPoly]

omit [DecidableEq E] in
/-- Mapping coefficients by `f` sends the ideal generated by $Y^{2^\beta}+1$ over `R` into the
ideal generated by $Y^{2^\beta}+1$ over `E`. -/
private theorem map_mem_modIdeal (f : R →+* E) {p : Polynomial R}
    (hp : p ∈ (powTwoCyclotomic (R := R) β).modIdeal) :
    Polynomial.map f p ∈ (powTwoCyclotomic (R := E) β).modIdeal := by
  simp only [modIdeal, Ideal.mem_span_singleton] at hp ⊢
  obtain ⟨c, rfl⟩ := hp
  rw [Polynomial.map_mul, powTwoCyclotomic_toPoly, powTwoCyclotomic_toPoly, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  exact dvd_mul_right _ _

/-- Scalar extension maps $0$ to $0$. -/
theorem extendScalars_zero (f : R →+* E) : extendScalars f β 0 = 0 := by
  apply Rq.toQuotient_injective (powTwoCyclotomic (R := E) β)
  rw [toQuotient_extendScalars, Rq.zero_val, CPolynomial.toPoly_zero, Polynomial.map_zero,
    map_zero]
  exact (map_zero (Rq.toQuotientHom _)).symm

/-- Scalar extension is additive. -/
theorem extendScalars_add (f : R →+* E) (a b : Rq (powTwoCyclotomic (R := R) β)) :
    extendScalars f β (a + b) = extendScalars f β a + extendScalars f β b := by
  apply Rq.toQuotient_injective (powTwoCyclotomic (R := E) β)
  rw [show (extendScalars f β a + extendScalars f β b).toQuotient
      = (extendScalars f β a).toQuotient + (extendScalars f β b).toQuotient from
    map_add (Rq.toQuotientHom _) _ _]
  simp only [toQuotient_extendScalars, Rq.add_val, CPolynomial.toPoly_add, Polynomial.map_add,
    map_add]

/-- Scalar extension maps $1$ to $1$. -/
theorem extendScalars_one (f : R →+* E) : extendScalars f β 1 = 1 := by
  apply Rq.toQuotient_injective (powTwoCyclotomic (R := E) β)
  rw [toQuotient_extendScalars, one_val_toPoly, Polynomial.map_one, map_one]
  exact (map_one (Rq.toQuotientHom _)).symm

/-- Scalar extension is multiplicative. -/
theorem extendScalars_mul (f : R →+* E) (a b : Rq (powTwoCyclotomic (R := R) β)) :
    extendScalars f β (a * b) = extendScalars f β a * extendScalars f β b := by
  have hab : (a * b).val.toPoly - a.val.toPoly * b.val.toPoly
      ∈ (powTwoCyclotomic (R := R) β).modIdeal := by
    have hmul : (a * b).toQuotient = a.toQuotient * b.toQuotient :=
      map_mul (Rq.toQuotientHom _) a b
    rw [← Ideal.Quotient.eq, map_mul]
    simpa only [Rq.toQuotient, quotientHom_apply] using hmul
  have hmul : (extendScalars f β a * extendScalars f β b).toQuotient
      = (extendScalars f β a).toQuotient * (extendScalars f β b).toQuotient :=
    map_mul (Rq.toQuotientHom _) _ _
  apply Rq.toQuotient_injective (powTwoCyclotomic (R := E) β)
  rw [hmul, toQuotient_extendScalars, toQuotient_extendScalars, toQuotient_extendScalars,
    ← map_mul, Ideal.Quotient.eq, ← Polynomial.map_mul, ← Polynomial.map_sub]
  exact map_mem_modIdeal f hab

/-- Scalar extension along `f : R →+* E` as a ring homomorphism. -/
def extendScalarsHom (f : R →+* E) (β : ℕ) :
    Rq (powTwoCyclotomic (R := R) β) →+* Rq (powTwoCyclotomic (R := E) β) where
  toFun := extendScalars f β
  map_one' := extendScalars_one f
  map_mul' := extendScalars_mul f
  map_zero' := extendScalars_zero f
  map_add' := extendScalars_add f

/-- The ring homomorphism `extendScalarsHom` applies `extendScalars`. -/
@[simp] theorem extendScalarsHom_apply (f : R →+* E) (c : Rq (powTwoCyclotomic (R := R) β)) :
    extendScalarsHom f β c = extendScalars f β c := rfl

/-- Scalar extension is injective: a field homomorphism is injective. -/
theorem extendScalars_injective (f : R →+* E) :
    Function.Injective (extendScalars f β) := by
  intro a b hab
  apply Subtype.ext
  rw [CPolynomial.eq_iff_coeff]
  intro k
  apply f.injective
  rw [← extendScalars_coeff f a k, hab, extendScalars_coeff]

/-- Scalar extension maps units to units. -/
theorem isUnit_extendScalars (f : R →+* E) {c : Rq (powTwoCyclotomic (R := R) β)}
    (hc : IsUnit c) : IsUnit (extendScalars f β c) :=
  hc.map (extendScalarsHom f β)

/-- For $\beta \le \alpha$, scalar extension commutes with the subring embedding. -/
theorem subringEmbedding_extendScalars [DecidableEq R] (h : β ≤ α) (f : R →+* E)
    (c : Rq (powTwoCyclotomic (R := R) β)) :
    subringEmbedding β α (extendScalars f β c) = extendScalars f α (subringEmbedding β α c) := by
  apply Subtype.ext
  rw [CPolynomial.eq_iff_coeff]
  intro j
  rw [subringEmbedding_coeff h, extendScalars_coeff, extendScalars_coeff,
    subringEmbedding_coeff h]
  split_ifs
  · rfl
  · exact (map_zero f).symm

end ScalarExtension

/-! ### Centered norms -/

section Norms

variable {q : ℕ} [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)] {β α : ℕ}

/-- For $\beta \le \alpha$, the subring embedding preserves the centered $\ell_1$ norm. -/
theorem Rq.l1Norm_subringEmbedding (h : β ≤ α) (c : Rq (powTwoCyclotomic (R := ZMod q) β)) :
    Rq.l1Norm _ (subringEmbedding β α c) = Rq.l1Norm _ c := by
  simp only [Rq.l1Norm, powTwoCyclotomic_natDegree]
  exact sum_range_subringEmbedding_coeff h c (fun x => x.valMinAbs.natAbs) (by simp)

/-- For $\beta \le \alpha$, the subring embedding preserves the centered squared $\ell_2$
norm. -/
theorem Rq.l2NormSq_subringEmbedding (h : β ≤ α) (c : Rq (powTwoCyclotomic (R := ZMod q) β)) :
    Rq.l2NormSq _ (subringEmbedding β α c) = Rq.l2NormSq _ c := by
  simp only [Rq.l2NormSq, powTwoCyclotomic_natDegree]
  exact sum_range_subringEmbedding_coeff h c (fun x => x.valMinAbs.natAbs ^ 2) (by simp)

/-- For $\beta \le \alpha$, the subring embedding preserves the centered $\ell_\infty$
norm. -/
theorem Rq.lInftyNorm_subringEmbedding (h : β ≤ α)
    (c : Rq (powTwoCyclotomic (R := ZMod q) β)) :
    Rq.lInftyNorm _ (subringEmbedding β α c) = Rq.lInftyNorm _ c := by
  simp only [Rq.lInftyNorm, powTwoCyclotomic_natDegree]
  exact sup_range_subringEmbedding_coeff h c (fun x => x.valMinAbs.natAbs) (by simp)

end Norms

end ArkLib.Lattices.CyclotomicModulus
