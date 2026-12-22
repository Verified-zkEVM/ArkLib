/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.EvaluableCode
public import ArkLib.Data.CodingTheory.ReedSolomon
public import CompPoly.Fields.Binary.AdditiveNTT.Coset
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Product encodings: Reed–Solomon codes as evaluable codes

A product encoding of message length `2 ^ c` over a domain `dom : ι ↪ F` encodes `m` as
`enc m x = ∑ w, m w * ∏ l, b (w_l) l (dom x)`, where `w_l` is bit `l` of `w` and
`b e l = coeff l e 0 + coeff l e 1 * P_l` for a polynomial `P_l` of degree exactly `2 ^ l` and
an invertible `2 × 2` matrix `coeff l`. The products `∏ l, b (w_l) l` span the polynomials of
degree less than `2 ^ c`, so the code is the Reed–Solomon code of degree `2 ^ c` on `dom`
(`ProductEncoding.range_enc`), whatever the choice of `P_l` and `coeff`. Every Reed–Solomon
result on the domain applies to it.

The weight of the functional at a point `y` factors over the bits. Given the `2 * c` bit factors
`b e l y`, the verifier evaluates its multilinear extension with `O(c)` further field operations.
This file does not bound the cost of the bit factors themselves, which is the cost of the
evaluators `factor l`. For `novelBasis` the evaluator of `factor l` takes products of length
`2 ^ l`.

Three instances are used in practice:

* `monomial`: `P_l = X ^ 2 ^ l` and `coeff = 1`, so `enc m x = ∑ w, m w * x ^ w`. Used by the
  reference WHIR implementation, Plonky3 and most prime-field systems.
* `powMultilinear`: `P_l = X ^ 2 ^ l`, `b 0 l = 1 - P_l` and `b 1 l = P_l`, so `enc m x` is the
  multilinear extension of `m` at `(x, x ^ 2, x ^ 4, …)`. This is the encoding of [ACFY24].
* `novelBasis`: `P_l` is the normalized subspace polynomial `Ŵ_l` of [LCH14] and
  `coeff = 1`, so `enc m x` is the novel-basis evaluation of `m` at `x`. This holds on any
  domain over any field in which the basis is independent. Binary-field consumers such as
  leanVM compute it on the subspace domains of characteristic two with the additive NTT of
  [LCH14]. Linking the encoder to that algorithm is later work.

## Main definitions

* `Whir.ProductEncoding F c ι`: the data `dom`, `factor`, `coeff`, with the degree and
  invertibility conditions as `Prop` fields.
* `Whir.ProductEncoding.pointWeight E y`: the weight of the functional at any point `y : F`,
  with an evaluator that takes `O(c)` field operations given the bit factors.
* `Whir.ProductEncoding.evalAt E m y`: the message polynomial of `m` evaluated at `y`.
* `Whir.ProductEncoding.toEvaluableCode E`: the evaluable code with column weights
  `pointWeight (dom x)`.
* `Whir.ProductEncoding.monomial`, `powMultilinear`, `novelBasis`: the three instances.

## Main statements

* `Whir.ProductEncoding.range_enc`: the code of a product encoding is the Reed–Solomon code of
  degree `2 ^ c` on its domain.
* `Whir.ProductEncoding.enc_injective`: on a domain of at least `2 ^ c` points, the encoder is
  injective.
* `Whir.ProductEncoding.eq_of_enc_eqOn`: any `2 ^ c` positions determine a message.
* `Whir.ProductEncoding.agree_le`: two distinct codewords agree on at most `2 ^ c - 1`
  positions.
* `Whir.ProductEncoding.interleavedWord_mem_code`: every row of an interleaved word is a
  Reed–Solomon codeword.
* `Whir.ProductEncoding.monomial_enc_apply`, `powMultilinear_enc_apply`,
  `novelBasis_enc_apply`: the encoders of the instances in closed form.
* `Whir.ProductEncoding.powMultilinear_pointWeight`: for `powMultilinear`, the weight at an
  out-of-domain point `ζ` is the power equality weight `EvaluableWeight.powEq ζ`.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* [Lin, S.-J., Chung, W.-H., and Han, Y. S., *Novel polynomial basis and its application to
    Reed–Solomon erasure codes*][LCH14]
-/

@[expose] public section

namespace Whir

open scoped BigOperators
open Polynomial

variable {F : Type*} [Field F] {c : ℕ} {ι : Type*}

/-- A product encoding of message length `2 ^ c` on the domain `dom`. The codeword of `m` at `x`
is `∑ w, m w * ∏ l, b (w_l) l (dom x)` with `b e l = coeff l e 0 + coeff l e 1 * factor l`.
The evaluator `factor l` computes a polynomial of degree exactly `2 ^ l`, and each `coeff l` is
invertible. -/
structure ProductEncoding (F : Type*) [Field F] (c : ℕ) (ι : Type*) where
  /-- The evaluation domain. -/
  dom : ι ↪ F
  /-- The evaluator of the factor polynomial `P_l`. -/
  factor : Fin c → F → F
  /-- The change of basis from `(1, P_l)` to `(b 0 l, b 1 l)`. -/
  coeff : Fin c → Matrix (Fin 2) (Fin 2) F
  /-- `factor l` evaluates a polynomial of degree exactly `2 ^ l`. -/
  factor_poly : ∀ l : Fin c, ∃ p : F[X], p.natDegree = 2 ^ (l : ℕ) ∧ ∀ x, factor l x = p.eval x
  /-- Each change of basis is invertible. -/
  coeff_det : ∀ l : Fin c, (coeff l).det ≠ 0

namespace ProductEncoding

variable (E : ProductEncoding F c ι)

/-- The factor `b e l y = coeff l e 0 + coeff l e 1 * P_l y` used for bit value `e` at
position `l`. -/
def bitFactor (e : Fin 2) (l : Fin c) (y : F) : F :=
  E.coeff l e 0 + E.coeff l e 1 * E.factor l y

/-- Expanding a product of binary sums indexes the terms by the bits of a word. -/
private lemma prod_bit_sum (f : Fin c → Fin 2 → F) :
    (∏ l, ∑ e, f l e) = ∑ w : Fin (2 ^ c), ∏ l, f l (finFunctionFinEquiv.symm w l) := by
  rw [Fintype.prod_sum]
  exact (finFunctionFinEquiv.symm.sum_comp (fun b => ∏ l, f l (b l))).symm

/-- The weight of the functional at a point `y : F`: entry `w` is `∏ l, b (w_l) l y`. Its
multilinear extension at `r` is `∏ l, ((1 - r l) * b 0 l y + r l * b 1 l y)`. Given the bit
factors `b e l y`, this product takes `O(c)` further field operations. The cost of the bit
factors is that of the evaluators `E.factor l`. -/
def pointWeight (y : F) : EvaluableWeight F c where
  table := fun w => ∏ l, E.bitFactor (finFunctionFinEquiv.symm w l) l y
  eval := fun r => ∏ l, ((1 - r l) * E.bitFactor 0 l y + r l * E.bitFactor 1 l y)
  eval_eq := by
    intro r
    let f (l : Fin c) (e : Fin 2) :=
      ((e.val : F) * r l + (1 - e.val) * (1 - r l)) * E.bitFactor e l y
    calc
      _ = ∏ l, ∑ e, f l e := by simp [Fin.sum_univ_two, f]
      _ = _ := by
        rw [prod_bit_sum]
        simp only [f, Finset.prod_mul_distrib, tableEval, eqKernel, bitsOf]

/-- The message polynomial of `m`, the polynomial of degree less than `2 ^ c` whose coefficients
in the basis `∏ l, b (w_l) l` are `m`, evaluated at any point `y : F`. At a point outside the
domain this is the out-of-domain value of the message, not a function of the codeword: on a
domain of fewer than `2 ^ c` points two messages can have the same codeword and different values
at `y`. On a domain of at least `2 ^ c` points the encoder is injective (`enc_injective`), and
the value is determined by the codeword. -/
def evalAt (m : Fin (2 ^ c) → F) (y : F) : F :=
  (E.pointWeight y).inner m

/-- The evaluable code of a product encoding: the column weight at `x` is the weight at `dom x`. -/
def toEvaluableCode : EvaluableCode F c ι :=
  ⟨fun x => E.pointWeight (E.dom x)⟩

/-- The codeword of a product encoding at `x` is the message polynomial at `dom x`. -/
theorem toEvaluableCode_enc_apply (m : Fin (2 ^ c) → F) (x : ι) :
    E.toEvaluableCode.enc m x = E.evalAt m (E.dom x) := rfl

/-- The message polynomial of `m` has degree less than `2 ^ c`. -/
theorem exists_polynomial_evalAt (m : Fin (2 ^ c) → F) :
    ∃ p ∈ Polynomial.degreeLT F (2 ^ c), ∀ y, E.evalAt m y = p.eval y := by
  choose P hdeg heval using E.factor_poly
  let B (w : Fin (2 ^ c)) (l : Fin c) :=
    let e := finFunctionFinEquiv.symm w l
    C (E.coeff l e 0) + C (E.coeff l e 1) * P l
  refine ⟨∑ w, (∏ l, B w l) * C (m w), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun w _ => mem_degreeLT.mpr ?_
    apply degree_le_natDegree.trans_lt
    apply WithBot.coe_lt_coe.mpr
    refine (natDegree_mul_C_le _ _).trans_lt ((natDegree_prod_le _ _).trans_lt ?_)
    have h := (finFunctionFinEquiv (fun _ : Fin c => (1 : Fin 2))).isLt
    simp only [finFunctionFinEquiv_apply, Fin.val_one, one_mul] at h
    refine lt_of_le_of_lt (Finset.sum_le_sum fun l _ => ?_) h
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact (natDegree_C_mul_le _ _).trans_eq (hdeg l)
  · intro y
    simp only [evalAt, EvaluableWeight.inner, pointWeight, bitFactor, B, heval,
      eval_finsetSum, eval_mul, eval_prod, eval_C, eval_add]

/-- Inverting the coefficient matrix recovers either `1` or the factor at this bit. -/
private lemma recover_factor (l : Fin c) (b : Fin 2) (y : F) :
    (∑ e, E.bitFactor e l y * (E.coeff l)⁻¹ b e) = E.factor l y ^ b.val := by
  let v (e : Fin 2) := E.factor l y ^ e.val
  have hv : (E.coeff l).mulVec v = fun e => E.bitFactor e l y := by
    funext e
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v, bitFactor]
  have h : ((E.coeff l)⁻¹).mulVec ((E.coeff l).mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (E.coeff_det l)),
      Matrix.one_mulVec]
  rw [hv] at h
  simpa only [Matrix.mulVec, dotProduct, mul_comm, v] using congrFun h b

/-- Each product of the original factors has an encoding, obtained by multiplying the
corresponding rows of the inverse matrices entrywise across the bits. -/
private lemma factor_product_mem_range (b : Fin c → Fin 2) :
    (fun x => ∏ l, E.factor l (E.dom x) ^ (b l).val) ∈ LinearMap.range E.toEvaluableCode.enc := by
  refine ⟨fun w => ∏ l, (E.coeff l)⁻¹ (b l) (finFunctionFinEquiv.symm w l), ?_⟩
  funext x
  simp_rw [← E.recover_factor, prod_bit_sum]
  simp only [toEvaluableCode_enc_apply, evalAt, EvaluableWeight.inner, pointWeight,
    Finset.prod_mul_distrib]

/-- The product indexed by `w` is nonzero and its degree is the binary expansion of `w`. -/
private lemma exists_product_degree (w : Fin (2 ^ c)) :
    ∃ q : F[X], q.degree = w.val ∧
      ReedSolomon.evalOnPoints E.dom q ∈ LinearMap.range E.toEvaluableCode.enc := by
  choose P hdeg heval using E.factor_poly
  let b := finFunctionFinEquiv.symm w
  have hn : ∀ l ∈ Finset.univ, P l ^ (b l).val ≠ 0 := by
    intro l _
    exact pow_ne_zero _ (ne_zero_of_natDegree_gt (by rw [hdeg]; exact Nat.two_pow_pos _))
  refine ⟨∏ l, P l ^ (b l).val, ?_, ?_⟩
  · rw [degree_eq_natDegree (Finset.prod_ne_zero_iff.mpr hn), natDegree_prod _ _ hn]
    simp only [natDegree_pow, hdeg]
    change ((finFunctionFinEquiv (finFunctionFinEquiv.symm w)).val : WithBot ℕ) = _
    rw [Equiv.apply_symm_apply]
  · convert E.factor_product_mem_range b using 1
    funext x
    change eval (E.dom x) _ = _
    simp only [eval_prod, eval_pow, heval]

/-- A submodule containing a polynomial of each degree below `n` contains `degreeLT F n`.
Subtracting a multiple of the matching polynomial cancels the leading term. -/
private lemma degreeLT_le_of_exists_degree {n : ℕ} (S : Submodule F F[X])
    (h : ∀ w : Fin n, ∃ q : F[X], q.degree = w.val ∧ q ∈ S) :
    degreeLT F n ≤ S := by
  intro p hp
  rw [mem_degreeLT] at hp
  induction p using degree_lt_wf.induction with
  | h p ih =>
    by_cases hp0 : p = 0
    · exact hp0.symm ▸ S.zero_mem
    have hd := degree_eq_natDegree hp0
    have hpn : p.natDegree < n := WithBot.coe_lt_coe.mp (hd.symm.trans_lt hp)
    obtain ⟨q, hq, hmem⟩ := h ⟨p.natDegree, hpn⟩
    have hq0 : q ≠ 0 := by
      intro hz
      simp [hz] at hq
    let a := p.leadingCoeff / q.leadingCoeff
    have hl := leadingCoeff_ne_zero.mpr hq0
    have ha : a ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hp0) hl
    have hlt : (p - C a * q).degree < p.degree := by
      refine degree_sub_lt_left ?_ hp0 ?_
      · rw [degree_C_mul ha, hq, hd]
      · rw [leadingCoeff_mul, leadingCoeff_C]
        exact (div_mul_cancel₀ _ hl).symm
    have hscaled : C a * q ∈ S := by rw [C_mul']; exact S.smul_mem a hmem
    apply (S.sub_mem_iff_left hscaled).mp
    exact ih _ hlt (hlt.trans hp)

/-- The code of a product encoding is the Reed–Solomon code of degree `2 ^ c` on its domain. -/
theorem range_enc :
    LinearMap.range E.toEvaluableCode.enc = ReedSolomon.code E.dom (2 ^ c) := by
  apply le_antisymm
  · rintro _ ⟨m, rfl⟩
    obtain ⟨p, hp, heval⟩ := E.exists_polynomial_evalAt m
    exact Submodule.mem_map.mpr ⟨p, hp, funext fun x => (heval (E.dom x)).symm⟩
  · exact Submodule.map_le_iff_le_comap.mpr
      (degreeLT_le_of_exists_degree _ E.exists_product_degree)

/-- On a domain of at least `2 ^ c` points the encoder of a product encoding is injective. Its
range is the Reed–Solomon code of degree `2 ^ c`, which has dimension `2 ^ c` there, so its
kernel is zero by rank-nullity. -/
theorem enc_injective [Fintype ι] (h : 2 ^ c ≤ Fintype.card ι) :
    Function.Injective E.toEvaluableCode.enc := by
  rw [← LinearMap.ker_eq_bot]
  have hr := LinearMap.finrank_range_add_finrank_ker E.toEvaluableCode.enc
  rw [E.range_enc, Module.finrank_fin_fun] at hr
  have hdim : Module.finrank F (ReedSolomon.code E.dom (2 ^ c)) = 2 ^ c :=
    ReedSolomon.dim_eq_deg_of_le h
  exact Submodule.finrank_eq_zero.mp (by omega)

/-- **Any `2 ^ c` positions determine a message.** Two messages whose codewords agree on a set
of at least `2 ^ c` positions are equal. This is `enc_injective` for the product encoding
restricted to that set. -/
theorem eq_of_enc_eqOn {U : Finset ι} (hU : 2 ^ c ≤ U.card) {m₁ m₂ : Fin (2 ^ c) → F}
    (h : ∀ x ∈ U, E.toEvaluableCode.enc m₁ x = E.toEvaluableCode.enc m₂ x) : m₁ = m₂ := by
  let E' : ProductEncoding F c U :=
    ⟨⟨fun x => E.dom x, E.dom.injective.comp Subtype.val_injective⟩,
      E.factor, E.coeff, E.factor_poly, E.coeff_det⟩
  exact E'.enc_injective (by rwa [Fintype.card_coe]) (funext fun x => h x x.property)

/-- **Two distinct codewords agree on at most `2 ^ c - 1` positions.** Agreement on `2 ^ c`
positions determines the message (`eq_of_enc_eqOn`). -/
theorem agree_le [Fintype ι] [DecidableEq F] {u v : ι → F}
    (hu : u ∈ Set.range E.toEvaluableCode.enc) (hv : v ∈ Set.range E.toEvaluableCode.enc)
    (hne : u ≠ v) : Code.agree u v ≤ 2 ^ c - 1 := by
  obtain ⟨m₁, rfl⟩ := hu
  obtain ⟨m₂, rfl⟩ := hv
  by_contra! h
  let U : Finset ι :=
    Finset.univ.filter fun x => E.toEvaluableCode.enc m₁ x = E.toEvaluableCode.enc m₂ x
  have hU : 2 ^ c - 1 < U.card := h
  exact hne (congrArg E.toEvaluableCode.enc
    (E.eq_of_enc_eqOn (U := U) (by omega) fun x hx => (Finset.mem_filter.mp hx).2))

/-- Every row of the interleaved word of a product encoding is a Reed–Solomon codeword. -/
theorem interleavedWord_mem_code (k : ℕ) (m : Fin (2 ^ (k + c)) → F) (u : Fin (2 ^ k)) :
    (fun x => E.toEvaluableCode.interleavedWord k m x u) ∈ ReedSolomon.code E.dom (2 ^ c) := by
  rw [← E.range_enc]
  exact ⟨rows k m u, rfl⟩

/-! ## Instances -/

/-- The monomial encoding over the power factors: `P_l = X ^ 2 ^ l` and `coeff = 1`, so
`enc m x = ∑ w, m w * x ^ w`. -/
def monomial (dom : ι ↪ F) (c : ℕ) : ProductEncoding F c ι where
  dom := dom
  factor := fun l x => x ^ 2 ^ (l : ℕ)
  coeff := fun _ => 1
  factor_poly := fun l => ⟨X ^ 2 ^ (l : ℕ), by simp, fun x => by simp⟩
  coeff_det := fun _ => by simp

/-- The multilinear encoding over the power factors: `P_l = X ^ 2 ^ l`, `b 0 l = 1 - P_l` and
`b 1 l = P_l`, so `enc m x` is the multilinear extension of `m` at `(x, x ^ 2, x ^ 4, …)`. -/
def powMultilinear (dom : ι ↪ F) (c : ℕ) : ProductEncoding F c ι where
  dom := dom
  factor := fun l x => x ^ 2 ^ (l : ℕ)
  coeff := fun _ => !![1, -1; 0, 1]
  factor_poly := fun l => ⟨X ^ 2 ^ (l : ℕ), by simp, fun x => by simp⟩
  coeff_det := fun _ => by simp [Matrix.det_fin_two]

/-- The monomial encoding over the normalized subspace polynomials `Ŵ_l` of the basis `β`:
`P_l = AdditiveNTT.Coset.normalized β l` and `coeff = 1`, so `enc m x` evaluates `m` in the
novel polynomial basis. The independence of `β 0, …, β (c - 1)` makes each `Ŵ_l` a polynomial
of degree exactly `2 ^ l`. -/
def novelBasis (dom : ι ↪ F) (c : ℕ) (β : ℕ → F) (hβ : AdditiveNTT.Coset.Independent β c) :
    ProductEncoding F c ι where
  dom := dom
  factor := fun l x => AdditiveNTT.Coset.normalized β l x
  coeff := fun _ => 1
  factor_poly := by
    intro l
    open AdditiveNTT.Coset in
      refine ⟨(∏ i ∈ Finset.range (2 ^ l.val), (X - C (point β i))) *
        C (vanishing β l (β l))⁻¹, ?_, ?_⟩
    · rw [natDegree_mul_C (inv_ne_zero (AdditiveNTT.Coset.vanishing_basis_ne_zero β hβ l.isLt)),
        natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
      simp
    · intro x
      simp [AdditiveNTT.Coset.normalized, AdditiveNTT.Coset.vanishing, div_eq_mul_inv,
        eval_prod]
  coeff_det := fun _ => by simp

/-! ## Read-back of the instances -/

/-- An identity coefficient matrix selects the factor raised to the given bit. -/
private lemma bitFactor_one (h : ∀ l, E.coeff l = 1) (e : Fin 2) (l : Fin c) (y : F) :
    E.bitFactor e l y = E.factor l y ^ e.val := by
  fin_cases e <;> simp [bitFactor, h]

/-- The `monomial` codeword at `x` is `∑ w, m w * (dom x) ^ w`. -/
theorem monomial_enc_apply (dom : ι ↪ F) (m : Fin (2 ^ c) → F) (x : ι) :
    (monomial dom c).toEvaluableCode.enc m x = ∑ w, m w * dom x ^ (w : ℕ) := by
  rw [toEvaluableCode_enc_apply]
  unfold evalAt EvaluableWeight.inner
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mul_comm]
  congr 1
  simp only [pointWeight, bitFactor_one (monomial dom c) (fun _ => rfl)]
  simp only [monomial, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  congr 1
  simp_rw [mul_comm (2 ^ _ : ℕ)]
  exact congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply w)

/-- A Lagrange factor is the equality kernel in one variable. -/
private lemma lagrange_table (dom : ι ↪ F) (ζ : F) :
    ((powMultilinear dom c).pointWeight ζ).table = (EvaluableWeight.powEq ζ).table := by
  funext w
  simp only [pointWeight, EvaluableWeight.powEq, EvaluableWeight.eq, eqKernel, bitsOf]
  refine Finset.prod_congr rfl fun l _ => ?_
  generalize finFunctionFinEquiv.symm w l = e
  fin_cases e <;> simp [bitFactor, powMultilinear, sub_eq_add_neg]

/-- The `powMultilinear` codeword at `x` is the multilinear extension of `m` at the power point
`(dom x, (dom x) ^ 2, (dom x) ^ 4, …)`. -/
theorem powMultilinear_enc_apply (dom : ι ↪ F) (m : Fin (2 ^ c) → F) (x : ι) :
    (powMultilinear dom c).toEvaluableCode.enc m x =
      tableEval m (fun l => dom x ^ 2 ^ (l : ℕ)) := by
  rw [toEvaluableCode_enc_apply, evalAt, ← EvaluableWeight.inner_powEq]
  unfold EvaluableWeight.inner
  rw [lagrange_table]
  rfl

/-- For `powMultilinear`, the weight at any point `ζ` is the power equality weight at `ζ`. -/
theorem powMultilinear_pointWeight (dom : ι ↪ F) (ζ : F) :
    (powMultilinear dom c).pointWeight ζ = EvaluableWeight.powEq ζ := by
  apply EvaluableWeight.ext
  · exact lagrange_table dom ζ
  · funext r
    rw [EvaluableWeight.eval_eq, EvaluableWeight.eval_eq, lagrange_table]

/-- For `powMultilinear`, the value at `ζ` of the message polynomial of `m` is
`(EvaluableWeight.powEq ζ).inner m`, the multilinear extension of `m` at the power point of
`ζ`. -/
theorem powMultilinear_evalAt (dom : ι ↪ F) (m : Fin (2 ^ c) → F) (ζ : F) :
    (powMultilinear dom c).evalAt m ζ = (EvaluableWeight.powEq ζ).inner m := by
  rw [evalAt, powMultilinear_pointWeight]

/-- The `novelBasis` codeword at `x` is the novel-basis evaluation at `dom x` of the
polynomial with coefficients `m` (extended by zero). The statement holds on any domain over any
field in which `β` is independent. On the subspace domains of a binary field, CompPoly's additive
NTT (`network_ntt`, with `novelEval_pad` for extra rows) computes these values. Linking it to
this encoder is a later step. -/
theorem novelBasis_enc_apply (dom : ι ↪ F) (β : ℕ → F)
    (hβ : AdditiveNTT.Coset.Independent β c) (m : Fin (2 ^ c) → F) (x : ι) :
    (novelBasis dom c β hβ).toEvaluableCode.enc m x =
      AdditiveNTT.Coset.novelEval β c (fun k => if h : k < 2 ^ c then m ⟨k, h⟩ else 0)
        (dom x) := by
  rw [toEvaluableCode_enc_apply, evalAt, EvaluableWeight.inner, AdditiveNTT.Coset.novelEval,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [w.isLt, dite_true, smul_eq_mul]
  congr 1
  simp only [pointWeight, bitFactor_one (novelBasis dom c β hβ) (fun _ => rfl)]
  rw [AdditiveNTT.Coset.novel, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  change AdditiveNTT.Coset.normalized β l (dom x) ^ (finFunctionFinEquiv.symm w l).val =
    if (finFunctionFinEquiv.symm w l).val = 1 then _ else _
  generalize finFunctionFinEquiv.symm w l = e
  fin_cases e <;> simp

end ProductEncoding

end Whir
