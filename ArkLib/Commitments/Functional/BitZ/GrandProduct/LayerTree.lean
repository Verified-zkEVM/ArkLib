/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/
module

public import ArkLib.Commitments.Functional.BitZ.ExponentLift
public import ArkLib.Data.MvPolynomial.Multilinear

/-!
# BitZ grand product: layer tree and sharp exponent-lift bridge

This file formalizes the binary product tree of [BGKLSW26, Construction 6.2] over any commutative
semiring, together with the sharp exponent-lift bridge connecting the BitZ batched grand-product
claim to integer inner products.

For a leaf table `leaf : (Fin (r₁ + r₂) → Fin 2) → K`, layer `i` (`i ≤ r₁`) stores at index
`z : Fin (i + r₂) → Fin 2` the product of all leaves whose suffix of length `i + r₂` equals `z`:
`prefixLayer leaf i z = ∏ p : Fin (r₁ - i) → Fin 2, leaf (Fin.append p z)`.

## Main definitions and statements

* `BitZ.GrandProduct.bitFactor`: the linear-in-bit factor `(y - 1) * g + 1`.
* `BitZ.GrandProduct.prefixLayer`: layer `i` of the grand-product binary tree.
* `BitZ.GrandProduct.prefixLayer_succ_mul`: every internal node is the product of its two children
  `(Fin.cons 0 z)` and `(Fin.cons 1 z)` in the next layer.
* `BitZ.GrandProduct.prefixLayer_zero_eq_prod`: the top layer `L₀` stores the column products.
* `BitZ.GrandProduct.bitzLeaf_prefixLayer_zero_eq_pow`: for the BitZ leaf table with bits `f`
  (or `γ b = 0`), column `c` of `L₀` equals `g₀ ^ (∑ b, γ b * f b c)`.
* `BitZ.GrandProduct.bitz_bridge_iff`: the exact necessary and sufficient condition for every
  column product to match `g₀ ^ μ` without wrap-around (`∀ c, ∑ b, γ b * f b c < orderOf g₀`).

## References

* [Bloemen, R., Garreta, A., Kostrzewa, M., Londhe, S., Soukhanov, L., and Wu, J.,
    *BitZ: proofs and commitments in arbitrary rings through binary fields*][BGKLSW26]
-/

@[expose] public section

open Finset

namespace BitZ.GrandProduct

section LayerTree

variable {K : Type*} [CommRing K]

/-- A single BitZ grand-product factor `(y - 1) * g + 1`. -/
def bitFactor (y g : K) : K := (y - 1) * g + 1

/-- Cast a boolean index vector along an equality of lengths. -/
def castIdx {m n : ℕ} (h : m = n) (x : Fin m → Fin 2) : Fin n → Fin 2 :=
  fun j => x (Fin.cast h.symm j)

@[simp]
theorem castIdx_rfl {n : ℕ} (x : Fin n → Fin 2) : castIdx rfl x = x := rfl

@[simp]
theorem castIdx_castIdx {m n p : ℕ} (h₁ : m = n) (h₂ : n = p) (x : Fin m → Fin 2) :
    castIdx h₂ (castIdx h₁ x) = castIdx (h₁.trans h₂) x := rfl

/-- Left `r₁` coordinates of a vector in `Fin (r₁ + r₂) → Fin 2`. -/
def splitLeft {r₁ r₂ : ℕ} (z : Fin (r₁ + r₂) → Fin 2) : Fin r₁ → Fin 2 :=
  fun j => z (Fin.castAdd r₂ j)

/-- Right `r₂` coordinates of a vector in `Fin (r₁ + r₂) → Fin 2`. -/
def splitRight {r₁ r₂ : ℕ} (z : Fin (r₁ + r₂) → Fin 2) : Fin r₂ → Fin 2 :=
  fun j => z (Fin.natAdd r₁ j)

@[simp]
theorem splitLeft_append {r₁ r₂ : ℕ} (b : Fin r₁ → Fin 2) (c : Fin r₂ → Fin 2) :
    splitLeft (Fin.append b c) = b := by
  ext j; simp [splitLeft, Fin.append_left]

@[simp]
theorem splitRight_append {r₁ r₂ : ℕ} (b : Fin r₁ → Fin 2) (c : Fin r₂ → Fin 2) :
    splitRight (Fin.append b c) = c := by
  ext j; simp [splitRight, Fin.append_right]

@[simp]
theorem append_splitLeft_splitRight {r₁ r₂ : ℕ} (z : Fin (r₁ + r₂) → Fin 2) :
    Fin.append (splitLeft z) (splitRight z) = z := by
  ext j
  induction j using Fin.addCases with
  | left i => simp [splitLeft, Fin.append_left]
  | right i => simp [splitRight, Fin.append_right]

/-- Layer `i` (`0 ≤ i ≤ r₁`) of the grand-product binary tree over `leaf`.
At node `z : Fin (i + r₂) → Fin 2`, it stores the product of `leaf` over all prefixes of length
`r₁ - i`. -/
def prefixLayer {r₁ r₂ : ℕ} (leaf : (Fin (r₁ + r₂) → Fin 2) → K)
    (i : ℕ) (hi : i ≤ r₁) (z : Fin (i + r₂) → Fin 2) : K :=
  ∏ p : Fin (r₁ - i) → Fin 2,
    leaf (castIdx (by omega : (r₁ - i) + (i + r₂) = r₁ + r₂) (Fin.append p z))

private theorem fin_append_apply {a b : ℕ} {α : Type*} (u : Fin a → α) (v : Fin b → α)
    (j : Fin (a + b)) :
    Fin.append u v j = if h : j.val < a then u ⟨j.val, h⟩ else v ⟨j.val - a, by omega⟩ := by
  induction j using Fin.addCases with
  | left x =>
    simp only [Fin.append_left, Fin.val_castAdd, x.isLt, ↓reduceDIte]
  | right y =>
    have hnot : ¬ (a + y.val < a) := by omega
    simp only [Fin.append_right, Fin.val_natAdd, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]

private theorem fin_cons_apply {n : ℕ} {α : Type*} (x : α) (v : Fin n → α) (j : Fin (n + 1)) :
    Fin.cons (α := fun _ => α) x v j = if h : j.val = 0 then x else v ⟨j.val - 1, by omega⟩ := by
  cases j using Fin.cases with
  | zero => simp
  | succ k => simp

private theorem fin_snoc_apply {n : ℕ} {α : Type*} (u : Fin n → α) (x : α) (j : Fin (n + 1)) :
    Fin.snoc (α := fun _ => α) u x j = if h : j.val < n then u ⟨j.val, h⟩ else x := by
  cases j using Fin.lastCases with
  | last => simp
  | cast k => simp [k.isLt]

/-- The bottom layer `i = r₁` equals `leaf`. -/
theorem prefixLayer_self {r₁ r₂ : ℕ} (leaf : (Fin (r₁ + r₂) → Fin 2) → K)
    (z : Fin (r₁ + r₂) → Fin 2) :
    prefixLayer leaf r₁ le_rfl z = leaf z := by
  unfold prefixLayer
  have hsub : r₁ - r₁ = 0 := Nat.sub_self r₁
  have huniq : ∀ p : Fin (r₁ - r₁) → Fin 2,
      castIdx (by omega : (r₁ - r₁) + (r₁ + r₂) = r₁ + r₂) (Fin.append p z) = z := by
    intro p
    funext j
    simp only [castIdx, fin_append_apply, Fin.val_cast]
    have hlt : ¬ (j.val < r₁ - r₁) := by omega
    simp only [hlt, ↓reduceDIte]
    exact congrArg z (Fin.ext (by simp))
  rw [Fintype.prod_eq_single (fun j => (hsub ▸ j).elim0)]
  · rw [huniq]
  · intro p hp
    exfalso; apply hp; funext j; exact (hsub ▸ j).elim0

/-- The top layer `i = 0` stores the column products over all `b : Fin r₁ → Fin 2`. -/
theorem prefixLayer_zero_eq_prod {r₁ r₂ : ℕ} (leaf : (Fin (r₁ + r₂) → Fin 2) → K)
    (c : Fin (0 + r₂) → Fin 2) :
    prefixLayer leaf 0 (Nat.zero_le r₁) c =
      ∏ b : Fin r₁ → Fin 2, leaf (Fin.append b (castIdx (Nat.zero_add r₂) c)) := by
  unfold prefixLayer
  let e : (Fin (r₁ - 0) → Fin 2) ≃ (Fin r₁ → Fin 2) :=
    Equiv.arrowCongr (finCongr (Nat.sub_zero r₁)) (Equiv.refl _)
  refine Fintype.prod_equiv e _ _ fun p => ?_
  congr 1; funext j
  simp only [castIdx, fin_append_apply, Fin.val_cast, e, Equiv.arrowCongr_apply, Equiv.refl_apply,
    Function.comp_apply, finCongr_symm_apply]
  by_cases hlt : j.val < r₁
  · have hlt' : j.val < r₁ - 0 := by omega
    simp only [hlt, hlt', ↓reduceDIte]; rfl
  · have hlt' : ¬ (j.val < r₁ - 0) := by omega
    simp only [hlt, hlt', ↓reduceDIte]
    exact congrArg c (Fin.ext (by simp))

/-- **Binary tree recurrence.** Every node `z` in layer `i < r₁` is the product of its left child
`Fin.cons 0 z` and right child `Fin.cons 1 z` in layer `i + 1`. -/
theorem prefixLayer_eq_mul_children {r₁ r₂ : ℕ} (leaf : (Fin (r₁ + r₂) → Fin 2) → K)
    {i : ℕ} (hi : i < r₁) (z : Fin (i + r₂) → Fin 2) :
    prefixLayer leaf i (Nat.le_of_lt hi) z =
      prefixLayer leaf (i + 1) hi (castIdx (by omega : i + r₂ + 1 = (i + 1) + r₂) (Fin.cons 0 z)) *
      prefixLayer leaf (i + 1) hi
        (castIdx (by omega : i + r₂ + 1 = (i + 1) + r₂) (Fin.cons 1 z)) := by
  unfold prefixLayer
  have hlen : r₁ - i = (r₁ - (i + 1)) + 1 := by omega
  let e : ((Fin (r₁ - (i + 1)) → Fin 2) × Fin 2) ≃ (Fin (r₁ - i) → Fin 2) :=
    { toFun := fun ⟨p, bit⟩ => castIdx hlen.symm (Fin.snoc p bit)
      invFun := fun q => (fun j => q ⟨j.val, by omega⟩, q ⟨r₁ - (i + 1), by omega⟩)
      left_inv := fun ⟨p, bit⟩ => by
        apply Prod.ext
        · funext j
          simp only [castIdx, fin_snoc_apply, Fin.val_cast, j.isLt, ↓reduceDIte]
        · simp only [castIdx, fin_snoc_apply, Fin.val_cast, lt_self_iff_false, ↓reduceDIte]
      right_inv := fun q => by
        funext j
        simp only [castIdx, fin_snoc_apply, Fin.val_cast]
        by_cases h : j.val < r₁ - (i + 1)
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte]; exact congrArg q (Fin.ext (by dsimp; omega)) }
  have hprod :
      ∏ p : Fin (r₁ - i) → Fin 2,
          leaf (castIdx (by omega : (r₁ - i) + (i + r₂) = r₁ + r₂) (Fin.append p z)) =
      ∏ pair : (Fin (r₁ - (i + 1)) → Fin 2) × Fin 2,
          leaf (castIdx (by omega : (r₁ - (i + 1)) + ((i + 1) + r₂) = r₁ + r₂)
            (Fin.append pair.1
              (castIdx (by omega : i + r₂ + 1 = (i + 1) + r₂) (Fin.cons pair.2 z)))) := by
    refine (Fintype.prod_equiv e _ _ fun ⟨p, bit⟩ => ?_).symm
    congr 1; funext j
    simp only [castIdx, e, Equiv.coe_fn_mk, fin_append_apply, fin_snoc_apply, fin_cons_apply,
      Fin.val_cast]
    by_cases h1 : j.val < r₁ - (i + 1)
    · have h2 : j.val < r₁ - i := by omega
      simp only [h1, h2, ↓reduceDIte]
    · by_cases hEq : j.val = r₁ - (i + 1)
      · have h2 : j.val < r₁ - i := by omega
        have h0 : j.val - (r₁ - (i + 1)) = 0 := by omega
        simp only [h1, h2, h0, ↓reduceDIte]
      · have h2 : ¬ (j.val < r₁ - i) := by omega
        have hne0 : j.val - (r₁ - (i + 1)) ≠ 0 := by omega
        simp only [h1, h2, hne0, ↓reduceDIte]
        exact congrArg z (Fin.ext (by simp; omega))
  rw [hprod, Fintype.prod_prod_type_right]
  exact Fin.prod_univ_two fun bit =>
    ∏ p : Fin (r₁ - (i + 1)) → Fin 2,
      leaf (castIdx (by omega : (r₁ - (i + 1)) + ((i + 1) + r₂) = r₁ + r₂)
        (Fin.append p (castIdx (by omega : i + r₂ + 1 = (i + 1) + r₂) (Fin.cons bit z))))

/-- The BitZ leaf table `((y_b - 1) * g_{b,c} + 1)`. -/
def bitzLeaf {r₁ r₂ : ℕ} (y : (Fin r₁ → Fin 2) → K)
    (g : (Fin (r₁ + r₂) → Fin 2) → K) : (Fin (r₁ + r₂) → Fin 2) → K :=
  fun z => bitFactor (y (splitLeft z)) (g z)

/-- Single-factor exponent lift accepting either a bit `f ≤ 1` or a zero exponent `γ = 0`. -/
theorem bitFactor_pow_eq_pow_of_le_one_or_zero (x : K) (γ f : ℕ) (h : f ≤ 1 ∨ γ = 0) :
    bitFactor (x ^ γ) (f : K) = x ^ (γ * f) := by
  rcases h with hf | hγ
  · exact BitZ.bitFactor_eq_pow x γ f hf
  · subst hγ
    simp [bitFactor]

/-- Product exponent lift for the BitZ leaf table: column `c` of layer `L₀` equals
`x ^ (∑ b, γ b * f b c)` whenever each entry satisfies `f b c ≤ 1 ∨ γ b = 0`. -/
theorem bitzLeaf_prefixLayer_zero_eq_pow {r₁ r₂ : ℕ} (x : K)
    (γ : (Fin r₁ → Fin 2) → ℕ) (f : (Fin r₁ → Fin 2) → (Fin r₂ → Fin 2) → ℕ)
    (hf : ∀ b c, f b c ≤ 1 ∨ γ b = 0) (c : Fin (0 + r₂) → Fin 2) :
    prefixLayer (bitzLeaf (fun b => x ^ γ b) (fun z => (f (splitLeft z) (splitRight z) : K)))
        0 (Nat.zero_le r₁) c =
      x ^ ∑ b : Fin r₁ → Fin 2, γ b * f b (castIdx (Nat.zero_add r₂) c) := by
  rw [prefixLayer_zero_eq_prod, ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun b _ => ?_
  simp only [bitzLeaf, splitLeft_append, splitRight_append]
  exact bitFactor_pow_eq_pow_of_le_one_or_zero x (γ b)
    (f b (castIdx (Nat.zero_add r₂) c)) (hf b _)

/-- **Exact exponent-lift bridge.** For a nonzero element `g₀` of finite order `n = orderOf g₀`,
exponents `γ`, and entries `f` with `∀ b c, f b c ≤ 1 ∨ γ b = 0`, the BitZ column grand product
recovers every target exponent `μ < orderOf g₀` without wrap-around if and only if every column
sum `S_c = ∑ b, γ b * f b c` is strictly less than `orderOf g₀`. -/
theorem bitz_bridge_iff {r₁ r₂ : ℕ} {g₀ : K} (hpos : 0 < orderOf g₀)
    (γ : (Fin r₁ → Fin 2) → ℕ) (f : (Fin r₁ → Fin 2) → (Fin r₂ → Fin 2) → ℕ)
    (hf : ∀ b c, f b c ≤ 1 ∨ γ b = 0) :
    (∀ (c : Fin r₂ → Fin 2) (μ : ℕ), μ < orderOf g₀ →
      (prefixLayer (bitzLeaf (fun b => g₀ ^ γ b) (fun z => (f (splitLeft z) (splitRight z) : K)))
          0 (Nat.zero_le r₁) (castIdx (Nat.zero_add r₂).symm c) = g₀ ^ μ ↔
        ∑ b : Fin r₁ → Fin 2, γ b * f b c = μ)) ↔
    ∀ c : Fin r₂ → Fin 2, ∑ b : Fin r₁ → Fin 2, γ b * f b c < orderOf g₀ := by
  constructor
  · intro h c
    set S := ∑ b : Fin r₁ → Fin 2, γ b * f b c
    set r := S % orderOf g₀
    have hr : r < orderOf g₀ := Nat.mod_lt S hpos
    have hpow : g₀ ^ S = g₀ ^ r := by
      conv_lhs => rw [← Nat.div_add_mod S (orderOf g₀)]
      rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
    have hprod := bitzLeaf_prefixLayer_zero_eq_pow g₀ γ f hf (castIdx (Nat.zero_add r₂).symm c)
    rw [castIdx_castIdx, castIdx_rfl] at hprod
    have hSr : S = r := (h c r hr).mp (hprod.trans hpow)
    omega
  · intro hlt c μ hμ
    have hprod := bitzLeaf_prefixLayer_zero_eq_pow g₀ γ f hf (castIdx (Nat.zero_add r₂).symm c)
    rw [castIdx_castIdx, castIdx_rfl] at hprod
    rw [hprod]
    exact ⟨fun h => pow_injOn_Iio_orderOf (hlt c) hμ h, fun h => by rw [h]⟩

end LayerTree

end BitZ.GrandProduct
