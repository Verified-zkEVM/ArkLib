/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Shared.Bounds
public import ArkLib.ProofSystem.Zook.Shared.PolyFun

/-! # ZOOK: one fold of a word, a message and a claim

One sumcheck round fixes one interleaving variable. This file relates the objects before and after:
the folded word (Definition 3.32 of [CFW26]), the folded message and its encoding (Lemma 3.34), and
the claim, which is a polynomial in the challenge (equation (8)). -/

@[expose] public section

namespace Whir

namespace Zook

open scoped RightActions

variable {R M St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] {j k n N : ℕ}

section Reindex

variable {«Σ» ι : Type} [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»] {K : ℕ}

/-- An interleaved word with `2 ^ K` rows, with its rows indexed along `K = j + k`. -/
def splitRows {j k : ℕ} (h : K = j + k) (y : InterleavedWord ι «Σ» K) :
    InterleavedWord ι «Σ» (j + k) :=
  fun z b ↦ y z fun i ↦ b (Fin.cast h i)

/-- A linear form with its columns reindexed along `n' = n`. -/
def castForm {n n' t : ℕ} (h : n' = n) (sl : ⟨M{t × n}|(St)) : ⟨M{t × n'}|(St) :=
  fun st ↦ Matrix.of fun i c ↦ sl st i (Fin.cast h c)

theorem two_pow_split {j k : ℕ} (h : K = j + k) (n : ℕ) : 2 ^ j * (2 ^ k * n) = 2 ^ K * n := by
  rw [h, pow_add, mul_assoc]

/-- Folding no coordinate of a word reindexed along `K = 0 + K` gives the word back. -/
theorem fold_zero_splitRows (h : K = 0 + K) (y : InterleavedWord ι «Σ» K) (γ : Fin 0 → R) :
    fold 0 (splitRows h y) γ = y := by
  funext z c
  simp only [fold, splitRows, Finset.univ_unique, Finset.sum_singleton, eq, List.ofFn_zero,
    List.prod_nil, MulOpposite.op_one, one_smul]
  congr 1
  funext i
  simp [Fin.append, Fin.addCases]

/-- Fixing no coordinate of a linear form reindexed along `2 ^ 0 * n = n` gives the form back. -/
theorem fixing_zero_castForm {n t : ℕ} (h : 2 ^ 0 * n = n) (sl : ⟨M{t × n}|(St)) (st : St)
    (γ : Fin 0 → R) :
    (⊙[0] (castForm h sl)) (st, γ) = sl st := by
  funext j c
  simp only [fixing, fold, castForm, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton,
    eq, List.ofFn_zero, List.prod_nil, MulOpposite.op_one, one_smul]
  congr 1

end Reindex

section Word

variable {«Σ» ι : Type} [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»]

/-- `eq` on one more coordinate. -/
theorem eq_snoc (b : Fin j → R) (a : R) (γ : Fin j → R) (g : R) :
    eq (Fin.snoc b a : Fin (j + 1) → R) (Fin.snoc γ g) =
      eq b γ * (a * g + (1 - a) * (1 - g)) := by
  simp [eq, List.ofFn_succ', List.concat_eq_append, -List.ofFn_succ]

theorem coe_snoc (b : BHypercube j) (a : Fin 2) :
    ((Fin.snoc b a : BHypercube (j + 1)) : Fin (j + 1) → R) =
      Fin.snoc (b : Fin j → R) ((a : ℕ) : R) := by
  funext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp

theorem coe_cons (a : Fin 2) (c : BHypercube k) :
    ((Fin.cons a c : BHypercube (k + 1)) : Fin (k + 1) → R) =
      Fin.cons ((a : ℕ) : R) (c : Fin k → R) := by
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp

/-- A point of `{0,1}^(j+1+k)` read as a prefix, one bit and a suffix. -/
theorem append_snoc_eq {α : Type} (b : Fin j → α) (a : α) (c : Fin k → α)
    (h : j + 1 + k = j + (k + 1)) :
    Fin.append (Fin.snoc b a : Fin (j + 1) → α) c =
      fun i ↦ Fin.append b (Fin.cons a c : Fin (k + 1) → α) (Fin.cast h i) := by
  rw [Fin.append_right_cons]
  rfl

/-- One more fold: `Fold(y, (γ, g)) = Fold(y, γ)₀ · (1 - g) + Fold(y, γ)₁ · g`. -/
theorem fold_succ (h : j + 1 + k = j + (k + 1)) (y : InterleavedWord ι «Σ» (j + 1 + k))
    (γ : Fin j → R) (g : R) (z : ι) (c : BHypercube k) :
    fold (j + 1) y (Fin.snoc γ g) z c =
      fold j (splitRows h y) γ z (Fin.cons 0 c) <• (1 - g) +
        fold j (splitRows h y) γ z (Fin.cons 1 c) <• g := by
  simp only [fold]
  rw [← (Fin.snocEquiv fun _ ↦ Fin 2).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
    Finset.smul_sum, Finset.smul_sum]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, coe_snoc, eq_snoc, splitRows, append_snoc_eq _ _ _ h]
  simp [mul_smul]

end Word

section Form

theorem binaryOrder_snoc (b : BHypercube j) (a : Fin 2) :
    (binaryOrder (j + 1) (Fin.snoc b a) : ℕ) = 2 * binaryOrder j b + a := by
  simp only [binaryOrder, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.coe_refl,
    finFunctionFinEquiv_apply_val, Fin.sum_univ_succ, Finset.mul_sum]
  rw [add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [Fin.rev_succ, pow_succ]; ring
  · simp

theorem binaryOrder_cons (a : Fin 2) (c : BHypercube k) :
    (binaryOrder (k + 1) (Fin.cons a c) : ℕ) = a * 2 ^ k + binaryOrder k c := by
  simp only [binaryOrder, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.coe_refl,
    finFunctionFinEquiv_apply_val, Fin.sum_univ_castSucc]
  simp [Fin.rev_castSucc, add_comm]

theorem cast_index_snoc (h₁ : 2 ^ (j + 1) * (2 ^ k * n) = N) (h₂ : 2 ^ j * (2 ^ (k + 1) * n) = N)
    (b : BHypercube j) (a : Fin 2) (c : BHypercube k) (t : Fin n) :
    Fin.cast h₁ (finProdFinEquiv (binaryOrder (j + 1) (Fin.snoc b a),
      finProdFinEquiv (binaryOrder k c, t))) =
    Fin.cast h₂ (finProdFinEquiv (binaryOrder j b,
      finProdFinEquiv (binaryOrder (k + 1) (Fin.cons a c), t))) := by
  apply Fin.ext
  simp only [Fin.val_cast, finProdFinEquiv_apply_val, binaryOrder_snoc, binaryOrder_cons]
  ring

theorem innerProd_fixing (sl : ⟨M{2 ^ j * n}|(St)) (st : St) (γ : Fin j → R) (w : Fin n → R) :
    ⟪(⊙[j] sl) (st, γ) 0, w⟫ = ∑ t : Fin n, ∑ b : BHypercube j,
      sl st 0 (finProdFinEquiv (binaryOrder j b, t)) <• (eq (b : Fin j → R) γ * w t) := by
  have h_b (b : BHypercube j) : (Fin.append b Fin.elim0 : Fin (j + 0) → Fin 2) = b :=
    Fin.append_elim0 b
  simp only [innerProd, fixing, fold, Matrix.of_apply, Finset.smul_sum, MulOpposite.op_mul,
    mul_smul, h_b]

theorem innerProd_fixing_rows (sl : ⟨M{2 ^ j * (2 ^ k * n)}|(St)) (st : St) (γ : Fin j → R)
    (w : Fin (2 ^ k * n) → R) :
    ⟪(⊙[j] sl) (st, γ) 0, w⟫ = ∑ c : BHypercube k, ∑ t : Fin n, ∑ b : BHypercube j,
      sl st 0 (finProdFinEquiv (binaryOrder j b, finProdFinEquiv (binaryOrder k c, t))) <•
        (eq (b : Fin j → R) γ * rowBlocks R k n w c t) := by
  rw [innerProd_fixing, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    ← (binaryOrder k).sum_comp]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun t _ ↦
    Finset.sum_congr rfl fun b _ ↦ ?_
  rw [rowBlocks_apply (i := finProdFinEquiv (binaryOrder k c, t)) (by simp [mul_comm, add_comm])]

/-- The rows of one fold of a message: row `c` is `row (0, c) · (1 - x) + row (1, c) · x`. -/
def foldRows (rows : Rows R (k + 1) n) (x : R) : Rows R k n :=
  fun c t ↦ rows (Fin.cons 0 c) t * (1 - x) + rows (Fin.cons 1 c) t * x

/-- One fold of a message given as a flat vector. -/
def foldFlat (w : Fin (2 ^ (k + 1) * n) → R) (x : R) : Fin (2 ^ k * n) → R :=
  (rowBlocks R k n).symm (foldRows (rowBlocks R (k + 1) n w) x)

theorem innerProd_fixing_foldFlat (h₁ : 2 ^ (j + 1) * (2 ^ k * n) = N)
    (h₂ : 2 ^ j * (2 ^ (k + 1) * n) = N) (sl : ⟨M{N}|(St)) (st : St) (γ : Fin j → R)
    (w : Fin (2 ^ (k + 1) * n) → R) (x : R) :
    ⟪(⊙[j + 1] (castForm h₁ sl)) (st, Fin.snoc γ x) 0, foldFlat w x⟫ =
      ∑ c : BHypercube k, ∑ t : Fin n, ∑ a : Fin 2, ∑ b : BHypercube j,
        sl st 0 (Fin.cast h₂ (finProdFinEquiv (binaryOrder j b,
          finProdFinEquiv (binaryOrder (k + 1) (Fin.cons a c), t)))) <•
        (eq (b : Fin j → R) γ * (((a : ℕ) : R) * x + (1 - ((a : ℕ) : R)) * (1 - x)) *
          (rowBlocks R (k + 1) n w (Fin.cons 0 c) t * (1 - x) +
            rowBlocks R (k + 1) n w (Fin.cons 1 c) t * x)) := by
  rw [innerProd_fixing_rows]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← (Fin.snocEquiv fun _ ↦ Fin 2).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, coe_snoc, eq_snoc, castForm, Matrix.of_apply,
    cast_index_snoc h₁ h₂, foldFlat, Equiv.apply_symm_apply, foldRows]

theorem innerProd_fixing_cons (h₂ : 2 ^ j * (2 ^ (k + 1) * n) = N) (sl : ⟨M{N}|(St)) (st : St)
    (γ : Fin j → R) (w : Fin (2 ^ (k + 1) * n) → R) :
    ⟪(⊙[j] (castForm h₂ sl)) (st, γ) 0, w⟫ =
      ∑ c : BHypercube k, ∑ t : Fin n, ∑ a : Fin 2, ∑ b : BHypercube j,
        sl st 0 (Fin.cast h₂ (finProdFinEquiv (binaryOrder j b,
          finProdFinEquiv (binaryOrder (k + 1) (Fin.cons a c), t)))) <•
        (eq (b : Fin j → R) γ * rowBlocks R (k + 1) n w (Fin.cons a c) t) := by
  rw [innerProd_fixing_rows, ← (Fin.consEquiv fun _ ↦ Fin 2).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_comm]
  rfl

theorem innerProd_fixing_step_sum (h₁ : 2 ^ (j + 1) * (2 ^ k * n) = N)
    (h₂ : 2 ^ j * (2 ^ (k + 1) * n) = N) (sl : ⟨M{N}|(St)) (st : St) (γ : Fin j → R)
    (w : Fin (2 ^ (k + 1) * n) → R) :
    ⟪(⊙[j + 1] (castForm h₁ sl)) (st, Fin.snoc γ 0) 0, foldFlat w 0⟫ +
      ⟪(⊙[j + 1] (castForm h₁ sl)) (st, Fin.snoc γ 1) 0, foldFlat w 1⟫ =
      ⟪(⊙[j] (castForm h₂ sl)) (st, γ) 0, w⟫ := by
  rw [innerProd_fixing_foldFlat h₁ h₂, innerProd_fixing_foldFlat h₁ h₂, innerProd_fixing_cons h₂,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [Fin.sum_univ_two]

theorem innerProd_fixing_step_polyFun (h₁ : 2 ^ (j + 1) * (2 ^ k * n) = N)
    (h₂ : 2 ^ j * (2 ^ (k + 1) * n) = N) (sl : ⟨M{N}|(St)) (st : St) (γ : Fin j → R)
    (w : Fin (2 ^ (k + 1) * n) → R) :
    PolyFun 3 fun x ↦ ⟪(⊙[j + 1] (castForm h₁ sl)) (st, Fin.snoc γ x) 0, foldFlat w x⟫ := by
  refine PolyFun.congr (fun x ↦ (innerProd_fixing_foldFlat h₁ h₂ sl st γ w x).symm) ?_
  refine PolyFun.sum _ _ fun c _ ↦ PolyFun.sum _ _ fun t _ ↦ PolyFun.sum _ _ fun a _ ↦
    PolyFun.sum _ _ fun b _ ↦ ?_
  exact PolyFun.quad _ _ _ _ _
end Form

section Mask

variable {dₘ dₛ r : ℕ}

theorem pow_e_append_snoc (e : ℕ) (γ : Fin j → R) (x : R) (c : Fin k → R) :
    pow_e e (Fin.append (Fin.snoc γ x : Fin (j + 1) → R) c) =
      if e = 0 then 1 else (∑ i, γ i ^ e + ∑ i, c i ^ e) + x ^ e := by
  unfold pow_e
  split_ifs
  · rfl
  · simp [Fin.sum_univ_add, Fin.sum_univ_castSucc]
    abel

theorem pow_e_append_cons (e : ℕ) (γ : Fin j → R) (x : R) (c : Fin k → R) :
    pow_e e (Fin.append γ (Fin.cons x c : Fin (k + 1) → R)) =
      if e = 0 then 1 else (∑ i, γ i ^ e + ∑ i, c i ^ e) + x ^ e := by
  unfold pow_e
  split_ifs
  · rfl
  · simp [Fin.sum_univ_add, Fin.sum_univ_succ]
    abel

theorem polyFun_pow_e (c₀ : M) (e : ℕ) (γ : Fin j → R) (c : Fin k → R) :
    PolyFun (e + 1) fun x ↦ c₀ <• pow_e e (Fin.append (Fin.snoc γ x : Fin (j + 1) → R) c) := by
  by_cases h_e : e = 0
  · subst h_e
    exact (PolyFun.const c₀).congr fun x ↦ by simp [pow_e]
  · refine PolyFun.congr (fun x ↦ ?_)
      (((PolyFun.const (c₀ <• (∑ i, γ i ^ e + ∑ i, c i ^ e))).mono (by omega)).add
        (((PolyFun.const c₀).smul_pow e).mono (by omega)))
    simp only [pow_e_append_snoc, h_e, ↓reduceIte, MulOpposite.op_add, add_smul]

theorem Ψ_step_polyFun (h_d : 2 ≤ dₛ) (m : Fin dₘ → M) (γ : Fin j → R)
    (s : Rows R (k + 1) (p dₘ dₛ)) :
    PolyFun dₛ fun x ↦ Ψ (j + 1) m (Fin.snoc γ x) (foldRows s x) := by
  unfold Ψ innerProd
  refine PolyFun.sum _ _ fun c _ ↦ PolyFun.sum _ _ fun ue _ ↦ ?_
  simp only [slᵤ, Matrix.of_apply, foldRows]
  exact ((polyFun_pow_e _ _ _ _).smul_affine _ _).mono (by omega)

theorem Ψ_step_sum (m : Fin dₘ → M) (γ : Fin j → R) (s : Rows R (k + 1) (p dₘ dₛ)) :
    Ψ (j + 1) m (Fin.snoc γ 0) (foldRows s 0) + Ψ (j + 1) m (Fin.snoc γ 1) (foldRows s 1) =
      Ψ j m γ s := by
  simp only [Ψ]
  rw [← (Fin.consEquiv fun _ ↦ Fin 2).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
  congr 1 <;> refine Finset.sum_congr rfl fun c _ ↦ ?_ <;>
    simp [foldRows, coe_cons, slᵤ, innerProd, pow_e_append_snoc, pow_e_append_cons, Fin.consEquiv]

theorem rowMasks_foldFlat (rand : Fin (2 ^ (k + 1) * (p dₘ dₛ + r)) → R) (x : R) :
    rowMasks (foldFlat rand x) = foldRows (rowMasks rand) x := by
  funext c i
  simp [rowMasks, foldFlat, foldRows]

variable {ℓ a : ℕ} {«Σ» ι : Type} [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»]

/-- One fold of a message with its main and auxiliary blocks. -/
def foldMsg (f : Fin (2 ^ (k + 1) * ℓ + 2 ^ (k + 1) * a) → R) (x : R) :
    Fin (2 ^ k * ℓ + 2 ^ k * a) → R :=
  Fin.append (foldFlat (fun i ↦ f (Fin.castAdd _ i)) x) (foldFlat (fun i ↦ f (Fin.natAdd _ i)) x)

theorem append_fold {m n : ℕ} (u₀ u₁ : Fin m → R) (v₀ v₁ : Fin n → R) (x y : R) :
    Fin.append (fun i ↦ u₀ i * x + u₁ i * y) (fun i ↦ v₀ i * x + v₁ i * y) =
      fun i ↦ Fin.append u₀ v₀ i * x + Fin.append u₁ v₁ i * y := by
  funext i
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> simp

theorem equivAppend_symm_fold {p : ℕ} (u₀ u₁ : Fin (ℓ + a) → R) (v₀ v₁ : Fin (p + r) → R)
    (x y : R) :
    (equivAppend R ℓ a p r).symm (fun i ↦ u₀ i * x + u₁ i * y, fun i ↦ v₀ i * x + v₁ i * y) =
      (equivAppend R ℓ a p r).symm (u₀, v₀) <• x + (equivAppend R ℓ a p r).symm (u₁, v₁) <• y :=
  rfl

omit [Ring R] [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»] in
theorem Enc_C_flat_eq (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)
    (f : Fin (2 ^ k * ℓ + 2 ^ k * a) → R) (rand : Fin (2 ^ k * (p dₘ dₛ + r)) → R) (z : ι)
    (b : BHypercube k) :
    Enc_C_flat Enc_C f rand z b = Enc_C ((equivAppend R ℓ a (p dₘ dₛ) r).symm
      (Fin.append (rowBlocks R k ℓ (fun i ↦ f (Fin.castAdd _ i)) b)
        (rowBlocks R k a (fun i ↦ f (Fin.natAdd _ i)) b),
        rowBlocks R k (p dₘ dₛ + r) rand b)) z := by
  unfold Enc_C_flat interleavedEncoding' interleavedEncoding rowMasks
  simp only [Function.comp, Fin.append_castAdd_natAdd]

theorem Enc_C_flat_fold (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → «Σ»))
    (f : Fin (2 ^ (k + 1) * ℓ + 2 ^ (k + 1) * a) → R)
    (rand : Fin (2 ^ (k + 1) * (p dₘ dₛ + r)) → R) (x : R) (z : ι) (c : BHypercube k) :
    Enc_C_flat Enc_C (foldMsg f x) (foldFlat rand x) z c =
      Enc_C_flat Enc_C f rand z (Fin.cons 0 c) <• (1 - x) +
        Enc_C_flat Enc_C f rand z (Fin.cons 1 c) <• x := by
  simp only [Enc_C_flat_eq, foldMsg, Fin.append_left, Fin.append_right, foldFlat,
    Equiv.apply_symm_apply]
  unfold foldRows
  rw [append_fold, equivAppend_symm_fold, map_add, map_smul, map_smul]
  rfl

omit [AddCommGroup M] in
theorem innerProd_slsla [AddCommMonoid M] [Module Rᵐᵒᵖ M] (sl : ⟨M{ℓ}|(St)) (slₐ : ⟨M{a}|(St))
    (st : St) (f : Fin (ℓ + a) → R) :
    ⟪slsla sl slₐ st 0, f⟫ =
      ⟪sl st 0, fun i ↦ f (Fin.castAdd a i)⟫ + ⟪slₐ st 0, fun i ↦ f (Fin.natAdd ℓ i)⟫ := by
  simp [slsla, innerProd, Fin.sum_univ_add]

/-- The claim after one more round is a polynomial of degree below `dₛ` in the challenge, and its
values at `0` and `1` add up to the claim before the round (equation (8) of [CFW26]). -/
theorem claim_step {Nℓ Nₐ : ℕ} (h_d : 3 ≤ dₛ)
    (hℓ₁ : 2 ^ (j + 1) * (2 ^ k * ℓ) = Nℓ) (hℓ₂ : 2 ^ j * (2 ^ (k + 1) * ℓ) = Nℓ)
    (hₐ₁ : 2 ^ (j + 1) * (2 ^ k * a) = Nₐ) (hₐ₂ : 2 ^ j * (2 ^ (k + 1) * a) = Nₐ)
    (sl : ⟨M{Nℓ}|(St)) (slₐ : ⟨M{Nₐ}|(St)) (m : Fin dₘ → M) (st : St) (ε : R) (γ : Fin j → R)
    (f : Fin (2 ^ (k + 1) * ℓ + 2 ^ (k + 1) * a) → R)
    (rand : Fin (2 ^ (k + 1) * (p dₘ dₛ + r)) → R) :
    ∃ q : UniPoly M dₛ,
      q.eval (0 : R) + q.eval (1 : R) = Ψ j m γ (rowMasks rand) +
        ⟪slsla (⊙[j] (castForm hℓ₂ sl)) (⊙[j] (castForm hₐ₂ slₐ)) (st, γ) 0, f⟫ <• ε ∧
      ∀ x : R, (∀ y, Commute x y) → q.eval x =
        Ψ (j + 1) m (Fin.snoc γ x) (rowMasks (foldFlat rand x)) +
          ⟪slsla (⊙[j + 1] (castForm hℓ₁ sl)) (⊙[j + 1] (castForm hₐ₁ slₐ)) (st, Fin.snoc γ x) 0,
            foldMsg f x⟫ <• ε := by
  have h_poly : PolyFun dₛ fun x ↦
      Ψ (j + 1) m (Fin.snoc γ x) (rowMasks (foldFlat rand x)) +
        ⟪slsla (⊙[j + 1] (castForm hℓ₁ sl)) (⊙[j + 1] (castForm hₐ₁ slₐ)) (st, Fin.snoc γ x) 0,
          foldMsg f x⟫ <• ε := by
    simp only [rowMasks_foldFlat, innerProd_slsla, foldMsg, Fin.append_left, Fin.append_right]
    exact (Ψ_step_polyFun (by omega) m γ (rowMasks rand)).add
      ((((innerProd_fixing_step_polyFun hℓ₁ hℓ₂ sl st γ _).add
        (innerProd_fixing_step_polyFun hₐ₁ hₐ₂ slₐ st γ _)).smul_const ε).mono h_d)
  obtain ⟨q, h_sum, h_q⟩ := h_poly.exists_eval
  refine ⟨q, ?_, h_q⟩
  rw [h_sum]
  simp only [rowMasks_foldFlat, innerProd_slsla, foldMsg, Fin.append_left, Fin.append_right]
  rw [← Ψ_step_sum, ← innerProd_fixing_step_sum hℓ₁ hℓ₂, ← innerProd_fixing_step_sum hₐ₁ hₐ₂]
  simp only [smul_add]
  abel

open Classical in
/-- The honest round polynomial: a polynomial of degree below `dₛ` whose values at `0` and `1` add
up to the claim before the round, and whose value at a central challenge is the claim after it.
It exists by `claim_step`, and it is chosen, not computed. -/
noncomputable def stepPoly {Nℓ Nₐ : ℕ}
    (hℓ₁ : 2 ^ (j + 1) * (2 ^ k * ℓ) = Nℓ) (hℓ₂ : 2 ^ j * (2 ^ (k + 1) * ℓ) = Nℓ)
    (hₐ₁ : 2 ^ (j + 1) * (2 ^ k * a) = Nₐ) (hₐ₂ : 2 ^ j * (2 ^ (k + 1) * a) = Nₐ)
    (sl : ⟨M{Nℓ}|(St)) (slₐ : ⟨M{Nₐ}|(St)) (m : Fin dₘ → M) (st : St) (ε : R) (γ : Fin j → R)
    (f : Fin (2 ^ (k + 1) * ℓ + 2 ^ (k + 1) * a) → R)
    (rand : Fin (2 ^ (k + 1) * (p dₘ dₛ + r)) → R) : UniPoly M dₛ :=
  if h : ∃ q : UniPoly M dₛ,
      q.eval (0 : R) + q.eval (1 : R) = Ψ j m γ (rowMasks rand) +
        ⟪slsla (⊙[j] (castForm hℓ₂ sl)) (⊙[j] (castForm hₐ₂ slₐ)) (st, γ) 0, f⟫ <• ε ∧
      ∀ x : R, (∀ y, Commute x y) → q.eval x =
        Ψ (j + 1) m (Fin.snoc γ x) (rowMasks (foldFlat rand x)) +
          ⟪slsla (⊙[j + 1] (castForm hℓ₁ sl)) (⊙[j + 1] (castForm hₐ₁ slₐ)) (st, Fin.snoc γ x) 0,
            foldMsg f x⟫ <• ε
  then h.choose else 0

theorem stepPoly_spec {Nℓ Nₐ : ℕ} (h_d : 3 ≤ dₛ)
    (hℓ₁ : 2 ^ (j + 1) * (2 ^ k * ℓ) = Nℓ) (hℓ₂ : 2 ^ j * (2 ^ (k + 1) * ℓ) = Nℓ)
    (hₐ₁ : 2 ^ (j + 1) * (2 ^ k * a) = Nₐ) (hₐ₂ : 2 ^ j * (2 ^ (k + 1) * a) = Nₐ)
    (sl : ⟨M{Nℓ}|(St)) (slₐ : ⟨M{Nₐ}|(St)) (m : Fin dₘ → M) (st : St) (ε : R) (γ : Fin j → R)
    (f : Fin (2 ^ (k + 1) * ℓ + 2 ^ (k + 1) * a) → R)
    (rand : Fin (2 ^ (k + 1) * (p dₘ dₛ + r)) → R) :
    (stepPoly hℓ₁ hℓ₂ hₐ₁ hₐ₂ sl slₐ m st ε γ f rand).eval (0 : R) +
        (stepPoly hℓ₁ hℓ₂ hₐ₁ hₐ₂ sl slₐ m st ε γ f rand).eval (1 : R) =
      Ψ j m γ (rowMasks rand) +
        ⟪slsla (⊙[j] (castForm hℓ₂ sl)) (⊙[j] (castForm hₐ₂ slₐ)) (st, γ) 0, f⟫ <• ε ∧
    ∀ x : R, (∀ y, Commute x y) →
      (stepPoly hℓ₁ hℓ₂ hₐ₁ hₐ₂ sl slₐ m st ε γ f rand).eval x =
        Ψ (j + 1) m (Fin.snoc γ x) (rowMasks (foldFlat rand x)) +
          ⟪slsla (⊙[j + 1] (castForm hℓ₁ sl)) (⊙[j + 1] (castForm hₐ₁ slₐ)) (st, Fin.snoc γ x) 0,
            foldMsg f x⟫ <• ε := by
  have h := claim_step h_d hℓ₁ hℓ₂ hₐ₁ hₐ₂ sl slₐ m st ε γ f rand
  unfold stepPoly
  rw [dite_eq_left h]
  exact h.choose_spec

end Mask

end Zook

end Whir

end
