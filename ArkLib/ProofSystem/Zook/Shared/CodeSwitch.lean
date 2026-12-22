/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Shared.Bounds

/-! # ZOOK: the data of the code switch

The generator form of an encoding (Definition 9.6 of [CFW26]) and the output linear form and claim
of the code-switching reduction (Theorem 9.8, Construction 9.9). The output form batches three
groups of rows with the coefficients `ze(ρ)`: the input form, the out-of-domain rows and the
generator form at the queried positions. -/

@[expose] public section

namespace Whir

namespace Zook

open scoped RightActions

section Defs

variable {R M St Dood Dze ι Row Col : Type} [Semiring R] [AddCommMonoid M] [Module Rᵐᵒᵖ M]
  {ℓ r rood w t tood n n' s : ℕ}

theorem lcVecMat_apply [Fintype Row] (vec : Row → M) (Z : Matrix Row Col R) (c : Col) :
    (vec ᵥ⋆ Z) c = ∑ i, vec i <• Z i c := by
  simp [lcVecMat, Fintype.linearCombination_apply]

/-- The generator form of an encoding (Definition 9.6 of [CFW26]): its value at `(x, j)` is the
row of the generating matrix that computes coordinate `j` of the symbol at `x`. -/
def generatorForm (Enc_C : Encoding R ℓ r ι (Fin w → M)) : ⟨M{ℓ + r}|(ι × Fin w) :=
  fun xj ↦ Matrix.of fun _ ↦ Fin.append (fun i ↦ Enc_C (Pi.single i 1, 0) xj.1 xj.2)
    (fun i ↦ Enc_C (0, Pi.single i 1) xj.1 xj.2)

/-- `0^{n'}(sl)`: a linear form extended by zero on `n'` further coordinates. -/
def padForm (n' : ℕ) (sl : ⟨M{s × n}|(St)) : ⟨M{s × (n + n')}|(St) :=
  fun st ↦ Matrix.of fun i ↦ Fin.append (sl st i) 0

/-- The message block of a message `(f, r, r_ood)` of the new code. -/
def switchMain (G : Fin (ℓ + r + rood) → R) : Fin ℓ → R :=
  fun i ↦ G (Fin.castAdd rood (Fin.castAdd r i))

/-- The randomness block of a message `(f, r, r_ood)` of the new code. -/
def switchRand (G : Fin (ℓ + r + rood) → R) : Fin r → R :=
  fun i ↦ G (Fin.castAdd rood (Fin.natAdd ℓ i))

/-- The rows that the code switch batches: the padded input form, the out-of-domain rows and the
padded generator form at the queried positions. -/
def switchRows (sl : ⟨M{ℓ}|(St)) (Enc_C : Encoding R ℓ r ι (Fin w → M))
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + r + rood)) M)
    (st : St) (ρood : Dood) (xs : Fin t → ι) : Fin (1 + tood + t * w) → Fin (ℓ + r + rood) → M :=
  fun i c ↦ Fin.append (Fin.append (fun _ ↦ padForm rood (padForm r sl) st 0 c)
      fun i ↦ zeood ρood i c)
    (fun q ↦ padForm rood (generatorForm Enc_C) (xs (finProdFinEquiv.symm q).1,
      (finProdFinEquiv.symm q).2) 0 c) i

/-- The output linear form `sl'` of the code switch (Theorem 9.8 of [CFW26]). -/
def switchForm (sl : ⟨M{ℓ}|(St)) (Enc_C : Encoding R ℓ r ι (Fin w → M))
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R) :
    ⟨M{ℓ + r + rood}|(St × Dood × (Fin t → ι) × Dze) :=
  fun st' ↦ Matrix.of fun _ c ↦
    ((fun i ↦ switchRows sl Enc_C zeood st'.1 st'.2.1 st'.2.2.1 i c) ᵥ⋆ ze st'.2.2.2) 0

/-- The claims that the code switch batches: the input claim, the out-of-domain answers and the
queried symbols. -/
def switchClaims (μ : M) (ys : Fin tood → M) (vals : Fin t → Fin w → M) :
    Fin (1 + tood + t * w) → M :=
  Fin.append (Fin.append (fun _ ↦ μ) ys)
    fun q ↦ vals (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2

omit [AddCommMonoid M] in
theorem switchClaims_injective {μ μ' : M} {ys ys' : Fin tood → M} {vals vals' : Fin t → Fin w → M}
    (h : switchClaims μ ys vals = switchClaims μ' ys' vals') :
    μ = μ' ∧ ys = ys' ∧ vals = vals' := by
  obtain ⟨h₁, h₂⟩ := append_eq_append h
  obtain ⟨h₃, h₄⟩ := append_eq_append h₁
  refine ⟨congrFun h₃ 0, h₄, funext fun i ↦ funext fun j ↦ ?_⟩
  simpa using congrFun h₂ (finProdFinEquiv (i, j))

theorem innerProd_switchForm (sl : ⟨M{ℓ}|(St)) (Enc_C : Encoding R ℓ r ι (Fin w → M))
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (h_central : ∀ ρ i (x : R), Commute (ze ρ i 0) x)
    (st : St) (ρood : Dood) (xs : Fin t → ι) (ρ : Dze) (G : Fin (ℓ + r + rood) → R) :
    ⟪switchForm sl Enc_C zeood ze (st, ρood, xs, ρ) 0, G⟫ =
      ((fun i ↦ ⟪switchRows sl Enc_C zeood st ρood xs i, G⟫) ᵥ⋆ ze ρ) 0 := by
  simp only [switchForm, innerProd, Matrix.of_apply, lcVecMat_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← mul_smul, ← mul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, (h_central ρ i (G c)).eq]

theorem generatorForm_innerProd
    (Enc_C : (Fin ℓ → R) × (Fin r → R) →ₗ[Rᵐᵒᵖ] (ι → Fin w → M)) (f : Fin ℓ → R)
    (rand : Fin r → R) (x : ι) (j : Fin w) :
    ⟪generatorForm Enc_C (x, j) 0, Fin.append f rand⟫ = Enc_C (f, rand) x j := by
  have h : (f, rand) = ∑ i, ((Pi.single i 1 : Fin ℓ → R), (0 : Fin r → R)) <• f i +
      ∑ i, ((0 : Fin ℓ → R), (Pi.single i 1 : Fin r → R)) <• rand i := by
    refine Prod.ext ?_ ?_ <;> funext k <;>
      simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h]
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    generatorForm, innerProd, Matrix.of_apply, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right]

theorem innerProd_switchRows (sl : ⟨M{ℓ}|(St))
    (Enc_C : (Fin ℓ → R) × (Fin r → R) →ₗ[Rᵐᵒᵖ] (ι → Fin w → M))
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + r + rood)) M)
    (st : St) (ρood : Dood) (xs : Fin t → ι) (G : Fin (ℓ + r + rood) → R) :
    (fun i ↦ ⟪switchRows sl Enc_C zeood st ρood xs i, G⟫) =
      switchClaims ⟪sl st 0, switchMain G⟫ (zeood ρood ⋆ᵥ G)
        fun i ↦ Enc_C (switchMain G, switchRand G) (xs i) := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i =>
      simp [switchRows, switchClaims, padForm, innerProd, Fin.sum_univ_add, switchMain]
    | right i => simp [switchRows, switchClaims, lcMatVec, innerProd]
  | right q =>
    simp only [switchClaims, Fin.append_right]
    rw [← generatorForm_innerProd]
    simp [switchRows, padForm, innerProd, Fin.sum_univ_add, switchMain, switchRand]

end Defs

section Algebra

variable {R M Row Col : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

theorem lcVecMat_sub [Fintype Row] (a b : Row → M) (Z : Matrix Row Col R) (c : Col) :
    ((a - b) ᵥ⋆ Z) c = (a ᵥ⋆ Z) c - (b ᵥ⋆ Z) c := by
  simp [lcVecMat_apply, smul_sub, Finset.sum_sub_distrib]

theorem lcMatVec_sub [Fintype Col] (W : Matrix Row Col M) (v v' : Col → R) :
    W ⋆ᵥ (v - v') = W ⋆ᵥ v - W ⋆ᵥ v' := by
  funext j
  simp [lcMatVec, innerProd, sub_smul, Finset.sum_sub_distrib]

end Algebra

end Zook

end Whir

end
