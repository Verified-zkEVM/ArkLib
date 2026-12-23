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
generator form at the queried positions.

## Correspondence with [CFW26]

* `generatorForm`: Definition 9.6.
* `zeForm`: Definition 5.2.
* `batchForm`: Definition 5.5.
* `SwitchState`: Construction 9.9.
* `switchForm`: Theorem 9.8.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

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

/-- The generator form of an encoding: its value at `(x, j)` is the row of the generating matrix
that computes coordinate `j` of the symbol at `x`. -/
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

/-- The `ze`-linear form of a zero-evader over `R`: its state is the sample, and its value is the
matrix. -/
def zeForm {D : Type} (ze : D → Matrix (Fin s) (Fin n) M) : ⟨M{s × n}|(D) :=
  ze

/-- Row `i` of a linear form, as a linear form with one row. -/
def rowForm (sl : ⟨M{s × n}|(St)) (i : Fin s) : ⟨M{n}|(St) :=
  fun st ↦ Matrix.of fun _ ↦ sl st i

/-- A list of `b` linear forms with states of one type, as a linear form with `b` rows. Its state
is the tuple of the states of the forms. -/
def stackForm {b : ℕ} (sls : Fin b → ⟨M{n}|(St)) : ⟨M{b × n}|(Fin b → St) :=
  fun st ↦ Matrix.of fun i ↦ sls i (st i) 0

/-- The concatenation of two lists of linear forms. Its state is the pair of their states. -/
def appendForm {S₁ S₂ : Type} {b₁ b₂ : ℕ} (F₁ : ⟨M{b₁ × n}|(S₁)) (F₂ : ⟨M{b₂ × n}|(S₂)) :
    ⟨M{(b₁ + b₂) × n}|(S₁ × S₂) :=
  fun st ↦ Matrix.of fun i c ↦ Fin.append (fun i ↦ F₁ st.1 i c) (fun i ↦ F₂ st.2 i c) i

/-- The `ze`-batched linear form `ze[sl₁, …, sl_b]`, for the list of forms given as the rows of `F`:
it maps `(st₁, …, st_b, ρ)` to `∑ᵢ slᵢ(stᵢ) · ze(ρ)ᵢ`. -/
def batchForm {b : ℕ} (F : ⟨M{b × n}|(St)) (ze : Dze → Matrix (Fin b) (Fin 1) R) :
    ⟨M{n}|(St × Dze) :=
  fun st ↦ Matrix.of fun _ c ↦ ((fun i ↦ F st.1 i c) ᵥ⋆ ze st.2) 0

/-- The state of the output form of the code switch: the input state, one out-of-domain sample for
each out-of-domain row, one pair `(xᵢ, j)` of a queried position and a coordinate for each generator
row, and the batching randomness. -/
abbrev SwitchState (St Dood ι Dze : Type) (t tood w : ℕ) : Type :=
  St × (Fin tood → Dood) × (Fin t × Fin w → ι × Fin w) × Dze

/-- The state `st' = (st, (ρ_ood)ᵢ, ((xᵢ, j))ᵢⱼ, ρ)` that the verifier of the code switch
outputs. -/
def switchState (st : St) (ρood : Dood) (xs : Fin t → ι) (ρ : Dze) :
    SwitchState St Dood ι Dze t tood w :=
  (st, fun _ ↦ ρood, fun ij ↦ (xs ij.1, ij.2), ρ)

/-- The output linear form of the code switch:
`sl' = ze[0^{r + r_ood}(sl), (ze_ood,i)ᵢ, (0^{r_ood}(sl_C))ᵢⱼ]`. -/
def switchForm (sl : ⟨M{ℓ}|(St)) (Enc_C : Encoding R ℓ r ι (Fin w → M))
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R) :
    ⟨M{ℓ + r + rood}|(SwitchState St Dood ι Dze t tood w) :=
  fun st' ↦ batchForm
    (appendForm
      (appendForm (padForm rood (padForm r sl)) (stackForm fun i ↦ rowForm (zeForm zeood) i))
      (stackForm fun _ : Fin (t * w) ↦ padForm rood (generatorForm Enc_C)))
    ze (((st'.1, st'.2.1), fun q ↦ st'.2.2.1 (finProdFinEquiv.symm q)), st'.2.2.2)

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
    ⟪switchForm sl Enc_C zeood ze (switchState st ρood xs ρ) 0, G⟫ =
      ((fun i ↦ ⟪switchRows sl Enc_C zeood st ρood xs i, G⟫) ᵥ⋆ ze ρ) 0 := by
  have h_rows (i : Fin (1 + tood + t * w)) (c : Fin (ℓ + r + rood)) :
      appendForm
        (appendForm (padForm rood (padForm r sl)) (stackForm fun i ↦ rowForm (zeForm zeood) i))
        (stackForm fun _ : Fin (t * w) ↦ padForm rood (generatorForm Enc_C))
        ((st, fun _ ↦ ρood), fun q ↦ (xs (finProdFinEquiv.symm q).1, (finProdFinEquiv.symm q).2))
        i c = switchRows sl Enc_C zeood st ρood xs i c := by
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i => simp [appendForm, switchRows, Subsingleton.elim i 0]
      | right i => simp [appendForm, switchRows, stackForm, rowForm, zeForm]
    | right q => simp [appendForm, switchRows, stackForm]
  simp only [switchForm, batchForm, switchState, h_rows, innerProd, Matrix.of_apply,
    lcVecMat_apply, Finset.smul_sum]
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
