/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Data.CodingTheory.ProximityGap.Folding

/-! # WHIR: folding -/

@[expose]
public section

namespace Whir

namespace Spec

section Fold

variable {F : Type} [Field F]
  {log_order : ℕ}
  {m : Type → Type*} [Monad m]

def foldAtPoint
    (domain : Domain.SmoothCosetFftDomain log_order F)
  (f : Fin (2 ^ log_order) → m F)
  (α : F)
  (j : Fin (2 ^ (log_order - 1))) :
  m F := do
  let i     : Fin (2 ^ log_order) := j.castLE (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  let half  : Fin (2 ^ log_order) :=
    ⟨2 ^ (log_order - 1) % 2 ^ log_order, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  let x     : F := domain i
  let fx    : F ← f i
  let fmx : F ← f (i + half)
  let lhs   : F := (fx + fmx) / 2
  let rhs   : F := α * ((fx - fmx) / (2 * x))
  return lhs + rhs

/-- The index `i + half` read by `foldAtPoint` is the point `−x`. -/
lemma apply_add_half_eq_neg
    (domain : Domain.SmoothCosetFftDomain log_order F)
  (h : log_order ≠ 0)
  (i : Fin (2 ^ log_order)) :
  domain (i + ⟨2 ^ (log_order - 1) % 2 ^ log_order, Nat.mod_lt _ (Nat.two_pow_pos _)⟩) =
    -domain i := by
  open Domain in
  set half : Fin (2 ^ log_order) :=
    ⟨2 ^ (log_order - 1) % 2 ^ log_order, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have h_val : half.val = 2 ^ (log_order - 1) :=
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have h_add : half + half = 0 := by
    ext
    simp only [Fin.val_add, h_val]
    rw [← two_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
    simp
  have h_sq : domain.toFftDomain half * domain.toFftDomain half = 1 := by
    rw [← FftDomainClass.apply_add_eq_mul, h_add, FftDomainClass.apply_zero_eq_one]
  have h_ne : domain.toFftDomain half ≠ 1 := by
    intro h_one
    have h_zero := CosetFftDomainClass.injective domain.toFftDomain
      (h_one.trans FftDomainClass.apply_zero_eq_one.symm)
    rw [Fin.ext_iff, h_val] at h_zero
    simp at h_zero
  have h_neg : domain.toFftDomain half = -1 :=
    (mul_self_eq_one_iff.mp h_sq).resolve_left h_ne
  rw [CosetFftDomainClass.eval_toFftDomain, CosetFftDomain.apply_zero] at h_neg
  rw [CosetFftDomain.apply_add_eq_inv_mul_mul, Units.val_inv_eq_inv_val]
  linear_combination (domain i) * h_neg

/-- `foldAtPoint` computes the library's one-step fold, `ProximityGap.foldWord`. -/
lemma foldAtPoint_eq_foldWord [DecidableEq F]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (h : log_order ≠ 0)
    (f : Fin (2 ^ log_order) → F)
    (α : F) :
    foldAtPoint (m := Id) domain f α = ProximityGap.foldWord domain f 1 α := by
  open Domain in
  have : NeZero log_order := ⟨h⟩
  funext j
  rw [ProximityGap.foldWord_k_1]
  set i : Fin (2 ^ log_order) :=
    j.castLE (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  set half : Fin (2 ^ log_order) :=
    ⟨2 ^ (log_order - 1) % 2 ^ log_order, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have h_fold : foldAtPoint (m := Id) domain f α j =
      (f i + f (i + half)) / 2 + α * ((f i - f (i + half)) / (2 * domain i)) := rfl
  rw [h_fold]
  have h_neg : domain (i + half) = -domain i := apply_add_half_eq_neg domain h i
  extract_lets r i₁ i₂
  have h_sq : r.val ^ 2 = (domain i) ^ 2 := by
    have h_root : r.val ^ 2 = domain.subdomain 1 j := CosetFftDomain.twoNthRoot_correct_one
    have h_pow := CosetFftDomainClass.pow_eq_subdomain_sqFoldMapGen (ω := domain) (i := 1) i
    have h_idx : CosetFftDomainClass.sqFoldMapGen (i := 1) i = j := by
      ext
      simp [CosetFftDomainClass.sqFoldMapGen, i, Nat.mod_eq_of_lt j.2]
    rw [h_root, ← h_idx]
    simp [h_pow]
  have h₁ : domain i₁ = r := CosetFftDomainClass.log_right_inverse'
  have h₂ : domain i₂ = -r.val := CosetFftDomainClass.log_right_inverse'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h_sq with h_r | h_r
  · have e₁ : i₁ = i := CosetFftDomainClass.injective domain (h₁.trans h_r)
    have e₂ : i₂ = i + half := CosetFftDomainClass.injective domain (by rw [h₂, h_r, h_neg])
    rw [e₁, e₂, h_r]
  · have e₁ : i₁ = i + half := CosetFftDomainClass.injective domain (by rw [h₁, h_r, h_neg])
    have e₂ : i₂ = i := CosetFftDomainClass.injective domain (by rw [h₂, h_r, neg_neg])
    rw [e₁, e₂, h_r, mul_neg, div_neg, ← neg_div, neg_sub, add_comm (f (i + half))]

def foldAtPointRec
    (domain : Domain.SmoothCosetFftDomain log_order F)
  (f : Fin (2 ^ log_order) → m F)
  {k : ℕ}
  (α : Fin k → F) :
  Fin (2 ^ (log_order - k)) → m F :=
  match k with
  | 0 => f
  | k + 1 => fun j ↦
    foldAtPoint
      (domain.subdomain k)
      (foldAtPointRec domain f (Fin.init α))
      (α (Fin.last k))
      (j.cast (by rw [Nat.sub_sub]))

/-- `foldAtPointRec` computes the library's iterated fold, `ProximityGap.iteratedFoldWord`. -/
theorem foldAtPointRec_eq_iteratedFoldWord [DecidableEq F]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (f : Fin (2 ^ log_order) → F)
    {k : ℕ}
    (α : Fin k → F)
    (hk : k ≤ log_order) :
    foldAtPointRec (m := Id) domain f α = ProximityGap.iteratedFoldWord domain f k α := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ProximityGap.iteratedFoldWord_succ]
    funext j
    change foldAtPoint (m := Id) (domain.subdomain k)
      (foldAtPointRec (m := Id) domain f (Fin.init α)) (α (Fin.last k)) (j.cast _) = _
    rw [ih (Fin.init α) (by omega), foldAtPoint_eq_foldWord _ (by omega)]
    rfl

end Fold

end Spec

end Whir

end
