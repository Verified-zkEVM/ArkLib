/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Data.Domain.CosetFftDomain.Subdomain

/-! # WHIR: folding -/

@[expose]
public section

namespace Whir

namespace Spec

section Fold

variable {F : Type} [Field F]
  {log_order : ℕ}
  {m : Type → Type} [Monad m]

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

end Fold

end Spec

end Whir

end
