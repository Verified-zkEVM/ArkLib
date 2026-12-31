/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Data.CodingTheory.ProximityGap.Folding

/-! # WHIR: folding

The fold of a word by index, as a program in a monad `m` that reads the word:
`foldAtPointRec`. The verifier runs it on oracle queries. In the identity monad it is the
library's `ProximityGap.butterfly` (`foldAtPointRec_eq_butterfly`), and so the iterated fold
`ProximityGap.iteratedFoldWord` (`foldAtPointRec_eq_iteratedFoldWord`).

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose]
public section

namespace Whir

namespace Spec

section Fold

variable {F : Type} [Field F]
  {logOrder : ℕ}
  {m : Type → Type*} [Monad m]

def foldAtPoint
    (domain : Domain.SmoothCosetFftDomain logOrder F)
  (h : logOrder ≠ 0)
  (f : Fin (2 ^ logOrder) → m F)
  (α : F)
  (j : Fin (2 ^ (logOrder - 1))) :
  m F := do
  let i     : Fin (2 ^ logOrder) := j.castLE (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  let half  : Fin (2 ^ logOrder) :=
    ⟨2 ^ (logOrder - 1), Nat.pow_lt_pow_right (by norm_num) (by omega)⟩
  let x     : F := domain i
  let fx    : F ← f i
  let fmx : F ← f (i + half)
  let lhs   : F := (fx + fmx) / 2
  let rhs   : F := α * ((fx - fmx) / (2 * x))
  return lhs + rhs

/-- The index `i + half` read by `foldAtPoint` is the point `−x`. -/
lemma apply_add_half_eq_neg
    (domain : Domain.SmoothCosetFftDomain logOrder F)
  (h : logOrder ≠ 0)
  (i : Fin (2 ^ logOrder)) :
  domain (i + ⟨2 ^ (logOrder - 1), Nat.pow_lt_pow_right (by norm_num) (by omega)⟩) =
    -domain i := by
  open Domain in
  set half : Fin (2 ^ logOrder) :=
    ⟨2 ^ (logOrder - 1), Nat.pow_lt_pow_right (by norm_num) (by omega)⟩
  have h_val : half.val = 2 ^ (logOrder - 1) := rfl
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
    (domain : Domain.SmoothCosetFftDomain logOrder F)
    (h : logOrder ≠ 0)
    (f : Fin (2 ^ logOrder) → F)
    (α : F) :
    foldAtPoint (m := Id) domain h f α = ProximityGap.foldWord domain f 1 α := by
  open Domain in
  have : NeZero logOrder := ⟨h⟩
  funext j
  rw [ProximityGap.foldWord_k_1]
  set i : Fin (2 ^ logOrder) :=
    j.castLE (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  set half : Fin (2 ^ logOrder) :=
    ⟨2 ^ (logOrder - 1), Nat.pow_lt_pow_right (by norm_num) (by omega)⟩
  have h_fold : foldAtPoint (m := Id) domain h f α j =
      (f i + f (i + half)) / 2 + α * ((f i - f (i + half)) / (2 * domain i)) := rfl
  rw [h_fold]
  have h_neg : domain (i + half) = -domain i := apply_add_half_eq_neg domain h i
  extract_lets r i₁ i₂
  have h_sq : r.val ^ 2 = (domain i) ^ 2 := by
    have h_root : r.val ^ 2 = domain.subdomain 1 j := CosetFftDomain.twoNthRoot_correct_one
    have h_pow := CosetFftDomainClass.pow_eq_subdomain_sqFoldMapGen (ω := domain) (i := 1) i
    have h_idx : CosetFftDomainClass.sqFoldMapGen (i := 1) i = j := by
      ext
      simp [CosetFftDomainClass.sqFoldMapGen, i, Nat.mod_eq_of_lt j.isLt]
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
    (domain : Domain.SmoothCosetFftDomain logOrder F)
  (f : Fin (2 ^ logOrder) → m F)
  {k : ℕ}
  (α : Fin k → F)
  (h : k ≤ logOrder) :
  Fin (2 ^ (logOrder - k)) → m F :=
  match k with
  | 0 => f
  | k + 1 => fun j ↦
    foldAtPoint
      (domain.subdomain k)
      (by omega)
      (foldAtPointRec domain f (Fin.init α) (by omega))
      (α (Fin.last k))
      (j.cast (by rw [Nat.sub_sub]))

/-- `foldAtPointRec` computes the library's iterated fold, `ProximityGap.iteratedFoldWord`. -/
theorem foldAtPointRec_eq_iteratedFoldWord [DecidableEq F]
    (domain : Domain.SmoothCosetFftDomain logOrder F)
    (f : Fin (2 ^ logOrder) → F)
    {k : ℕ}
    (α : Fin k → F)
    (hk : k ≤ logOrder) :
    foldAtPointRec (m := Id) domain f α hk = ProximityGap.iteratedFoldWord domain f k α := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ProximityGap.iteratedFoldWord_succ]
    funext j
    change foldAtPoint (m := Id) (domain.subdomain k) (by omega)
      (foldAtPointRec (m := Id) domain f (Fin.init α) (by omega)) (α (Fin.last k)) (j.cast _) = _
    rw [ih (Fin.init α) (by omega), foldAtPoint_eq_foldWord _ (by omega)]
    rfl

/-- In the identity monad, `foldAtPointRec` is the library's `ProximityGap.butterfly`. The monadic
form is the verifier's query algorithm: it reads the word through the monad. -/
theorem foldAtPointRec_eq_butterfly
    (domain : Domain.SmoothCosetFftDomain logOrder F)
    (f : Fin (2 ^ logOrder) → F)
    {k : ℕ}
    (α : Fin k → F)
    (hk : k ≤ logOrder) :
    foldAtPointRec (m := Id) domain f α hk = ProximityGap.butterfly domain f k hk α := by
  classical
  rw [foldAtPointRec_eq_iteratedFoldWord, ProximityGap.butterfly_eq_iteratedFoldWord]

/-- The run of `foldAtPoint` under a monad morphism `φ` that sends every read to a pure value is
the pure fold. -/
theorem foldAtPoint_hom
    {n : Type → Type*} [Monad n] [LawfulMonad n]
    (φ : ∀ {β : Type}, m β → n β)
    (h_pure : ∀ {β : Type} (b : β), φ (pure b : m β) = pure b)
    (h_bind : ∀ {β γ : Type} (x : m β) (g : β → m γ), φ (x >>= g) = φ x >>= fun b ↦ φ (g b))
    (domain : Domain.SmoothCosetFftDomain logOrder F)
    (h : logOrder ≠ 0)
    (f : Fin (2 ^ logOrder) → m F)
    (w : Fin (2 ^ logOrder) → F)
    (h_f : ∀ i, φ (f i) = pure (w i))
    (α : F)
    (j : Fin (2 ^ (logOrder - 1))) :
    φ (foldAtPoint domain h f α j) = pure (foldAtPoint (m := Id) domain h w α j) := by
  simp only [foldAtPoint, h_bind, h_f, h_pure, pure_bind]
  rfl

/-- The run of `foldAtPointRec` under a monad morphism `φ` that sends every read to a pure value
is the pure fold. -/
theorem foldAtPointRec_hom
    {n : Type → Type*} [Monad n] [LawfulMonad n]
    (φ : ∀ {β : Type}, m β → n β)
    (h_pure : ∀ {β : Type} (b : β), φ (pure b : m β) = pure b)
    (h_bind : ∀ {β γ : Type} (x : m β) (g : β → m γ), φ (x >>= g) = φ x >>= fun b ↦ φ (g b))
    (domain : Domain.SmoothCosetFftDomain logOrder F)
    (f : Fin (2 ^ logOrder) → m F)
    (w : Fin (2 ^ logOrder) → F)
    (h_f : ∀ i, φ (f i) = pure (w i))
    {k : ℕ}
    (α : Fin k → F)
    (h : k ≤ logOrder)
    (j : Fin (2 ^ (logOrder - k))) :
    φ (foldAtPointRec domain f α h j) = pure (foldAtPointRec (m := Id) domain w α h j) := by
  induction k with
  | zero => exact h_f j
  | succ k ih =>
    exact foldAtPoint_hom φ h_pure h_bind (domain.subdomain k) (by omega) _ _
      (fun i ↦ ih (Fin.init α) (by omega) i) _ _

/-- The oracle run of `foldAtPointRec` returns the pure fold of the word the oracle answers
with. -/
theorem simulateQ_foldAtPointRec
    {ι : Type} {spec : OracleSpec ι}
    {n : Type → Type*} [Monad n] [LawfulMonad n]
    (impl : QueryImpl spec n)
    (domain : Domain.SmoothCosetFftDomain logOrder F)
    (f : Fin (2 ^ logOrder) → OracleComp spec F)
    (w : Fin (2 ^ logOrder) → F)
    (h_f : ∀ i, simulateQ impl (f i) = pure (w i))
    {k : ℕ}
    (α : Fin k → F)
    (h : k ≤ logOrder)
    (j : Fin (2 ^ (logOrder - k))) :
    simulateQ impl (foldAtPointRec domain f α h j) =
      pure (foldAtPointRec (m := Id) domain w α h j) :=
  foldAtPointRec_hom (fun x ↦ simulateQ impl x) (fun b ↦ simulateQ_pure impl b)
    (fun x g ↦ simulateQ_bind impl x g) domain f w h_f α h j

/-- The indices of `L` that `foldAtPointRec` reads for the index `j` of `L^(2^k)`, in the order
it reads them. -/
def foldIndices :
    (k : ℕ) → k ≤ logOrder → Fin (2 ^ (logOrder - k)) → List (Fin (2 ^ logOrder))
  | 0, _, j => [j]
  | k + 1, h, j =>
    let i : Fin (2 ^ (logOrder - k)) :=
      (j.cast (show 2 ^ (logOrder - (k + 1)) = 2 ^ (logOrder - k - 1) by rw [Nat.sub_sub])).castLE
        (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
    let half : Fin (2 ^ (logOrder - k)) :=
      ⟨2 ^ (logOrder - k - 1), Nat.pow_lt_pow_right (by norm_num) (by omega)⟩
    foldIndices k (by omega) i ++ foldIndices k (by omega) (i + half)

/-- `foldAtPointRec` reads the word exactly at `foldIndices`, in this order. -/
theorem foldAtPointRec_reads
    (domain : Domain.SmoothCosetFftDomain logOrder F)
    (w : Fin (2 ^ logOrder) → F)
    {k : ℕ}
    (α : Fin k → F)
    (h : k ≤ logOrder)
    (j : Fin (2 ^ (logOrder - k)))
    (l : List (Fin (2 ^ logOrder))) :
    (foldAtPointRec (m := StateM (List (Fin (2 ^ logOrder)))) domain
      (fun i ↦ modifyGet fun l ↦ (w i, l ++ [i])) α h j).run l =
      (foldAtPointRec (m := Id) domain w α h j, l ++ foldIndices k h j) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    change (foldAtPoint (m := StateM _) (domain.subdomain k) (by omega)
      (foldAtPointRec (m := StateM _) domain _ (Fin.init α) (by omega)) (α (Fin.last k))
      (j.cast _)).run l = _
    simp only [foldAtPoint, StateT.run_bind, ih, StateT.run_pure]
    exact Prod.ext rfl (List.append_assoc _ _ _)

end Fold

end Spec

end Whir

end
