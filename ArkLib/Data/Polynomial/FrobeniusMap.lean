/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans
Modified for ArkLib: new namespace and docstrings, shift-`m` corollary, `frobPhi_zero` in any ring
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/ToArkLib/FrobeniusMap.lean
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.Fintype.BigOperators
import ToMathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
# The two-stage Frobenius map

Let `R` be a commutative ring of characteristic two. Then `a ↦ a ^ 2 ^ k` is additive, so for
coefficients `g : Fin m → R` and `f : Fin n → R` and a shift `s`, the maps
$$\Psi(a) = \sum_{b < m} g_b a^{2^b}, \qquad
  \Phi(a) = \sum_{p < n} f_p \Psi(a)^{2^{s p}}$$
are additive. Expanding the Frobenius powers gives
$$\Phi(a) = \sum_{p < n} \sum_{b < m} f_p g_b^{2^{s p}} a^{2^{s p + b}}.$$
Ring switching with the Frobenius map draws `f` and `g` as challenges. With `s = m` the exponents
`s * p + b` run exactly once over `[0, n * m)`.

For weights `w` and a family `δ` indexed by a finite set `S`, the Frobenius pairing is
$\pi_k(\delta) = \sum_{i \in S} w_i \delta_i^{2^k}$. Then
$$\sum_{i \in S} w_i \Phi(\delta_i) = \sum_{p < n} f_p M_p(g), \qquad
  M_p(g) = \sum_{b < m} g_b^{2^{s p}} \pi_{s p + b}(\delta).$$
Over a finite field `F` of characteristic two, the soundness count goes stage by stage.

* If $\pi_{s p + b}(\delta) \ne 0$ for some `p` and `b`, then $M_p$ is a nonzero linear form in
  the Frobenius powers $g_b^{2^{s p}}$. The Frobenius permutes `F`, so $M_p$ vanishes at no more
  than $|F|^{m - 1}$ of the `g`.
* If $M(g) \ne 0$, the outer sum is a nonzero linear form in `f`, which vanishes at no more than
  $|F|^{n - 1}$ of the `f`.

So the weighted sum vanishes at no more than $2 |F|^{n + m - 1}$ of the $|F|^{n + m}$ challenge
pairs `(f, g)`, an error of $2 / |F|$. The `g_b` enter `Φ` with degree up to $2^{s (n - 1)}$, so a
direct Schwartz–Zippel count over both challenge vectors can be weaker. The stage-by-stage count
uses that each stage is linear in its own challenges, after the Frobenius twist of the `g_b`.

## Main definitions

* `FrobeniusMap.frobPsi`: the inner stage `Ψ`.
* `FrobeniusMap.frobPhi`: the two-stage map `Φ` with shift `s`.
* `FrobeniusMap.frobPhiHom`: `Φ` as an additive homomorphism in characteristic two.
* `FrobeniusMap.frobPair`: the Frobenius pairing $\pi_k(\delta)$.

## Main statements

* `FrobeniusMap.frobPhi_eq_sum`: the expansion of `Φ` as a sum of Frobenius powers, for any shift.
* `FrobeniusMap.sum_frobPhi`: the weighted sum of `Φ` over a family, through the pairings.
* `FrobeniusMap.card_linear_zero_le`: a nonzero linear form has at most $|F|^{m - 1}$ zeros.
* `FrobeniusMap.card_frob_linear_zero_le`: the same after a Frobenius twist of the variables.
* `FrobeniusMap.card_frobPhi_zero_le`: at most $2 |F|^{n + m - 1}$ challenge pairs cancel a family
  with a nonzero pairing.
* `FrobeniusMap.card_frobPhi_zero_le_of_lt`: the same with shift `s = m`, for a nonzero pairing at
  any exponent below `n * m`.

## References

* leanVM, `formal/lean_vm/LeanVM/Protocol/ToArkLib/FrobeniusMap.lean` at commit `273ee9794`, the
  source of these definitions and results. It cites no paper.
-/

@[expose] public section

namespace FrobeniusMap

open Finset

variable {R : Type*} [CommRing R]

/-! ## The map -/

/-- The inner stage of the Frobenius map, `Ψ(a) = ∑ b, g b * a ^ 2 ^ b`. -/
def frobPsi {m : ℕ} (g : Fin m → R) (a : R) : R := ∑ b : Fin m, g b * a ^ 2 ^ (b : ℕ)

/-- The two-stage Frobenius map with shift `s`, `Φ(a) = ∑ p, f p * Ψ(a) ^ 2 ^ (s * p)`, where `Ψ`
is `frobPsi g`. -/
def frobPhi (s : ℕ) {n m : ℕ} (f : Fin n → R) (g : Fin m → R) (a : R) : R :=
  ∑ p : Fin n, f p * frobPsi g a ^ 2 ^ (s * p)

/-- The Frobenius pairing of weights `w` with a family `δ` over `S` at exponent `k`,
`∑ i ∈ S, w i * δ i ^ 2 ^ k`. -/
def frobPair {ι : Type*} (S : Finset ι) (w δ : ι → R) (k : ℕ) : R :=
  ∑ i ∈ S, w i * δ i ^ 2 ^ k

/-- The two-stage map sends `0` to `0`. -/
theorem frobPhi_zero (s : ℕ) {n m : ℕ} (f : Fin n → R) (g : Fin m → R) :
    frobPhi s f g 0 = 0 := by
  simp [frobPhi, frobPsi]

variable [CharP R 2]

/-- In characteristic two the inner stage is additive. -/
theorem frobPsi_add {m : ℕ} (g : Fin m → R) (a b : R) :
    frobPsi g (a + b) = frobPsi g a + frobPsi g b := by
  simp only [frobPsi, add_pow_char_pow, mul_add, Finset.sum_add_distrib]

/-- In characteristic two the two-stage map is additive. -/
theorem frobPhi_add (s : ℕ) {n m : ℕ} (f : Fin n → R) (g : Fin m → R) (a b : R) :
    frobPhi s f g (a + b) = frobPhi s f g a + frobPhi s f g b := by
  simp only [frobPhi, frobPsi_add, add_pow_char_pow, mul_add, Finset.sum_add_distrib]

/-- The two-stage map as an additive homomorphism, in characteristic two. -/
def frobPhiHom (s : ℕ) {n m : ℕ} (f : Fin n → R) (g : Fin m → R) : R →+ R where
  toFun := frobPhi s f g
  map_zero' := frobPhi_zero s f g
  map_add' := frobPhi_add s f g

/-- Applying `frobPhiHom s f g` evaluates `frobPhi s f g`. -/
@[simp]
theorem frobPhiHom_apply (s : ℕ) {n m : ℕ} (f : Fin n → R) (g : Fin m → R) (a : R) :
    frobPhiHom s f g a = frobPhi s f g a :=
  rfl

/-- In characteristic two the two-stage map sends differences to differences. -/
theorem frobPhi_sub (s : ℕ) {n m : ℕ} (f : Fin n → R) (g : Fin m → R) (a b : R) :
    frobPhi s f g (a - b) = frobPhi s f g a - frobPhi s f g b := by
  exact map_sub (frobPhiHom s f g) a b

/-- In characteristic two the two-stage map commutes with finite sums. -/
theorem frobPhi_sum (s : ℕ) {n m : ℕ} (f : Fin n → R) (g : Fin m → R) {ι : Type*}
    (S : Finset ι) (a : ι → R) :
    frobPhi s f g (∑ i ∈ S, a i) = ∑ i ∈ S, frobPhi s f g (a i) := by
  exact map_sum (frobPhiHom s f g) a S

/-- A Frobenius power of the inner stage:
`frobPsi g a ^ 2 ^ t = ∑ b, g b ^ 2 ^ t * a ^ 2 ^ (t + b)`. -/
theorem frobPsi_pow {m : ℕ} (g : Fin m → R) (a : R) (t : ℕ) :
    frobPsi g a ^ 2 ^ t = ∑ b : Fin m, g b ^ 2 ^ t * a ^ 2 ^ (t + (b : ℕ)) := by
  rw [frobPsi, sum_pow_char_pow]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_comm (b : ℕ) t]

/-- **Frobenius expansion.** For any shift `s`, the two-stage map is the sum over `p` and `b` of
`f p * g b ^ 2 ^ (s * p) * a ^ 2 ^ (s * p + b)`. -/
theorem frobPhi_eq_sum (s : ℕ) {n m : ℕ} (f : Fin n → R) (g : Fin m → R) (a : R) :
    frobPhi s f g a =
      ∑ p : Fin n, ∑ b : Fin m, f p * g b ^ 2 ^ (s * p) * a ^ 2 ^ (s * p + (b : ℕ)) := by
  simp only [frobPhi, frobPsi_pow, Finset.mul_sum, mul_assoc]

/-- **The map through a family.** The weighted sum `∑ i ∈ S, w i * Φ(δ i)` is the linear form in
`f` whose `p`-th coefficient is `∑ b, g b ^ 2 ^ (s * p) * frobPair S w δ (s * p + b)`. -/
theorem sum_frobPhi (s : ℕ) {n m : ℕ} (f : Fin n → R) (g : Fin m → R) {ι : Type*}
    (S : Finset ι) (w δ : ι → R) :
    ∑ i ∈ S, w i * frobPhi s f g (δ i) =
      ∑ p : Fin n, f p * ∑ b : Fin m, g b ^ 2 ^ (s * p) * frobPair S w δ (s * p + b) := by
  simp only [frobPhi_eq_sum, frobPair, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-! ## Counting the bad challenges -/

section Count

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A nonzero linear form `h ↦ ∑ b, h b * c b` on `Fin m → F` vanishes at no more than
`|F| ^ (m - 1)` points. -/
theorem card_linear_zero_le {m : ℕ} {c : Fin m → F} (hc : c ≠ 0) :
    #{h : Fin m → F | ∑ b, h b * c b = 0} ≤ Fintype.card F ^ (m - 1) := by
  classical
  obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hc
  let P : MvPolynomial (Fin m) F := ∑ b, MvPolynomial.X b * MvPolynomial.C (c b)
  have hev : ∀ h : Fin m → F, MvPolynomial.eval h P = ∑ b, h b * c b := fun h ↦ by
    simp [P]
  have hP : P ≠ 0 := by
    intro h0
    have h1 := hev (Pi.single b₀ 1)
    rw [h0, map_zero] at h1
    have h2 : ∑ b, (Pi.single b₀ (1 : F) : Fin m → F) b * c b = c b₀ := by
      rw [Finset.sum_eq_single b₀ (fun b _ hb ↦ by simp [hb])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    exact hb₀ (by rw [← h2, ← h1]; rfl)
  have hdeg : P.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun b _ ↦ ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, add_zero]
    exact (MvPolynomial.totalDegree_X b).le
  have h := MvPolynomial.card_zeros_le_of_totalDegree_le P hP hdeg
  simp only [hev, one_mul, Fintype.card_fin] at h
  exact h

/-- In characteristic two, for `c ≠ 0` the map `g ↦ ∑ b, g b ^ 2 ^ t * c b`, a linear form in the
coordinates `g b ^ 2 ^ t`, vanishes at no more than `|F| ^ (m - 1)` points. -/
theorem card_frob_linear_zero_le [CharP F 2] {m : ℕ} (t : ℕ) {c : Fin m → F} (hc : c ≠ 0) :
    #{g : Fin m → F | ∑ b, g b ^ 2 ^ t * c b = 0} ≤ Fintype.card F ^ (m - 1) := by
  refine (Finset.card_le_card_of_injOn (fun g b ↦ g b ^ 2 ^ t) ?_ ?_).trans
    (card_linear_zero_le hc)
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    exact hg
  · intro g₁ _ g₂ _ h
    funext b
    exact iterateFrobenius_inj F 2 t (congrFun h b)

/-- Count pairs satisfying a predicate by fixing the second coordinate. -/
private theorem card_filter_prod {α β : Type*} [Fintype α] [Fintype β] (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] :
    #{x : α × β | P x.1 x.2} = ∑ b : β, #{a : α | P a b} := by
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.card_filter]

/-- **Soundness of the two-stage map.** In characteristic two, if the pairing
`frobPair S w δ (s * p + b)` is nonzero for some `p < n` and `b < m`, then the weighted sum
`∑ i ∈ S, w i * Φ(δ i)` vanishes at no more than `2 * |F| ^ (n + m - 1)` challenge pairs
`(f, g)`. -/
theorem card_frobPhi_zero_le [CharP F 2] {ι : Type*} (S : Finset ι) (w δ : ι → F) (s : ℕ)
    {n m : ℕ} (h : ∃ p : Fin n, ∃ b : Fin m, frobPair S w δ (s * p + b) ≠ 0) :
    #{fg : (Fin n → F) × (Fin m → F) | ∑ i ∈ S, w i * frobPhi s fg.1 fg.2 (δ i) = 0} ≤
      2 * Fintype.card F ^ (n + m - 1) := by
  obtain ⟨p₀, b₀, hne⟩ := h
  let M : (Fin m → F) → Fin n → F := fun g p ↦
    ∑ b : Fin m, g b ^ 2 ^ (s * p) * frobPair S w δ (s * p + b)
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h ↦ by subst h; exact p₀.elim0
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h ↦ by subst h; exact b₀.elim0
  -- The outer stage at a fixed `g`.
  have hf : ∀ g : Fin m → F, #{f : Fin n → F | ∑ p, f p * M g p = 0} ≤
      Fintype.card F ^ (n - 1) + (if M g p₀ = 0 then Fintype.card F ^ n else 0) := by
    intro g
    by_cases h0 : M g p₀ = 0
    · simp only [h0, ↓reduceIte]
      refine (Finset.card_le_univ _).trans ?_
      rw [Fintype.card_fun, Fintype.card_fin]
      exact Nat.le_add_left _ _
    · simp only [h0, ↓reduceIte, add_zero]
      exact card_linear_zero_le fun hM ↦ h0 (congrFun hM p₀)
  -- The inner stage at `p₀`.
  have hg : #{g : Fin m → F | M g p₀ = 0} ≤ Fintype.card F ^ (m - 1) :=
    card_frob_linear_zero_le (s * p₀) fun hc ↦ hne (congrFun hc b₀)
  have hset : (Finset.univ.filter fun fg : (Fin n → F) × (Fin m → F) ↦
      ∑ i ∈ S, w i * frobPhi s fg.1 fg.2 (δ i) = 0) =
      Finset.univ.filter fun fg : (Fin n → F) × (Fin m → F) ↦ ∑ p, fg.1 p * M fg.2 p = 0 :=
    Finset.filter_congr fun fg _ ↦ by rw [sum_frobPhi s fg.1 fg.2 S w δ]
  have hsplit : #{fg : (Fin n → F) × (Fin m → F) | ∑ p, fg.1 p * M fg.2 p = 0} =
      ∑ g : Fin m → F, #{f : Fin n → F | ∑ p, f p * M g p = 0} :=
    card_filter_prod (fun (f : Fin n → F) (g : Fin m → F) ↦ ∑ p, f p * M g p = 0)
  have hite : ∑ g : Fin m → F, (if M g p₀ = 0 then Fintype.card F ^ n else 0) =
      #{g : Fin m → F | M g p₀ = 0} * Fintype.card F ^ n := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hconst : ∑ _g : Fin m → F, Fintype.card F ^ (n - 1) =
      Fintype.card F ^ m * Fintype.card F ^ (n - 1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
  rw [hset, hsplit]
  refine (Finset.sum_le_sum fun g _ ↦ hf g).trans ?_
  rw [Finset.sum_add_distrib, hite, hconst]
  calc Fintype.card F ^ m * Fintype.card F ^ (n - 1) + #{g : Fin m → F | M g p₀ = 0} *
        Fintype.card F ^ n
      ≤ Fintype.card F ^ m * Fintype.card F ^ (n - 1) + Fintype.card F ^ (m - 1) *
        Fintype.card F ^ n := Nat.add_le_add_left (Nat.mul_le_mul_right _ hg) _
    _ = 2 * Fintype.card F ^ (n + m - 1) := by
        rw [← pow_add, ← pow_add, two_mul]
        congr 2 <;> omega

/-- **Soundness with shift `m`.** In characteristic two, with shift `s = m` the exponents
`m * p + b` cover `[0, n * m)`. So if the pairing `frobPair S w δ k` is nonzero at some `k < n * m`,
then the weighted sum vanishes at no more than `2 * |F| ^ (n + m - 1)` challenge pairs. -/
theorem card_frobPhi_zero_le_of_lt [CharP F 2] {ι : Type*} (S : Finset ι) (w δ : ι → F)
    {n m k : ℕ} (hk : k < n * m) (h : frobPair S w δ k ≠ 0) :
    #{fg : (Fin n → F) × (Fin m → F) | ∑ i ∈ S, w i * frobPhi m fg.1 fg.2 (δ i) = 0} ≤
      2 * Fintype.card F ^ (n + m - 1) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm ↦ by simp [hm] at hk
  apply card_frobPhi_zero_le S w δ m
  refine ⟨⟨k / m, (Nat.div_lt_iff_lt_mul hm).mpr hk⟩, ⟨k % m, Nat.mod_lt k hm⟩, ?_⟩
  change frobPair S w δ (m * (k / m) + k % m) ≠ 0
  rw [Nat.div_add_mod]
  exact h

end Count

end FrobeniusMap
