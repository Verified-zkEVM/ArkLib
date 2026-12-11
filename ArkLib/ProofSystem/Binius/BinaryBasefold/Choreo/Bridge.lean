/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Binius.BinaryBasefold.Choreo.Domain
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Choreo.Protocol
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Prelude
public import CompPoly.Fields.Binary.AdditiveNTT.CosetBridge

/-!
# The bridge from Binary Basefold on the interaction layer to the legacy domains

The computable Binary Basefold of `ArkLib.ProofSystem.Binius.BinaryBasefold.Choreo` reads its
words, functions `L → L`, at the points `domainPoint β i v` of coordinate vectors
`v : Fin (ℓ + R) → Fin 2`. The legacy Basefold mathematics
(`ArkLib.ProofSystem.Binius.BinaryBasefold.Prelude`) and CompPoly's additive NTT state the same
objects on the subspaces `sDomain 𝔽q β' h i` of `L`, for a linearly independent family
`β' : Fin d → L` over a two-element field `𝔽q`. This file proves that the two presentations agree,
for a sequence `β : ℕ → L` with `β j = β' j` for `j < d` and in the strict range `h : ℓ + R < d`.
Numbered references are to the May 2026 revision of [DP24] (ePrint 2024/504).

The statements follow the plan in `docs/design/interaction-rebuild/D18-binary-basefold.md`,
section 7.3. Each one has the new definition on the left and the legacy form on the right.

1. **Subspace polynomials.** `Wⱼ(βⱼ) ≠ 0` for every `j < d`, from linear independence over `F₂`.
   `Wᵢ`, `Ŵᵢ` and `q⁽ⁱ⁾` are the evaluations of CompPoly's polynomials `W`, `normalizedW` and
   `qMap`.
2. **The domains.** `domainPoint β i v` lies in `S⁽ⁱ⁾ = sDomain 𝔽q β' h i`. Its coordinates in
   CompPoly's basis `sDomain_basis` are `v i, v (i + 1), …`. On suffix vectors, padded below `i`
   by `prependZeros`, it is a bijection onto `S⁽ⁱ⁾` that agrees with CompPoly's
   `sDomainFinEquiv` and the little-endian `finFunctionFinEquiv`.
3. **The encoding.** With `β₀ = 1`, the commitment `encode β t` is the evaluation of
   `polynomialFromNovelCoeffsF₂` on the values of `t`, and its restriction to `S⁽⁰⁾` is the legacy
   oracle `polyToOracleFunc` of that polynomial.
4. **The fold.** The legacy fiber `quotientFiber` of a domain point is the fiber of coordinates
   `setBlock`, and the legacy `fold` and `iteratedFold` at a domain point are `foldFiber` and
   `iteratedFold` here. Hence `blockFold` is the legacy iterated fold, and the checks of the query
   phase, `queryChecks`, pass iff the legacy iterated folds match the next words and `c`.

## Main definitions

* `prependZeros i u`: the vector with the coordinates `u` at the positions `i, i + 1, …` and zeros
  below `i`.
* `sDomainPoint 𝔽q hb h i v`: the point `domainPoint β i v` as an element of `sDomain 𝔽q β' h i`.

## Main statements

* `subspaceVanishing_self_ne_zero`: `Wⱼ(βⱼ) ≠ 0` for `j < d`.
* `subspaceVanishing_eq_eval_W`, `normalizedVanishing_eq_eval_normalizedW`,
  `quotientMap_eq_eval_qMap`: `Wᵢ`, `Ŵᵢ` and `q⁽ⁱ⁾` are CompPoly's `W`, `normalizedW` and `qMap`.
* `repr_sDomainPoint`: the coordinates of `sDomainPoint` in `sDomain_basis`.
* `sDomainPoint_prependZeros_bijective`, `sDomainFinEquiv_sDomainPoint_prependZeros`: the
  bijection from suffix vectors onto `S⁽ⁱ⁾`, and its agreement with `sDomainFinEquiv`.
* `sDomainPoint_zero_bijective`: at level `0`, every vector gives a different point of `S⁽⁰⁾`, and
  every point arises.
* `novelEval_zero_eq_coset`, `encode_eq_eval_polynomialFromNovelCoeffs`,
  `encode_eq_polyToOracleFunc`: the encoding.
* `quotientFiber_sDomainPoint`, `fold_sDomainPoint`, `iteratedFold_sDomainPoint`: the fold.
* `blockFold_eq_iteratedFold`, `all_queryChecks_iff`, `all_queryChecks_iff_iteratedFold`: the
  query phase.

## Implementation notes

* **Hypotheses.** The section variables are those of the legacy domains: a field `𝔽q` with two
  elements, an `𝔽q`-algebra `L`, and `Fact (LinearIndependent 𝔽q β')`. The encoding needs
  `β₀ = 1` as well. The new `novelEval` multiplies by `x` at level `0`, where CompPoly's novel basis
  multiplies by `Ŵ₀(x) = x / β₀`. The legacy `fold`, `iteratedFold`, `quotientFiber` and
  `polyToOracleFunc` take `[NeZero R]`, and the statements about them take it too.
* **Indices.** The new definitions index levels by natural numbers and the legacy ones by
  `Fin d`. The statements about the fold take the legacy indices `i dest : Fin d` with the
  hypotheses `(dest : ℕ) = i + m` that the legacy definitions need, instead of building them
  from natural numbers with casts.
* **The endpoint `ℓ + R = d`.** CompPoly's `sDomain` takes `h : ℓ + R < d`, strictly. When `β'` is
  a basis of `L`, `d` is the degree of `L` over `F₂`, and [DP24] allows `ℓ + R ≤ d`, for example
  `ℓ = 7`, `R = 1` and `L = GF(2⁸)`. This file does not cover the endpoint. It remains an open
  obligation: either generalize `sDomain` and the legacy results to `ℓ + R ≤ d`, or prove the
  needed results on `domainPoint` directly.
* **The logical query check.** The legacy `LogicalCheckSingleRepetition` lives in a module that
  imports the legacy specification, which this file may not import.
  `all_queryChecks_iff_iteratedFold` states the checks through the legacy `iteratedFold`, the
  form that `LogicalCheckSingleRepetition` unfolds to, and leaves the last step to the module
  that hosts the logical check.

## References

* [Diamond, B. E. and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary Towers*][DP24]
-/

@[expose] public section

namespace Binius.BinaryBasefold.Choreo

open AdditiveNTT Polynomial
open Sumcheck.Relative (Input)
open Interactive.Choreo (VerifierCheck)

variable {L : Type} [Field L] [Fintype L] [DecidableEq L]
variable (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q] [hF₂ : Fact (Fintype.card 𝔽q = 2)] [Algebra 𝔽q L]

omit [Fintype 𝔽q] hF₂ in
/-- The characteristic of `𝔽q` is a prime, as CompPoly's domains require. -/
local instance instFactPrimeRingCharBridge [Finite 𝔽q] : Fact (Nat.Prime (ringChar 𝔽q)) :=
  ⟨CharP.prime_ringChar 𝔽q⟩

omit [Fintype L] [DecidableEq L] in
include hF₂ in
/-- An algebra over a field with two elements has characteristic `2`. -/
theorem charP_two_of_algebra : CharP L 2 := by
  have : CharP 𝔽q 2 := charP_of_card_eq_prime hF₂.out
  exact (Algebra.charP_iff 𝔽q L 2).mp this

variable {d : ℕ} [NeZero d] {β' : Fin d → L} [Fact (LinearIndependent 𝔽q β')] {β : ℕ → L}

/-! ### Subspace polynomials -/

omit [Fintype L] [DecidableEq L] in
include 𝔽q in
/-- **`Wⱼ(βⱼ) ≠ 0` below the dimension** ([DP24], §2.3): `βⱼ` does not lie in
`Uⱼ = ⟨β₀, …, β_{j-1}⟩`, since `β'` is linearly independent over `𝔽q`. This is the hypothesis
of `quotientMap_normalizedVanishing` and of the completeness of the new protocol. -/
theorem subspaceVanishing_self_ne_zero [Finite L] (hb : ∀ j : Fin d, β j = β' j) {j : ℕ}
    (hj : j < d) : subspaceVanishing β j (β j) ≠ 0 := by
  have := Fintype.ofFinite L
  classical
  rw [subspaceVanishing_eq_vanishing]
  exact Coset.vanishing_basis_ne_zero β (Coset.independent_of_linearIndependent (𝔽q := 𝔽q) hb) hj

omit [DecidableEq L] in
/-- **`Wᵢ` is CompPoly's `W`**: the subspace vanishing polynomial of the new algebra is the
evaluation of the polynomial `W 𝔽q β' i` behind `sDomain`. -/
theorem subspaceVanishing_eq_eval_W (hb : ∀ j : Fin d, β j = β' j) (i : Fin d) (x : L) :
    subspaceVanishing β i x = (W 𝔽q β' i).eval x := by
  classical
  rw [subspaceVanishing_eq_vanishing]
  exact Coset.vanishing_eq_eval_W (𝔽q := 𝔽q) hb i x

omit [DecidableEq L] in
/-- **`Ŵᵢ` is CompPoly's `normalizedW`**, the polynomial whose image of `U_{ℓ+R}` is
`sDomain 𝔽q β' h i`. -/
theorem normalizedVanishing_eq_eval_normalizedW (hb : ∀ j : Fin d, β j = β' j) (i : Fin d)
    (x : L) : normalizedVanishing β i x = (normalizedW 𝔽q β' i).eval x := by
  classical
  rw [normalizedVanishing_eq_normalized]
  exact Coset.normalized_eq_eval_normalizedW (𝔽q := 𝔽q) hb i x

omit [DecidableEq L] in
/-- **`q⁽ⁱ⁾` is CompPoly's `qMap`** ([DP24], Definition 4.1). Over `𝔽q = F₂` the product
`∏_{c ∈ 𝔽q} (X - c)` is `X² - X = X · (X + 1)` in characteristic `2`, and the constants agree by
`subspaceVanishing_eq_eval_W`. -/
theorem quotientMap_eq_eval_qMap (hb : ∀ j : Fin d, β j = β' j) (i : Fin d)
    (hi : (i : ℕ) + 1 < d) (x : L) :
    quotientMap β i x = (qMap 𝔽q β' i hi).eval x := by
  have := charP_two_of_algebra 𝔽q (L := L)
  rw [qMap, eval_mul, eval_C, Polynomial.prod_poly_sub_C_eq_poly_pow_card_sub_poly_in_L,
    eval_sub, eval_pow, eval_X, hF₂.out, quotientMap,
    subspaceVanishing_eq_eval_W 𝔽q hb i, subspaceVanishing_eq_eval_W 𝔽q hb ⟨i + 1, hi⟩,
    hb i, show β ((i : ℕ) + 1) = β' ⟨i + 1, hi⟩ from hb ⟨i + 1, hi⟩]
  linear_combination ((W 𝔽q β' i).eval (β' i) ^ 2 /
    (W 𝔽q β' ⟨i + 1, hi⟩).eval (β' ⟨i + 1, hi⟩) * x) * (CharTwo.two_eq_zero : (2 : L) = 0)

/-! ### The domains -/

omit [Fintype 𝔽q] hF₂ in
/-- The legacy `finTwoCast`, which sends the bit `0` to `0` and the bit `1` to `1` in `𝔽q`, is
injective. -/
theorem finTwoCast_injective : Function.Injective (finTwoCast 𝔽q) := by
  intro a b hab
  rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;>
    simp_all [finTwoCast]

/-- **A suffix vector padded with zeros**: the vector of length `n` with the coordinates
`u₀, u₁, …` at the positions `i, i + 1, …` and zeros below `i`. The domain point
`domainPoint β i (prependZeros i u)` has the coordinates `u` in `S⁽ⁱ⁾`
(`sDomainPoint_prependZeros_bijective`). -/
def prependZeros {n : ℕ} (i : ℕ) (u : Fin (n - i) → Fin 2) : Fin n → Fin 2 :=
  fun k => if h : i ≤ (k : ℕ) then u ⟨k - i, by omega⟩ else 0

/-- `prependZeros i u` has the coordinate `u j` at the position `i + j`. -/
@[simp]
theorem prependZeros_add {n i : ℕ} (u : Fin (n - i) → Fin 2) (j : Fin (n - i)) :
    prependZeros i u ⟨i + j, by omega⟩ = u j := by
  simp only [prependZeros, Nat.le_add_right, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]

variable {ℓ R : ℕ}

/-- `Ŵᵢ(β_k)` lies in `S⁽ⁱ⁾ = Ŵᵢ(U_{ℓ+R})` for `k < ℓ + R`. -/
theorem normalizedVanishing_mem_sDomain (hb : ∀ j : Fin d, β j = β' j) (h : ℓ + R < d)
    (i : Fin d) {k : ℕ} (hk : k < ℓ + R) :
    normalizedVanishing β i (β k) ∈ sDomain 𝔽q β' h i := by
  rw [normalizedVanishing_eq_eval_normalizedW 𝔽q hb,
    show β k = β' ⟨k, by omega⟩ from hb ⟨k, by omega⟩]
  exact Submodule.mem_map_of_mem
    (Submodule.subset_span ⟨⟨k, by omega⟩, ⟨Fin.zero_le _, Fin.mk_lt_mk.mpr hk⟩, rfl⟩)

/-- **The point of `v` in `S⁽ⁱ⁾`**: `domainPoint β i v = ∑_{i ≤ k < ℓ+R} v_k · Ŵᵢ(β_k)`, as an
element of CompPoly's `sDomain 𝔽q β' h i`. It lies there because every `Ŵᵢ(β_k)` does
(`normalizedVanishing_mem_sDomain`). -/
def sDomainPoint (hb : ∀ j : Fin d, β j = β' j) (h : ℓ + R < d) (i : Fin d)
    (v : Fin (ℓ + R) → Fin 2) : sDomain 𝔽q β' h i :=
  ⟨domainPoint β i v, Submodule.sum_mem _ fun k _ => by
    split_ifs
    · exact normalizedVanishing_mem_sDomain 𝔽q hb h i k.isLt
    · exact Submodule.zero_mem _⟩

/-- The value of `sDomainPoint` in `L` is `domainPoint`. -/
@[simp]
theorem coe_sDomainPoint (hb : ∀ j : Fin d, β j = β' j) (h : ℓ + R < d) (i : Fin d)
    (v : Fin (ℓ + R) → Fin 2) : (sDomainPoint 𝔽q hb h i v : L) = domainPoint β i v :=
  rfl

/-- **`sDomainPoint` in CompPoly's basis**: for `i < ℓ + R`, the point of `v` in `S⁽ⁱ⁾` is
`∑_j v_{i+j} · Ŵᵢ(β_{i+j})`, the combination of the basis `sDomain_basis` with the coordinates
`v i, v (i + 1), …`. -/
theorem sDomainPoint_eq_sum_basis (hb : ∀ j : Fin d, β j = β' j) (h : ℓ + R < d) {i : Fin d}
    (hi : (i : ℕ) < ℓ + R) (v : Fin (ℓ + R) → Fin 2) :
    sDomainPoint 𝔽q hb h i v =
      ∑ j : Fin (ℓ + R - i),
        finTwoCast 𝔽q (v ⟨i + j, by omega⟩) • sDomain_basis 𝔽q β' h i hi j := by
  apply Subtype.ext
  rw [Submodule.coe_sum, coe_sDomainPoint, domainPoint]
  symm
  refine Fintype.sum_of_injective (fun j : Fin (ℓ + R - i) => (⟨i + j, by omega⟩ : Fin (ℓ + R)))
    (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)) _ _ ?_ ?_
  · intro k hk
    have hik : ¬ (i : ℕ) ≤ k := fun hik =>
      hk ⟨⟨k - i, by omega⟩, Fin.ext (by simp only; omega)⟩
    simp [hik]
  · intro j
    rw [Submodule.coe_smul, get_sDomain_basis, normalizedVanishing_eq_eval_normalizedW 𝔽q hb,
      show β (i + j) = β' ⟨i + j, by omega⟩ from hb ⟨i + j, by omega⟩]
    rcases Fin.exists_fin_two.mp ⟨v ⟨i + j, by omega⟩, rfl⟩ with hv | hv <;>
      simp [hv, finTwoCast]

/-- **The coordinates of a domain point**: for `i < ℓ + R`, coordinate `j` of the point of `v`
in the basis `sDomain_basis` of `S⁽ⁱ⁾` is `v (i + j)`, read in `𝔽q`. -/
theorem repr_sDomainPoint (hb : ∀ j : Fin d, β j = β' j) (h : ℓ + R < d) {i : Fin d}
    (hi : (i : ℕ) < ℓ + R) (v : Fin (ℓ + R) → Fin 2) (j : Fin (ℓ + R - i)) :
    (sDomain_basis 𝔽q β' h i hi).repr (sDomainPoint 𝔽q hb h i v) j =
      finTwoCast 𝔽q (v ⟨i + j, by omega⟩) := by
  rw [sDomainPoint_eq_sum_basis 𝔽q hb h hi, Module.Basis.repr_sum_self]

/-- Two vectors give the same point of `S⁽ⁱ⁾` iff they agree at the positions `k ≥ i`, for
`i < ℓ + R`. -/
theorem sDomainPoint_eq_iff (hb : ∀ j : Fin d, β j = β' j) (h : ℓ + R < d) {i : Fin d}
    (hi : (i : ℕ) < ℓ + R) {v v' : Fin (ℓ + R) → Fin 2} :
    sDomainPoint 𝔽q hb h i v = sDomainPoint 𝔽q hb h i v' ↔
      ∀ k : Fin (ℓ + R), (i : ℕ) ≤ k → v k = v' k := by
  refine ⟨fun hv k hk => ?_, fun hv => Subtype.ext (domainPoint_congr β hv)⟩
  have hj := congrArg (fun x => (sDomain_basis 𝔽q β' h i hi).repr x ⟨k - i, by omega⟩) hv
  simp only [repr_sDomainPoint] at hj
  have hk' : (⟨i + (k - i), by omega⟩ : Fin (ℓ + R)) = k := Fin.ext (by simp only; omega)
  rw [hk'] at hj
  exact finTwoCast_injective 𝔽q hj

/-- **The suffix bijection** ([DP24], Corollary 4.5, `S⁽ⁱ⁾ ≅ B_{ℓ+R-i}`): for `i < ℓ + R`, the
map `u ↦ domainPoint β i (prependZeros i u)` is a bijection from the suffix vectors
`Fin (ℓ + R - i) → Fin 2` onto `S⁽ⁱ⁾`. It is injective by `sDomainPoint_eq_iff`, and both sides
have `2 ^ (ℓ + R - i)` elements. -/
theorem sDomainPoint_prependZeros_bijective (hb : ∀ j : Fin d, β j = β' j) (h : ℓ + R < d)
    {i : Fin d} (hi : (i : ℕ) < ℓ + R) :
    Function.Bijective fun u : Fin (ℓ + R - i) → Fin 2 =>
      sDomainPoint 𝔽q hb h i (prependZeros i u) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun u u' huu => funext fun j => ?_, ?_⟩
  · have := (sDomainPoint_eq_iff 𝔽q hb h hi).mp huu ⟨i + j, by omega⟩ (Nat.le_add_right _ _)
    simpa using this
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, sDomain_card 𝔽q β' h i hi, hF₂.out]

/-- **Agreement with `sDomainFinEquiv`**: CompPoly's index of the point of the suffix vector `u`
in `S⁽ⁱ⁾` is `finFunctionFinEquiv u = ∑_j u_j · 2^j`. Bit `j` of the index is coordinate `j` of
`u`, and the two orders of coordinates agree. -/
theorem sDomainFinEquiv_sDomainPoint_prependZeros [DecidableEq 𝔽q]
    (hb : ∀ j : Fin d, β j = β' j) (h : ℓ + R < d) {i : Fin d} (hi : (i : ℕ) < ℓ + R)
    (u : Fin (ℓ + R - i) → Fin 2) :
    sDomainFinEquiv 𝔽q β' h i hi (sDomainPoint 𝔽q hb h i (prependZeros i u)) =
      finFunctionFinEquiv u := by
  rw [← Equiv.eq_symm_apply]
  apply (sDomain_basis 𝔽q β' h i hi).repr.injective
  ext j
  rw [repr_sDomainPoint, prependZeros_add]
  change _ = (sDomain_basis 𝔽q β' h i hi).repr ((sDomain_basis 𝔽q β' h i hi).repr.symm
    (Finsupp.equivFunOnFinite.symm (finToBinaryCoeffs 𝔽q i (finFunctionFinEquiv u)))) j
  rw [LinearEquiv.apply_symm_apply, Finsupp.equivFunOnFinite_symm_apply_apply, finToBinaryCoeffs]
  have hbit : Nat.getBit j (finFunctionFinEquiv u) = u j := by
    rw [Nat.getBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod,
      ← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply]
  rw [hbit]
  rcases Fin.exists_fin_two.mp ⟨u j, rfl⟩ with hv | hv <;> simp [hv, finTwoCast]

/-- **The bijection at level `0`**: when `ℓ + R > 0`, `v ↦ domainPoint β 0 v` is a bijection from
`Fin (ℓ + R) → Fin 2` onto `S⁽⁰⁾`. A uniform query vector `v` therefore gives a uniform point of
`S⁽⁰⁾`. -/
theorem sDomainPoint_zero_bijective (hb : ∀ j : Fin d, β j = β' j) (h : ℓ + R < d)
    (hn : 0 < ℓ + R) : Function.Bijective (sDomainPoint 𝔽q hb h 0) := by
  have hi : ((0 : Fin d) : ℕ) < ℓ + R := by rw [Fin.val_zero]; exact hn
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun v v' hv => funext fun k => (sDomainPoint_eq_iff 𝔽q hb h hi).mp hv k (by simp), ?_⟩
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, sDomain_card 𝔽q β' h 0 hi, hF₂.out,
    Fin.val_zero, Nat.sub_zero]

/-! ### The encoding -/

omit [Fintype L] [DecidableEq L] in
/-- **The level-`i` novel basis at `Ŵᵢ(x)`** ([DP24], Lemma 4.2 and §4.3): `novelEval β i m a`
at `Ŵᵢ(x)` is `∑_k a_k · ∏_{j < m, k_j = 1} Ŵ_{i+j}(x)`. Each step of the recursion of
`novelEval` applies `q⁽ⁱ⁾`, and `q⁽ⁱ⁾(Ŵᵢ(x)) = Ŵ_{i+1}(x)` when `Wᵢ(βᵢ) ≠ 0`. -/
theorem novelEval_normalizedVanishing [CharP L 2] (β : ℕ → L) :
    ∀ (m i : ℕ), (∀ j, i ≤ j → j < i + m → subspaceVanishing β j (β j) ≠ 0) →
      ∀ (a : ℕ → L) (x : L),
        novelEval β i m a (normalizedVanishing β i x) =
          ∑ k ∈ Finset.range (2 ^ m), (∏ j ∈ Finset.range m,
            if k.testBit j then normalizedVanishing β (i + j) x else 1) * a k
  | 0, i, _, a, x => by simp [novelEval]
  | m + 1, i, hc, a, x => by
    have ih := novelEval_normalizedVanishing β m (i + 1) fun j hj hj' => hc j (by omega) (by omega)
    rw [novelEval, quotientMap_normalizedVanishing β (hc i le_rfl (by omega)), ih, ih,
      Nat.pow_succ', sum_range_two_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.prod_range_succ', Finset.prod_range_succ']
    simp only [testBit_two_mul_zero, testBit_two_mul_add_one_zero, testBit_two_mul_succ,
      testBit_two_mul_add_one_succ, Nat.add_zero, Bool.false_eq_true, ↓reduceIte]
    have hP : (∏ j ∈ Finset.range m,
        if k.testBit j then normalizedVanishing β (i + (j + 1)) x else 1) =
          ∏ j ∈ Finset.range m, if k.testBit j then normalizedVanishing β (i + 1 + j) x else 1 :=
      Finset.prod_congr rfl fun j _ => by rw [show i + (j + 1) = i + 1 + j by omega]
    rw [hP]
    ring

omit [Fintype L] [DecidableEq L] in
/-- **The level-`0` novel basis is CompPoly's**: with `β₀ = 1`, `Ŵ₀(x) = x`, and
`novelEval β 0 m a` is `AdditiveNTT.Coset.novelEval β m a`, the combination of the novel basis
`X_k = ∏_{j < m, k_j = 1} Ŵⱼ` of Lin, Chung and Han. -/
theorem novelEval_zero_eq_coset [CharP L 2] (β : ℕ → L) (hβ₀ : β 0 = 1) {m : ℕ}
    (hc : ∀ j < m, subspaceVanishing β j (β j) ≠ 0) (a : ℕ → L) (x : L) :
    novelEval β 0 m a x = Coset.novelEval β m a x := by
  have hx : normalizedVanishing β 0 x = x := by
    rw [normalizedVanishing, subspaceVanishing_zero, subspaceVanishing_zero, hβ₀, div_one]
  conv_lhs => rw [← hx]
  rw [novelEval_normalizedVanishing β m 0 (fun j _ hj => hc j (by omega)), Coset.novelEval]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Coset.novel, normalizedVanishing_eq_normalized, Nat.zero_add, smul_eq_mul]

/-- **The commitment is the legacy polynomial**: with `β₀ = 1`, `encode β t` is the evaluation of
`polynomialFromNovelCoeffsF₂`, the polynomial whose coefficients in the novel basis are the values
of `t` on the cube ([DP24], Construction 4.12, step 2). -/
theorem encode_eq_eval_polynomialFromNovelCoeffs (hb : ∀ j : Fin d, β j = β' j) (hβ₀ : β 0 = 1)
    {ℓ : ℕ} (hℓ : ℓ ≤ d) (t : Input L 1 ℓ) (x : L) :
    encode β t x =
      (polynomialFromNovelCoeffsF₂ 𝔽q β' ℓ hℓ fun ω => lagrangeCoeffs t ω : L[X]).eval x := by
  have := charP_two_of_algebra 𝔽q (L := L)
  rw [encode, novelEval_zero_eq_coset β hβ₀
    (fun j hj => subspaceVanishing_self_ne_zero 𝔽q hb (by omega))]
  exact Coset.novelEval_eq_eval_polynomialFromNovelCoeffs (𝔽q := 𝔽q) hb hℓ _ _ (fun _ => rfl) x

omit [Fintype L] [DecidableEq L] in
/-- The Lagrange coefficients of `t` are the values that the legacy code reads off `t` as an
`MvPolynomial`: `t` at the point `bitsOfIndex ω` of the cube. -/
theorem lagrangeCoeffs_eq_eval_bitsOfIndex {ℓ : ℕ} (t : Input L 1 ℓ)
    (ω : Fin (2 ^ ℓ)) :
    lagrangeCoeffs t ω = MvPolynomial.eval (bitsOfIndex ω) (CPoly.fromCMvPolynomial t.val) := by
  rw [lagrangeCoeffs, CPoly.eval_equiv]
  rfl

/-- **The commitment on `S⁽⁰⁾` is the legacy first oracle**: restricted to `S⁽⁰⁾`, `encode β t`
is `polyToOracleFunc` of `polynomialFromNovelCoeffsF₂` on the values `t(bitsOfIndex ω)`, the form
in which the legacy relations state the first oracle. -/
theorem encode_eq_polyToOracleFunc [Fact (β' 0 = 1)] [NeZero R]
    (hb : ∀ j : Fin d, β j = β' j) {ℓ : ℕ} (h : ℓ + R < d) (t : Input L 1 ℓ) :
    (fun y : sDomain 𝔽q β' h 0 => encode β t y) =
      polyToOracleFunc 𝔽q β' (h_ℓ_add_R_rate := h) (domainIdx := 0)
        (polynomialFromNovelCoeffsF₂ 𝔽q β' ℓ (by omega) fun ω =>
          MvPolynomial.eval (bitsOfIndex ω) (CPoly.fromCMvPolynomial t.val)) := by
  have hβ₀ : β 0 = 1 := by
    rw [show β 0 = β' 0 from hb 0]
    exact Fact.out
  funext y
  rw [polyToOracleFunc, encode_eq_eval_polynomialFromNovelCoeffs 𝔽q hb hβ₀ (by omega)]
  simp only [lagrangeCoeffs_eq_eval_bitsOfIndex]

/-! ### The fold -/

/-- On the coordinates from `i`, setting one level at `i` to the bit `b`, after setting `m` levels
at `i + 1` to the bits of `u`, sets `m + 1` levels at `i` to the bits of `2u + b`. -/
theorem setBlock_one_setBlock {n : ℕ} (v : Fin n → Fin 2) (i m : ℕ) (u : Fin (2 ^ m))
    (b : Fin (2 ^ 1)) (hu : 2 * (u : ℕ) + b < 2 ^ (m + 1)) (k : Fin n) (hk : i ≤ k) :
    setBlock (setBlock v (i + 1) m u) i 1 b k = setBlock v i (m + 1) ⟨2 * u + b, hu⟩ k := by
  have hb : (b : ℕ) < 2 := by simpa using b.isLt
  rcases Nat.lt_or_ge i k with hik | hik
  · rw [setBlock_two_mul v i m u b hb hu k hik]
    simp only [setBlock, show ¬(i ≤ (k : ℕ) ∧ (k : ℕ) < i + 1) by omega, ↓reduceIte]
  · have hki : (k : ℕ) - i = 0 := by omega
    simp only [setBlock, show i ≤ (k : ℕ) ∧ (k : ℕ) < i + 1 by omega,
      show i ≤ (k : ℕ) ∧ (k : ℕ) < i + (m + 1) by omega, and_self, ↓reduceIte, hki]
    obtain ⟨b, hb'⟩ := b
    simp only at hb
    interval_cases b
    · simp
    · simp

variable [NeZero R]

/-- **The legacy fiber is the fiber of coordinates**: the point `u` of the legacy
`quotientFiber` over the point of `w` in `S⁽ᵈᵉˢᵗ⁾`, `dest = i + s`, is the point of `S⁽ⁱ⁾` with the
coordinates `setBlock w i s u`, that is `(u₀, …, u_{s-1}, w_{i+s}, …)`. Both have the same
coordinates in `sDomain_basis` (`quotientFiber_repr_coeff`, `repr_sDomainPoint`). -/
theorem quotientFiber_sDomainPoint (hb : ∀ j : Fin d, β j = β' j) (h : ℓ + R < d) (i : Fin d)
    {dest : Fin d} (s : ℕ) (hd : (dest : ℕ) = i + s) (hle : (dest : ℕ) ≤ ℓ)
    (w : Fin (ℓ + R) → Fin 2) (u : Fin (2 ^ s)) :
    quotientFiber 𝔽q β' i s hd hle (sDomainPoint 𝔽q hb h dest w) u =
      sDomainPoint 𝔽q hb h i (setBlock w i s u) := by
  have hi : (i : ℕ) < ℓ + R := by have := NeZero.pos R; omega
  apply (sDomain_basis 𝔽q β' h i hi).repr.injective
  ext j
  have hx := quotientFiber_repr_coeff 𝔽q β' i s hd hle (sDomainPoint 𝔽q hb h dest w) u j
  rw [hx, repr_sDomainPoint, fiberCoeff]
  by_cases hj : (j : ℕ) < s
  · simp only [hj, ↓reduceDIte]
    simp only [setBlock, show i ≤ (i : ℕ) + j ∧ (i : ℕ) + j < i + s by omega, and_self,
      ↓reduceIte, Nat.add_sub_cancel_left, Nat.getBit_eq_testBit]
    cases (u : ℕ).testBit j <;> simp [finTwoCast]
  · simp only [hj, ↓reduceDIte]
    rw [repr_sDomainPoint]
    simp only [setBlock, show ¬((i : ℕ) ≤ i + j ∧ (i : ℕ) + j < i + s) by omega, ↓reduceIte]
    congr 2
    exact Fin.ext (by simp only; omega)

/-- **The legacy fold at a domain point** ([DP24], Definition 4.6): the legacy `fold` of `g` by
`r`, at the point of `w` in `S⁽ⁱ⁺¹⁾`, is `foldFiber` on the two points of the fiber of `w` over
one level from `i`. -/
theorem fold_sDomainPoint (hb : ∀ j : Fin d, β j = β' j) (h : ℓ + R < d) (i : Fin d)
    {mid : Fin d} (hmid : (mid : ℕ) = i + 1) (hle : (mid : ℕ) ≤ ℓ) (g : sDomain 𝔽q β' h i → L)
    (r : L) (w : Fin (ℓ + R) → Fin 2) :
    Binius.BinaryBasefold.fold 𝔽q β' i hmid hle g r (sDomainPoint 𝔽q hb h mid w) =
      foldFiber r (fiberPoint β w i 1 0) (fiberPoint β w i 1 1)
        (g (sDomainPoint 𝔽q hb h i (setBlock w i 1 0)))
        (g (sDomainPoint 𝔽q hb h i (setBlock w i 1 1))) := by
  have h₀ := quotientFiber_sDomainPoint 𝔽q hb h i 1 hmid hle w 0
  have h₁ := quotientFiber_sDomainPoint 𝔽q hb h i 1 hmid hle w 1
  simp only [Binius.BinaryBasefold.fold, h₀, h₁, coe_sDomainPoint, fiberPoint, foldFiber]
  ring

/-- **The iterated fold is the legacy `iteratedFold`** ([DP24], Definition 4.8). Let `g` be a
function on `S⁽ⁱ⁾`. The new `iteratedFold` of the values of `g` on the fiber of `v` over `m` levels
from `i` is the legacy `iteratedFold` of `g` by the same challenges, at the point of `v` in
`S⁽ⁱ⁺ᵐ⁾`. The proof is by induction on `m`, through `iteratedFold_first` and
`fold_sDomainPoint`. -/
theorem iteratedFold_sDomainPoint (hb : ∀ j : Fin d, β j = β' j) (h : ℓ + R < d)
    (v : Fin (ℓ + R) → Fin 2) :
    ∀ (m : ℕ) (i dest : Fin d) (hd : (dest : ℕ) = i + m) (hle : (dest : ℕ) ≤ ℓ)
      (g : sDomain 𝔽q β' h i → L) (r : Fin m → L),
      iteratedFold β v i r (fun u => g (sDomainPoint 𝔽q hb h i (setBlock v i m u))) =
        Binius.BinaryBasefold.iteratedFold 𝔽q β' i m hd hle g r (sDomainPoint 𝔽q hb h dest v)
  | 0, i, dest, hd, hle, g, r => by
    obtain rfl : dest = i := Fin.ext hd
    rw [Binius.BinaryBasefold.iteratedFold_zero_steps 𝔽q β' dest hd hle g r]
    simp only [iteratedFold, setBlock_zero, cast_eq]
  | m + 1, i, dest, hd, hle, g, r => by
    have hmid : (i : ℕ) + 1 < d := by omega
    rw [Binius.BinaryBasefold.iteratedFold_first 𝔽q β' i (midIdx := ⟨i + 1, hmid⟩) m rfl hd hle]
    refine Eq.trans ?_ (iteratedFold_sDomainPoint hb h v m ⟨i + 1, hmid⟩ dest
      (by simp only; omega) hle _ _)
    simp only [iteratedFold]
    congr 1
    funext u
    rw [fold_sDomainPoint 𝔽q hb h i rfl (by simp only; omega) g (r 0)]
    have hu₀ : 2 * (u : ℕ) + 0 < 2 ^ (m + 1) := by have := u.isLt; rw [Nat.pow_succ]; omega
    have hu₁ : 2 * (u : ℕ) + 1 < 2 ^ (m + 1) := by have := u.isLt; rw [Nat.pow_succ]; omega
    have e₀ := domainPoint_congr β
      (setBlock_one_setBlock v i m u 0 hu₀)
    have e₁ := domainPoint_congr β
      (setBlock_one_setBlock v i m u 1 hu₁)
    simp only [fiberPoint]
    rw [e₀, e₁, show sDomainPoint 𝔽q hb h i (setBlock (setBlock v (i + 1) m u) i 1 0) =
      sDomainPoint 𝔽q hb h i (setBlock v i (m + 1) ⟨_, hu₀⟩) from Subtype.ext e₀,
      show sDomainPoint 𝔽q hb h i (setBlock (setBlock v (i + 1) m u) i 1 1) =
      sDomainPoint 𝔽q hb h i (setBlock v i (m + 1) ⟨_, hu₁⟩) from Subtype.ext e₁]
    rfl

/-! ### The query phase -/

section QueryPhase

variable {ϑ k : ℕ}

omit [NeZero R] in
/-- The block `b` ends at `ϑ · b + ϑ ≤ ϑ · (k + 1)`. -/
theorem mul_add_le_mul_succ (b : Fin (k + 1)) : ϑ * (b : ℕ) + ϑ ≤ ϑ * (k + 1) := by
  rw [← Nat.mul_add_one]
  exact Nat.mul_le_mul_left ϑ b.isLt

/-- **The value folded from word `b` is the legacy iterated fold**: `blockFold` of the words `w`
is the legacy `iteratedFold` of `w b`, restricted to `S⁽ᶿᵇ⁾`, by the challenges of block `b`, at the
point of `v` in `S⁽ᶿᵇ⁺ᶿ⁾`. -/
theorem blockFold_eq_iteratedFold (hb : ∀ j : Fin d, β j = β' j) (h : ϑ * (k + 1) + R < d)
    (w : Fin (k + 1) → L → L) (r' : Fin (ϑ * (k + 1)) → L) (v : Fin (ϑ * (k + 1) + R) → Fin 2)
    (b : Fin (k + 1)) (i dest : Fin d) (hi : (i : ℕ) = ϑ * b) (hd : (dest : ℕ) = i + ϑ)
    (hle : (dest : ℕ) ≤ ϑ * (k + 1)) :
    blockFold β w r' v b =
      Binius.BinaryBasefold.iteratedFold 𝔽q β' i ϑ hd hle (fun x => w b x) (blockChallenges r' b)
        (sDomainPoint 𝔽q hb h dest v) := by
  obtain ⟨i, hi'⟩ := i
  simp only at hi
  subst hi
  exact iteratedFold_sDomainPoint 𝔽q hb h v ϑ _ dest hd hle (fun x => w b x) _

omit [Fintype L] [NeZero R] in
/-- **The checks of the query phase** ([DP24], Construction 4.12, query step 4): they all pass
iff the value folded from each word `b < k` is word `b + 1` at the point of `v` in `S⁽ᶿ⁽ᵇ⁺¹⁾⁾`,
and the value folded from the last word is `c`. -/
theorem all_queryChecks_iff (w : Fin (k + 1) → L → L) (r' : Fin (ϑ * (k + 1)) → L) (c : L)
    (v : Fin (ϑ * (k + 1) + R) → Fin 2) :
    (queryChecks β w r' c v).all VerifierCheck.holds = true ↔
      (∀ b : Fin k, blockFold β w r' v b.castSucc = w b.succ (domainPoint β (ϑ * (b + 1)) v)) ∧
        blockFold β w r' v (Fin.last k) = c := by
  have hpos : ∀ b : Fin k, fiberPoint β v (ϑ * ((b : ℕ) + 1)) ϑ (blockPos v (ϑ * ((b : ℕ) + 1))) =
      domainPoint β (ϑ * ((b : ℕ) + 1)) v := fun b => by
    refine fiberPoint_blockPos β ?_ v
    have := mul_add_le_mul_succ (ϑ := ϑ) b.succ
    simp only [Fin.val_succ] at this
    omega
  simp only [queryChecks, List.all_append, List.all_map, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Function.comp_apply, beq_iff_eq, hpos]

/-- A property of the value folded from word `b` holds iff it holds for the legacy iterated fold
from level `ϑ · b`. -/
theorem blockFold_iff_iteratedFold (hb : ∀ j : Fin d, β j = β' j) (h : ϑ * (k + 1) + R < d)
    (w : Fin (k + 1) → L → L) (r' : Fin (ϑ * (k + 1)) → L) (v : Fin (ϑ * (k + 1) + R) → Fin 2)
    (b : Fin (k + 1)) (P : ℕ → L → Prop) :
    P (ϑ * b + ϑ) (blockFold β w r' v b) ↔
      ∀ (i dest : Fin d), (i : ℕ) = ϑ * b → ∀ (hd : (dest : ℕ) = i + ϑ)
        (hle : (dest : ℕ) ≤ ϑ * (k + 1)),
        P dest (Binius.BinaryBasefold.iteratedFold 𝔽q β' i ϑ hd hle (fun x => w b x)
          (blockChallenges r' b) (sDomainPoint 𝔽q hb h dest v)) := by
  have hle := mul_add_le_mul_succ (ϑ := ϑ) b
  refine ⟨fun H i dest hi hd hle' => ?_, fun H => ?_⟩
  · rw [← blockFold_eq_iteratedFold 𝔽q hb h w r' v b i dest hi hd hle',
      show (dest : ℕ) = ϑ * b + ϑ by omega]
    exact H
  · have := H ⟨ϑ * b, by omega⟩ ⟨ϑ * b + ϑ, by omega⟩ rfl rfl hle
    rwa [← blockFold_eq_iteratedFold] at this

/-- **The checks of the query phase, through the legacy iterated fold**: they all pass iff, for
each block `b < k`, the legacy iterated fold of word `b` on the fiber of `v` equals word `b + 1` at
the point of `v` in `S⁽ᵈᵉˢᵗ⁾`, and the legacy iterated fold of the last word equals `c`. -/
theorem all_queryChecks_iff_iteratedFold (hb : ∀ j : Fin d, β j = β' j)
    (h : ϑ * (k + 1) + R < d) (w : Fin (k + 1) → L → L) (r' : Fin (ϑ * (k + 1)) → L) (c : L)
    (v : Fin (ϑ * (k + 1) + R) → Fin 2) :
    (queryChecks β w r' c v).all VerifierCheck.holds = true ↔
      (∀ (b : Fin k) (i dest : Fin d), (i : ℕ) = ϑ * b → ∀ (hd : (dest : ℕ) = i + ϑ)
          (hle : (dest : ℕ) ≤ ϑ * (k + 1)),
          Binius.BinaryBasefold.iteratedFold 𝔽q β' i ϑ hd hle (fun x => w b.castSucc x)
              (blockChallenges r' b.castSucc) (sDomainPoint 𝔽q hb h dest v) =
            w b.succ (sDomainPoint 𝔽q hb h dest v)) ∧
        ∀ (i dest : Fin d), (i : ℕ) = ϑ * k → ∀ (hd : (dest : ℕ) = i + ϑ)
          (hle : (dest : ℕ) ≤ ϑ * (k + 1)),
          Binius.BinaryBasefold.iteratedFold 𝔽q β' i ϑ hd hle (fun x => w (Fin.last k) x)
            (blockChallenges r' (Fin.last k)) (sDomainPoint 𝔽q hb h dest v) = c := by
  rw [all_queryChecks_iff]
  refine and_congr (forall_congr' fun b => ?_) ?_
  · rw [show ϑ * ((b : ℕ) + 1) = ϑ * (b.castSucc : ℕ) + ϑ by
      rw [Fin.val_castSucc, Nat.mul_add_one]]
    exact blockFold_iff_iteratedFold 𝔽q hb h w r' v b.castSucc
      (fun n y => y = w b.succ (domainPoint β n v))
  · exact blockFold_iff_iteratedFold 𝔽q hb h w r' v (Fin.last k) (fun _ y => y = c)

end QueryPhase

end Binius.BinaryBasefold.Choreo
