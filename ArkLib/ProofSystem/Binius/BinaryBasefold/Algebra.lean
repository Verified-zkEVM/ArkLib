/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Basic

/-!
# The algebra of Binary Basefold, computably

This file gives the computable algebra behind Binary Basefold ([DP24], Section 4): the subspace
vanishing polynomials and the novel polynomial basis of Lin, Chung and Han, the FRI domains
`S⁽ⁱ⁾` and the maps `q⁽ⁱ⁾` of Definition 4.1, the fold of Definitions 4.6 and 4.8, the honest
prover's words, and the honest prover's Sum-check messages. `ArkLib.ProofSystem.Binius.
BinaryBasefold.Protocol` states the protocol with them. Numbered references are to the
May 2026 revision of [DP24] (ePrint 2024/504).

Fix a field `L` and a sequence `β : ℕ → L`. The paper takes `L` binary and `(β₀, …, β_{r-1})` an
`F₂`-basis of `L` with `β₀ = 1`. The definitions here make sense for every `β`. The paper's
assumptions are hypotheses of the theorems that need them
(`ArkLib.ProofSystem.Binius.BinaryBasefold.Domain`).

* `Uᵢ = ⟨β₀, …, β_{i-1}⟩`, `Wᵢ(X) = ∏_{u ∈ Uᵢ} (X - u)`, `Ŵᵢ(X) = Wᵢ(X) / Wᵢ(βᵢ)` (§2.3).
* `q⁽ⁱ⁾(X) = (Wᵢ(βᵢ)² / W_{i+1}(β_{i+1})) · X · (X + 1)` (Definition 4.1).
* `S⁽ⁱ⁾ = Ŵᵢ(⟨β₀, …, β_{ℓ+R-1}⟩)`, with the basis `Ŵᵢ(βᵢ), …, Ŵᵢ(β_{ℓ+R-1})`. The point of `S⁽ⁱ⁾`
  with coordinates `(vᵢ, …, v_{ℓ+R-1})` is `∑_{k ≥ i} v_k · Ŵᵢ(β_k)` (Corollary 4.5).
* `fold(f⁽ⁱ⁾, r)(y) = [1 - r, r] · [[x₁, -x₀], [-1, 1]] · [f⁽ⁱ⁾(x₀), f⁽ⁱ⁾(x₁)]` on the fiber
  `(x₀, x₁)` of `q⁽ⁱ⁾` over `y` (Definition 4.6), and its iterate (Definition 4.8).
* The `i`-th order novel basis `X⁽ⁱ⁾_j` and the identity
  `P⁽ⁱ⁾(X) = P₀⁽ⁱ⁺¹⁾(q⁽ⁱ⁾(X)) + X · P₁⁽ⁱ⁺¹⁾(q⁽ⁱ⁾(X))` (equation (38)), by which the prover evaluates
  a polynomial given by its coefficients in that basis.
* Lemma 4.14: folding `f⁽ⁱ⁾` by `r` folds the coefficients,
  `a⁽ⁱ⁺¹⁾_j = (1 - r) a_{2j} + r a_{2j+1}`.
* The Sum-check rounds of Construction 4.12 on `h(X) = eq̃(r, X) · t(X)`. The prover keeps the
  values of `eq̃(r, ·)` and of `t` on the cube, folds both tables with each challenge by the same
  rule as the coefficients, and reads the round polynomial off the folded tables.

## Main definitions

* `subspaceVanishing β i x`, `normalizedVanishing β i x`: `Wᵢ(x)` and `Ŵᵢ(x)`.
* `quotientMap β i x`: `q⁽ⁱ⁾(x)`.
* `domainPoint β i v`: the point of `S⁽ⁱ⁾` with the coordinates `v`, read from position `i` on.
* `setBlock v i m u`, `fiberPoint β v i m u`: for `u : Fin (2 ^ m)`, the coordinates
  `(u₀, …, u_{m-1}, v_{i+m}, …)` and the point of `S⁽ⁱ⁾` with them.
* `blockIndex v i m`, `blockPos v i`: the position of `v` in its own fiber over `m` levels, as a
  number and as an element of `Fin (2 ^ m)`.
* `foldFiber r x₀ x₁ f₀ f₁`: the fold of Definition 4.6 on one fiber.
* `iteratedFoldFiber β v i r vals`: the fold of Definition 4.8 by the `m` challenges `r : Fin m → L`
  on the fiber of `v` over `m` levels, with the values `vals : Fin (2 ^ m) → L`.
* `novelEval β i m a x`: the value at `x` of `∑_{j < 2^m} a_j · X⁽ⁱ⁾_j(x)`.
* `foldStep r a`, `foldCoeffs m r a`: one fold and `m` folds of a coefficient sequence, by
  Lemma 4.14.
* `lagrangeCoeffs t`: the values `t(w)` of a multilinear `t` on the cube.
* `encode β t`: the commitment `f(x) = P(x)` with `P(X) = ∑_{w ∈ B_ℓ} t(w) · X_{{w}}(X)`
  (Construction 4.12, step 2).
* `honestWord β t r'`: the honest prover's word `f⁽ⁱ⁾` after the challenges `r'₀, …, r'_{i-1}`.
* `eqTable r`, `eqTilde r r'`: the values of `eq̃(r, ·)` on the cube, and `eq̃(r, r')`.
* `quadratic c₀ c₁ c₂`: the round message `c₀ + c₁ X + c₂ X²`.
* `tableInnerProduct ℓ A t`, `tableHonestMessage A t r'`, `tableHonestClaim A t r'`: the
  product-sum claim, honest round polynomial, and honest claim for a general multiplier table
  `A : ℕ → L` (specializing to `honestMessage` and `honestClaim` at `A = eqTable r`).
* `tableMessage m A T`, `honestMessage r t r'`: the round polynomial of a product of two tables,
  and the honest prover's round polynomial `hᵢ`.
* `honestClaim r t r'`: the honest claim `sᵢ` after the challenges `r'`.

## Main statements

* `evaluate_tableMessage`, `evaluate_tableMessage_zero_add_one`: the round polynomial of two
  tables at `x` is the sum of the products of the tables folded by `x`, and its values at `0` and
  `1` sum to the sum of the products of the tables.
* `foldCoeffs_snoc`: folding by one more challenge is one more `foldStep`.
* `foldCoeffs_eqTable`: the tables of `eq̃(r, ·)` folded by `r'` start with `eq̃(r, r')`.
* `foldCoeffs_lagrangeCoeffs`: the values of `t` on the cube, folded by `r`, start with `t(r)`.
* `honestClaim_zero`, `evaluate_honestMessage_zero_add_one`, `evaluate_honestMessage`,
  `honestClaim_last`: the honest claim starts at `t(r)`, each honest round polynomial sums to the
  claim on `{0, 1}` and gives the next claim at the challenge, and after all `ℓ` rounds the claim
  is `eq̃(r, r') · t(r')`.

## Implementation notes

* **Representation.** A multilinear polynomial `t` is `Sumcheck.Input L 1 ℓ`, the
  CompPoly polynomial with degree at most `1` in each variable. Words are functions `L → L`,
  defined on all of `L`: the analysis restricts them to `S⁽ⁱ⁾`.
* **Coordinates.** A point of `B_{ℓ+R}` is a vector `v : Fin n → Fin 2`, with `n = ℓ + R`. A domain
  point at level `i` reads only the positions `k ≥ i` of `v`. The positions are selected by offset,
  so no type such as `Fin (ℓ + R - i)` appears.
* **Fibers.** The fiber of a point over `m` levels has `2 ^ m` points, indexed by `u : Fin (2 ^ m)`
  with the bits `u₀, …, u_{m-1}` of `u` as the coordinates `i, …, i + m - 1`. Fiber values are
  functions `Fin (2 ^ m) → L`. The bound proofs sit next to the operations that need them: the
  pairing of `2u` and `2u + 1` in `iteratedFoldFiber`, and `blockIndex_lt` for `blockPos`.
* **Sequences.** Coefficient vectors and tables are functions `ℕ → L` read below `2 ^ m`
  (`novelEval`, `foldCoeffs`). This keeps the prover's recursions free of index proofs. Bit `k` of
  an index is variable `k`, and every fold acts on variable `0`, the lowest bit.
* **The honest prover folds coefficients.** The prover's word `f⁽ⁱ⁺¹⁾` is `fold(f⁽ⁱ⁾, r'ᵢ)` in the
  paper. Here the prover keeps the multilinear `t`, folds its coefficients by Lemma 4.14 and
  evaluates the result in the `(i+1)`-th order novel basis. On `S⁽ⁱ⁺¹⁾` the two agree
  (`iteratedFoldFiber_novelEval`). Off the domain the folded word of the paper is not defined: a
  word defined pointwise by `fold` would need the fiber `q⁽ⁱ⁾⁻¹({y})` of an arbitrary `y : L`, a
  root computation.
* **The honest round polynomials.** The round polynomial `hᵢ(X) = ∑_w h(r'₀, …, r'_{i-1}, X, w)`
  of `h = eq̃(r, ·) · t` is computed from the tables of `eq̃(r, ·)` and of `t` folded by the
  challenges so far. Each folded table is affine in the next variable. Hence `hᵢ` is the sum of
  the products of two lines, a polynomial of degree at most `2`. The message is this polynomial in
  CompPoly's coefficient form, the message type `Sumcheck.Impl.Representation.Message L 2` of
  Sum-check. The Lagrange coefficients `lagrangeCoeffs t` are also the coefficients of the
  committed word in the novel basis. One fold of the table therefore serves both the round
  polynomials and the words.
* **Subspace polynomials.** `subspaceVanishing` and `normalizedVanishing` are CompPoly's
  `AdditiveNTT.Coset.vanishing` and `AdditiveNTT.Coset.normalized`, written with a cheaper
  enumeration of `Uᵢ`. Both run over the `2 ^ i` points `m < 2 ^ i` of `Uᵢ` in the same order.
  `spanPoint β i m` sums over the `i` bits `j < i` of `m`, and `AdditiveNTT.Coset.point β m` sums
  over the `m` bits `j < m`. One evaluation of `Wᵢ` therefore spends about `i · 2 ^ i` steps on
  the points here, against about `4 ^ i / 2` with CompPoly's points (at `i = 8`, about 2,000
  against 33,000). The definitions here are kept for that reason.
  `ArkLib.ProofSystem.Binius.BinaryBasefold.Domain` proves that the two agree
  (`subspaceVanishing_eq_vanishing`) and takes the recursion and additivity of `Wᵢ` from CompPoly
  through that equation.
* **Costs.** The code is a specification for small instances, not an efficient implementation.
  The definitions recompute `Wᵢ(βᵢ)`, the coefficients and the tables at each use. The verifier is
  affected too. `domainPoint` evaluates `Ŵᵢ` as a product of `2 ^ i` factors, and a single query
  point at level `i` therefore costs field work exponential in `i`. The verifier of [DP24] spends
  `O(2 ^ ϑ · ℓ / ϑ)` field operations per query repetition, `O(ℓ)` for fixed `ϑ` (§4.4). An
  implementation would tabulate these
  values, update the tables in place, use the additive NTT of CompPoly for the prover, and evaluate
  the subspace polynomials by the cached recurrence `W_{k+1}(x) = W_k(x) · (W_k(x) + W_k(β_k))` of
  `CompPoly.Fields.Binary.AdditiveNTT.Executable` (`subspacePolynomialConstantsArray`,
  `evalWAtCachedConstants`), which takes `i` multiplications per point once the constants
  `W_k(β_k)` are cached.

## References

* [Diamond, B. E. and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary Towers*][DP24]
-/

@[expose] public section

namespace Binius.BinaryBasefold

open CPoly CompPoly
open Sumcheck (Input)
open Sumcheck.Impl.Representation (Message evaluate)

variable {L : Type}

/-! ### Subspace polynomials and the maps `q⁽ⁱ⁾` -/

section Field

variable [Field L] (β : ℕ → L)

/-- **The `m`-th element of `Uᵢ = ⟨β₀, …, β_{i-1}⟩`**: `∑_{j < i} m_j · β_j`, where `m_j` is bit `j`
of `m`. As `m` runs over `0, …, 2 ^ i - 1`, it runs over `Uᵢ` ([DP24], §2.3). -/
def spanPoint (i m : ℕ) : L :=
  ∑ j ∈ Finset.range i, if m.testBit j then β j else 0

/-- **The subspace vanishing polynomial** `Wᵢ(X) = ∏_{u ∈ Uᵢ} (X - u)` at `x`, for
`Uᵢ = ⟨β₀, …, β_{i-1}⟩` ([DP24], §2.3). -/
def subspaceVanishing (i : ℕ) (x : L) : L :=
  ∏ m ∈ Finset.range (2 ^ i), (x - spanPoint β i m)

/-- **The normalized subspace vanishing polynomial** `Ŵᵢ(X) = Wᵢ(X) / Wᵢ(βᵢ)` at `x` ([DP24],
§2.3). It takes the value `1` at `βᵢ` when `βᵢ ∉ Uᵢ`. -/
def normalizedVanishing (i : ℕ) (x : L) : L :=
  subspaceVanishing β i x / subspaceVanishing β i (β i)

/-- **The map `q⁽ⁱ⁾`** of [DP24], Definition 4.1:
`q⁽ⁱ⁾(X) = (Wᵢ(βᵢ)² / W_{i+1}(β_{i+1})) · X · (X + 1)`. By Lemma 4.2, `q⁽ⁱ⁾ ∘ Ŵᵢ = Ŵ_{i+1}`.
Hence `q⁽ⁱ⁾` maps `S⁽ⁱ⁾` onto `S⁽ⁱ⁺¹⁾` and, in coordinates, drops the coordinate `i`. -/
def quotientMap (i : ℕ) (x : L) : L :=
  subspaceVanishing β i (β i) ^ 2 / subspaceVanishing β (i + 1) (β (i + 1)) * x * (x + 1)

/-! ### Domain points -/

/-- **The point of `S⁽ⁱ⁾` with the coordinates `(vᵢ, …, v_{n-1})`**: `∑_{i ≤ k < n} v_k · Ŵᵢ(β_k)`,
in the basis `Ŵᵢ(βᵢ), …, Ŵᵢ(β_{n-1})` of `S⁽ⁱ⁾ = Ŵᵢ(⟨β₀, …, β_{n-1}⟩)` ([DP24], Definition 4.1 and
Corollary 4.5), with `n = ℓ + R`. The paper identifies `S⁽ⁱ⁾ ≅ B_{ℓ+R-i}` by this map. The
coordinates `v₀, …, v_{i-1}` are not read. -/
def domainPoint (i : ℕ) {n : ℕ} (v : Fin n → Fin 2) : L :=
  ∑ k : Fin n, if i ≤ (k : ℕ) ∧ v k = 1 then normalizedVanishing β i (β k) else 0

/-- **The coordinates `(u₀, …, u_{m-1}, v_{i+m}, …, v_{n-1})`**: `v` with the coordinates
`i, …, i + m - 1` replaced by the bits `u₀, …, u_{m-1}` of `u`. Only the coordinates below `n`
change: a bit of `u` at a position `i + j ≥ n` is dropped. When `i + m ≤ n`, the `2 ^ m` values of
`u` give `2 ^ m` distinct coordinate vectors, the points of the fiber over `(v_{i+m}, …, v_{n-1})`
in [DP24], Construction 4.12, query step 4. The protocol calls it with `n = ℓ + R` and
`i + m ≤ ℓ`. -/
def setBlock {n : ℕ} (v : Fin n → Fin 2) (i m : ℕ) (u : Fin (2 ^ m)) : Fin n → Fin 2 :=
  fun k => if i ≤ (k : ℕ) ∧ (k : ℕ) < i + m then (if (u : ℕ).testBit (k - i) then 1 else 0)
    else v k

/-- **The point `u` of the fiber of `v` over `m` levels from level `i`**: the point of `S⁽ⁱ⁾` with
the coordinates `(u₀, …, u_{m-1}, v_{i+m}, …)`. When `i + m ≤ n` and `β` satisfies the basis
assumptions, as `u` runs over `Fin (2 ^ m)` it runs over `(q⁽ⁱ⁺ᵐ⁻¹⁾ ∘ ⋯ ∘ q⁽ⁱ⁾)⁻¹({y})`, where
`y ∈ S⁽ⁱ⁺ᵐ⁾` has the coordinates `(v_{i+m}, …)` ([DP24], Corollary 4.4 for the composition, and
Construction 4.12 and the text after it). The partial application `fiberPoint β v i m` is the
fiber, a function `Fin (2 ^ m) → L`. -/
def fiberPoint {n : ℕ} (v : Fin n → Fin 2) (i m : ℕ) (u : Fin (2 ^ m)) : L :=
  domainPoint β i (setBlock v i m u)

/-- **The block of `v` from position `i`, as a number**: `∑_{j < m} v_{i+j} · 2^j`, the index of
the point `(vᵢ, …, v_{n-1})` in its own fiber over `m` levels. `blockPos` is the same number as an
element of `Fin (2 ^ m)`. -/
def blockIndex {n : ℕ} (v : Fin n → Fin 2) (i m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, if h : i + j < n then (v ⟨i + j, h⟩ : ℕ) * 2 ^ j else 0

/-- The block of `m` bits is below `2 ^ m`. -/
theorem blockIndex_lt {n : ℕ} (v : Fin n → Fin 2) (i m : ℕ) : blockIndex v i m < 2 ^ m := by
  induction m with
  | zero => simp [blockIndex]
  | succ m ih =>
    simp only [blockIndex] at ih ⊢
    rw [Finset.sum_range_succ, Nat.pow_succ]
    have hm : (if h : i + m < n then (v ⟨i + m, h⟩ : ℕ) * 2 ^ m else 0) ≤ 2 ^ m := by
      split
      · have := (v ⟨i + m, ‹_›⟩).isLt
        have := Nat.mul_le_mul_right (2 ^ m) (show (v ⟨i + m, ‹_›⟩ : ℕ) ≤ 1 by omega)
        omega
      · exact Nat.zero_le _
    omega

/-- **The position of `v` in its own fiber over `m` levels from level `i`**: `blockIndex v i m`
as an element of `Fin (2 ^ m)`. In [DP24], Construction 4.12, query step 4, line 5, the verifier
reads `f⁽ⁱ⁾(vᵢ, …, v_{ℓ+R-1})` from the values on the fiber of `v` at this position:
`fiberPoint β v i m (blockPos v i)` is `domainPoint β i v` when `i + m ≤ n`
(`fiberPoint_blockPos`). -/
def blockPos {n : ℕ} (v : Fin n → Fin 2) (i : ℕ) {m : ℕ} : Fin (2 ^ m) :=
  ⟨blockIndex v i m, blockIndex_lt v i m⟩

/-! ### Folding -/

/-- **The fold of [DP24], Definition 4.6, on one fiber**:
`fold(f⁽ⁱ⁾, r)(y) = [1 - r, r] · [[x₁, -x₀], [-1, 1]] · [f⁽ⁱ⁾(x₀), f⁽ⁱ⁾(x₁)]`, where `(x₀, x₁)` is
the fiber of `q⁽ⁱ⁾` over `y` and `f₀ = f⁽ⁱ⁾(x₀)`, `f₁ = f⁽ⁱ⁾(x₁)`. -/
def foldFiber (r x₀ x₁ f₀ f₁ : L) : L :=
  (1 - r) * (x₁ * f₀ - x₀ * f₁) + r * (f₁ - f₀)

/-- **The iterated fold of [DP24], Definition 4.8**,
`fold(f⁽ⁱ⁾, r₀, …, r_{m-1}) = fold(⋯ fold(f⁽ⁱ⁾, r₀) ⋯, r_{m-1})`, at the point
`y ∈ S⁽ⁱ⁺ᵐ⁾` with the coordinates `(v_{i+m}, …)`. The argument `vals u` is `f⁽ⁱ⁾` at the fiber
point `fiberPoint β v i m u`, and `r j` is the challenge of level `i + j`. The first fold, by `r 0`,
pairs the fiber points `2u` and `2u + 1`, which differ in the coordinate `i`. It leaves the values
of `fold(f⁽ⁱ⁾, r 0)` on the fiber over `m - 1` levels from level `i + 1`, which the recursion folds
by the remaining challenges `Fin.tail r`. -/
def iteratedFoldFiber {n : ℕ} (v : Fin n → Fin 2) (i : ℕ) : {m : ℕ} → (r : Fin m → L) →
    (vals : Fin (2 ^ m) → L) → L
  | 0, _, vals => vals 0
  | m + 1, r, vals =>
    -- the fiber points `2u` and `2u + 1` over `m + 1` levels, the two preimages under `q⁽ⁱ⁾` of
    -- the point `u` of the fiber over `m` levels from level `i + 1`
    let x₀ : Fin (2 ^ m) → Fin (2 ^ (m + 1)) := fun u =>
      ⟨2 * u, by have := u.isLt; rw [Nat.pow_succ]; omega⟩
    let x₁ : Fin (2 ^ m) → Fin (2 ^ (m + 1)) := fun u =>
      ⟨2 * u + 1, by have := u.isLt; rw [Nat.pow_succ]; omega⟩
    iteratedFoldFiber v (i + 1) (Fin.tail r) fun u =>
      foldFiber (r 0) (fiberPoint β v i (m + 1) (x₀ u)) (fiberPoint β v i (m + 1) (x₁ u))
        (vals (x₀ u)) (vals (x₁ u))

/-! ### The novel basis and the honest words -/

/-- **A polynomial in the `i`-th order novel basis**: the value at `x` of
`P⁽ⁱ⁾(X) = ∑_{j < 2^m} a_j · X⁽ⁱ⁾_j(X)`, where `X⁽ⁱ⁾_j = ∏_k (Ŵ⁽ⁱ⁾_k)^{j_k}` and
`Ŵ⁽ⁱ⁾_k = q⁽ⁱ⁺ᵏ⁻¹⁾ ∘ ⋯ ∘ q⁽ⁱ⁾` ([DP24], §4.3, before Lemma 4.14). It computes by equation (38),
`P⁽ⁱ⁾(X) = P₀⁽ⁱ⁺¹⁾(q⁽ⁱ⁾(X)) + X · P₁⁽ⁱ⁺¹⁾(q⁽ⁱ⁾(X))`, where `P₀⁽ⁱ⁺¹⁾` and `P₁⁽ⁱ⁺¹⁾` have the
even and the odd coefficients of `P⁽ⁱ⁾`. At level `0` the basis is the novel basis
`X_j = ∏_k Ŵ_k^{j_k}` of Lin, Chung and Han, by Lemma 4.2. -/
def novelEval (i : ℕ) : (m : ℕ) → (a : ℕ → L) → L → L
  | 0, a, _ => a 0
  | m + 1, a, x =>
    novelEval (i + 1) m (fun j => a (2 * j)) (quotientMap β i x) +
      x * novelEval (i + 1) m (fun j => a (2 * j + 1)) (quotientMap β i x)

/-- **One fold of a coefficient sequence**, by [DP24], Lemma 4.14: folding by `r` maps the
coefficients `a` to `a'_j = (1 - r) · a_{2j} + r · a_{2j+1}`. Read as a table of values on the
cube, indexed by bits, it fixes the variable of the lowest bit to `r` in the multilinear
interpolation of the table (`foldStep_lagrangeCoeffs`). -/
def foldStep (r : L) (a : ℕ → L) : ℕ → L :=
  fun j => (1 - r) * a (2 * j) + r * a (2 * j + 1)

/-- **The coefficients after `m` folds**, by [DP24], Lemma 4.14: `foldStep` by `r'₀`, then by
`r'₁`, and so on, up to `r'_{m-1}`. -/
def foldCoeffs : (m : ℕ) → (r' : Fin m → L) → (a : ℕ → L) → ℕ → L
  | 0, _, a => a
  | m + 1, r', a => foldCoeffs m (Fin.tail r') (foldStep (r' 0) a)

variable [DecidableEq L] {ℓ : ℕ}

/-- **The Lagrange coefficients of `t`**: `j ↦ t(j₀, …, j_{ℓ-1})`, the value of `t` at the point of
the cube `B_ℓ` with the bits of `j`. Construction 4.12 reads them as the coefficients of `P` in
the novel basis. -/
def lagrangeCoeffs (t : Input L 1 ℓ) (j : ℕ) : L :=
  t.val.eval fun k => if j.testBit k then 1 else 0

/-- **The commitment of `t`** ([DP24], Construction 4.12, step 2): `f(x) = P(x)`, where
`P(X) = ∑_{w ∈ B_ℓ} t(w) · X_{{w}}(X)` has the Lagrange coefficients of `t` as its coefficients in
the novel basis. The paper computes `f` on `S⁽⁰⁾` by the additive NTT (Algorithm 2). Here `f` is
the evaluation of `P` at every point of `L`. -/
def encode (t : Input L 1 ℓ) : L → L :=
  novelEval β 0 ℓ (lagrangeCoeffs t)

/-- **The honest prover's word `f⁽ⁱ⁾`** after the challenges `r' = (r'₀, …, r'_{i-1})`: the
evaluation of `P⁽ⁱ⁾(X) = ∑_j a⁽ⁱ⁾_j · X⁽ⁱ⁾_j(X)`, where `a⁽ⁱ⁾` are the Lagrange coefficients of `t`
folded by `r'` (Lemma 4.14). On `S⁽ⁱ⁾` this is `fold(f⁽⁰⁾, r'₀, …, r'_{i-1})` of [DP24],
Construction 4.12, line 4. With no challenges it is `encode β t`. -/
def honestWord (t : Input L 1 ℓ) {i : ℕ} (r' : Fin i → L) : L → L :=
  novelEval β i (ℓ - i) (foldCoeffs i r' (lagrangeCoeffs t))

end Field

/-! ### The Sum-check rounds -/

section Sumcheck

variable [Field L]

/-- **The equality polynomial on the cube**: `j ↦ eq̃(r, (j₀, …, j_{n-1}))`, where `j_k` is bit `k`
of `j` and `eq̃(r, w) = ∏_k (r_k · w_k + (1 - r_k) · (1 - w_k))` ([DP24], §2.1). The factor of
variable `k` is `r_k` if bit `k` of `j` is set, and `1 - r_k` otherwise. -/
def eqTable {n : ℕ} (r : Fin n → L) (j : ℕ) : L :=
  ∏ k : Fin n, if j.testBit k then r k else 1 - r k

/-- **The value** `eq̃(r, r') = ∏_i (rᵢ · r'ᵢ + (1 - rᵢ) · (1 - r'ᵢ))` ([DP24], §2.1), which the
verifier computes in Construction 4.12, step 3. -/
def eqTilde {n : ℕ} (r r' : Fin n → L) : L :=
  ∏ i, (r i * r' i + (1 - r i) * (1 - r' i))

variable [DecidableEq L]

/-- **The quadratic round message** `c₀ + c₁ X + c₂ X²`, in CompPoly's coefficient form, with its
degree bound. -/
def quadratic (c₀ c₁ c₂ : L) : Message L 2 :=
  ⟨CPolynomial.C c₀ + CPolynomial.X * (CPolynomial.C c₁ + CPolynomial.X * CPolynomial.C c₂), by
    rw [CPolynomial.degree_toPoly, CPolynomial.toPoly_add, CPolynomial.toPoly_mul,
      CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, CPolynomial.C_toPoly,
      CPolynomial.C_toPoly, CPolynomial.X_toPoly]
    compute_degree!⟩

/-- **The round polynomial of a product of two tables**: for tables `A` and `T` of `2 ^ (m + 1)`
values on the cube, the polynomial `∑_{j < 2^m} A_j(X) · T_j(X)`, where `A_j(X)` is the line
through `A (2j)` at `0` and `A (2j + 1)` at `1`, and `T_j(X)` likewise. It is the round polynomial
of Sum-check on the product of the multilinear interpolations of `A` and `T`, in the variable of
the lowest bit (`evaluate_tableMessage`). -/
def tableMessage (m : ℕ) (A T : ℕ → L) : Message L 2 :=
  quadratic (∑ j ∈ Finset.range (2 ^ m), A (2 * j) * T (2 * j))
    (∑ j ∈ Finset.range (2 ^ m),
      (A (2 * j) * (T (2 * j + 1) - T (2 * j)) + (A (2 * j + 1) - A (2 * j)) * T (2 * j)))
    (∑ j ∈ Finset.range (2 ^ m), (A (2 * j + 1) - A (2 * j)) * (T (2 * j + 1) - T (2 * j)))

variable {ℓ : ℕ}

/-- **The inner product of a multiplier table `A` with the cube values of `t`**:
`∑_{j < 2^ℓ} A_j · t(j₀, …, j_{ℓ-1})`. For `A = eqTable r` this is `t(r)`. -/
def tableInnerProduct (ℓ : ℕ) (A : ℕ → L) (t : Input L 1 ℓ) : L :=
  ∑ j ∈ Finset.range (2 ^ ℓ), A j * lagrangeCoeffs t j

/-- **The honest round polynomial for a general multiplier table `A`**:
`hᵢ(X) = ∑_{w ∈ B_{ℓ-i-1}} A(r'₀, …, r'_{i-1}, X, w) · t(r'₀, …, r'_{i-1}, X, w)`. -/
def tableHonestMessage (A : ℕ → L) (t : Input L 1 ℓ) {i : ℕ} (r' : Fin i → L) : Message L 2 :=
  tableMessage (ℓ - i - 1) (foldCoeffs i r' A) (foldCoeffs i r' (lagrangeCoeffs t))

/-- **The honest claim for a general multiplier table `A`** after the challenges `r'`:
the sum of the products of `A` and `lagrangeCoeffs t` folded by `r'`. -/
def tableHonestClaim (A : ℕ → L) (t : Input L 1 ℓ) {i : ℕ} (r' : Fin i → L) : L :=
  ∑ j ∈ Finset.range (2 ^ (ℓ - i)),
    foldCoeffs i r' A j * foldCoeffs i r' (lagrangeCoeffs t) j

/-- **The honest round polynomial** `hᵢ(X) = ∑_{w ∈ B_{ℓ-i-1}} h(r'₀, …, r'_{i-1}, X, w)` of
[DP24], Construction 4.12, step 2, line 1, for `h(X) = eq̃(r, X) · t(X)`. It is the round
polynomial (`tableMessage`) of the tables of `eq̃(r, ·)` and of `t` on the cube, folded by the
challenges `r'` so far. -/
def honestMessage (r : Fin ℓ → L) (t : Input L 1 ℓ) {i : ℕ} (r' : Fin i → L) : Message L 2 :=
  tableHonestMessage (eqTable r) t r'

/-- **The honest claim** `sᵢ = ∑_{w ∈ B_{ℓ-i}} h(r'₀, …, r'_{i-1}, w)` after the challenges `r'`,
for `h(X) = eq̃(r, X) · t(X)`: the sum of the products of the tables of `eq̃(r, ·)` and of `t`
folded by `r'`. It starts at `t(r)` (`honestClaim_zero`), and the honest round polynomial `hᵢ` sums
to it on `{0, 1}` (`evaluate_honestMessage_zero_add_one`). -/
def honestClaim (r : Fin ℓ → L) (t : Input L 1 ℓ) {i : ℕ} (r' : Fin i → L) : L :=
  tableHonestClaim (eqTable r) t r'

end Sumcheck

/-! ### Lemmas for the Sum-check rounds -/

section SumcheckLemmas

/-- A sum over `2N` terms is the sum over `N` pairs of an even and an odd term. -/
theorem sum_range_two_mul {M : Type} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ j ∈ Finset.range (2 * N), f j = ∑ j ∈ Finset.range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

/-- Bit `0` of `2j` is clear. -/
theorem testBit_two_mul_zero (j : ℕ) : (2 * j).testBit 0 = false := by
  simp [Nat.testBit_zero]

/-- Bit `0` of `2j + 1` is set. -/
theorem testBit_two_mul_add_one_zero (j : ℕ) : (2 * j + 1).testBit 0 = true := by
  simp [Nat.testBit_zero]

/-- Bit `k + 1` of `2j` is bit `k` of `j`. -/
theorem testBit_two_mul_succ (j k : ℕ) : (2 * j).testBit (k + 1) = j.testBit k := by
  rw [Nat.testBit_succ, show 2 * j / 2 = j by omega]

/-- Bit `k + 1` of `2j + 1` is bit `k` of `j`. -/
theorem testBit_two_mul_add_one_succ (j k : ℕ) : (2 * j + 1).testBit (k + 1) = j.testBit k := by
  rw [Nat.testBit_succ, show (2 * j + 1) / 2 = j by omega]

variable [Field L]

/-- Folding a table by `0` keeps its even entries. -/
@[simp]
theorem foldStep_zero (a : ℕ → L) (j : ℕ) : foldStep 0 a j = a (2 * j) := by
  simp [foldStep]

/-- Folding a table by `1` keeps its odd entries. -/
@[simp]
theorem foldStep_one (a : ℕ → L) (j : ℕ) : foldStep 1 a j = a (2 * j + 1) := by
  simp [foldStep]

/-- `foldCoeffs` by no challenges is the identity. -/
@[simp]
theorem foldCoeffs_zero (r' : Fin 0 → L) (a : ℕ → L) : foldCoeffs 0 r' a = a :=
  rfl

/-- `foldCoeffs` by `m + 1` challenges folds by the first, then by the others. -/
theorem foldCoeffs_succ {m : ℕ} (r' : Fin (m + 1) → L) (a : ℕ → L) :
    foldCoeffs (m + 1) r' a = foldCoeffs m (Fin.tail r') (foldStep (r' 0) a) :=
  rfl

/-- **Folding by one more challenge** is one more `foldStep`, by the new challenge. -/
theorem foldCoeffs_snoc {i : ℕ} (r' : Fin i → L) (x : L) (a : ℕ → L) :
    foldCoeffs (i + 1) (Fin.snoc r' x) a = foldStep x (foldCoeffs i r' a) := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih =>
    rw [← Fin.cons_self_tail r', ← Fin.cons_snoc_eq_snoc_cons, foldCoeffs_succ, Fin.tail_cons,
      Fin.cons_zero, ih, foldCoeffs_succ, Fin.tail_cons, Fin.cons_zero]

/-- Folding commutes with scaling. -/
theorem foldCoeffs_const_mul {m : ℕ} (r' : Fin m → L) (c : L) (a : ℕ → L) :
    foldCoeffs m r' (fun j => c * a j) = fun j => c * foldCoeffs m r' a j := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [foldCoeffs_succ, foldCoeffs_succ, ← ih]
    congr 1
    funext j
    simp only [foldStep]
    ring

/-- The entries `2j` and `2j + 1` of `eqTable r` split off the factor of variable `0`. -/
theorem eqTable_two_mul {n : ℕ} (r : Fin (n + 1) → L) (j : ℕ) :
    eqTable r (2 * j) = (1 - r 0) * eqTable (Fin.tail r) j ∧
      eqTable r (2 * j + 1) = r 0 * eqTable (Fin.tail r) j := by
  constructor <;>
    simp [eqTable, Fin.prod_univ_succ, testBit_two_mul_succ, testBit_two_mul_add_one_succ,
      Fin.tail]

/-- **Folding `eqTable r` by `x`** scales the table of the other variables by
`eq̃(r₀, x) = (1 - x)(1 - r₀) + x r₀`. -/
theorem foldStep_eqTable {n : ℕ} (r : Fin (n + 1) → L) (x : L) :
    foldStep x (eqTable r) =
      fun j => ((1 - x) * (1 - r 0) + x * r 0) * eqTable (Fin.tail r) j := by
  funext j
  rw [foldStep, (eqTable_two_mul r j).1, (eqTable_two_mul r j).2]
  ring

/-- **The tables of `eq̃(r, ·)` folded by `r'` start with `eq̃(r, r')`.** -/
theorem foldCoeffs_eqTable {n : ℕ} (r r' : Fin n → L) :
    foldCoeffs n r' (eqTable r) 0 = eqTilde r r' := by
  induction n with
  | zero => simp [eqTable, eqTilde]
  | succ n ih =>
    rw [foldCoeffs_succ, foldStep_eqTable, foldCoeffs_const_mul]
    simp only [ih, eqTilde, Fin.prod_univ_succ, Fin.tail]
    ring

/-- **Summing a table against `eqTable r`** gives the entry `0` of the table folded by `r`. -/
theorem sum_eqTable_mul {n : ℕ} (r : Fin n → L) (a : ℕ → L) :
    ∑ j ∈ Finset.range (2 ^ n), eqTable r j * a j = foldCoeffs n r a 0 := by
  induction n generalizing a with
  | zero => simp [eqTable]
  | succ n ih =>
    rw [pow_succ, mul_comm, sum_range_two_mul, foldCoeffs_succ, ← ih]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(eqTable_two_mul r j).1, (eqTable_two_mul r j).2, foldStep]
    ring

/-- **A multilinear polynomial is affine in its first variable**:
`t(y, z) = (1 - y) · t(0, z) + y · t(1, z)`. -/
theorem eval_cons_eq_affine {n : ℕ} (t : Input L 1 (n + 1)) (y : L)
    (z : Fin n → L) :
    t.val.eval (Fin.cons y z) =
      (1 - y) * t.val.eval (Fin.cons 0 z) + y * t.val.eval (Fin.cons 1 z) := by
  simp only [CPoly.eval_equiv, MvPolynomial.eval_eq_eval_mv_eval']
  set q := Polynomial.map (MvPolynomial.eval z) (MvPolynomial.finSuccEquiv L n
    (CPoly.fromCMvPolynomial t.val))
  have hq : q.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_map_le).trans ?_
    have h := congrFun (CPoly.degreeOf_equiv (S := L) (p := t.val)) 0
    rw [MvPolynomial.natDegree_finSuccEquiv, ← h]
    exact t.property 0
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one hq]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

variable [DecidableEq L]

/-- **Folding the values of `t` by `x`** gives the values of `t(x, ·)`: the table of
`lagrangeCoeffs t` folded by `x` is the table of the polynomial `t` with its first variable fixed
to `x`. -/
theorem foldStep_lagrangeCoeffs {n : ℕ} (t : Input L 1 (n + 1)) (x : L) :
    foldStep x (lagrangeCoeffs t) =
      lagrangeCoeffs ((Sumcheck.fixFirstVar (deg := 1) x).f t) := by
  funext j
  have hbits (b : ℕ) (hb : b = 2 * j ∨ b = 2 * j + 1) :
      (fun k : Fin (n + 1) => if b.testBit k then (1 : L) else 0) =
        Fin.cons (if b.testBit 0 then 1 else 0) fun k : Fin n => if j.testBit k then 1 else 0 := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · rfl
    · rcases hb with rfl | rfl
      · simp only [Fin.cons_succ, Fin.val_succ, testBit_two_mul_succ]
      · simp only [Fin.cons_succ, Fin.val_succ, testBit_two_mul_add_one_succ]
  simp only [foldStep, lagrangeCoeffs, Sumcheck.fixFirstVar,
    CMvPolynomial.partialEvalFirst_eval]
  rw [hbits _ (.inl rfl), hbits _ (.inr rfl), testBit_two_mul_zero, testBit_two_mul_add_one_zero,
    eval_cons_eq_affine t x]
  simp

omit [DecidableEq L] in
/-- **The values of `t` on the cube, folded by `r`, start with `t(r)`.** -/
theorem foldCoeffs_lagrangeCoeffs {n : ℕ} (t : Input L 1 n) (r : Fin n → L) :
    foldCoeffs n r (lagrangeCoeffs t) 0 = t.val.eval r := by
  classical
  induction n with
  | zero =>
    simp only [foldCoeffs_zero, lagrangeCoeffs]
    congr 1
    exact Subsingleton.elim _ _
  | succ n ih =>
    rw [foldCoeffs_succ, foldStep_lagrangeCoeffs, ih]
    simp only [Sumcheck.fixFirstVar, CMvPolynomial.partialEvalFirst_eval]
    rw [Fin.cons_self_tail]

/-- **The quadratic message at `x`** is `c₀ + x · (c₁ + x · c₂)`, by Horner's rule. -/
theorem evaluate_quadratic (c₀ c₁ c₂ x : L) :
    evaluate L 2 (quadratic c₀ c₁ c₂) x = c₀ + x * (c₁ + x * c₂) := by
  simp only [evaluate, quadratic, CPolynomial.eval_horner_eq_eval, CPolynomial.eval_add,
    CPolynomial.eval_mul, CPolynomial.eval_C, CPolynomial.eval_X]

/-- **The round polynomial of two tables at `x`** is the sum of the products of the two tables
folded by `x`. -/
theorem evaluate_tableMessage (m : ℕ) (A T : ℕ → L) (x : L) :
    evaluate L 2 (tableMessage m A T) x =
      ∑ j ∈ Finset.range (2 ^ m), foldStep x A j * foldStep x T j := by
  rw [tableMessage, evaluate_quadratic]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [foldStep]
  ring

/-- **The round check of two tables**: the values of their round polynomial at `0` and `1` sum to
the sum of the products of the tables. -/
theorem evaluate_tableMessage_zero_add_one (m : ℕ) (A T : ℕ → L) :
    evaluate L 2 (tableMessage m A T) 0 + evaluate L 2 (tableMessage m A T) 1 =
      ∑ j ∈ Finset.range (2 ^ (m + 1)), A j * T j := by
  rw [evaluate_tableMessage, evaluate_tableMessage, ← Finset.sum_add_distrib, pow_succ, mul_comm,
    sum_range_two_mul]
  simp

variable {ℓ : ℕ}

omit [DecidableEq L] in
/-- **The table honest claim starts at `tableInnerProduct ℓ A t`.** -/
theorem tableHonestClaim_zero (A : ℕ → L) (t : Input L 1 ℓ) (r' : Fin 0 → L) :
    tableHonestClaim A t r' = tableInnerProduct ℓ A t := by
  rfl

/-- **The honest round check passes for any multiplier table `A`**, for `i < ℓ`. -/
theorem evaluate_tableHonestMessage_zero_add_one (A : ℕ → L) (t : Input L 1 ℓ) {i : ℕ}
    (r' : Fin i → L) (hi : i < ℓ) :
    evaluate L 2 (tableHonestMessage A t r') 0 + evaluate L 2 (tableHonestMessage A t r') 1 =
      tableHonestClaim A t r' := by
  rw [tableHonestMessage, evaluate_tableMessage_zero_add_one, tableHonestClaim,
    show ℓ - i - 1 + 1 = ℓ - i by omega]

/-- **The next honest claim for any multiplier table `A`**. -/
theorem evaluate_tableHonestMessage (A : ℕ → L) (t : Input L 1 ℓ) {i : ℕ}
    (r' : Fin i → L) (x : L) :
    evaluate L 2 (tableHonestMessage A t r') x = tableHonestClaim A t (Fin.snoc r' x) := by
  rw [tableHonestMessage, evaluate_tableMessage, tableHonestClaim, foldCoeffs_snoc,
    foldCoeffs_snoc, Nat.sub_sub]

omit [DecidableEq L] in
/-- **The table honest claim after all `ℓ` rounds** is `foldCoeffs ℓ r' A 0 · c`. -/
theorem tableHonestClaim_last (A : ℕ → L) (r' : Fin ℓ → L) (t : Input L 1 ℓ) :
    tableHonestClaim A t r' = foldCoeffs ℓ r' A 0 * foldCoeffs ℓ r' (lagrangeCoeffs t) 0 := by
  rw [tableHonestClaim, Nat.sub_self, pow_zero, Finset.sum_range_one]

omit [DecidableEq L] in
/-- **The honest claim starts at `t(r)`**: with no challenges, it is the value that the claim
`t(r) = s` asserts. -/
theorem honestClaim_zero (r : Fin ℓ → L) (t : Input L 1 ℓ) (r' : Fin 0 → L) :
    honestClaim r t r' = t.val.eval r := by
  classical
  rw [honestClaim, tableHonestClaim, Nat.sub_zero, ← foldCoeffs_lagrangeCoeffs, ← sum_eqTable_mul]
  rfl

/-- **The honest round check passes**: the honest round polynomial `hᵢ` sums to the honest claim
`sᵢ` on `{0, 1}`, for `i < ℓ`. -/
theorem evaluate_honestMessage_zero_add_one (r : Fin ℓ → L) (t : Input L 1 ℓ) {i : ℕ}
    (r' : Fin i → L) (hi : i < ℓ) :
    evaluate L 2 (honestMessage r t r') 0 + evaluate L 2 (honestMessage r t r') 1 =
      honestClaim r t r' :=
  evaluate_tableHonestMessage_zero_add_one (eqTable r) t r' hi

/-- **The next honest claim**: the honest round polynomial `hᵢ` at the challenge `x` is the honest
claim `s_{i+1}` after the challenges `r'` and `x`. -/
theorem evaluate_honestMessage (r : Fin ℓ → L) (t : Input L 1 ℓ) {i : ℕ} (r' : Fin i → L)
    (x : L) :
    evaluate L 2 (honestMessage r t r') x = honestClaim r t (Fin.snoc r' x) :=
  evaluate_tableHonestMessage (eqTable r) t r' x

omit [DecidableEq L] in
/-- **The honest claim after all `ℓ` rounds** is `eq̃(r, r') · c`, where `c` is the entry `0` of
the values of `t` folded by `r'`. -/
theorem honestClaim_last (r r' : Fin ℓ → L) (t : Input L 1 ℓ) :
    honestClaim r t r' = eqTilde r r' * foldCoeffs ℓ r' (lagrangeCoeffs t) 0 := by
  rw [honestClaim, tableHonestClaim_last, foldCoeffs_eqTable]

omit [DecidableEq L] in
/-- **The honest word after all `ℓ` challenges** is the constant `c`, the entry `0` of the values
of `t` folded by `r'`. -/
theorem honestWord_last (β : ℕ → L) (t : Input L 1 ℓ) (r' : Fin ℓ → L) (x : L) :
    honestWord β t r' x = foldCoeffs ℓ r' (lagrangeCoeffs t) 0 := by
  rw [honestWord, Nat.sub_self]
  rfl

end SumcheckLemmas

end Binius.BinaryBasefold
