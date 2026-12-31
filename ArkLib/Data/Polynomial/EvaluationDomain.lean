/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Data.Polynomial.FiniteDomainQuotient
public import CompPoly.Univariate.Lagrange
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Evaluation domains

An evaluation domain of size `n` over a field `F` is an injective family `node : Fin n → F`. Row
`i` of a table of `n` field elements sits at `node i`. Interpolation identifies these tables with
the polynomials of degree less than `n`, and a polynomial vanishes on the domain when it is zero
at every node.

The main instance is the domain of the `n`-th roots of unity: for a primitive `n`-th root of unity
`ω`, row `i` sits at `ω ^ i`. For `0 < n` its nodal polynomial is `X ^ n - 1`. A verifier
therefore evaluates the nodal polynomial at a point with one power and one subtraction, and this
file packages that evaluation as a certified `FiniteDomainQuotient.Domain`.

The file connects the indexed view of a domain with the finite-set view of
`ArkLib.Data.Polynomial.FiniteDomainQuotient`. `EvaluationDomain.points` is the node set as a
`Finset`, the image of the node embedding. Vanishing at every node is `Polynomial.ZeroOn` on that
set, and a product over the set is a product over the rows.

Interpolation comes in two forms. `EvaluationDomain.interpolate` uses Mathlib's polynomials and is
noncomputable. `EvaluationDomain.Computable.interpolate` computes the same polynomial with
CompPoly's coefficient arrays, and `EvaluationDomain.Computable.interpolate_toPoly` equates the two.

## Main definitions

* `EvaluationDomain F n`: `n` distinct points of `F`, indexed by the rows `Fin n`.
* `EvaluationDomain.primitiveRoot ω hω`: the domain `ω ^ i` for `i < n`, where `ω` is a primitive
  `n`-th root of unity.
* `EvaluationDomain.interpolate`: the polynomial of degree less than `n` with prescribed values
  at the nodes.
* `EvaluationDomain.Vanishes`: vanishing at every node.
* `EvaluationDomain.lagrange`: the Lagrange polynomial of one row.
* `EvaluationDomain.points`: the nodes as a `Finset`.
* `rootsOfUnityPoints ω hω`: the `n`-th roots of unity as a `Finset`.
* `FiniteDomainQuotient.rootsOfUnityDomain ω hω hn`: the roots of unity as a certified finite
  domain whose nodal evaluation is `z ^ n - 1`.
* `EvaluationDomain.Computable.interpolate`: executable interpolation.
* `EvaluationDomain.Computable.interpolateLT`: executable interpolation into
  `CPolynomial.DegreeLT F n`, the computable polynomials of degree less than `n`.

## Main statements

* `EvaluationDomain.primitiveRoot_nodes`: for `0 < n`, the primitive-root nodes are the solutions
  of `x ^ n = 1`.
* `EvaluationDomain.interpolate_unique`: a polynomial of degree less than `n` is the interpolant
  of its node values.
* `EvaluationDomain.prod_points`: a product over `D.points` is a product over the rows.
* `EvaluationDomain.vanishes_iff_zeroOn`: vanishing at every node is `Polynomial.ZeroOn` on
  `D.points`.
* `Lagrange.nodal_rootsOfUnityPoints`: for `0 < n`, the nodal polynomial of the `n`-th roots of
  unity is `X ^ n - 1`.
* `EvaluationDomain.Computable.interpolate_toPoly`: executable interpolation computes the
  mathematical interpolant.

## References

* [Gabizon, A., Williamson, Z. J., and Ciobotaru, O., *PLONK: Permutations over Lagrange-bases
  for Oecumenical Noninteractive arguments of Knowledge*][GWZC19], Sections 4 and 5.
-/

@[expose] public section

/-- An evaluation domain of size `n`: one point of `F` for each row `i : Fin n`, with distinct
rows at distinct points. -/
structure EvaluationDomain (F : Type*) [Field F] (n : ℕ) where
  /-- The point at which row `i` sits. -/
  node : Fin n → F
  /-- Different rows sit at different points. -/
  injective : Function.Injective node

namespace EvaluationDomain

open Polynomial

variable {F : Type*} [Field F] {n : ℕ}

/-- The set of nodes of an evaluation domain. -/
def nodes (D : EvaluationDomain F n) : Set F := Set.range D.node

/-- The nodes multiplied by `k`. For a multiplicative subgroup `H` and `k ≠ 0`, this is the
coset `kH`. -/
def scaledNodes (D : EvaluationDomain F n) (k : F) : Set F :=
  Set.range (fun i => k * D.node i)

/-- The powers `ω ^ i` for `i < n` of a primitive `n`-th root of unity `ω`. The proof `hω` makes
the powers distinct. -/
def primitiveRoot (ω : F) (hω : IsPrimitiveRoot ω n) : EvaluationDomain F n where
  node i := ω ^ (i : ℕ)
  injective i j hij := Fin.ext (hω.pow_inj i.isLt j.isLt hij)

/-- Row `i` of the primitive-root domain sits at `ω ^ i`. -/
@[simp]
theorem primitiveRoot_node (ω : F) (hω : IsPrimitiveRoot ω n) (i : Fin n) :
    (primitiveRoot ω hω).node i = ω ^ (i : ℕ) := rfl

/-- For `0 < n`, the nodes of the primitive-root domain are the solutions of `x ^ n = 1`. -/
theorem primitiveRoot_nodes (ω : F) (hω : IsPrimitiveRoot ω n) (hn : 0 < n) :
    (primitiveRoot ω hω).nodes = {x | x ^ n = 1} := by
  let : NeZero n := ⟨hn.ne'⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    change (ω ^ (i : ℕ)) ^ n = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  · intro hx
    obtain ⟨i, hi, hix⟩ := hω.eq_pow_of_pow_eq_one hx
    exact ⟨⟨i, hi⟩, hix⟩

/-- For `0 < n`, the nodes of the primitive-root domain are the image in `F` of the subgroup
`rootsOfUnity n F` of `Fˣ`. -/
theorem primitiveRoot_nodes_eq_rootsOfUnity (ω : F) (hω : IsPrimitiveRoot ω n)
    (hn : 0 < n) :
    (primitiveRoot ω hω).nodes =
      ((↑) : Fˣ → F) '' (rootsOfUnity n F : Set Fˣ) := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [Units.val_set_image_rootsOfUnity, primitiveRoot_nodes ω hω hn]

/-! ### Interpolation -/

/-- The unique polynomial of degree less than `n` that takes the value `v i` at the node of each
row `i`. It uses Mathlib's noncomputable Lagrange interpolation.
`EvaluationDomain.Computable.interpolate` computes the same polynomial. -/
noncomputable def interpolate (D : EvaluationDomain F n) (v : Fin n → F) : degreeLT F n :=
  ⟨Lagrange.interpolate Finset.univ D.node v, mem_degreeLT.mpr (by
    simpa using Lagrange.degree_interpolate_lt (s := Finset.univ) v D.injective.injOn)⟩

/-- The interpolant of `v` takes the value `v i` at the node of row `i`. -/
@[simp]
theorem eval_interpolate (D : EvaluationDomain F n) (v : Fin n → F) (i : Fin n) :
    (D.interpolate v).val.eval (D.node i) = v i :=
  Lagrange.eval_interpolate_at_node v D.injective.injOn (Finset.mem_univ i)

/-- A polynomial of degree less than `n` that takes the value `v i` at each node `D.node i` is the
interpolant of `v`. -/
theorem interpolate_unique (D : EvaluationDomain F n) (v : Fin n → F)
    (p : degreeLT F n) (hp : ∀ i, p.val.eval (D.node i) = v i) : p = D.interpolate v := by
  apply Subtype.ext
  exact Lagrange.eq_interpolate_of_eval_eq (s := Finset.univ) v D.injective.injOn
    (by simpa using mem_degreeLT.mp p.property) (fun i _ => hp i)

/-- Interpolating the node values of a polynomial of degree less than `n` recovers the
polynomial. -/
@[simp]
theorem interpolate_eval (D : EvaluationDomain F n) (p : degreeLT F n) :
    D.interpolate (fun i => p.val.eval (D.node i)) = p :=
  (D.interpolate_unique _ p (fun _ => rfl)).symm

/-- The polynomial `p` vanishes at every node of the domain. -/
def Vanishes (D : EvaluationDomain F n) (p : F[X]) : Prop :=
  ∀ i, p.eval (D.node i) = 0

/-- The Lagrange polynomial of row `j`: the interpolant that is `1` at the node of row `j` and
`0` at every other node. It uses Mathlib's noncomputable interpolation. -/
noncomputable def lagrange (D : EvaluationDomain F n) (j : Fin n) : degreeLT F n :=
  D.interpolate (fun i => if i = j then 1 else 0)

/-- The Lagrange polynomial of row `j` is `1` at the node of row `j` and `0` at every other
node. -/
@[simp]
theorem eval_lagrange (D : EvaluationDomain F n) (j i : Fin n) :
    (D.lagrange j).val.eval (D.node i) = if i = j then 1 else 0 :=
  D.eval_interpolate _ i

/-! ### The nodes as a finite set -/

/-- The nodes of an evaluation domain as a finite set, the image of the node embedding. -/
def points (D : EvaluationDomain F n) : Finset F :=
  Finset.univ.map ⟨D.node, D.injective⟩

/-- A point lies in `D.points` exactly when some row sits at it. -/
@[simp]
theorem mem_points {D : EvaluationDomain F n} {x : F} : x ∈ D.points ↔ ∃ i, D.node i = x := by
  simp [points]

/-- An evaluation domain of size `n` has `n` points. -/
@[simp]
theorem card_points (D : EvaluationDomain F n) : D.points.card = n := by
  simp [points]

/-- A product over the points of a domain is the product over its rows. -/
theorem prod_points {M : Type*} [CommMonoid M] (D : EvaluationDomain F n) (f : F → M) :
    ∏ x ∈ D.points, f x = ∏ i, f (D.node i) :=
  Finset.prod_map _ _ _

/-- With decidable equality on `F`, the point set is the image of the node map. -/
theorem points_eq_image [DecidableEq F] (D : EvaluationDomain F n) :
    D.points = Finset.univ.image D.node := by
  simp [points, Finset.map_eq_image]

/-- A polynomial vanishes at every node exactly when it vanishes on the point set. -/
theorem vanishes_iff_zeroOn (D : EvaluationDomain F n) (p : F[X]) :
    D.Vanishes p ↔ ZeroOn D.points p := by
  simp [Vanishes, ZeroOn]

end EvaluationDomain

section RootsOfUnity

open Polynomial

variable {F : Type*} [Field F] {n : ℕ}

/-- The `n`-th roots of unity `ω ^ i` for `i < n`, as a finite set. The proof `hω` that `ω` is a
primitive `n`-th root of unity makes the powers distinct. -/
abbrev rootsOfUnityPoints (ω : F) (hω : IsPrimitiveRoot ω n) : Finset F :=
  (EvaluationDomain.primitiveRoot ω hω).points

/-- For `0 < n`, the nodal polynomial of the `n`-th roots of unity is `X ^ n - 1`. -/
theorem Lagrange.nodal_rootsOfUnityPoints (ω : F) (hω : IsPrimitiveRoot ω n) (hn : 0 < n) :
    Lagrange.nodal (rootsOfUnityPoints ω hω) id = X ^ n - 1 := by
  have hdegree : degree (1 : F[X]) < degree ((X : F[X]) ^ n) := by
    simpa using hn
  apply eq_of_degree_le_of_eval_index_eq (v := id) (rootsOfUnityPoints ω hω)
    Function.injective_id.injOn
  · exact Lagrange.degree_nodal.le
  · rw [Lagrange.degree_nodal, EvaluationDomain.card_points,
      degree_sub_eq_left_of_degree_lt hdegree]
    simp
  · rw [Lagrange.nodal_monic, leadingCoeff_sub_of_degree_lt hdegree, monic_X_pow]
  · intro x hx
    rw [Lagrange.eval_nodal_at_node hx]
    obtain ⟨i, rfl⟩ := EvaluationDomain.mem_points.mp hx
    simp only [id_eq, eval_sub, eval_pow, eval_X, eval_one,
      EvaluationDomain.primitiveRoot_node]
    rw [← pow_mul, Nat.mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self]

/-- For `0 < n`, the nodal polynomial of the `n`-th roots of unity takes the value `z ^ n - 1`
at `z`. -/
theorem Lagrange.eval_nodal_rootsOfUnityPoints (ω : F) (hω : IsPrimitiveRoot ω n) (hn : 0 < n)
    (z : F) : (Lagrange.nodal (rootsOfUnityPoints ω hω) id).eval z = z ^ n - 1 := by
  rw [Lagrange.nodal_rootsOfUnityPoints ω hω hn]
  simp

/-- The `n`-th roots of unity as a certified finite domain, which evaluates its nodal polynomial
as `z ^ n - 1`. The certificate needs `0 < n`: for `n = 0` the point set is empty, its nodal
polynomial is `1`, and `z ^ 0 - 1 = 0`. -/
def FiniteDomainQuotient.rootsOfUnityDomain (ω : F) (hω : IsPrimitiveRoot ω n) (hn : 0 < n) :
    FiniteDomainQuotient.Domain F where
  points := rootsOfUnityPoints ω hω
  evalNodal z := z ^ n - 1
  evalNodal_eq z := (Lagrange.eval_nodal_rootsOfUnityPoints ω hω hn z).symm

end RootsOfUnity

namespace EvaluationDomain.Computable

open CompPoly

variable {F : Type*} [Field F] [BEq F] [LawfulBEq F] {n : ℕ}

/-- The interpolant of a table of node values, computed with CompPoly's coefficient arrays. -/
def interpolate (D : EvaluationDomain F n) (v : Fin n → F) : CPolynomial F :=
  CPolynomial.CLagrange.interpolate Finset.univ D.node v

/-- Executable interpolation computes the mathematical interpolant `D.interpolate v`. -/
@[simp]
theorem interpolate_toPoly (D : EvaluationDomain F n) (v : Fin n → F) :
    (interpolate D v).toPoly = (D.interpolate v).val := by
  exact CPolynomial.CLagrange.cinterpolate_eq_interpolate

/-- The executable interpolant has degree less than the domain size. It is CompPoly's
`CLagrange.interpolate_mem_degreeLT` on the `n` rows. -/
theorem interpolate_mem_degreeLT (D : EvaluationDomain F n) (v : Fin n → F) :
    interpolate D v ∈ CPolynomial.degreeLT (R := F) n := by
  have h := CPolynomial.CLagrange.interpolate_mem_degreeLT (s := Finset.univ) D.injective.injOn v
  rwa [Finset.card_univ, Fintype.card_fin] at h

/-- The executable interpolant of `v` takes the value `v i` at the node of row `i`. It is
CompPoly's `CLagrange.eval_interpolate_at_node` at row `i`. -/
@[simp]
theorem eval_interpolate (D : EvaluationDomain F n) (v : Fin n → F) (i : Fin n) :
    (interpolate D v).eval (D.node i) = v i :=
  CPolynomial.CLagrange.eval_interpolate_at_node v D.injective.injOn (Finset.mem_univ i)

/-- The executable interpolant of `v` as a polynomial of degree less than `n`, an element of
`CPolynomial.DegreeLT F n`. It is CompPoly's `DegreeLT.interpolate` on the rows, whose cutoff
`Finset.univ.card` is `n`. -/
def interpolateLT (D : EvaluationDomain F n) (v : Fin n → F) : CPolynomial.DegreeLT F n :=
  (CPolynomial.DegreeLT.interpolate Finset.univ D.node D.injective.injOn v).castLE (by simp)

/-- The polynomial of `interpolateLT D v` is the executable interpolant `interpolate D v`. -/
@[simp]
theorem val_interpolateLT (D : EvaluationDomain F n) (v : Fin n → F) :
    (interpolateLT D v).val = interpolate D v :=
  (CPolynomial.DegreeLT.val_castLE _ _).trans (CPolynomial.DegreeLT.val_interpolate _ _ _ _)

end EvaluationDomain.Computable
