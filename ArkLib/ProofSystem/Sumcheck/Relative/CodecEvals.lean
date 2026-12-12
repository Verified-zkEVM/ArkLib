/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Relative.CodecLoop
public import CompPoly.Univariate.Lagrange
public import CompPoly.Univariate.ToPoly.Equiv

/-!
# Evaluation codecs for Sum-check rounds

A round polynomial `g` of degree at most `deg` may travel as its values at `deg + 1` nodes
`ν : Fin (deg + 1) → Node R`, instead of as its coefficients. A node is a point of `R`, where `g`
takes its value, or `∞`, where `g` takes its coefficient of `X ^ deg` (`evalNode`). This file
gives the two codecs of this kind, over a field `R` with decidable equality.

* `Codec.evals ν` sends all `deg + 1` values. The verifier interpolates them
  (`nodeInterpolate`). When no node is `∞`, this is Lagrange interpolation at the nodes. When a
  node is `∞` with value `a`, the decoded polynomial is `a • N + L`, where `N = ∏ (X − xᵢ)` runs
  over the `deg` finite nodes and `L` interpolates the finite values with degree less than `deg`.
  The decoder ignores the rule and the claim.
* `Codec.evalsOmit ν j` omits the value at `ν j`. Let `Lᵢ` be the basis polynomial of node `i`
  (`nodeBasis`), the decoding of the unit vector at `i`, and let `wᵢ = ρ.apply Lᵢ` be the rule's
  weight on the value at `ν i` (`Rule.nodeWeight`). Then `ρ.apply g = ∑ i, wᵢ * g(ν i)`
  (`Rule.apply_eq_sum_nodeWeight`), and the verifier solves this identity at the claim `t` for the
  omitted value, `vⱼ = (t − ∑ i ≠ j, wᵢ * vᵢ) / wⱼ`. Flock sends `G(1)` and `G(∞)` under Gruen's
  rule and recovers `G(0)` this way.

The node hypothesis is `Function.Injective ν`: the finite nodes are distinct, and at most one node
is `∞`. The codecs are total and computable without it. Some results also hold without it: the
interpolant has degree at most `deg` (`degree_toPoly_nodeInterpolant_le`), the decoder is linear
(`Rule.apply_nodeInterpolate`), and `evalsOmit ν j` determines the rule exactly when `wⱼ ≠ 0`
(`Codec.evalsOmit_determines_iff`). The results that recover values assume it. Under it, the
decoded polynomial of `evals ν` is the only polynomial of degree at most `deg` with the sent values
at the nodes (`nodeInterpolate_eq_iff`), `evals ν` is lawful for every rule (`Codec.evals_lawful`),
and `evalsOmit ν j` is lawful exactly when `wⱼ ≠ 0` (`Codec.evalsOmit_lawful_iff`). Without it,
`wⱼ ≠ 0` does not make `evalsOmit ν j` lawful. With two nodes at `∞` and `deg = 1`, every basis
polynomial is the constant `1`, and the honest message of `X` decodes to `0` at its true claim
under the rule `g(0) = t`, although the check passes. When `wⱼ = 0` the field's `x / 0 = 0` keeps
the decoder total, and the round stays sound, since its soundness needs no law of the codec.

The rounds and loops of `CodecRound.lean` and `CodecLoop.lean` take these codecs as they are. Their
soundness theorems hold for every codec, and this file adds the completeness corollaries and a
read-back theorem for a round whose nodes are its grid.

The design is section 4.4 of `docs/design/interaction-rebuild/D21-sumcheck-codecs.md`.

## Main definitions

* `Sumcheck.Relative.Node.point`: the point of a finite node.
* `Sumcheck.Relative.finiteNodes`, `Sumcheck.Relative.inftyNodes`: the indices of the finite nodes
  and of the nodes at `∞`.
* `Sumcheck.Relative.nodeInterpolant`: the computable interpolant at the nodes, a linear map into
  `CPolynomial R`.
* `Sumcheck.Relative.nodeInterpolate`: the interpolant as a message of degree at most `deg`.
* `Sumcheck.Relative.nodeBasis`, `Sumcheck.Relative.Rule.nodeWeight`: the basis polynomials of
  the nodes and the rule's weights on the values at the nodes.
* `Sumcheck.Relative.Codec.evals`: the codec that sends the values at the nodes.
* `Sumcheck.Relative.Codec.evalsOmit`: the codec that sends the values at all nodes but one.

## Main results

* `Sumcheck.Relative.toPoly_nodeInterpolate_of_forall_ne_infty`,
  `Sumcheck.Relative.toPoly_nodeInterpolate_of_eq_infty`: the decoded polynomial is Mathlib's
  Lagrange interpolant, or `C a * nodal + interpolate` when a node is `∞`.
* `Sumcheck.Relative.evalNode_nodeInterpolate`: the decoded polynomial takes the sent values.
* `Sumcheck.Relative.nodeInterpolate_eq_iff`: it is the only such polynomial.
* `Sumcheck.Relative.Codec.evals_lawful`: `evals ν` is lawful for every rule.
* `Sumcheck.Relative.Rule.apply_eq_sum_nodeWeight`: `ρ.apply g = ∑ i, wᵢ * g(ν i)`.
* `Sumcheck.Relative.Codec.evalsOmit_determines_iff`: for all nodes, `evalsOmit ν j` determines
  the rule exactly when `wⱼ ≠ 0`.
* `Sumcheck.Relative.Codec.evalsOmit_lawful_iff`: for distinct nodes, `evalsOmit ν j` is lawful
  exactly when `wⱼ ≠ 0`.
* `Sumcheck.Relative.Summand.sumcheckWith_evals_completeness`,
  `Sumcheck.Relative.Summand.sumcheckWith_evalsOmit_completeness`: completeness of the loop with
  these codecs, and the same for the round.
* `Sumcheck.Relative.Summand.eval_roundWith_evals_grid`: when the nodes are the grid, the round
  checks that the sent values sum to the claim.
-/

@[expose] public section

namespace Sumcheck.Relative

open CompPoly
open Sumcheck.Impl.Representation (Message evaluate evaluate_eq_eval_toPoly)

/-! ### Finite nodes and nodes at `∞` -/

namespace Node

variable {R : Type} [Zero R]

/-- **The point of a finite node**: `x` at the node `pt x`, and `0` at `∞`, where the codecs of
this file do not read it. -/
def point : Node R → R
  | .pt x => x
  | .infty => 0

/-- The point of the node `pt x` is `x`. -/
@[simp]
theorem point_pt (x : R) : (pt x : Node R).point = x :=
  rfl

end Node

section Nodes

variable {R : Type} [DecidableEq R] {n : ℕ} {ν : Fin n → Node R}

/-- **The indices of the finite nodes** among `ν`. -/
def finiteNodes (ν : Fin n → Node R) : Finset (Fin n) :=
  Finset.univ.filter fun i => ν i ≠ .infty

/-- **The indices of the nodes at `∞`** among `ν`. -/
def inftyNodes (ν : Fin n → Node R) : Finset (Fin n) :=
  Finset.univ.filter fun i => ν i = .infty

/-- The index `i` is the index of a finite node exactly when `ν i` is not `∞`. -/
@[simp]
theorem mem_finiteNodes {i : Fin n} : i ∈ finiteNodes ν ↔ ν i ≠ .infty := by
  simp [finiteNodes]

/-- The index `i` is the index of a node at `∞` exactly when `ν i` is `∞`. -/
@[simp]
theorem mem_inftyNodes {i : Fin n} : i ∈ inftyNodes ν ↔ ν i = .infty := by
  simp [inftyNodes]

/-- Every index is the index of a finite node or of a node at `∞`. -/
theorem card_finiteNodes_add_card_inftyNodes (ν : Fin n → Node R) :
    (finiteNodes ν).card + (inftyNodes ν).card = n := by
  rw [add_comm, inftyNodes, finiteNodes, Finset.card_filter_add_card_filter_not,
    Finset.card_univ, Fintype.card_fin]

/-- With distinct nodes, at most one node is `∞`. -/
theorem card_inftyNodes_le_one (hν : Function.Injective ν) : (inftyNodes ν).card ≤ 1 :=
  Finset.card_le_one.mpr fun _ ha _ hb =>
    hν ((mem_inftyNodes.mp ha).trans (mem_inftyNodes.mp hb).symm)

/-- With distinct nodes and `ν j = ∞`, the only node at `∞` is `ν j`. -/
theorem inftyNodes_eq_singleton (hν : Function.Injective ν) {j : Fin n} (hj : ν j = .infty) :
    inftyNodes ν = {j} := by
  ext i
  rw [mem_inftyNodes, Finset.mem_singleton]
  exact ⟨fun h => hν (h.trans hj.symm), fun h => h ▸ hj⟩

/-- When `ν j` is the only node at `∞`, the finite nodes are all the nodes but `ν j`. This needs
no hypothesis on the finite nodes. -/
theorem finiteNodes_eq_erase_of_inftyNodes_eq {j : Fin n} (h : inftyNodes ν = {j}) :
    finiteNodes ν = Finset.univ.erase j := by
  ext i
  have hi := Finset.ext_iff.mp h i
  rw [mem_inftyNodes, Finset.mem_singleton] at hi
  rw [mem_finiteNodes, Finset.mem_erase, and_iff_left (Finset.mem_univ i)]
  exact not_congr hi

/-- With distinct nodes and `ν j = ∞`, the finite nodes are all the nodes but `ν j`. -/
theorem finiteNodes_eq_erase (hν : Function.Injective ν) {j : Fin n} (hj : ν j = .infty) :
    finiteNodes ν = Finset.univ.erase j :=
  finiteNodes_eq_erase_of_inftyNodes_eq (inftyNodes_eq_singleton hν hj)

/-- When no node is `∞`, every node is finite. -/
theorem finiteNodes_eq_univ (h : ∀ i, ν i ≠ .infty) : finiteNodes ν = Finset.univ := by
  ext i
  simp [h i]

/-- When no node is `∞`, there is no index of a node at `∞`. -/
theorem inftyNodes_eq_empty (h : ∀ i, ν i ≠ .infty) : inftyNodes ν = ∅ := by
  ext i
  simp [h i]

/-- With distinct nodes, the points of the finite nodes are distinct. -/
theorem injOn_point_finiteNodes [Zero R] (hν : Function.Injective ν) :
    Set.InjOn (fun i => (ν i).point) (finiteNodes ν) := by
  intro a ha b hb hab
  have ha' := mem_finiteNodes.mp (Finset.mem_coe.mp ha)
  have hb' := mem_finiteNodes.mp (Finset.mem_coe.mp hb)
  apply hν
  cases hνa : ν a with
  | infty => exact absurd hνa ha'
  | pt x =>
    cases hνb : ν b with
    | infty => exact absurd hνb hb'
    | pt y =>
      simp only [hνa, hνb, Node.point_pt] at hab
      rw [hab]

end Nodes

/-! ### Interpolation at the nodes -/

section Field

variable {R : Type} [Field R] [DecidableEq R] {deg m : ℕ}

/-- **The product `N = ∏ (X − xᵢ)` over the finite nodes `xᵢ`** of `ν`, as a computable
polynomial. With `deg` finite nodes it is monic of degree `deg`. -/
def finiteNodal {n : ℕ} (ν : Fin n → Node R) : CPolynomial R :=
  ∏ i ∈ finiteNodes ν, (CPolynomial.X - CPolynomial.C (ν i).point)

/-- The Mathlib polynomial of `finiteNodal ν` is `Lagrange.nodal` over the finite nodes. -/
theorem toPoly_finiteNodal {n : ℕ} (ν : Fin n → Node R) :
    (finiteNodal ν).toPoly = Lagrange.nodal (finiteNodes ν) fun i => (ν i).point := by
  rw [finiteNodal, CPolynomial.toPoly_prod, Lagrange.nodal_eq]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [CPolynomial.toPoly_sub, CPolynomial.X_toPoly, CPolynomial.C_toPoly]

/-- **The interpolant of the values `v` at the nodes `ν`**, as a computable polynomial linear in
`v`: `a • N + L`, where `a` is the sum of the values at the nodes at `∞`, `N` is
`finiteNodal ν`, and `L` is `CompPoly.CPolynomial.CLagrange.interpolate` of the values at the
finite nodes. `L` takes those values when the points of the finite nodes are distinct. With no node
at `∞`, `a = 0` and the interpolant is `L`. With exactly one, `a` is its value. For every `ν` the
interpolant has degree at most `deg` (`degree_toPoly_nodeInterpolant_le`). -/
def nodeInterpolant (ν : Fin (deg + 1) → Node R) : (Fin (deg + 1) → R) →ₗ[R] CPolynomial R :=
  (∑ i ∈ inftyNodes ν, (LinearMap.proj i : (Fin (deg + 1) → R) →ₗ[R] R)).smulRight
      (finiteNodal ν) +
    CPolynomial.CLagrange.interpolate (finiteNodes ν) fun i => (ν i).point

/-- The interpolant is `a • N + L`. -/
theorem nodeInterpolant_apply (ν : Fin (deg + 1) → Node R) (v : Fin (deg + 1) → R) :
    nodeInterpolant ν v = (∑ i ∈ inftyNodes ν, v i) • finiteNodal ν +
      CPolynomial.CLagrange.interpolate (finiteNodes ν) (fun i => (ν i).point) v := by
  simp [nodeInterpolant, LinearMap.smulRight_apply, LinearMap.sum_apply]

/-- **The Mathlib polynomial of the interpolant** is `C a * nodal + interpolate`, with Mathlib's
`Lagrange.nodal` and `Lagrange.interpolate` over the finite nodes, where `a` is the sum of the
values at `∞`. -/
theorem toPoly_nodeInterpolant (ν : Fin (deg + 1) → Node R) (v : Fin (deg + 1) → R) :
    (nodeInterpolant ν v).toPoly =
      Polynomial.C (∑ i ∈ inftyNodes ν, v i) *
          Lagrange.nodal (finiteNodes ν) (fun i => (ν i).point) +
        Lagrange.interpolate (finiteNodes ν) (fun i => (ν i).point) v := by
  rw [nodeInterpolant_apply, CPolynomial.toPoly_add, CPolynomial.toPoly_smul, toPoly_finiteNodal,
    CPolynomial.CLagrange.cinterpolate_eq_interpolate, Polynomial.smul_eq_C_mul]

omit [DecidableEq R] in
/-- Mathlib's Lagrange interpolant over `s` has degree at most `#s − 1`, for all points: each
basis polynomial is a product of `#s − 1` factors of degree at most `1`. -/
private theorem natDegree_interpolate_le {ι : Type} [DecidableEq ι] (s : Finset ι)
    (x r : ι → R) : (Lagrange.interpolate s x r).natDegree ≤ s.card - 1 := by
  rw [Lagrange.interpolate_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  unfold Lagrange.basis
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ k ∈ s.erase i, (Lagrange.basisDivisor (x i) (x k)).natDegree
      ≤ ∑ _k ∈ s.erase i, 1 := Finset.sum_le_sum fun k _ => by
        unfold Lagrange.basisDivisor
        exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C _).le
    _ = s.card - 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hi]

/-- **The interpolant has degree at most `deg`**, for all nodes. `L` has degree at most one less
than the number of finite nodes, which is at most `deg + 1`. With no node at `∞` the term `a • N`
is `0`. With one or more, there are at most `deg` finite nodes, and `N` has degree at most
`deg`. -/
theorem degree_toPoly_nodeInterpolant_le (ν : Fin (deg + 1) → Node R) (v : Fin (deg + 1) → R) :
    (nodeInterpolant ν v).toPoly.degree ≤ deg := by
  rw [toPoly_nodeInterpolant]
  have hcard := card_finiteNodes_add_card_inftyNodes ν
  have hL := natDegree_interpolate_le (finiteNodes ν) (fun i => (ν i).point) v
  refine Polynomial.degree_le_of_natDegree_le
    ((Polynomial.natDegree_add_le _ _).trans (max_le ?_ (hL.trans (by omega))))
  by_cases hinf : inftyNodes ν = ∅
  · rw [hinf, Finset.sum_empty, Polynomial.C_0, zero_mul, Polynomial.natDegree_zero]
    exact Nat.zero_le _
  · have hpos := (Finset.nonempty_iff_ne_empty.mpr hinf).card_pos
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Lagrange.natDegree_nodal]
    omega

/-- **With distinct nodes, the interpolant takes the value `v i` at a finite node `ν i = pt x`**:
`N` vanishes there, and `L` takes the value `v i`. -/
theorem eval_toPoly_nodeInterpolant {ν : Fin (deg + 1) → Node R} (hν : Function.Injective ν)
    (v : Fin (deg + 1) → R) {i : Fin (deg + 1)} {x : R} (hi : ν i = .pt x) :
    (nodeInterpolant ν v).toPoly.eval x = v i := by
  have hmem : i ∈ finiteNodes ν := mem_finiteNodes.mpr (by simp [hi])
  have hx : x = (ν i).point := by rw [hi, Node.point_pt]
  have hN : (Lagrange.nodal (finiteNodes ν) fun i => (ν i).point).eval (ν i).point = 0 :=
    Lagrange.eval_nodal_at_node (v := fun i => (ν i).point) hmem
  have hL : (Lagrange.interpolate (finiteNodes ν) (fun i => (ν i).point) v).eval (ν i).point =
      v i :=
    Lagrange.eval_interpolate_at_node v (injOn_point_finiteNodes hν) hmem
  rw [toPoly_nodeInterpolant, Polynomial.eval_add, Polynomial.eval_mul, hx, hN, mul_zero,
    zero_add, hL]

/-- **When `ν j` is the only node at `∞`, the interpolant has the coefficient `v j` at
`X ^ deg`**: `N` is monic of degree `deg`, and `L` has degree less than `deg`. This needs no
hypothesis on the finite nodes. With distinct nodes, `inftyNodes_eq_singleton` gives the
condition from `ν j = ∞`. -/
theorem coeff_toPoly_nodeInterpolant {ν : Fin (deg + 1) → Node R} (v : Fin (deg + 1) → R)
    {j : Fin (deg + 1)} (hj : inftyNodes ν = {j}) :
    (nodeInterpolant ν v).toPoly.coeff deg = v j := by
  have hcard := card_finiteNodes_add_card_inftyNodes ν
  rw [hj, Finset.card_singleton] at hcard
  have hfin : (finiteNodes ν).card = deg := by omega
  have hN : (Lagrange.nodal (finiteNodes ν) fun i => (ν i).point).coeff deg = 1 := by
    have h :=
      (Lagrange.nodal_monic (s := finiteNodes ν) (v := fun i => (ν i).point)).coeff_natDegree
    rwa [Lagrange.natDegree_nodal, hfin] at h
  have hL : (Lagrange.interpolate (finiteNodes ν) (fun i => (ν i).point) v).coeff deg = 0 := by
    rcases Nat.eq_zero_or_pos deg with h0 | hpos
    · rw [Finset.card_eq_zero.mp (hfin.trans h0), Lagrange.interpolate_empty,
        Polynomial.coeff_zero]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((natDegree_interpolate_le _ _ _).trans_lt (by omega))
  rw [toPoly_nodeInterpolant, hj, Finset.sum_singleton,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, hN, hL, mul_one, add_zero]

/-- **The decoder of the values `v` at the nodes `ν`**: the interpolant `nodeInterpolant ν v`, as a
message of degree at most `deg`. It is the decoder of `Codec.evals ν`. The interpolant has degree
at most `deg` for all nodes (`degree_toPoly_nodeInterpolant_le`), and this bound is the proof in
the message. With distinct nodes it takes the values `v` at the nodes
(`evalNode_nodeInterpolate`), and it is the only message that does (`nodeInterpolate_eq_iff`). -/
def nodeInterpolate (ν : Fin (deg + 1) → Node R) (v : Fin (deg + 1) → R) : Message R deg :=
  ⟨nodeInterpolant ν v, by
    rw [CPolynomial.degree_toPoly]
    exact degree_toPoly_nodeInterpolant_le ν v⟩

/-- The decoded message is the interpolant, for all nodes. -/
theorem val_nodeInterpolate (ν : Fin (deg + 1) → Node R) (v : Fin (deg + 1) → R) :
    (nodeInterpolate ν v).val = nodeInterpolant ν v :=
  rfl

/-- **The Mathlib polynomial of the decoded message**, for all nodes:
`C a * nodal + interpolate` over the finite nodes, where `a` is the sum of the values at `∞`. -/
theorem toPoly_nodeInterpolate (ν : Fin (deg + 1) → Node R) (v : Fin (deg + 1) → R) :
    (nodeInterpolate ν v).val.toPoly =
      Polynomial.C (∑ i ∈ inftyNodes ν, v i) *
          Lagrange.nodal (finiteNodes ν) (fun i => (ν i).point) +
        Lagrange.interpolate (finiteNodes ν) (fun i => (ν i).point) v := by
  rw [val_nodeInterpolate, toPoly_nodeInterpolant]

/-- **With no node at `∞`, the decoded polynomial is Mathlib's Lagrange interpolant** of the values
`v` at the points of the nodes. It takes those values when the points are distinct. -/
theorem toPoly_nodeInterpolate_of_forall_ne_infty {ν : Fin (deg + 1) → Node R}
    (h : ∀ i, ν i ≠ .infty) (v : Fin (deg + 1) → R) :
    (nodeInterpolate ν v).val.toPoly =
      Lagrange.interpolate Finset.univ (fun i => (ν i).point) v := by
  rw [toPoly_nodeInterpolate, inftyNodes_eq_empty h, finiteNodes_eq_univ h, Finset.sum_empty,
    Polynomial.C_0, zero_mul, zero_add]

/-- **When `ν j` is the only node at `∞`, the decoded polynomial is `a • N + L`**, where `a = v j`,
`N = ∏ (X − xᵢ)` runs over the other nodes, and `L` is Mathlib's `Lagrange.interpolate` over the
other indices. The formula allows repeated finite points. When the finite points are distinct, `L`
takes the supplied values there. With distinct nodes, `inftyNodes_eq_singleton` gives the condition
from `ν j = ∞`. -/
theorem toPoly_nodeInterpolate_of_eq_infty {ν : Fin (deg + 1) → Node R}
    {j : Fin (deg + 1)} (hj : inftyNodes ν = {j}) (v : Fin (deg + 1) → R) :
    (nodeInterpolate ν v).val.toPoly =
      Polynomial.C (v j) * Lagrange.nodal (Finset.univ.erase j) (fun i => (ν i).point) +
        Lagrange.interpolate (Finset.univ.erase j) (fun i => (ν i).point) v := by
  rw [toPoly_nodeInterpolate, hj, finiteNodes_eq_erase_of_inftyNodes_eq hj, Finset.sum_singleton]

/-- **The decoded polynomial takes the sent values**: with distinct nodes, the message
`nodeInterpolate ν v` takes the value `v i` at the node `ν i`. -/
theorem evalNode_nodeInterpolate {ν : Fin (deg + 1) → Node R} (hν : Function.Injective ν)
    (v : Fin (deg + 1) → R) (i : Fin (deg + 1)) : evalNode (nodeInterpolate ν v) (ν i) = v i := by
  cases hi : ν i with
  | pt x =>
    rw [evalNode_pt, evaluate_eq_eval_toPoly, val_nodeInterpolate]
    exact eval_toPoly_nodeInterpolant hν v hi
  | infty =>
    rw [evalNode_infty, CPolynomial.coeff_toPoly, val_nodeInterpolate]
    exact coeff_toPoly_nodeInterpolant v (inftyNodes_eq_singleton hν hi)

omit [DecidableEq R] in
/-- **A message is determined by its values at distinct nodes.** Two polynomials of degree at
most `deg` with the same values at the nodes are equal. Their difference vanishes at the finite
nodes. With no node at `∞` these are `deg + 1` points. With one, they are `deg` points, and the
difference has degree less than `deg`, since its coefficient of `X ^ deg` is `0`. -/
theorem eq_of_forall_evalNode_eq {ν : Fin (deg + 1) → Node R} (hν : Function.Injective ν)
    {g h : Message R deg} (hgh : ∀ i, evalNode g (ν i) = evalNode h (ν i)) : g = h := by
  classical
  have hdeg (q : Message R deg) : q.val.toPoly.degree ≤ deg := by
    rw [← CPolynomial.degree_toPoly]
    exact q.property
  have hsub : (g.val.toPoly - h.val.toPoly).degree ≤ deg :=
    (Polynomial.degree_sub_le _ _).trans (max_le (hdeg g) (hdeg h))
  refine Subtype.ext (CPolynomial.toPoly_injective ?_)
  refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq
    ((finiteNodes ν).image fun i => (ν i).point) ?_ ?_
  · rw [Finset.card_image_of_injOn (injOn_point_finiteNodes hν)]
    have hcard := card_finiteNodes_add_card_inftyNodes ν
    by_cases hinf : ∃ j, ν j = .infty
    · obtain ⟨j, hj⟩ := hinf
      rw [inftyNodes_eq_singleton hν hj, Finset.card_singleton] at hcard
      rw [show (finiteNodes ν).card = deg by omega]
      refine (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun k hk => ?_
      rcases hk.eq_or_lt with rfl | hk
      · have hj' := hgh j
        rw [hj, evalNode_infty, evalNode_infty, CPolynomial.coeff_toPoly,
          CPolynomial.coeff_toPoly] at hj'
        rw [Polynomial.coeff_sub, hj', sub_self]
      · exact Polynomial.coeff_eq_zero_of_degree_lt (hsub.trans_lt (by exact_mod_cast hk))
    · simp only [not_exists] at hinf
      rw [inftyNodes_eq_empty hinf, Finset.card_empty, add_zero] at hcard
      rw [hcard]
      exact hsub.trans_lt (by exact_mod_cast Nat.lt_succ_self deg)
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' := hgh i
    cases hνi : ν i with
    | infty => exact absurd hνi (mem_finiteNodes.mp hi)
    | pt y =>
      rw [hνi, evalNode_pt, evalNode_pt, evaluate_eq_eval_toPoly, evaluate_eq_eval_toPoly] at hi'
      simpa only [Node.point_pt] using hi'

/-- **The decoded polynomial is the only polynomial of degree at most `deg` with the sent
values**: with distinct nodes, `nodeInterpolate ν v = g` exactly when `g` takes the value `v i`
at the node `ν i` for every `i`. -/
theorem nodeInterpolate_eq_iff {ν : Fin (deg + 1) → Node R} (hν : Function.Injective ν)
    (v : Fin (deg + 1) → R) (g : Message R deg) :
    nodeInterpolate ν v = g ↔ ∀ i, evalNode g (ν i) = v i :=
  ⟨fun h i => h ▸ evalNode_nodeInterpolate hν v i, fun h =>
    eq_of_forall_evalNode_eq hν fun i => (evalNode_nodeInterpolate hν v i).trans (h i).symm⟩

/-! ### The basis polynomials and the weights of a rule -/

/-- **The basis polynomial `Lᵢ` of the node `ν i`**: the decoding of the unit vector at `i`.
With distinct nodes, it takes the value `1` at `ν i` and `0` at the other nodes, `∞` included
(`evalNode_nodeBasis`). -/
def nodeBasis (ν : Fin (deg + 1) → Node R) (i : Fin (deg + 1)) : Message R deg :=
  nodeInterpolate ν (Pi.single i 1)

/-- With distinct nodes, the basis polynomial `Lᵢ` takes the value `1` at `ν i` and `0` at the
other nodes. -/
theorem evalNode_nodeBasis {ν : Fin (deg + 1) → Node R} (hν : Function.Injective ν)
    (i k : Fin (deg + 1)) : evalNode (nodeBasis ν i) (ν k) = Pi.single (M := fun _ => R) i 1 k :=
  evalNode_nodeInterpolate hν _ k

/-- **The decoder is linear**: the coefficient of `X ^ k` in `nodeInterpolate ν v` is the sum of
the values against the coefficients of the basis polynomials. This needs no hypothesis on the
nodes. -/
theorem coeff_nodeInterpolate (ν : Fin (deg + 1) → Node R) (v : Fin (deg + 1) → R)
    (k : Fin (deg + 1)) :
    (nodeInterpolate ν v).val.coeff k = ∑ i, v i * (nodeBasis ν i).val.coeff k := by
  simp only [nodeBasis, val_nodeInterpolate]
  rw [LinearMap.pi_apply_eq_sum_univ (nodeInterpolant ν) v, CPolynomial.coeff_toPoly,
    CPolynomial.toPoly_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : (fun j => if i = j then (1 : R) else 0) = Pi.single i 1 := by
    funext j
    rw [Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  rw [CPolynomial.toPoly_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    ← CPolynomial.coeff_toPoly, hs]

namespace Rule

/-- **The weight `wᵢ` of the rule `ρ` on the value at the node `ν i`**: the left side of the rule
at the basis polynomial `Lᵢ`. With distinct nodes, the rule is the sum of the values at the nodes
against these weights (`Rule.apply_eq_sum_nodeWeight`). -/
def nodeWeight (ρ : Rule R m) (ν : Fin (deg + 1) → Node R) (i : Fin (deg + 1)) : R :=
  ρ.apply (nodeBasis ν i)

/-- **The rule at a decoded polynomial**: `ρ.apply (nodeInterpolate ν v) = ∑ i, wᵢ * v i`. This
needs no hypothesis on the nodes, since the decoder is linear. -/
theorem apply_nodeInterpolate (ρ : Rule R m) (ν : Fin (deg + 1) → Node R)
    (v : Fin (deg + 1) → R) : ρ.apply (nodeInterpolate ν v) = ∑ i, ρ.nodeWeight ν i * v i := by
  have hb (i : Fin (deg + 1)) :
      ρ.nodeWeight ν i = ∑ k : Fin (deg + 1), (nodeBasis ν i).val.coeff k * ρ.coeffWeight k :=
    ρ.apply_eq_sum_coeff _
  rw [ρ.apply_eq_sum_coeff]
  simp only [hb, coeff_nodeInterpolate, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- **A rule is linear in the values at distinct nodes**: `ρ.apply g = ∑ i, wᵢ * g(ν i)`, where
`wᵢ = ρ.nodeWeight ν i`. With distinct nodes, `g` is the decoding of its values. -/
theorem apply_eq_sum_nodeWeight {ν : Fin (deg + 1) → Node R} (hν : Function.Injective ν)
    (ρ : Rule R m) (g : Message R deg) :
    ρ.apply g = ∑ i, ρ.nodeWeight ν i * evalNode g (ν i) := by
  have h : nodeInterpolate ν (fun i => evalNode g (ν i)) = g :=
    (nodeInterpolate_eq_iff hν _ g).mpr fun _ => rfl
  conv_lhs => rw [← h]
  exact ρ.apply_nodeInterpolate ν _

end Rule

/-! ### The codec `evals` -/

namespace Codec

/-- **The codec that sends the values at the nodes `ν`.** The prover sends `g(ν i)` for every
`i`, with the coefficient of `X ^ deg` at a node `∞`. The verifier decodes the values with
`nodeInterpolate`, which ignores the rule and the claim. With distinct nodes, the codec is lawful
for every rule (`evals_lawful`). It is reducible, so that its message type unfolds to
`Fin (deg + 1) → R`. -/
abbrev evals (ν : Fin (deg + 1) → Node R) : Codec R deg where
  Msg := Fin (deg + 1) → R
  encode g i := evalNode g (ν i)
  decode _ _ v := nodeInterpolate ν v

/-- The message of `evals ν` lists the values of `g` at the nodes. -/
@[simp]
theorem evals_encode (ν : Fin (deg + 1) → Node R) (g : Message R deg) (i : Fin (deg + 1)) :
    (evals ν).encode g i = evalNode g (ν i) :=
  rfl

/-- The decoder of `evals ν` interpolates the sent values, whatever the rule and the claim. -/
@[simp]
theorem evals_decode (ν : Fin (deg + 1) → Node R) (ρ : Rule R m) (t : R)
    (v : Fin (deg + 1) → R) : (evals ν).decode ρ t v = nodeInterpolate ν v :=
  rfl

/-- **`evals ν` is lawful for every rule**, when the nodes are distinct: the values of `g` at the
nodes decode to `g` (`nodeInterpolate_eq_iff`). -/
theorem evals_lawful {ν : Fin (deg + 1) → Node R} (hν : Function.Injective ν) (ρ : Rule R m) :
    (evals ν).Lawful ρ :=
  fun g => (nodeInterpolate_eq_iff hν _ g).mpr fun _ => rfl

/-! ### The codec `evalsOmit` -/

/-- **The codec that omits the value at the node `ν j`.** The prover sends the values at the
other `deg` nodes, in order. The verifier solves the identity `∑ i, wᵢ * vᵢ = t` of the rule
`ρ` at the claim `t` for the omitted value, `vⱼ = (t − ∑ i ≠ j, wᵢ * vᵢ) / wⱼ`, where
`wᵢ = ρ.nodeWeight ν i`, and decodes all `deg + 1` values as `evals ν` does. For all nodes, it
determines the rule exactly when `wⱼ ≠ 0` (`evalsOmit_determines_iff`). For distinct nodes, it is
lawful exactly when `wⱼ ≠ 0` (`evalsOmit_lawful_iff`). With repeated nodes, `wⱼ ≠ 0` does not
make it lawful. When `wⱼ = 0`, the field's `x / 0 = 0` keeps the decoder total. It is reducible,
so that its message type unfolds to `Fin deg → R`. -/
abbrev evalsOmit (ν : Fin (deg + 1) → Node R) (j : Fin (deg + 1)) : Codec R deg where
  Msg := Fin deg → R
  encode g := Fin.removeNth j fun i => evalNode g (ν i)
  decode ρ t msg := nodeInterpolate ν (Fin.insertNth j
    ((t - ∑ i, ρ.nodeWeight ν (j.succAbove i) * msg i) / ρ.nodeWeight ν j) msg)

variable {ν : Fin (deg + 1) → Node R} {j : Fin (deg + 1)}

/-- The message of `evalsOmit ν j` lists the values of `g` at the nodes other than `ν j`. -/
@[simp]
theorem evalsOmit_encode (ν : Fin (deg + 1) → Node R) (j : Fin (deg + 1)) (g : Message R deg)
    (i : Fin deg) : (evalsOmit ν j).encode g i = evalNode g (ν (j.succAbove i)) :=
  rfl

/-- **What `evalsOmit ν j` decodes**: the interpolant of the sent values, with the value
`(t − ∑ i ≠ j, wᵢ * vᵢ) / wⱼ` inserted at `ν j`. -/
theorem evalsOmit_decode (ν : Fin (deg + 1) → Node R) (j : Fin (deg + 1)) (ρ : Rule R m) (t : R)
    (msg : Fin deg → R) :
    (evalsOmit ν j).decode ρ t msg = nodeInterpolate ν (Fin.insertNth j
      ((t - ∑ i, ρ.nodeWeight ν (j.succAbove i) * msg i) / ρ.nodeWeight ν j) msg) :=
  rfl

/-- **`evalsOmit ν j` keeps the sent values**: with distinct nodes, the decoded polynomial takes
the value `msg i` at the node `ν (j.succAbove i)`, whatever the rule and the claim. -/
theorem evalNode_evalsOmit_decode_succAbove (hν : Function.Injective ν) (ρ : Rule R m) (t : R)
    (msg : Fin deg → R) (i : Fin deg) :
    evalNode ((evalsOmit ν j).decode ρ t msg) (ν (j.succAbove i)) = msg i := by
  rw [evalsOmit_decode, evalNode_nodeInterpolate hν, Fin.insertNth_apply_succAbove]

/-- **The value that `evalsOmit ν j` recovers**: with distinct nodes, the decoded polynomial takes
the value `(t − ∑ i ≠ j, wᵢ * vᵢ) / wⱼ` at the omitted node `ν j`. -/
theorem evalNode_evalsOmit_decode_self (hν : Function.Injective ν) (ρ : Rule R m) (t : R)
    (msg : Fin deg → R) :
    evalNode ((evalsOmit ν j).decode ρ t msg) (ν j) =
      (t - ∑ i, ρ.nodeWeight ν (j.succAbove i) * msg i) / ρ.nodeWeight ν j := by
  rw [evalsOmit_decode, evalNode_nodeInterpolate hν, Fin.insertNth_apply_same]

/-- **The rule at a polynomial that `evalsOmit ν j` decodes.** With `S = ∑ i ≠ j, wᵢ * vᵢ` the
sent values against their weights, the left side of the rule is `wⱼ * ((t − S) / wⱼ) + S`. This
needs no hypothesis on the nodes. -/
theorem apply_evalsOmit_decode (ν : Fin (deg + 1) → Node R) (j : Fin (deg + 1)) (ρ : Rule R m)
    (t : R) (msg : Fin deg → R) :
    ρ.apply ((evalsOmit ν j).decode ρ t msg) =
      ρ.nodeWeight ν j * ((t - ∑ i, ρ.nodeWeight ν (j.succAbove i) * msg i) / ρ.nodeWeight ν j) +
        ∑ i, ρ.nodeWeight ν (j.succAbove i) * msg i := by
  rw [evalsOmit_decode, Rule.apply_nodeInterpolate, Fin.sum_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

/-- **`evalsOmit ν j` determines the rule exactly when `wⱼ ≠ 0`**, with no hypothesis on the
nodes. Then every decoded polynomial satisfies the rule at the claim. Conversely, when `wⱼ = 0`,
the message `0` at the claim `1` decodes to a polynomial at which the rule is `0`. -/
theorem evalsOmit_determines_iff (ν : Fin (deg + 1) → Node R) (j : Fin (deg + 1))
    (ρ : Rule R m) : (evalsOmit ν j).Determines ρ ↔ ρ.nodeWeight ν j ≠ 0 := by
  constructor
  · intro h hw
    have h1 := h 1 (0 : Fin deg → R)
    rw [apply_evalsOmit_decode, hw] at h1
    simp at h1
  · intro hw t (msg : Fin deg → R)
    rw [apply_evalsOmit_decode, mul_div_assoc', mul_div_cancel_left₀ _ hw, sub_add_cancel]

/-- **`evalsOmit ν j` is lawful exactly when `wⱼ ≠ 0`**, when the nodes are distinct. When
`wⱼ ≠ 0`, the identity `ρ.apply g = ∑ i, wᵢ * g(ν i)` (`Rule.apply_eq_sum_nodeWeight`) gives back
the omitted value `g(ν j)`. When `wⱼ = 0`, the basis polynomial `Lⱼ` decodes to a polynomial with
value `0` at `ν j`, where `Lⱼ` has value `1`. -/
theorem evalsOmit_lawful_iff (hν : Function.Injective ν) (ρ : Rule R m) :
    (evalsOmit ν j).Lawful ρ ↔ ρ.nodeWeight ν j ≠ 0 := by
  constructor
  · intro h hw
    have h1 := congrArg (fun g => evalNode g (ν j)) (h (nodeBasis ν j))
    simp only at h1
    rw [evalNode_evalsOmit_decode_self hν, hw, div_zero, evalNode_nodeBasis hν,
      Pi.single_eq_same] at h1
    exact zero_ne_one h1
  · intro hw g
    have hval : (ρ.apply g - ∑ i, ρ.nodeWeight ν (j.succAbove i) *
        Fin.removeNth j (fun i => evalNode g (ν i)) i) / ρ.nodeWeight ν j = evalNode g (ν j) := by
      rw [div_eq_iff hw, Rule.apply_eq_sum_nodeWeight hν ρ g, Fin.sum_univ_succAbove _ j]
      simp only [Fin.removeNth_apply]
      ring
    have hins : Fin.insertNth j (evalNode g (ν j)) (Fin.removeNth j fun i => evalNode g (ν i)) =
        fun i => evalNode g (ν i) :=
      Fin.insertNth_self_removeNth j _
    change nodeInterpolate ν (Fin.insertNth j ((ρ.apply g - ∑ i, ρ.nodeWeight ν (j.succAbove i) *
        Fin.removeNth j (fun i => evalNode g (ν i)) i) / ρ.nodeWeight ν j)
        (Fin.removeNth j fun i => evalNode g (ν i))) = g
    rw [hval, hins]
    exact (nodeInterpolate_eq_iff hν _ g).mpr fun _ => rfl

end Codec

/-! ### Rounds and loops with evaluation codecs -/

namespace Summand

open Interactive Interaction OracleComp

variable (S : Summand R deg) {d : ℕ} (D : Fin d → R) {ν : Fin (deg + 1) → Node R}
  {j : Fin (deg + 1)}

/-- **Perfect completeness of one round with `evals ν`**, when the nodes are distinct, for every
type `W` of prover state and every invariant `inv` that fixing a variable keeps. The codec is
lawful for the grid rule (`Codec.evals_lawful`). -/
theorem roundWith_evals_perfectlyComplete (hν : Function.Injective ν) (k : ℕ) {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (hinv : S.IsFixInvariant inv) :
    Choreo.PerfectlyComplete (S.roundWith D (Codec.evals ν) k W) (S.relation D inv (k + 1))
      (S.relation D inv k) :=
  S.roundWith_perfectlyComplete D _ (Codec.evals_lawful hν _) k inv hinv

/-- **Completeness of one round with `evals ν` as an oracle reduction**, when the nodes are
distinct, with error `0` for every challenge oracle `oracle`. -/
theorem roundWith_evals_completeness (hν : Function.Injective ν) (k : ℕ) {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (hinv : S.IsFixInvariant inv)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (Codec.evals ν).roundProtocolSpec)) :
    (Choreo.oracleReduction (S.roundWith D (Codec.evals ν) k W)).completeness oracle
      (S.relation D inv (k + 1)) (S.relation D inv k) 0 :=
  S.roundWith_completeness D _ (Codec.evals_lawful hν _) k inv hinv oracle

/-- **Perfect completeness of the loop with `evals ν`**, when the nodes are distinct. -/
theorem sumcheckWith_evals_perfectlyComplete (hν : Function.Injective ν) (n : ℕ) {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (hinv : S.IsFixInvariant inv) :
    Choreo.PerfectlyComplete (S.sumcheckWith D (Codec.evals ν) n W) (S.relation D inv n)
      (S.relation D inv 0) :=
  S.sumcheckWith_perfectlyComplete D _ (Codec.evals_lawful hν _) n inv hinv

/-- **Completeness of the loop with `evals ν` as an oracle reduction**, when the nodes are
distinct, with error `0` for every challenge oracle `oracle`. -/
theorem sumcheckWith_evals_completeness (hν : Function.Injective ν) (n : ℕ) {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (hinv : S.IsFixInvariant inv)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles ((Codec.evals ν).sumcheckProtocolSpec n))) :
    (Choreo.oracleReduction (S.sumcheckWith D (Codec.evals ν) n W)).completeness oracle
      (S.relation D inv n) (S.relation D inv 0) 0 :=
  S.sumcheckWith_completeness D _ (Codec.evals_lawful hν _) n inv hinv oracle

/-- **Perfect completeness of one round with `evalsOmit ν j`**, when the nodes are distinct and
the grid rule's weight on the omitted value is not zero (`Codec.evalsOmit_lawful_iff`). -/
theorem roundWith_evalsOmit_perfectlyComplete (hν : Function.Injective ν)
    (hw : (Rule.grid D).nodeWeight ν j ≠ 0) (k : ℕ) {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (hinv : S.IsFixInvariant inv) :
    Choreo.PerfectlyComplete (S.roundWith D (Codec.evalsOmit ν j) k W) (S.relation D inv (k + 1))
      (S.relation D inv k) :=
  S.roundWith_perfectlyComplete D _ ((Codec.evalsOmit_lawful_iff hν _).mpr hw) k inv hinv

/-- **Completeness of one round with `evalsOmit ν j` as an oracle reduction**, when the nodes are
distinct and the grid rule's weight on the omitted value is not zero, with error `0` for every
challenge oracle `oracle`. -/
theorem roundWith_evalsOmit_completeness (hν : Function.Injective ν)
    (hw : (Rule.grid D).nodeWeight ν j ≠ 0) (k : ℕ) {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (hinv : S.IsFixInvariant inv)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (Codec.evalsOmit ν j).roundProtocolSpec)) :
    (Choreo.oracleReduction (S.roundWith D (Codec.evalsOmit ν j) k W)).completeness oracle
      (S.relation D inv (k + 1)) (S.relation D inv k) 0 :=
  S.roundWith_completeness D _ ((Codec.evalsOmit_lawful_iff hν _).mpr hw) k inv hinv oracle

/-- **Perfect completeness of the loop with `evalsOmit ν j`**, when the nodes are distinct and the
grid rule's weight on the omitted value is not zero. -/
theorem sumcheckWith_evalsOmit_perfectlyComplete (hν : Function.Injective ν)
    (hw : (Rule.grid D).nodeWeight ν j ≠ 0) (n : ℕ) {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (hinv : S.IsFixInvariant inv) :
    Choreo.PerfectlyComplete (S.sumcheckWith D (Codec.evalsOmit ν j) n W) (S.relation D inv n)
      (S.relation D inv 0) :=
  S.sumcheckWith_perfectlyComplete D _ ((Codec.evalsOmit_lawful_iff hν _).mpr hw) n inv hinv

/-- **Completeness of the loop with `evalsOmit ν j` as an oracle reduction**, when the nodes are
distinct and the grid rule's weight on the omitted value is not zero, with error `0` for every
challenge oracle `oracle`. -/
theorem sumcheckWith_evalsOmit_completeness (hν : Function.Injective ν)
    (hw : (Rule.grid D).nodeWeight ν j ≠ 0) (n : ℕ) {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (hinv : S.IsFixInvariant inv)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles ((Codec.evalsOmit ν j).sumcheckProtocolSpec n))) :
    (Choreo.oracleReduction (S.sumcheckWith D (Codec.evalsOmit ν j) n W)).completeness oracle
      (S.relation D inv n) (S.relation D inv 0) 0 :=
  S.sumcheckWith_completeness D _ ((Codec.evalsOmit_lawful_iff hν _).mpr hw) n inv hinv oracle

/-- **The check of a round with `evalsOmit ν j` always passes** when the grid rule's weight on the
omitted value is not zero, with no hypothesis on the nodes: the codec then determines the grid
rule (`Codec.evalsOmit_determines_iff`). A verifier that skips the check accepts the same
transcripts and outputs the same claim. -/
theorem check_roundWith_evalsOmit (hw : (Rule.grid D).nodeWeight ν j ≠ 0) (k : ℕ) (W : Type)
    (t : R) (x : S.Stmt (k + 1)) (o : (S.Oracle (k + 1)).Data) (msg : Fin deg → R) (r : R) :
    ((S.roundWith D (Codec.evalsOmit ν j) k W (t, x)).eval o ⟨msg, r, ⟨⟩⟩).1 = [⟨"sum", true⟩] :=
  S.check_roundWith_of_determines D _ ((Codec.evalsOmit_determines_iff ν j _).mpr hw) k W t x o
    msg r

/-- **When the nodes are the points of the grid, the decoded polynomial sums to the sent values**:
for distinct points `D`, the polynomial that `evals` decodes from the values `v` at `D` has the sum
`∑ i, v i` over `D`. -/
theorem sum_evaluate_nodeInterpolate_grid {D : Fin (deg + 1) → R} (hD : Function.Injective D)
    (v : Fin (deg + 1) → R) :
    ∑ i, evaluate R deg (nodeInterpolate (fun i => .pt (D i)) v) (D i) = ∑ i, v i :=
  Finset.sum_congr rfl fun i _ =>
    evalNode_nodeInterpolate (ν := fun i => .pt (D i)) (fun _ _ h => hD (Node.pt.inj h)) v i

/-- **A round with `evals` at the points of the grid checks that the sent values sum to the
claim.** For distinct points `D`, on the transcript `⟨v, r, ⟨⟩⟩` the round checks
`∑ i, v i = t` and outputs the claim `(g(r), S.fixStmt r x)`, where `g` is the polynomial of
degree at most `deg` with the values `v` at `D`. -/
theorem eval_roundWith_evals_grid (S : Summand R deg) {D : Fin (deg + 1) → R}
    (hD : Function.Injective D) (k : ℕ) (W : Type) (t : R) (x : S.Stmt (k + 1))
    (o : (S.Oracle (k + 1)).Data) (v : Fin (deg + 1) → R) (r : R) :
    (S.roundWith D (Codec.evals fun i => .pt (D i)) k W (t, x)).eval o ⟨v, r, ⟨⟩⟩ =
      ([⟨"sum", decide (∑ i, v i = t)⟩],
        (evaluate R deg (nodeInterpolate (fun i => .pt (D i)) v) r, S.fixStmt r x),
        (S.fixOracle r).f o) := by
  rw [eval_roundWith, eval_round, Codec.evals_decode, sum_evaluate_nodeInterpolate_grid hD]

end Summand

end Field

end Sumcheck.Relative
