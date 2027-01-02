/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Commitments.Functional.Hachi.EvalSplit
public import ArkLib.Data.Lattices.CyclotomicRing.PowTwo
public import ArkLib.Data.Lattices.CyclotomicRing.Subfield.Bijectivity

/-!
# Akita evaluation by trace

For one group, `PackedPoint` derives the position, block and packing weights
in (66), (95) and (96) from the split point (65) of [DBKVBGLZT26].
`PackedPoint.trace_eq_iff` characterizes the functional (97) by the trace
identity after clearing the unit denominator `d_A / k`. Given the packed weights,
`scaledTrace` computes the left side of this identity in the inner ring.

`PackedPoint.row_eq_eval` identifies the row (98) on the partials (66) with the
multilinear evaluation of the decoded table. This identity depends on the
ring degree, the number of positions per block and the stored block count.
It does not require commitments or a fold.

The weights are computed in the inner ring and proved to lie in the fixed
subring. To decode a coordinate, pair the ring element with a unit vector
and divide by the trace scale in the coefficient field. The inverse of
`psiLinearEquiv` is used only in proofs.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
    Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial
    Commitment Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

open ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus CompPoly CMlPolynomialEval

namespace Akita

variable (q κ α : ℕ) [Fact (Nat.Prime q)]

/-- The scalar subring with scalar degree `2 ^ κ` in a ring of degree `2 ^ α`. -/
abbrev PackedScalar : Type := fixedSubring (R := ZMod q) α (2 ^ κ)

/-- A split point for `b` stored blocks of `n` entries each, with packing on the low bits. -/
structure PackedPoint (n b : ℕ) where
  /-- Two must be invertible in the coefficient field. -/
  h2 : (2 : ZMod q) ≠ 0
  /-- The subgroup and packing maps require twice the scalar degree to divide the ring degree. -/
  hk : 2 * 2 ^ κ ∣ 2 ^ α
  /-- Number of position variables. -/
  posBits : ℕ
  /-- Number of block variables, including the space for padding. -/
  blockBits : ℕ
  /-- A stored block contains one ring element for each Boolean position. -/
  entries : n = 2 ^ posBits
  /-- The stored blocks occupy a prefix of the block cube. -/
  blocks : b ≤ 2 ^ blockBits
  /-- Point for the coordinates packed into a single ring element. -/
  pack : Vector (PackedScalar q κ α) (α - κ)
  /-- Point within a block. -/
  position : Vector (PackedScalar q κ α) posBits
  /-- Point across blocks. -/
  block : Vector (PackedScalar q κ α) blockBits

variable {q κ α} {n b : ℕ}

/-- The unnormalized trace of the partial against the conjugate of the packed weights.
For weights from an admissible point the result is its observation scaled by `d_A / k`. -/
def scaledTrace (α kBits : ℕ) (z packed : PrimePowTwoRing q α) : PrimePowTwoRing q α :=
  traceHComp α (2 ^ kBits) (z * galoisAut (primePowTwoModulus q α) (conjExp α) packed)

namespace PackedPoint

variable (ρ : PackedPoint q κ α n b)

/-- Concatenate the variables from least to most significant in CompPoly's order. -/
def point : Vector (PackedScalar q κ α) (α - κ + ρ.posBits + ρ.blockBits) :=
  (ρ.pack ++ ρ.position) ++ ρ.block

/-- The packing axis indexes exactly the coordinates of `ψ`. -/
theorem width (ρ : PackedPoint q κ α n b) :
    2 ^ α / 2 ^ κ = 2 ^ (α - κ) :=
  Nat.pow_div (Nat.le_of_succ_le (succ_le_of_two_mul_two_pow_dvd ρ.hk)) Nat.two_pos

private theorem weight_eq {n : ℕ} (v : Vector (PackedScalar q κ α) n) (i : Fin (2 ^ n)) :
    (∏ j : Fin n, if (BitVec.ofFin i).getLsb j then (v.get j).val else 1 - (v.get j).val) =
      ((lagrangeBasis v).get i).val := by
  rw [Hachi.lagrangeBasis_get]
  simp [apply_ite]

/-- Evaluate one Lagrange basis weight using the arithmetic of the inner ring. -/
def equalityWeight {n : ℕ} (v : Vector (PackedScalar q κ α) n) (i : Fin (2 ^ n)) :
    PackedScalar q κ α :=
  ⟨∏ j : Fin n, if (BitVec.ofFin i).getLsb j then (v.get j).val else 1 - (v.get j).val, by
    rw [weight_eq]
    exact ((lagrangeBasis v).get i).property⟩

/-- The computed weight agrees with the scalar Lagrange basis at the same index. -/
theorem equalityWeight_eq {n : ℕ} (v : Vector (PackedScalar q κ α) n) (i : Fin (2 ^ n)) :
    equalityWeight v i = (lagrangeBasis v).get i := Subtype.ext (weight_eq v i)

/-- Position weights for the partial, embedded into the inner ring. -/
def positionWeights :
    PolyVec (PrimePowTwoRing q α) n :=
  fun x ↦ equalityWeight ρ.position (finCongr ρ.entries x)

/-- Block weights restricted to the stored blocks. -/
def blockWeights : PolyVec (PackedScalar q κ α) b :=
  fun i ↦ equalityWeight ρ.block (i.castLE ρ.blocks)

/-- Equality weights in the coordinate order of `ψ`. -/
def packWeights :
    PolyVec (PackedScalar q κ α) (2 ^ α / 2 ^ κ) :=
  fun u ↦ equalityWeight ρ.pack (finCongr ρ.width u)

private theorem scaledTrace_eq_iff_dot (ρ : PackedPoint q κ α n b)
    (w : PolyVec (PackedScalar q κ α) (2 ^ α / 2 ^ κ))
    (z : PrimePowTwoRing q α) (y : PackedScalar q κ α) :
    scaledTrace α κ z (psi α (2 ^ κ) w) =
      (2 ^ α / 2 ^ κ) • (y : PrimePowTwoRing q α) ↔
    dot w ((psiLinearEquiv q _ κ ρ.h2 ρ.hk).symm z) = y := by
  let e := psiLinearEquiv q α κ ρ.h2 ρ.hk
  have h := traceH_psi_mul_conj_eq_iff _ κ ρ.h2 ρ.hk (e.symm z) w y
  have hz : psi α (2 ^ κ) (e.symm z) = z := e.apply_symm_apply z
  rw [scaledTrace, traceHComp_eq]
  rw [hz, ← dot_eq_sum, dot_comm] at h
  exact h

private theorem normalize (ρ : PackedPoint q κ α n b) (x : PrimePowTwoRing q α) :
    ((2 ^ (α - κ) : ZMod q)⁻¹).val •
      ((2 ^ α / 2 ^ κ) • x) = x := by
  let Φ := primePowTwoModulus q α
  let f : ZMod q →+* Φ.Rq :=
    (Rq.equivQuotient Φ).symm.toRingHom.comp (algebraMap (ZMod q) Φ.CyclotomicRing)
  have h := congrArg f (inv_mul_cancel₀ (pow_ne_zero (α - κ) ρ.h2))
  rw [← ZMod.natCast_zmod_val ((2 ^ (α - κ) : ZMod q)⁻¹),
    map_mul, map_natCast, map_pow, map_ofNat, map_one] at h
  rw [ρ.width, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, h, one_mul]

/-- Pair a ring element with scalar weights using the normalized trace. -/
def traceDot
    (w : PolyVec (PackedScalar q κ α) (2 ^ α / 2 ^ κ))
    (z : PrimePowTwoRing q α) : PackedScalar q κ α :=
  ⟨((2 ^ (α - κ) : ZMod q)⁻¹).val •
      scaledTrace α κ z (psi α (2 ^ κ) w), by
    rw [(ρ.scaledTrace_eq_iff_dot w z _).mpr rfl, ρ.normalize]
    exact Subtype.property _⟩

/-- Trace pairing computes a dot product with the coordinates of the inverse packing map. -/
theorem traceDot_eq
    (w : PolyVec (PackedScalar q κ α) (2 ^ α / 2 ^ κ))
    (z : PrimePowTwoRing q α) :
    ρ.traceDot w z = dot w ((psiLinearEquiv q _ κ ρ.h2 ρ.hk).symm z) := by
  apply Subtype.ext
  simp only [traceDot, (ρ.scaledTrace_eq_iff_dot w z _).mpr rfl, ρ.normalize]

/-- The normalized trace against the packed equality weights. -/
def observe :
    PrimePowTwoRing q α →ₗ[PackedScalar q κ α] PackedScalar q κ α where
  toFun := ρ.traceDot ρ.packWeights
  map_add' x y := by simp only [traceDot_eq, map_add, dot_add_right]
  map_smul' c z := by
    simp only [traceDot_eq, map_smul]
    exact dot_scalarVecMul c _ _

/-- The functional takes the inner product of the packing weights with the unpacked values. -/
theorem observe_apply (z : PrimePowTwoRing q α) :
    ρ.observe z = ∑ u, ρ.packWeights u * (psiLinearEquiv q _ κ ρ.h2 ρ.hk).symm z u :=
  (ρ.traceDot_eq ρ.packWeights z).trans (dot_eq_sum _ _)

/-- The trace against the conjugate of the packed weights determines the observation uniquely. -/
theorem trace_eq_iff (z : PrimePowTwoRing q α) (y : PackedScalar q κ α) :
    scaledTrace α κ z (psi α (2 ^ κ) ρ.packWeights) =
      (2 ^ α / 2 ^ κ) • (y : PrimePowTwoRing q α) ↔
    ρ.observe z = y := by
  rw [ρ.scaledTrace_eq_iff_dot, ρ.observe_apply, dot_eq_sum]

variable (m : Fin b →
  PolyVec (PrimePowTwoRing q α) n)

/-- A scalar unit vector for extracting a single packing coordinate. -/
def unitWeight (u j : Fin (2 ^ α / 2 ^ κ)) : PackedScalar q κ α :=
  ⟨if j = u then 1 else 0, by split <;> simp⟩

/-- A single trace pairing recovers the selected coordinate of the inverse packing map. -/
theorem traceDot_unitWeight (z : PrimePowTwoRing q α)
    (u : Fin (2 ^ α / 2 ^ κ)) :
    ρ.traceDot (unitWeight u) z = (psiLinearEquiv q _ κ ρ.h2 ρ.hk).symm z u := by
  have h : (unitWeight (q := q) u : _ → PackedScalar q κ α) = Pi.single u 1 := by
    funext j
    apply Subtype.ext
    by_cases hj : j = u <;> simp [hj, unitWeight]
  rw [h, traceDot_eq, dot_eq_sum]
  simp [Pi.single_apply]

/-- Unpack the stored ring elements and extend the table by zero over absent blocks. -/
def decode :
    CMlPolynomialEval (PackedScalar q κ α) (α - κ + ρ.posBits + ρ.blockBits) :=
  Vector.ofFn fun j ↦
    let (i, v) := (Hachi.splitEquiv (α - κ + ρ.posBits) ρ.blockBits).symm j
    if hi : i.val < b then
      let (x, u) := (Hachi.splitEquiv (α - κ) ρ.posBits).symm v
      ρ.traceDot (unitWeight ((finCongr ρ.width).symm u))
        (m ⟨i.val, hi⟩ ((finCongr ρ.entries).symm x))
    else ⟨0, by simp⟩

/-- Reading a stored cell in block, position and packing order gives its `ψ⁻¹` coordinate. -/
theorem decode_get (i : Fin b) (x : Fin n)
    (u : Fin (2 ^ α / 2 ^ κ)) :
    (ρ.decode m).get (Hachi.splitEquiv _ _ (i.castLE ρ.blocks,
      Hachi.splitEquiv _ _ (finCongr ρ.entries x, finCongr ρ.width u))) =
    (psiLinearEquiv q _ κ ρ.h2 ρ.hk).symm (m i x) u := by
  simp [decode, i.isLt, traceDot_unitWeight]

/-- All coordinates of an absent block are zero. -/
theorem decode_padding (i : Fin (2 ^ ρ.blockBits))
    (j : Fin (2 ^ (α - κ + ρ.posBits)))
    (hi : b ≤ i.val) :
    (ρ.decode m).get (Hachi.splitEquiv _ _ (i, j)) = 0 := by
  simp [decode, Nat.not_lt.mpr hi]

private theorem observe_partial
    (v : PolyVec (PrimePowTwoRing q α) n) :
    ρ.observe (dot ρ.positionWeights v) =
    ∑ x, (lagrangeBasis ρ.position).get (finCongr ρ.entries x) * ρ.observe (v x) := by
  rw [dot_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  unfold positionWeights
  rw [equalityWeight_eq]
  exact ρ.observe.map_smul ((lagrangeBasis ρ.position).get (finCongr ρ.entries x)) (v x)

private theorem sum_split {R : Type} [AddCommMonoid R] {l h : ℕ}
    (f : Fin (2 ^ (l + h)) → R) :
    ∑ j, f j = ∑ i, ∑ v, f (Hachi.splitEquiv l h (i, v)) := by
  rw [← Equiv.sum_comp (Hachi.splitEquiv l h) f, Fintype.sum_prod_type]

/-- Block-weighted observations evaluate one decoded table at the split point. -/
theorem row_eq_eval :
    dot ρ.blockWeights (fun i ↦ ρ.observe (dot ρ.positionWeights (m i))) =
      (ρ.decode m).eval ρ.point := by
  rw [dot_eq_sum, Hachi.evalEval_eq_sum, sum_split]
  refine Fintype.sum_of_injective _ (Fin.castLE_injective ρ.blocks) _ _ ?_ ?_
  · intro i hi
    have absent : b ≤ i.val :=
      Nat.le_of_not_gt fun h ↦ hi ⟨⟨i.val, h⟩, rfl⟩
    simp [decode_padding ρ m i _ absent]
  intro i
  rw [observe_partial, Finset.mul_sum, sum_split]
  refine Fintype.sum_equiv (finCongr ρ.entries) _ _ fun x ↦ ?_
  rw [observe_apply, Finset.mul_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (finCongr ρ.width) _ _ fun u ↦ ?_
  rw [decode_get, point, Hachi.lagrangeBasis_split, Hachi.lagrangeBasis_split]
  simp only [blockWeights, packWeights, equalityWeight_eq]
  ac_rfl

end PackedPoint

end Akita
