/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
import ArkLib.Data.Lattices.CyclotomicRing.NormBounds.MultiplicationNorm
import ArkLib.Data.Lattices.CyclotomicRing.SubringEmbedding
import ArkLib.Data.Lattices.CyclotomicRing.Subfield.Basis

/-!
# The subring embedding from $\mathbb{Z}_{17}[Y]/(Y^2+1)$ into $\mathbb{Z}_{17}[X]/(X^8+1)$

The map $Y \mapsto X^4$ evaluated on small elements: coefficients move to the positions divisible
by $4$, an inverse pair maps to an inverse pair, the unit $Y$ maps to the unit $X^4$, and the
three centered norms of $3 + 15Y$ agree with those of its image. Under $Y \mapsto X^2$ into
$\mathbb{Z}_{17}[X]/(X^4+1)$, the negacyclic matrix of the image of $3 + 15Y$ holds two copies of
the negacyclic matrix of $3 + 15Y$, one at the even positions and one at the odd positions. So the
image has the multiplication norm of $3 + 15Y$. Extending scalars maps the unit
$Y$ to a unit over any field that receives $\mathbb{Z}_{17}$, and commutes with the embedding.
For $\beta = \alpha$ the map is the identity. For $\beta > \alpha$ the map $Y \mapsto X$ from
$\mathbb{Z}_{17}[Y]/(Y^8+1)$ to $\mathbb{Z}_{17}[X]/(X^2+1)$ is not multiplicative, so the
hypothesis $\beta \le \alpha$ of `subringEmbedding_mul` cannot be dropped.

Parts of this file were produced with Claude (Anthropic).
-/

namespace SubringEmbeddingTest

open ArkLib.Lattices.CyclotomicModulus

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The element $a + bY$ of $\mathbb{Z}_{17}[Y]/(Y^2+1)$. -/
private def lin (a b : ZMod 17) : Rq (powTwoCyclotomic (R := ZMod 17) 1) :=
  (Rq.powTwoCoeffEquiv 1).symm ![a, b]

/-- The coefficients of an element of $\mathbb{Z}_{17}[X]/(X^{2^\alpha}+1)$, as natural numbers
below $17$. -/
private def coeffs {α : ℕ} (x : Rq (powTwoCyclotomic (R := ZMod 17) α)) : List ℕ :=
  List.ofFn fun j : Fin (2 ^ α) => (x.val.coeff j).val

/-- info: [3, 0, 0, 0, 5, 0, 0, 0] -/
#guard_msgs in
#eval coeffs (subringEmbedding 1 3 (lin 3 5))

/-- info: [3, 0, 0, 0, 5, 0, 0, 0] -/
#guard_msgs in
#eval coeffs (subringEmbeddingHom (by decide : 1 ≤ 3) (lin 3 5))

/-! ### Units -/

/-- info: [1, 0] -/
#guard_msgs in
#eval coeffs (lin 1 1 * lin 9 8)

/-- info: [1, 0, 0, 0, 0, 0, 0, 0] -/
#guard_msgs in
#eval coeffs (subringEmbedding 1 3 (lin 1 1) * subringEmbedding 1 3 (lin 9 8))

/-- info: [0, 0, 0, 0, 1, 0, 0, 0] -/
#guard_msgs in
#eval coeffs (subringEmbedding 1 3 (Xpow (powTwoCyclotomic (R := ZMod 17) 1) 1))

/-- $Y$ is a unit of $\mathbb{Z}_{17}[Y]/(Y^2+1)$, with inverse $Y^3$. -/
private theorem isUnit_Xpow_one : IsUnit (Xpow (powTwoCyclotomic (R := ZMod 17) 1) 1) :=
  isUnit_iff_exists_inv.mpr ⟨Xpow _ 3, by
    rw [← Xpow_add, show 1 + 3 = 2 ^ (1 + 1) by norm_num, Xpow_conductor]⟩

example : IsUnit (subringEmbedding 1 3 (Xpow (powTwoCyclotomic (R := ZMod 17) 1) 1)) :=
  isUnit_subringEmbedding (by decide) isUnit_Xpow_one

-- The unit statement holds over any coefficient field `E`.
example {E : Type*} [Field E] [BEq E] [LawfulBEq E] [DecidableEq E]
    {c : Rq (powTwoCyclotomic (R := E) 1)} (hc : IsUnit c) : IsUnit (subringEmbedding 1 3 c) :=
  isUnit_subringEmbedding (by decide) hc

/-! ### Scalar extension -/

/-- info: [3, 5] -/
#guard_msgs in
#eval coeffs (extendScalars (RingHom.id (ZMod 17)) 1 (lin 3 5))

-- Extending scalars along `f : ZMod 17 →+* E` keeps the unit `Y` of the challenge subring a unit,
-- and embedding it afterwards gives a unit of `E[X]/(X^8+1)`.
example {E : Type*} [Field E] [BEq E] [LawfulBEq E] [DecidableEq E] (f : ZMod 17 →+* E) :
    IsUnit (extendScalars f 1 (Xpow (powTwoCyclotomic (R := ZMod 17) 1) 1)) :=
  isUnit_extendScalars f isUnit_Xpow_one

example {E : Type*} [Field E] [BEq E] [LawfulBEq E] [DecidableEq E] (f : ZMod 17 →+* E) :
    IsUnit
      (subringEmbedding 1 3 (extendScalars f 1 (Xpow (powTwoCyclotomic (R := ZMod 17) 1) 1))) :=
  isUnit_subringEmbedding (by decide) (isUnit_extendScalars f isUnit_Xpow_one)

example {E : Type*} [Field E] [BEq E] [LawfulBEq E] [DecidableEq E] (f : ZMod 17 →+* E) :
    subringEmbedding 1 3 (extendScalars f 1 (lin 3 5))
      = extendScalars f 3 (subringEmbedding 1 3 (lin 3 5)) :=
  subringEmbedding_extendScalars (by decide) f _

/-! ### Norms of $3 + 15Y$, whose centered coefficients are $3$ and $-2$ -/

/-- info: [5, 13, 3] -/
#guard_msgs in
#eval [Rq.l1Norm _ (lin 3 15), Rq.l2NormSq _ (lin 3 15), Rq.lInftyNorm _ (lin 3 15)]

/-- info: [5, 13, 3] -/
#guard_msgs in
#eval [Rq.l1Norm _ (subringEmbedding 1 3 (lin 3 15)),
  Rq.l2NormSq _ (subringEmbedding 1 3 (lin 3 15)),
  Rq.lInftyNorm _ (subringEmbedding 1 3 (lin 3 15))]

example : Rq.l1Norm _ (subringEmbedding 1 3 (lin 3 15)) = Rq.l1Norm _ (lin 3 15) :=
  Rq.l1Norm_subringEmbedding (by decide) _

example : Rq.l2NormSq _ (subringEmbedding 1 3 (lin 3 15)) = Rq.l2NormSq _ (lin 3 15) :=
  Rq.l2NormSq_subringEmbedding (by decide) _

example : Rq.lInftyNorm _ (subringEmbedding 1 3 (lin 3 15)) = Rq.lInftyNorm _ (lin 3 15) :=
  Rq.lInftyNorm_subringEmbedding (by decide) _

/-! ### The multiplication norm of $3 + 15Y$ -/

/-- The rows of an integer matrix. -/
private def rows {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : List (List ℤ) :=
  List.ofFn fun i => List.ofFn fun j => M i j

/-- info: [[3, 2], [-2, 3]] -/
#guard_msgs in
#eval rows (Rq.negacyclicMatrix (lin 3 15))

-- The image is `3 + 15 X ^ 2`. Rows and columns `0, 2` hold the matrix above, including the sign of
-- the wrap past `X ^ 4 = -1` in entry `(0, 2)`, and rows and columns `1, 3` hold a second copy.
/-- info: [[3, 0, 2, 0], [0, 3, 0, 2], [-2, 0, 3, 0], [0, -2, 0, 3]] -/
#guard_msgs in
#eval rows (Rq.negacyclicMatrix (subringEmbedding 1 2 (lin 3 15)))

example :
    (Rq.negacyclicMatrix (subringEmbedding 1 2 (lin 3 15))).submatrix
        (strideIndexEquiv (by decide : 1 ≤ 2)) (strideIndexEquiv (by decide : 1 ≤ 2))
      = Matrix.blockDiagonal fun _ => Rq.negacyclicMatrix (lin 3 15) :=
  Rq.negacyclicMatrix_subringEmbedding _ _

example : Rq.mulOpNorm (subringEmbedding 1 2 (lin 3 15)) = Rq.mulOpNorm (lin 3 15) :=
  Rq.mulOpNorm_subringEmbedding (by decide) _

example (c : Rq (powTwoCyclotomic (R := ZMod 17) 1)) :
    Rq.mulOpNorm (subringEmbedding 1 3 c) = Rq.mulOpNorm c :=
  Rq.mulOpNorm_subringEmbedding (by decide) c

/-! ### Equal dimensions and a larger source dimension -/

/-- info: [3, 5] -/
#guard_msgs in
#eval coeffs (subringEmbedding 1 1 (lin 3 5))

example : subringEmbedding 1 1 (lin 3 5) = lin 3 5 := subringEmbedding_self _

/-! Without `β ≤ α` the map is not multiplicative: in $\mathbb{Z}_{17}[Y]/(Y^8+1)$,
$Y^4 \cdot Y^4 = -1$, whose image is $-1$, while $Y^4$ maps to $X^4 = 1$ in
$\mathbb{Z}_{17}[X]/(X^2+1)$. -/

/-- The element $Y^4$ of $\mathbb{Z}_{17}[Y]/(Y^8+1)$. -/
private def bigY4 : Rq (powTwoCyclotomic (R := ZMod 17) 3) :=
  Xpow (powTwoCyclotomic (R := ZMod 17) 3) 4

/-- info: [16, 0] -/
#guard_msgs in
#eval coeffs (subringEmbedding 3 1 (bigY4 * bigY4))

/-- info: [1, 0] -/
#guard_msgs in
#eval coeffs (subringEmbedding 3 1 bigY4 * subringEmbedding 3 1 bigY4)

/-! ### Axioms -/

/--
info: 'ArkLib.Lattices.CyclotomicModulus.subringEmbedding_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms subringEmbedding_mul

/--
info: 'ArkLib.Lattices.CyclotomicModulus.subringEmbedding_coeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms subringEmbedding_coeff

/--
info: 'ArkLib.Lattices.CyclotomicModulus.subringEmbedding_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms subringEmbedding_injective

/--
info: 'ArkLib.Lattices.CyclotomicModulus.subringEmbedding_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms subringEmbedding_self

/--
info: 'ArkLib.Lattices.CyclotomicModulus.isUnit_subringEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isUnit_subringEmbedding

/--
info: 'ArkLib.Lattices.CyclotomicModulus.isUnit_extendScalars' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isUnit_extendScalars

/--
info: 'ArkLib.Lattices.CyclotomicModulus.subringEmbedding_extendScalars' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms subringEmbedding_extendScalars

/--
info: 'ArkLib.Lattices.CyclotomicModulus.Rq.l1Norm_subringEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rq.l1Norm_subringEmbedding

/--
info: 'ArkLib.Lattices.CyclotomicModulus.Rq.l2NormSq_subringEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rq.l2NormSq_subringEmbedding

/--
info: 'ArkLib.Lattices.CyclotomicModulus.Rq.lInftyNorm_subringEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rq.lInftyNorm_subringEmbedding

/--
info: 'ArkLib.Lattices.CyclotomicModulus.Rq.negacyclicMatrix_subringEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rq.negacyclicMatrix_subringEmbedding

/--
info: 'ArkLib.Lattices.CyclotomicModulus.Rq.mulOpNorm_subringEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rq.mulOpNorm_subringEmbedding

end SubringEmbeddingTest
