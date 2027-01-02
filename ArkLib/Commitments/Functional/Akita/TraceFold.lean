/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Commitments.Functional.Hachi.Gadget.Core
public import ArkLib.Commitments.Functional.Hachi.RingSwitch.LiftRelations
public import ArkLib.ProofSystem.RingSwitching.Lift.Batching
public import ArkLib.ProofSystem.VanishingCheck.DigitRangeFusion

/-!
# The uncompressed evaluation-trace fold

The uncompressed path of Figure 5 has four ring families and one scalar equation.
Here there is one group and one claim. The group uses evaluation trace, so the fold
and inner equations share the full ring. The outer and opening matrices use consecutive
blocks of the same digits in their own dimensions. The blocks need no ring embedding.

## Reading the table

The main prefix in (75) has three consecutive segments. In each native block
the coefficient varies fastest, then the digit. The exponents `p.a`, `p.b` and
`p.d` give the ring dimensions d_A, d_B and d_D as powers of two.

| Start | Digits | Reads from the same segment |
| --- | --- | --- |
| `0` | Response ẑ | `responseRead` for both full-ring equations |
| `partialStart` | Partials ê | `partialRead` for the fold and scalar, `openingRead` for D |
| `innerStart` | Inner images t̂ | `innerRead` for A, `outerRead` for B |

## Figure 5 in row order

1. `Instance.Holds.evaluation` checks (103). The challenge-weighted partials
   equal the position-weighted response after applying the source gadget.
2. `Instance.Holds.inner` checks (104). The same challenges combine the inner
   images, and A reads the same response as in (103). In the lift (114), the
   inner residual is A·z minus the challenge-weighted images, then minus the
   modulus times the quotient. The fold in (115) takes the challenge sum first.
3. `Instance.Holds.outer` checks (105). Each slice reuses B on the raw inner
   digits. A short slice supplies zero columns up to the common width.
4. `Instance.Holds.opening` checks (106). D reads the raw partial digits once,
   across all blocks. Compression depth zero leaves no chain rows.
5. `Opening.Holds` checks (101) for one claim. `block` supplies χ_blk, `basis`
   supplies the values of the trace on monomials and `scale` supplies θ.
   `value` is the scaled target. This row has no quotient.

## Results and scope

* `Instance.equations_iff` relates the ordered rows to the matrix equations (103)–(106).
  The outer slices use the floor boundaries in (43) and zero padding in (44).
* `Opening.scalar_iff` relates the scalar row to (101) with single-claim weight one.
  The caller supplies the scaled target, position and block weights, scale and values
  of the trace functional on the monomial basis. The caller also supplies the
  matrices. These inputs need separate checks against the transcript. For
  example, zero basis values and a zero target satisfy (101) on every table.

The reads implement (346)–(347) on the main prefix (75) of (76). This file defines the
equations for a given table. It does not check digit ranges or derive the public data
from a commitment or a reduction transcript.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
  Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based
  Polynomial Commitment Scheme*][DBKVBGLZT26], §§4, 5.5, 7.1–7.2 and Appendix L.2.

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace Akita.TraceFold

open ArkLib.Lattices ArkLib.Lattices.Ajtai ArkLib.Lattices.Ajtai.InnerOuter
open ArkLib.Lattices.CyclotomicModulus RingSwitching.Lift RingSwitching.Lift.Batching
open VanishingCheck.DigitRange.Fusion (Cube)

/-- Radix and actual number of digits in a coefficient. -/
structure Encoding where
  /-- The digit base. -/
  base : ℕ
  /-- Digits per coefficient. -/
  depth : ℕ+
  /-- Schedule convention on natural numbers. The radix may vanish modulo the prime. -/
  valid : 1 < base

/-- One opening group and one claim. The outer and opening rings divide the full
dimension. Their matrix widths follow from the two factorizations. -/
structure Shape where
  /-- Logarithm of the full ring dimension. -/
  a : ℕ
  /-- Logarithm of the outer ring dimension. -/
  b : ℕ
  /-- Logarithm of the opening ring dimension. -/
  d : ℕ
  /-- Each outer block fits in a full ring element. -/
  outer_le : b ≤ a
  /-- Each opening block fits in a full ring element. -/
  opening_le : d ≤ a
  /-- Number of source blocks. -/
  blocks : ℕ+
  /-- Source positions per block. -/
  positions : ℕ+
  /-- Logarithm of the number of consecutive outer slices. -/
  sliceBits : ℕ
  /-- No slice is empty. -/
  slices_le : 2 ^ sliceBits ≤ blocks.val
  /-- Number of inner rows. -/
  nA : ℕ+
  /-- Number of outer rows per slice. -/
  nB : ℕ+
  /-- Number of shared opening rows. -/
  nD : ℕ+
  /-- Source encoding, with depth one for an identity source map. -/
  source : Encoding
  /-- Encoding of the folded response. -/
  response : Encoding
  /-- Encoding of the partials and inner images. -/
  opening : Encoding

namespace Shape

variable (p : Shape)

/-- Width of the inner matrix, including the source digit axis. -/
def mA : ℕ := p.positions.val * p.source.depth.val

/-- Number of times the same outer matrix is applied. -/
def slices : ℕ := 2 ^ p.sliceBits

/-- Every slice reserves space for this many blocks. -/
def perSlice : ℕ := (p.blocks.val + p.slices - 1) / p.slices

/-- Number of outer ring columns per source block. -/
def perBlock : ℕ := p.nA.val * 2 ^ (p.a - p.b) * p.opening.depth.val

/-- Width of the common outer matrix. -/
def mB : ℕ := p.perSlice * p.perBlock

/-- Exact width of the unsliced opening matrix. -/
def mD : ℕ := p.blocks.val * 2 ^ (p.a - p.d) * p.opening.depth.val

/-- Start of the partial digits after the response. -/
def partialStart : ℕ := p.mA * p.response.depth.val * 2 ^ p.a

/-- Start of the inner-image digits after the partials. -/
def innerStart : ℕ := p.partialStart + p.mD * 2 ^ p.d

/-- End of the three main segments and start of the quotient digits. -/
def quotientStart : ℕ := p.innerStart + p.blocks.val * p.perBlock * 2 ^ p.b

/-- The fold row, the inner rows, all slices of the outer matrix and the opening rows. -/
def ringCount : ℕ := 1 + (p.nA.val + (p.slices * p.nB.val + p.nD.val))

/-- Native exponents in row order, independent of table size or matrix entries. -/
def exponent : Fin p.ringCount → ℕ :=
  Fin.append (fun _ : Fin 1 ↦ p.a) (Fin.append (fun _ : Fin p.nA.val ↦ p.a)
    (Fin.append (fun _ : Fin (p.slices * p.nB.val) ↦ p.b) (fun _ : Fin p.nD.val ↦ p.d)))

end Shape

variable {q : ℕ} [Fact (Nat.Prime q)] {k : ℕ}

/-- The native ring of dimension `2^e` over the prime field. -/
abbrev Native (q : ℕ) [Fact (Nat.Prime q)] (e : ℕ) := Rq (powTwoCyclotomic (R := ZMod q) e)

/-- One public coefficient read for each position in a native ring element. -/
abbrev Column (q : ℕ) [Fact (Nat.Prime q)] (k e : ℕ) :=
  Reads (ZMod q) (Cube k) (powTwoCyclotomic (R := ZMod q) e).φ.natDegree

/-- Select a digit in Boolean order. An address outside the cube reads as zero.
A complete plan requires room for the main prefix and all quotient segments. -/
def cell (q k : ℕ) (pos : ℕ) (x : Cube k) : ZMod q :=
  if (finFunctionFinEquiv x).val = pos then 1 else 0

/-- Recompose full coefficient `j` of value `i`, whose digits are grouped in native
blocks of width `width`. The coefficient index changes fastest, then the digit. -/
def recompose (q k start width parts : ℕ) (enc : Encoding) (i j : ℕ) (x : Cube k) :
    ZMod q :=
  ∑ u : Fin enc.depth.val, (enc.base : ZMod q) ^ u.val *
    cell q k (start + ((i * parts + j / width) * enc.depth.val + u.val) * width + j % width) x

variable (p : Shape)

/-- Response column. The source digit index is part of `j`. -/
def responseRead (j : Fin p.mA) : Column q k p.a :=
  fun l ↦ recompose q k 0 (2 ^ p.a) 1 p.response j.val l.val

/-- The full-ring view of a partial splits into consecutive opening blocks. -/
def partialRead (i : Fin p.blocks.val) : Column q k p.a :=
  fun l ↦ recompose q k p.partialStart (2 ^ p.d) (2 ^ (p.a - p.d)) p.opening i.val l.val

/-- The inner equation reads one full-ring inner image per block and inner row. -/
def innerRead (r : Fin p.nA.val) (i : Fin p.blocks.val) : Column q k p.a :=
  fun l ↦ recompose q k p.innerStart (2 ^ p.b) (2 ^ (p.a - p.b)) p.opening
    (i.val * p.nA.val + r.val) l.val

/-- One opening matrix column reads a native block of digits without recomposition. -/
def openingRead (j : Fin p.mD) : Column q k p.d :=
  fun l ↦ cell q k (p.partialStart + j.val * 2 ^ p.d + l.val)

/-- First block of a slice or the exclusive endpoint for the last slice. -/
def boundary (s : ℕ) : ℕ := s * p.blocks.val / p.slices

private theorem slices_pos : 0 < p.slices := pow_pos (by decide) _

/-- The first slice starts at block zero. -/
theorem boundary_zero : boundary p 0 = 0 := by simp [boundary]

/-- The last slice ends just after the final block. -/
theorem boundary_end : boundary p p.slices = p.blocks.val :=
  Nat.mul_div_cancel_left _ (slices_pos p)

/-- Every slice contains a block, since there are at most as many slices as blocks. -/
theorem boundary_lt (s : ℕ) : boundary p s < boundary p (s + 1) := by
  apply (Nat.le_div_iff_mul_le (slices_pos p)).mpr
  rw [Nat.succ_mul, Nat.succ_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) p.slices_le

/-- The ceiling width suffices even for the longer slices. -/
theorem boundary_le (s : ℕ) : boundary p (s + 1) ≤ boundary p s + p.perSlice := by
  have hs := slices_pos p
  have hb : p.blocks.val ≤ p.perSlice * p.slices := by
    have h := Nat.lt_div_mul_add (a := p.blocks.val + p.slices - 1) hs
    unfold Shape.perSlice
    omega
  apply (Nat.div_le_iff_le_mul hs).mpr
  rw [Nat.succ_mul, Nat.add_mul]
  have h := Nat.lt_div_mul_add (a := s * p.blocks.val) hs
  unfold boundary
  omega

/-- The floor boundaries assign each block to exactly one slice. -/
theorem unique_slice (i : Fin p.blocks.val) :
    ∃! s : Fin p.slices, boundary p s.val ≤ i.val ∧ i.val < boundary p (s.val + 1) := by
  have mono : StrictMono (boundary p) := strictMono_nat_of_lt_succ (boundary_lt p)
  have hex : ∃ n, i.val < boundary p n := ⟨p.slices, by rw [boundary_end]; exact i.isLt⟩
  have lt := Nat.find_spec hex
  have pos : 0 < Nat.find hex := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, boundary_zero] at lt
    omega
  have le := Nat.find_min' hex (show i.val < boundary p p.slices by
    rw [boundary_end]; exact i.isLt)
  refine ⟨⟨Nat.find hex - 1, by omega⟩, ⟨?_, ?_⟩, ?_⟩
  · exact le_of_not_gt (Nat.find_min hex (by dsimp; omega))
  · simpa only [Nat.sub_add_cancel pos] using lt
  · rintro s ⟨hs, ht⟩
    have hlo := Nat.find_min' hex ht
    have hhi := mono.lt_iff_lt.mp (lt_of_le_of_lt hs lt)
    apply Fin.ext
    dsimp
    omega

/-- A slice reads the inner digits in block order. Short slices end with zero columns
even when the next block exists in the table. -/
def outerRead (s : Fin p.slices) (j : Fin p.mB) : Column q k p.b :=
  let i := boundary p s.val + j.val / p.perBlock
  if i < boundary p (s.val + 1) then
    fun l ↦ cell q k (p.innerStart + (i * p.perBlock + j.val % p.perBlock) * 2 ^ p.b + l.val)
  else 0

/-- Every native column of a block in the slice occurs at its local index. -/
theorem outerRead_block (s : Fin p.slices) (i : Fin p.blocks.val)
    (hlo : boundary p s.val ≤ i.val) (hhi : i.val < boundary p (s.val + 1))
    (r : Fin p.perBlock) :
    ∃ j : Fin p.mB, j.val = (i.val - boundary p s.val) * p.perBlock + r.val ∧
      outerRead (q := q) (k := k) p s j = fun l ↦
        cell q k (p.innerStart + (i.val * p.perBlock + r.val) * 2 ^ p.b + l.val) := by
  have hr := Nat.zero_lt_of_lt r.isLt
  let t := i.val - boundary p s.val
  have ht : t < p.perSlice := by
    have := boundary_le p s.val
    unfold t
    omega
  have hj : t * p.perBlock + r.val < p.mB := by
    have h := Nat.mul_le_mul_right p.perBlock ht
    rw [Nat.succ_mul] at h
    exact lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _) h
  refine ⟨⟨_, hj⟩, rfl, ?_⟩
  have hi : boundary p s.val + (t * p.perBlock + r.val) / p.perBlock = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
    exact Nat.add_sub_of_le hlo
  have hm : (t * p.perBlock + r.val) % p.perBlock = r.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  simp only [outerRead, hi, ite_eq_left hhi, hm]

/-- Selecting an in-bounds cell recovers that digit, in little-endian cube order. -/
theorem cell_apply (w : Cube k → ZMod q) (i : Fin (2 ^ k)) :
    dotProduct w (cell q k i.val) = w (finFunctionFinEquiv.symm i) := by
  have he (x : Cube k) : (finFunctionFinEquiv x).val = i.val ↔
      x = finFunctionFinEquiv.symm i :=
    Fin.ext_iff.symm.trans finFunctionFinEquiv.eq_symm_apply.symm
  simp only [dotProduct, cell, he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- A short slice cannot read digits from the next slice. -/
theorem outerRead_padding (s : Fin p.slices) (j : Fin p.mB)
    (h : boundary p (s.val + 1) ≤ boundary p s.val + j.val / p.perBlock) :
    outerRead (q := q) (k := k) p s j = 0 :=
  ite_eq_right (not_lt.mpr h)

/-- Decode the selected table cells into a native ring element. -/
def read {e : ℕ} (v : Column q k e) (w : Cube k → ZMod q) : Native q e :=
  readRq (powTwoCyclotomic e) v w

/-- A decoded coefficient is the specified linear combination of the table entries. -/
theorem coeff_read {e : ℕ} (v : Column q k e) (w : Cube k → ZMod q)
    (j : Fin (powTwoCyclotomic (R := ZMod q) e).φ.natDegree) :
    (read v w).val.coeff j.val = dotProduct w (v j) := by
  have hd : ((powTwoCyclotomic (R := ZMod q) e).φ.natDegree : WithBot ℕ) ≤
      (powTwoCyclotomic (R := ZMod q) e).φ.toPoly.degree := by
    rw [powTwoCyclotomic_toPoly_degree, powTwoCyclotomic_natDegree]
  rw [read, readRq, Rq.ofFinCoeff_coeff _ _ hd]
  simp only [ite_eq_left j.isLt, dite_eq_left j.isLt]

/-- One ring equation before the point and batching challenges. Neither the witness
nor the quotient digits are part of the public data. -/
structure Equation (q : ℕ) [Fact (Nat.Prime q)] (k : ℕ) where
  /-- Logarithm of the native dimension. -/
  exponent : ℕ
  /-- Number of terms in the row. -/
  width : ℕ
  /-- Public multipliers, including signs. -/
  coeff : Fin width → Native q exponent
  /-- Public linear reads of the common table. -/
  columns : Fin width → Column q k exponent
  /-- Right-hand side of the equation. -/
  target : Native q exponent

namespace Equation

variable (r : Equation q k)

/-- Decode the witness columns and form the single-row system for the native ring check. -/
def atTable (w : Cube k → ZMod q) : RingRow (ZMod q) where
  S := Native q r.exponent
  P := cyclotomicPresentation (powTwoCyclotomic r.exponent)
  laws := isPresentation_cyclotomic _ (by rw [powTwoCyclotomic_natDegree]; positivity)
  n := 1
  width := r.width
  M := fun _ ↦ r.coeff
  z := fun j ↦ read (r.columns j) w
  y := fun _ ↦ r.target
  i := 0

/-- Write a dot product with a public target. -/
def linear {e n : ℕ} (M : Fin n → Native q e) (v : Fin n → Column q k e)
    (y : Native q e) : Equation q k :=
  ⟨e, n, M, v, y⟩

/-- Move the right-hand dot product to the left. -/
def balance {e m n : ℕ} (c : Fin m → Native q e) (v : Fin m → Column q k e)
    (a : Fin n → Native q e) (z : Fin n → Column q k e) : Equation q k :=
  linear (Fin.append c (-a)) (Fin.append v z) 0

/-- The two families of reads share one table, including any shared addresses. -/
theorem balance_holds {e m n : ℕ} (c : Fin m → Native q e) (v : Fin m → Column q k e)
    (a : Fin n → Native q e) (z : Fin n → Column q k e) (w : Cube k → ZMod q) :
    ((balance c v a z).atTable w).Holds ↔
      dot c (fun j ↦ read (v j) w) = dot a (fun j ↦ read (z j) w) := by
  change dot (Fin.append c (-a)) (fun j ↦ read (Fin.append v z j) w) = 0 ↔ _
  rw [dot_append]
  simp only [Fin.append_left, Fin.append_right, dot_neg_left, ← sub_eq_add_neg, sub_eq_zero]

end Equation

/-- Public ring data after the fold challenges. The position weights already lie in
the full ring. The same challenge vector appears in the fold and inner equations. -/
structure Instance (q : ℕ) [Fact (Nat.Prime q)] (p : Shape) where
  /-- Full-ring challenges, one per source block. -/
  challenge : Fin p.blocks.val → Native q p.a
  /-- Embedded equality weights on the positions within one block. -/
  position : Fin p.positions.val → Native q p.a
  /-- Inner matrix. -/
  A : PolyMatrix (Native q p.a) p.nA.val p.mA
  /-- Outer matrix shared across slices. -/
  B : PolyMatrix (Native q p.b) p.nB.val p.mB
  /-- Unsliced opening matrix. -/
  D : PolyMatrix (Native q p.d) p.nD.val p.mD
  /-- Public outer payload indexed by slice and matrix row. -/
  outer : Fin p.slices → Fin p.nB.val → Native q p.b
  /-- Public opening payload. -/
  opening : Fin p.nD.val → Native q p.d

/-- The source gadget recovers one ring element at each position from its source digits. -/
def sourceMap (q : ℕ) [Fact (Nat.Prime q)] :
    PolyMatrix (Native q p.a) p.positions.val p.mA :=
  gadgetMatrix (powTwoCyclotomic p.a) (p.source.base : ZMod q) p.positions.val p.source.depth.val

namespace Instance

variable {p : Shape} (x : Instance q p)

/-- The full-ring fold equation, followed by the inner, sliced outer and opening rows. -/
def equations : Fin p.ringCount → Equation q k :=
  let fold : Equation q k := Equation.balance x.challenge (partialRead p)
    (matVecMul (sourceMap p q).transpose x.position) (responseRead p)
  let inner := fun r ↦ Equation.balance (x.A r) (responseRead p) x.challenge (innerRead p r)
  let outer := fun j : Fin (p.slices * p.nB.val) ↦
    let (s, r) := finProdFinEquiv.symm j
    Equation.linear (x.B r) (outerRead p s) (x.outer s r)
  let opening := fun r ↦ Equation.linear (x.D r) (openingRead p) (x.opening r)
  Fin.append (fun _ : Fin 1 ↦ fold) (Fin.append inner (Fin.append outer opening))

/-- The four uncompressed ring families in their original matrix form. The response
is common to the first two equations. Both commitments use the raw opening digits.
The enclosing plan enforces capacity. At this level out-of-cube reads give zero. -/
structure Holds (w : Cube k → ZMod q) : Prop where
  /-- Evaluation of the response after source recomposition. -/
  evaluation : dot x.challenge (fun i ↦ read (partialRead p i) w) =
    dot x.position (matVecMul (sourceMap p q) (fun j ↦ read (responseRead p j) w))
  /-- Each row of the inner commitment has the same folded response. -/
  inner : ∀ r, dot x.challenge (fun i ↦ read (innerRead p r i) w) =
    matVecMul x.A (fun j ↦ read (responseRead p j) w) r
  /-- Every slice commits to exactly its own range of blocks with the shared matrix. -/
  outer : ∀ s, matVecMul x.B (fun j ↦ read (outerRead p s j) w) = x.outer s
  /-- The opening commitment uses all partial digits once in their original order. -/
  opening : matVecMul x.D (fun j ↦ read (openingRead p j) w) = x.opening

private theorem all_append {m n : ℕ} (u : Fin m → Equation q k) (v : Fin n → Equation q k)
    (w : Cube k → ZMod q) :
    (∀ i, ((Fin.append u v i).atTable w).Holds) ↔
    (∀ i, ((u i).atTable w).Holds) ∧ ∀ i, ((v i).atTable w).Holds := by
  rw [Fin.forall_fin_add]
  simp only [Fin.append_left, Fin.append_right]

/-- The ordered list of equations is equivalent to all four ring families. -/
theorem equations_iff (w : Cube k → ZMod q) :
    (∀ i, ((x.equations i).atTable w).Holds) ↔ x.Holds w := by
  simp only [Shape.ringCount, equations, all_append, Equation.balance_holds, forall_const]
  rw [← dot_matVecMul_transpose]
  constructor
  · rintro ⟨he, ha, hb, hd⟩
    refine ⟨he, fun r ↦ (ha r).symm, fun s ↦ funext fun r ↦ ?_, funext hd⟩
    have hu := hb (finProdFinEquiv (s, r))
    rw [Equiv.symm_apply_apply] at hu
    exact hu
  · intro h
    refine ⟨h.evaluation, fun r ↦ (h.inner r).symm, fun j ↦ ?_, fun r ↦ congrFun h.opening r⟩
    exact congrFun (h.outer (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2

/-- The row layout determines each modulus independently of the public matrices. -/
theorem equations_exponent (i : Fin p.ringCount) :
    (x.equations (k := k) i).exponent = p.exponent i := by
  revert i
  simp only [Shape.ringCount, equations, Shape.exponent, Fin.forall_fin_add, Fin.append_left,
    Fin.append_right, Equation.balance, Equation.linear, implies_true, and_self]

/-- Every native modulus has degree at most that of the full ring. -/
theorem exponent_le (i : Fin p.ringCount) :
    (x.equations (k := k) i).exponent ≤ p.a := by
  revert i
  simp only [Shape.ringCount, equations, Fin.forall_fin_add, Fin.append_left, Fin.append_right,
    Equation.balance, Equation.linear, le_refl, p.outer_le, p.opening_le,
    forall_const, implies_true, and_self]

end Instance

variable {p : Shape} {E : Type} [Field E]

/-- Public data of the scalar opening check after tensor reduction. The trace
functional is specified by its values on the monomial basis of the full ring. -/
structure Opening (q : ℕ) [Fact (Nat.Prime q)] (p : Shape) (E : Type) [Field E] where
  /-- Equality weights at the reduced block point. -/
  block : Fin p.blocks.val → E
  /-- Value of the trace functional on each power of the indeterminate. -/
  basis : Fin (powTwoCyclotomic (R := ZMod q) p.a).φ.natDegree → E
  /-- Public tensor-reduction factor, equal to one for the identity reduction. -/
  scale : E
  /-- The checked tensor-reduction factor is nonzero. -/
  scale_ne : scale ≠ 0
  /-- Fused target, already scaled by the tensor-reduction factor. -/
  value : E

namespace Opening

variable (o : Opening q p E) (φ : ZMod q →+* E)

/-- Evaluate the supplied functional on the canonical coefficients of a partial. -/
def traceValue (v : Native q p.a) : E :=
  ∑ j, o.basis j * φ (v.val.coeff j.val)

/-- The single scalar equation uses the same partials as the full-ring fold equation. -/
def Holds (w : Cube k → ZMod q) : Prop :=
  o.scale * ∑ i, o.block i * o.traceValue φ (read (partialRead p i) w) = o.value

/-- When the supplied target is the scaled claim, the scalar check recovers exactly
the unscaled trace equation. Tensor reduction requires a nonzero scale. -/
theorem holds_iff (w : Cube k → ZMod q) (v : E) (hv : o.value = o.scale * v) :
    o.Holds φ w ↔ ∑ i, o.block i * o.traceValue φ (read (partialRead p i) w) = v := by
  rw [Holds, hv, mul_right_inj' o.scale_ne]

/-- The scalar row has neither a quotient nor a dependence on the ring reduction point. -/
def scalar : Row E (Cube k) where
  weight := o.scale • fun x ↦ ∑ i, o.block i * ∑ j, o.basis j * φ (partialRead p i j x)
  target := o.value

/-- Applying the public scalar row to the digit table evaluates the trace equation. -/
theorem scalar_iff (w : Cube k → ZMod q) :
    (o.scalar φ).residual (φ ∘ w) = 0 ↔ o.Holds φ w := by
  have swap {α : Type} [Fintype α] (v : α → Cube k → E) (b : α → E) :
      (∑ x, φ (w x) * ∑ i, b i * v i x) = ∑ i, b i * ∑ x, φ (w x) * v i x := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
  simp only [Row.residual, scalar, sub_eq_zero, Holds, traceValue, coeff_read,
    dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, Function.comp_apply, map_sum, map_mul, swap]

end Opening

end Akita.TraceFold
