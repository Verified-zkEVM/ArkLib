/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.RingSwitching.PrefixHead
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.ZMod

/-!
# Acceptance tests for `RingSwitching.PrefixHead`

Exercises `RingSwitching.PrefixHead` on two independent quotient-free computable binary field
extensions:

1. `GF4` over `ZMod 2` (`κ = 1`, `x^2 + x + 1 = 0`), with collision bound `1 / 4 < 1`.
2. `GF16` over `ZMod 2` (`κ = 2`, `y^2 + y + ω = 0` over `GF4`), with collision bound
   `2 / 16 < 1`.

For each basis, the file checks that `headVerify` accepts honest columns on a true source claim
(with non-trivial prefix truncation and surplus coordinate), rejects a tampered column, and
satisfies the headline `prob_batchColumns_eq_le` and `head_rbrKnowledgeSoundness` theorems with
explicit error `< 1`.

## Main definitions

* `RingSwitching.PrefixHeadTest.GF4`, `RingSwitching.PrefixHeadTest.gf4Basis`: degree-2
  extension of `ZMod 2`.
* `RingSwitching.PrefixHeadTest.GF16`, `RingSwitching.PrefixHeadTest.gf16Basis`: degree-4
  extension of `ZMod 2`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace RingSwitching.PrefixHeadTest

open RingSwitching.PrefixHead
open RingSwitching.Packing.TensorPrefix.Computable (Cube)
open OracleComp Probability
open scoped BigOperators NNReal ENNReal

/-- Primality witness for `Field (ZMod 2)`. -/
instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Minimal computable `GF(4)` (`κ = 1` over `ZMod 2`) -/

/-- Elements of `GF(4) ≅ (ZMod 2)[x] / (x^2 + x + 1)`, stored as `(c₀, c₁)`. -/
@[ext]
structure GF4 where
  /-- Constant coefficient. -/
  c0 : ZMod 2
  /-- Linear coefficient (coefficient of `ω` where `ω^2 = ω + 1`). -/
  c1 : ZMod 2
deriving DecidableEq, Repr

namespace GF4

/-- Convert `GF4` to a pair. -/
def toProd (a : GF4) : ZMod 2 × ZMod 2 := (a.c0, a.c1)

/-- Convert a pair to `GF4`. -/
def ofProd (p : ZMod 2 × ZMod 2) : GF4 := ⟨p.1, p.2⟩

/-- Equivalence between `GF4` and `ZMod 2 × ZMod 2`. -/
def equivProd : GF4 ≃ ZMod 2 × ZMod 2 where
  toFun := toProd
  invFun := ofProd
  left_inv a := by cases a; rfl
  right_inv p := by cases p; rfl

instance : Fintype GF4 := Fintype.ofEquiv (ZMod 2 × ZMod 2) equivProd.symm

instance : Zero GF4 := ⟨⟨0, 0⟩⟩
instance : One GF4 := ⟨⟨1, 0⟩⟩
instance : Add GF4 := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1⟩⟩
instance : Neg GF4 := ⟨id⟩
instance : Sub GF4 := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1⟩⟩
instance : Mul GF4 := ⟨fun a b =>
  ⟨a.c0 * b.c0 + a.c1 * b.c1, a.c0 * b.c1 + a.c1 * b.c0 + a.c1 * b.c1⟩⟩
instance : Inv GF4 := ⟨fun a => ⟨a.c0 + a.c1, a.c1⟩⟩

/-- The generator `ω` satisfying `ω^2 + ω + 1 = 0`. -/
def omega : GF4 := ⟨0, 1⟩

instance : Field GF4 where
  add := (· + ·)
  add_assoc a b c := by decide +revert
  zero := 0
  zero_add a := by decide +revert
  add_zero a := by decide +revert
  nsmul := nsmulRec
  neg := Neg.neg
  sub := (· - ·)
  sub_eq_add_neg a b := by decide +revert
  zsmul := zsmulRec
  neg_add_cancel a := by decide +revert
  add_comm a b := by decide +revert
  mul := (· * ·)
  left_distrib a b c := by decide +revert
  right_distrib a b c := by decide +revert
  zero_mul a := by decide +revert
  mul_zero a := by decide +revert
  mul_assoc a b c := by decide +revert
  one := 1
  one_mul a := by decide +revert
  mul_one a := by decide +revert
  mul_comm a b := by decide +revert
  inv := Inv.inv
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel a h := by revert a h; decide
  inv_zero := by decide
  nnqsmul := _
  qsmul := _

/-- Embed `ZMod 2` into `GF4` as the constant coefficient. -/
def ofBase : ZMod 2 →+* GF4 where
  toFun c := ⟨c, 0⟩
  map_one' := rfl
  map_mul' a b := by decide +revert
  map_zero' := rfl
  map_add' a b := by decide +revert

/-- A nontrivial ring in which `2 = 0` has characteristic `2`. -/
theorem charP_of_two_eq_zero {R : Type} [Ring R] [Nontrivial R] (h2 : (2 : R) = 0) :
    CharP R 2 :=
  ⟨fun n => by
    constructor
    · intro h
      have hmod : (n : R) = ((n % 2 : ℕ) : R) := by
        conv_lhs => rw [← Nat.div_add_mod n 2]
        rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : R) = 0 by simpa using h2, zero_mul,
          zero_add]
      rw [hmod] at h
      have hlt : n % 2 < 2 := Nat.mod_lt n (by omega)
      interval_cases hn : n % 2
      · exact Nat.dvd_of_mod_eq_zero hn
      · simp at h
    · rintro ⟨k, rfl⟩
      rw [Nat.cast_mul, show ((2 : ℕ) : R) = 0 by simpa using h2, zero_mul]⟩

instance : CharP GF4 2 :=
  charP_of_two_eq_zero (by change (1 : GF4) + 1 = 0; decide)

instance : Algebra (ZMod 2) GF4 := ZMod.algebra GF4 2

/-- The canonical `ZMod 2`-algebra map into `GF4` agrees with `ofBase`. -/
theorem algebraMap_eq (c : ZMod 2) : algebraMap (ZMod 2) GF4 c = ofBase c := by
  fin_cases c
  · exact map_zero _
  · exact map_one _

noncomputable instance : SampleableType GF4 := SampleableType.ofFintype GF4

@[simp] theorem card_gf4 : Fintype.card GF4 = 4 := by
  rw [Fintype.card_congr equivProd]
  decide

end GF4

/-- The polynomial basis `{1, ω}` of `GF4` over `ZMod 2` (`κ = 1`). -/
def gf4Basis : ComputableBasis (ZMod 2) GF4 1 where
  coord x i := if i.val = 0 then x.c0 else x.c1
  basis i := if i.val = 0 then 1 else GF4.omega
  coord_zero i := by fin_cases i <;> rfl
  coord_add x y i := by fin_cases i <;> rfl
  coord_smul c x i := by
    rw [GF4.algebraMap_eq]
    revert c x i; decide
  coord_basis i j := by fin_cases i <;> fin_cases j <;> decide
  reconstruct x := by
    change ∑ i : Fin 2,
      algebraMap (ZMod 2) GF4 (if i.val = 0 then x.c0 else x.c1) *
        (if i.val = 0 then 1 else GF4.omega) = x
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero, GF4.algebraMap_eq]
    revert x; decide

/-! ### Minimal computable `GF(16)` (`κ = 2` over `ZMod 2`) -/

/-- Elements of `GF(16) ≅ GF(4)[y] / (y^2 + y + ω)`, stored as `(lo, hi)`. -/
@[ext]
structure GF16 where
  /-- Constant coefficient over `GF4`. -/
  lo : GF4
  /-- Linear coefficient over `GF4` (coefficient of `η` where `η^2 = η + ω`). -/
  hi : GF4
deriving DecidableEq, Repr

namespace GF16

/-- Convert `GF16` to a pair over `GF4`. -/
def toProd (a : GF16) : GF4 × GF4 := (a.lo, a.hi)

/-- Convert a pair over `GF4` to `GF16`. -/
def ofProd (p : GF4 × GF4) : GF16 := ⟨p.1, p.2⟩

/-- Equivalence between `GF16` and `GF4 × GF4`. -/
def equivProd : GF16 ≃ GF4 × GF4 where
  toFun := toProd
  invFun := ofProd
  left_inv a := by cases a; rfl
  right_inv p := by cases p; rfl

instance : Fintype GF16 := Fintype.ofEquiv (GF4 × GF4) equivProd.symm

instance : Zero GF16 := ⟨⟨0, 0⟩⟩
instance : One GF16 := ⟨⟨1, 0⟩⟩
instance : Add GF16 := ⟨fun a b => ⟨a.lo + b.lo, a.hi + b.hi⟩⟩
instance : Neg GF16 := ⟨id⟩
instance : Sub GF16 := ⟨fun a b => ⟨a.lo + b.lo, a.hi + b.hi⟩⟩
instance : Mul GF16 := ⟨fun a b =>
  ⟨a.lo * b.lo + GF4.omega * (a.hi * b.hi),
   a.lo * b.hi + a.hi * b.lo + a.hi * b.hi⟩⟩
instance : Inv GF16 := ⟨fun a =>
  let n := a.lo * a.lo + a.lo * a.hi + GF4.omega * (a.hi * a.hi)
  ⟨(a.lo + a.hi) * n⁻¹, a.hi * n⁻¹⟩⟩

/-- The norm `a.lo^2 + a.lo * a.hi + ω * a.hi^2` vanishes only at zero. -/
theorem norm_ne_zero (a : GF16) (ha : a ≠ 0) :
    a.lo * a.lo + a.lo * a.hi + GF4.omega * (a.hi * a.hi) ≠ 0 := by
  have hirred : ∀ t : GF4, t * t + t + GF4.omega ≠ 0 := by decide
  intro hzero
  by_cases hh : a.hi = 0
  · have hl : a.lo ≠ 0 := fun h => ha (GF16.ext h hh)
    simp only [hh, mul_zero, add_zero] at hzero
    exact hl (mul_self_eq_zero.mp hzero)
  · have hdiv := hirred (a.lo * a.hi⁻¹)
    apply hdiv
    have hmul : (a.hi * a.hi) *
        ((a.lo * a.hi⁻¹) * (a.lo * a.hi⁻¹) + a.lo * a.hi⁻¹ + GF4.omega) = 0 := by
      have : a.hi * a.hi⁻¹ = 1 := mul_inv_cancel₀ hh
      calc (a.hi * a.hi) *
            ((a.lo * a.hi⁻¹) * (a.lo * a.hi⁻¹) + a.lo * a.hi⁻¹ + GF4.omega)
          = a.lo * a.lo * (a.hi * a.hi⁻¹) * (a.hi * a.hi⁻¹) +
            a.lo * a.hi * (a.hi * a.hi⁻¹) + GF4.omega * (a.hi * a.hi) := by ring
        _ = a.lo * a.lo + a.lo * a.hi + GF4.omega * (a.hi * a.hi) := by simp [this]
        _ = 0 := hzero
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hh hh)

/-- Every element of `GF4` is self-additive. -/
theorem char2_add_self (x : GF4) : x + x = 0 := by revert x; decide

@[simp] theorem add_lo (a b : GF16) : (a + b).lo = a.lo + b.lo := rfl
@[simp] theorem add_hi (a b : GF16) : (a + b).hi = a.hi + b.hi := rfl
@[simp] theorem mul_lo (a b : GF16) :
    (a * b).lo = a.lo * b.lo + GF4.omega * (a.hi * b.hi) := rfl
@[simp] theorem mul_hi (a b : GF16) :
    (a * b).hi = a.lo * b.hi + a.hi * b.lo + a.hi * b.hi := rfl
@[simp] theorem zero_lo : (0 : GF16).lo = 0 := rfl
@[simp] theorem zero_hi : (0 : GF16).hi = 0 := rfl
@[simp] theorem one_lo : (1 : GF16).lo = 1 := rfl
@[simp] theorem one_hi : (1 : GF16).hi = 0 := rfl

instance : Field GF16 where
  add := (· + ·)
  add_assoc a b c := by apply GF16.ext <;> exact add_assoc _ _ _
  zero := 0
  zero_add a := by apply GF16.ext <;> exact zero_add _
  add_zero a := by apply GF16.ext <;> exact add_zero _
  nsmul := nsmulRec
  neg := Neg.neg
  sub := (· - ·)
  sub_eq_add_neg a b := by rfl
  zsmul := zsmulRec
  neg_add_cancel a := by apply GF16.ext <;> exact char2_add_self _
  add_comm a b := by apply GF16.ext <;> exact add_comm _ _
  mul := (· * ·)
  left_distrib a b c := by apply GF16.ext <;> simp only [add_lo, add_hi, mul_lo, mul_hi] <;> ring
  right_distrib a b c := by apply GF16.ext <;> simp only [add_lo, add_hi, mul_lo, mul_hi] <;> ring
  zero_mul a := by apply GF16.ext <;> simp only [zero_lo, zero_hi, mul_lo, mul_hi] <;> ring
  mul_zero a := by apply GF16.ext <;> simp only [zero_lo, zero_hi, mul_lo, mul_hi] <;> ring
  mul_assoc a b c := by apply GF16.ext <;> simp only [mul_lo, mul_hi] <;> ring
  one := 1
  one_mul a := by apply GF16.ext <;> simp only [one_lo, one_hi, mul_lo, mul_hi] <;> ring
  mul_one a := by apply GF16.ext <;> simp only [one_lo, one_hi, mul_lo, mul_hi] <;> ring
  mul_comm a b := by apply GF16.ext <;> simp only [mul_lo, mul_hi] <;> ring
  inv := Inv.inv
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel a ha := by
    have hn : a.lo * a.lo + a.lo * a.hi + GF4.omega * (a.hi * a.hi) ≠ 0 := norm_ne_zero a ha
    have hinv := mul_inv_cancel₀ hn
    apply GF16.ext
    · change a.lo * ((a.lo + a.hi) * _) + GF4.omega * (a.hi * (a.hi * _)) = 1
      calc a.lo * ((a.lo + a.hi) *
              (a.lo * a.lo + a.lo * a.hi + GF4.omega * (a.hi * a.hi))⁻¹) +
            GF4.omega * (a.hi * (a.hi *
              (a.lo * a.lo + a.lo * a.hi + GF4.omega * (a.hi * a.hi))⁻¹))
          = (a.lo * a.lo + a.lo * a.hi + GF4.omega * (a.hi * a.hi)) *
              (a.lo * a.lo + a.lo * a.hi + GF4.omega * (a.hi * a.hi))⁻¹ := by ring
        _ = 1 := hinv
    · change a.lo * (a.hi * _) + a.hi * ((a.lo + a.hi) * _) + a.hi * (a.hi * _) = 0
      calc a.lo * (a.hi * (a.lo * a.lo + a.lo * a.hi + GF4.omega * (a.hi * a.hi))⁻¹) +
            a.hi * ((a.lo + a.hi) *
              (a.lo * a.lo + a.lo * a.hi + GF4.omega * (a.hi * a.hi))⁻¹) +
            a.hi * (a.hi * (a.lo * a.lo + a.lo * a.hi + GF4.omega * (a.hi * a.hi))⁻¹)
          = ((a.lo * a.hi + a.lo * a.hi) + (a.hi * a.hi + a.hi * a.hi)) *
              (a.lo * a.lo + a.lo * a.hi + GF4.omega * (a.hi * a.hi))⁻¹ := by ring
        _ = 0 := by rw [char2_add_self, char2_add_self, add_zero, zero_mul]
  inv_zero := by
    apply GF16.ext <;> dsimp only [Zero.zero, Inv.inv] <;> simp
  nnqsmul := _
  qsmul := _

/-- Embed `ZMod 2` into `GF16` as the constant coefficient. -/
def ofBase : ZMod 2 →+* GF16 where
  toFun c := ⟨GF4.ofBase c, 0⟩
  map_one' := rfl
  map_mul' a b := by
    apply GF16.ext
    · simp only [mul_lo, mul_zero, add_zero]
      exact GF4.ofBase.map_mul a b
    · simp only [mul_hi, mul_zero, zero_mul, add_zero]
  map_zero' := rfl
  map_add' a b := by
    apply GF16.ext
    · simp only [add_lo]
      exact GF4.ofBase.map_add a b
    · simp only [add_hi, add_zero]

instance : CharP GF16 2 :=
  GF4.charP_of_two_eq_zero (by
    change (1 : GF16) + 1 = 0
    apply GF16.ext
    · change (1 : GF4) + 1 = 0; decide
    · change (0 : GF4) + 0 = 0; decide)

instance : Algebra (ZMod 2) GF16 := ZMod.algebra GF16 2

@[simp] theorem ofBase_lo (c : ZMod 2) : (ofBase c).lo = GF4.ofBase c := rfl
@[simp] theorem ofBase_hi (c : ZMod 2) : (ofBase c).hi = 0 := rfl

/-- The canonical `ZMod 2`-algebra map into `GF16` agrees with `ofBase`. -/
theorem algebraMap_eq (c : ZMod 2) : algebraMap (ZMod 2) GF16 c = ofBase c := by
  fin_cases c
  · exact map_zero _
  · exact map_one _

noncomputable instance : SampleableType GF16 := SampleableType.ofFintype GF16

@[simp] theorem card_gf16 : Fintype.card GF16 = 16 := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, GF4.card_gf4]

end GF16

/-- The basis `{1, ω, η, ωη}` of `GF16` over `ZMod 2` (`κ = 2`). -/
def gf16Basis : ComputableBasis (ZMod 2) GF16 2 where
  coord x i :=
    match i.val with
    | 0 => x.lo.c0
    | 1 => x.lo.c1
    | 2 => x.hi.c0
    | _ => x.hi.c1
  basis i :=
    match i.val with
    | 0 => ⟨1, 0⟩
    | 1 => ⟨GF4.omega, 0⟩
    | 2 => ⟨0, 1⟩
    | _ => ⟨0, GF4.omega⟩
  coord_zero i := by fin_cases i <;> rfl
  coord_add x y i := by fin_cases i <;> rfl
  coord_smul c x i := by
    rw [GF16.algebraMap_eq]
    have hmul : ∀ (a : ZMod 2) (b : GF4), (GF4.ofBase a * b).c0 = a * b.c0 ∧
        (GF4.ofBase a * b).c1 = a * b.c1 := by decide
    fin_cases i
    · change (GF4.ofBase c * x.lo + GF4.omega * (0 * x.hi)).c0 = c * x.lo.c0
      rw [zero_mul, mul_zero, add_zero]; exact (hmul c x.lo).1
    · change (GF4.ofBase c * x.lo + GF4.omega * (0 * x.hi)).c1 = c * x.lo.c1
      rw [zero_mul, mul_zero, add_zero]; exact (hmul c x.lo).2
    · change (GF4.ofBase c * x.hi + 0 * x.lo + 0 * x.hi).c0 = c * x.hi.c0
      simp only [zero_mul, add_zero]; exact (hmul c x.hi).1
    · change (GF4.ofBase c * x.hi + 0 * x.lo + 0 * x.hi).c1 = c * x.hi.c1
      simp only [zero_mul, add_zero]; exact (hmul c x.hi).2
  coord_basis i j := by fin_cases i <;> fin_cases j <;> decide
  reconstruct x := by
    have hrec : ∀ a : GF4, GF4.ofBase a.c0 * 1 + GF4.ofBase a.c1 * GF4.omega = a := by decide
    change ∑ i : Fin 4, algebraMap (ZMod 2) GF16 _ * _ = x
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, GF16.algebraMap_eq]
    apply GF16.ext
    · simp only [GF16.add_lo, GF16.mul_lo, GF16.ofBase_lo, GF16.ofBase_hi,
        mul_zero, zero_mul, add_zero]
      exact hrec x.lo
    · simp only [GF16.add_hi, GF16.mul_hi, GF16.ofBase_lo, GF16.ofBase_hi,
        mul_zero, zero_mul, add_zero, zero_add]
      exact hrec x.hi

/-! ### Acceptance checks for `GF4` (`κ = 1`) -/

section GF4Tests

private def gf4Packed : Cube 1 → GF4 := fun y =>
  if (y 0).val = 0 then ⟨1, 1⟩ else ⟨0, 1⟩

private def gf4ZLow : Fin 1 → GF4 := fun _ => GF4.omega
private def gf4Z : Fin 1 → GF4 := fun _ => ⟨1, 1⟩
private def gf4Surplus : Fin 1 → GF4 := fun _ => GF4.omega
private def gf4Row : Fin 1 → GF4 := fun _ => ⟨1, 0⟩

private def gf4Claim : GF4 :=
  sourceEvaluation gf4Basis 1 gf4ZLow gf4Z gf4Surplus gf4Packed

private def gf4Cols : Fin (2 ^ 1) → GF4 :=
  honestColumns gf4Basis 1 gf4Z gf4Surplus gf4Packed

private def gf4Tampered : Fin (2 ^ 1) → GF4 := fun v =>
  if v.val = 0 then gf4Cols v + 1 else gf4Cols v

example :
    headVerify gf4Basis gf4ZLow gf4Claim gf4Cols gf4Row =
      some (∑ y, gf4Packed y * multiplierTable gf4Basis 1 gf4Z gf4Surplus gf4Row y) :=
  headVerify_honestColumns gf4Basis 1 gf4ZLow gf4Z gf4Surplus gf4Row gf4Packed

example :
    (headVerify gf4Basis gf4ZLow gf4Claim gf4Cols gf4Row).isSome = true := by decide

example :
    headVerify gf4Basis gf4ZLow gf4Claim gf4Tampered gf4Row = none := by decide

example : ((1 : ℝ≥0) / (Fintype.card GF4 : ℝ≥0) : ℝ≥0) < 1 := by
  rw [GF4.card_gf4]
  norm_num

example {columns other : Fin (2 ^ 1) → GF4} (h : columns ≠ other) :
    Pr{let row ← $ᵗ (Fin 1 → GF4)}[
      batchColumns gf4Basis columns row = batchColumns gf4Basis other row] ≤
      ((1 : ℝ≥0) / (4 : ℝ≥0) : ℝ≥0) := by
  have hb := prob_batchColumns_eq_le gf4Basis h
  rw [GF4.card_gf4] at hb
  exact_mod_cast hb

example (oracle : StatefulOracle unifSpec
    (Interactive.challengeSpec Interactive.oracleRoles (headProtocolSpec 1 GF4))) :
    (head gf4Basis Interactive.OracleBundle.empty (m := 1) (s := 1)).completenessWithOracle oracle
      { ((stmt, _), packed) |
          stmt.value = sourceEvaluation gf4Basis stmt.nPack stmt.zLow stmt.z stmt.surplus packed }
      { ((out, _), packed) |
          out.target = ∑ y, packed y *
            multiplierTable gf4Basis out.nPack out.z out.surplus out.row y } 0 := by
  have h := head_perfectCompleteness gf4Basis Interactive.OracleBundle.empty (m := 1) (s := 1)
    oracle
  simpa only [true_and] using h

example (bind : Interactive.OracleBundle.empty.Data → (Cube 1 → GF4) → Prop)
    (hUnique : ∀ d w₁ w₂, bind d w₁ → bind d w₂ → w₁ = w₂) :
    (headVerifier gf4Basis Interactive.OracleBundle.empty (m := 1) (s := 1)).rbrKnowledgeSoundness
      { ((stmt, input), packed) | bind input packed ∧
        stmt.value = sourceEvaluation gf4Basis stmt.nPack stmt.zLow stmt.z stmt.surplus packed }
      { ((out, input), packed) | bind input packed ∧
        out.target = ∑ y, packed y *
          multiplierTable gf4Basis out.nPack out.z out.surplus out.row y }
      (headError 1 GF4) :=
  head_rbrKnowledgeSoundness gf4Basis Interactive.OracleBundle.empty bind hUnique

end GF4Tests

/-! ### Acceptance checks for `GF16` (`κ = 2`) -/

section GF16Tests

private def gf16Packed : Cube 1 → GF16 := fun y =>
  if (y 0).val = 0 then ⟨⟨1, 1⟩, ⟨0, 1⟩⟩ else ⟨⟨0, 1⟩, ⟨1, 0⟩⟩

private def gf16ZLow : Fin 2 → GF16 := fun i =>
  if i.val = 0 then ⟨GF4.omega, 0⟩ else ⟨0, 1⟩

private def gf16Z : Fin 1 → GF16 := fun _ => ⟨1, GF4.omega⟩
private def gf16Surplus : Fin 1 → GF16 := fun _ => ⟨0, 1⟩
private def gf16Row : Fin 2 → GF16 := fun i =>
  if i.val = 0 then ⟨1, 1⟩ else ⟨GF4.omega, GF4.omega⟩

private def gf16Claim : GF16 :=
  sourceEvaluation gf16Basis 2 gf16ZLow gf16Z gf16Surplus gf16Packed

private def gf16Cols : Fin (2 ^ 2) → GF16 :=
  honestColumns gf16Basis 2 gf16Z gf16Surplus gf16Packed

private def gf16Tampered : Fin (2 ^ 2) → GF16 := fun v =>
  if v.val = 1 then gf16Cols v + 1 else gf16Cols v

example :
    headVerify gf16Basis gf16ZLow gf16Claim gf16Cols gf16Row =
      some (∑ y, gf16Packed y * multiplierTable gf16Basis 2 gf16Z gf16Surplus gf16Row y) :=
  headVerify_honestColumns gf16Basis 2 gf16ZLow gf16Z gf16Surplus gf16Row gf16Packed

example :
    (headVerify gf16Basis gf16ZLow gf16Claim gf16Cols gf16Row).isSome = true := by decide

example :
    headVerify gf16Basis gf16ZLow gf16Claim gf16Tampered gf16Row = none := by decide

example : ((2 : ℝ≥0) / (Fintype.card GF16 : ℝ≥0) : ℝ≥0) < 1 := by
  rw [GF16.card_gf16]
  norm_num

example {columns other : Fin (2 ^ 2) → GF16} (h : columns ≠ other) :
    Pr{let row ← $ᵗ (Fin 2 → GF16)}[
      batchColumns gf16Basis columns row = batchColumns gf16Basis other row] ≤
      ((2 : ℝ≥0) / (16 : ℝ≥0) : ℝ≥0) := by
  have hb := prob_batchColumns_eq_le gf16Basis h
  rw [GF16.card_gf16] at hb
  exact_mod_cast hb

example (oracle : StatefulOracle unifSpec
    (Interactive.challengeSpec Interactive.oracleRoles (headProtocolSpec 2 GF16))) :
    (head gf16Basis Interactive.OracleBundle.empty (m := 1) (s := 1)).completenessWithOracle oracle
      { ((stmt, _), packed) |
          stmt.value = sourceEvaluation gf16Basis stmt.nPack stmt.zLow stmt.z stmt.surplus packed }
      { ((out, _), packed) |
          out.target = ∑ y, packed y *
            multiplierTable gf16Basis out.nPack out.z out.surplus out.row y } 0 := by
  have h := head_perfectCompleteness gf16Basis Interactive.OracleBundle.empty (m := 1) (s := 1)
    oracle
  simpa only [true_and] using h

example (bind : Interactive.OracleBundle.empty.Data → (Cube 1 → GF16) → Prop)
    (hUnique : ∀ d w₁ w₂, bind d w₁ → bind d w₂ → w₁ = w₂) :
    (headVerifier gf16Basis Interactive.OracleBundle.empty (m := 1) (s := 1)).rbrKnowledgeSoundness
      { ((stmt, input), packed) | bind input packed ∧
        stmt.value = sourceEvaluation gf16Basis stmt.nPack stmt.zLow stmt.z stmt.surplus packed }
      { ((out, input), packed) | bind input packed ∧
        out.target = ∑ y, packed y *
          multiplierTable gf16Basis out.nPack out.z out.surplus out.row y }
      (headError 2 GF16) :=
  head_rbrKnowledgeSoundness gf16Basis Interactive.OracleBundle.empty bind hUnique

end GF16Tests

/-! ### Axiom pins for headline statements -/

/--
info: 'RingSwitching.PrefixHead.headVerifier_verifyWith' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RingSwitching.PrefixHead.headVerifier_verifyWith

/--
info: 'RingSwitching.PrefixHead.head_perfectCompleteness' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RingSwitching.PrefixHead.head_perfectCompleteness

/--
info: 'RingSwitching.PrefixHead.prob_batchColumns_eq_le' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RingSwitching.PrefixHead.prob_batchColumns_eq_le

/--
info: 'RingSwitching.PrefixHead.head_rbrKnowledgeSoundness' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RingSwitching.PrefixHead.head_rbrKnowledgeSoundness

end RingSwitching.PrefixHeadTest

/-! ### Exact statement pins for headline theorems -/

/--
info: @RingSwitching.PrefixHead.headVerifier_verifyWith : ∀ {K L : Type} [inst : Field K]
  [inst_1 : Field L] [inst_2 : Algebra K L] {κ m s : ℕ} [inst_3 : DecidableEq L]
  (B : RingSwitching.PrefixHead.ComputableBasis K L κ) (I : Interactive.OracleBundle)
  (stmt : RingSwitching.PrefixHead.Statement L κ m s) (input : I.Data)
  (columns : Fin (2 ^ κ) → L) (row : Fin κ → L),
  (RingSwitching.PrefixHead.headVerifier B I).verifyWith stmt ⟨columns, ⟨row, PUnit.unit⟩⟩
      (input, ()) =
    Option.map
      (fun target ↦ { z := stmt.z, surplus := stmt.surplus, nPack := stmt.nPack,
        target := target, row := row })
      (RingSwitching.PrefixHead.headVerify B stmt.zLow stmt.value columns row)
-/
#guard_msgs (whitespace := lax) in
#check @RingSwitching.PrefixHead.headVerifier_verifyWith

/--
info: @RingSwitching.PrefixHead.head_perfectCompleteness : ∀ {K L : Type} [inst : Field K]
  [inst_1 : Field L] [inst_2 : Algebra K L] {κ m s : ℕ} [inst_3 : DecidableEq L]
  (B : RingSwitching.PrefixHead.ComputableBasis K L κ) (I : Interactive.OracleBundle)
  (oracle : StatefulOracle unifSpec
    (Interactive.challengeSpec Interactive.oracleRoles
      (RingSwitching.PrefixHead.headProtocolSpec κ L)))
  (bind : optParam
    (I.Data → (RingSwitching.Packing.TensorPrefix.Computable.Cube m → L) → Prop)
    fun x x_1 ↦ True),
  (RingSwitching.PrefixHead.head B I).completenessWithOracle oracle
    {((stmt, input), packed) |
      bind input packed ∧
        stmt.value = RingSwitching.PrefixHead.sourceEvaluation B stmt.nPack stmt.zLow
          stmt.z stmt.surplus packed}
    {((out, input), packed) |
      bind input packed ∧
        out.target = ∑ y, packed y *
          RingSwitching.PrefixHead.multiplierTable B out.nPack out.z out.surplus out.row y}
    0
-/
#guard_msgs (whitespace := lax) in
#check @RingSwitching.PrefixHead.head_perfectCompleteness

/--
info: @RingSwitching.PrefixHead.prob_batchColumns_eq_le : ∀ {K L : Type} [inst : Field K]
  [inst_1 : Field L] [inst_2 : Algebra K L] {κ : ℕ} [inst_3 : Fintype L]
  [inst_4 : SampleableType L] (B : RingSwitching.PrefixHead.ComputableBasis K L κ)
  {columns other : Fin (2 ^ κ) → L},
  columns ≠ other →
    Pr{let row ← $ᵗ (Fin κ → L)}[RingSwitching.PrefixHead.batchColumns B columns row =
        RingSwitching.PrefixHead.batchColumns B other row] ≤
      ↑(↑κ / ↑(Fintype.card L))
-/
#guard_msgs (whitespace := lax) in
#check @RingSwitching.PrefixHead.prob_batchColumns_eq_le

/--
info: @RingSwitching.PrefixHead.head_rbrKnowledgeSoundness : ∀ {K L : Type} [inst : Field K]
  [inst_1 : Field L] [inst_2 : Algebra K L] {κ m s : ℕ}
  (B : RingSwitching.PrefixHead.ComputableBasis K L κ) [inst_3 : DecidableEq L]
  [inst_4 : Fintype L] [inst_5 : SampleableType L] (I : Interactive.OracleBundle)
  (bind : I.Data → (RingSwitching.Packing.TensorPrefix.Computable.Cube m → L) → Prop),
  (∀ (d : I.Data) (w₁ w₂ : RingSwitching.Packing.TensorPrefix.Computable.Cube m → L),
    bind d w₁ → bind d w₂ → w₁ = w₂) →
    (RingSwitching.PrefixHead.headVerifier B I).rbrKnowledgeSoundness
      {((stmt, input), packed) |
        bind input packed ∧
          stmt.value = RingSwitching.PrefixHead.sourceEvaluation B stmt.nPack stmt.zLow
            stmt.z stmt.surplus packed}
      {((out, input), packed) |
        bind input packed ∧
          out.target = ∑ y, packed y *
            RingSwitching.PrefixHead.multiplierTable B out.nPack out.z out.surplus out.row y}
      (RingSwitching.PrefixHead.headError κ L)
-/
#guard_msgs (whitespace := lax) in
#check @RingSwitching.PrefixHead.head_rbrKnowledgeSoundness
