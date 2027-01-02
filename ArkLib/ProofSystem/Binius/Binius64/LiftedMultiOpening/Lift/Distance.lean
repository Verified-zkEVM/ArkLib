/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Data.CodingTheory.Basic.Distance
public import ArkLib.Data.CodingTheory.ReedSolomon
public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Lift.Basic
import ArkLib.ToMathlib.InformationTheory.Hamming

/-!
# Hamming distance under low-bit lifts

A local disagreement contributes all points in its lift fiber to the common column
distance. The local Reed–Solomon radius then follows from the common radius.
A nearby codeword also inherits the received word's constancy on the lift fibers.

## Main definitions

* `dropLowOfLe`

## Main statements

* `dropLowOfLe_val`
* `hammingDist_dropLowOfLe`
* `mul_local_hammingDist_le_common`
* `local_half_distance_of_lift`
* `local_half_hammingDist_lt_of_common`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.Encoding

open scoped Binius.Binius64

/-- Repeating each coordinate on a fiber multiplies distance by the fiber size. -/
private theorem hammingDist_repeat_fst {I J A : Type*} [Fintype I] [Fintype J] [DecidableEq A]
    (u v : I → A) :
    hammingDist (u ∘ (Prod.fst : I × J → I)) (v ∘ Prod.fst) =
      hammingDist u v * Fintype.card J := by
  classical
  have h : Code.disagreementCols (u ∘ (Prod.fst : I × J → I)) (v ∘ Prod.fst) =
      Code.disagreementCols u v ×ˢ (Finset.univ : Finset J) := by
    ext i
    simp
  rw [Code.hammingDist_eq_disagreementCols_card, h, Finset.card_product, Finset.card_univ,
    ← Code.hammingDist_eq_disagreementCols_card]

private def splitLiftIndex {n a : ℕ} (ha : a ≤ n) :
    Fin (2 ^ n) ≃ Fin (2 ^ (n - a)) × Fin (2 ^ a) :=
  (finCongr (by rw [← pow_add, Nat.sub_add_cancel ha])).trans finProdFinEquiv.symm

/-- Drop the low bits when the full width is given rather than the remaining width. -/
def dropLowOfLe {n a : ℕ} (ha : a ≤ n) (i : Fin (2 ^ n)) : Fin (2 ^ (n - a)) :=
  dropLow a (Fin.cast (by rw [Nat.sub_add_cancel ha]) i)

/-- Dropping `a` low bits right-shifts the index value by `2 ^ a`. -/
@[simp]
theorem dropLowOfLe_val {n a : ℕ} (ha : a ≤ n) (i : Fin (2 ^ n)) :
    (dropLowOfLe ha i).val = i.val / 2 ^ a := rfl

/-- Repeating a word over all low-bit fibers scales its distance by the fiber size. -/
theorem hammingDist_dropLowOfLe {A : Type*} [DecidableEq A] {n a : ℕ} (ha : a ≤ n)
    (u v : Fin (2 ^ (n - a)) → A) :
    hammingDist (u ∘ dropLowOfLe ha) (v ∘ dropLowOfLe ha) = hammingDist u v * 2 ^ a := by
  let e := splitLiftIndex ha
  change hammingDist ((u ∘ Prod.fst) ∘ e) ((v ∘ Prod.fst) ∘ e) = _
  rw [hammingDist_comp_equiv, hammingDist_repeat_fst, Fintype.card_fin]

/-- A fixed-lane projection of the common columns incurs every local disagreement on
every point of the corresponding lift fiber. -/
theorem mul_local_hammingDist_le_common {A B : Type*} [DecidableEq A] [DecidableEq B]
    {n a : ℕ} (ha : a ≤ n) (u v : Fin (2 ^ (n - a)) → A)
    (received encoded : Fin (2 ^ n) → B)
    (project : Fin (2 ^ n) → B → A)
    (hReceived : ∀ i, project i (received i) = u (dropLowOfLe ha i))
    (hEncoded : ∀ i, project i (encoded i) = v (dropLowOfLe ha i)) :
    hammingDist u v * 2 ^ a ≤ hammingDist received encoded := by
  have hDist := hammingDist_comp_le_hammingDist project (x := received) (y := encoded)
  simp_rw [hReceived, hEncoded] at hDist
  change hammingDist (u ∘ dropLowOfLe ha) (v ∘ dropLowOfLe ha) ≤ _ at hDist
  simpa only [hammingDist_dropLowOfLe] using hDist

/-- At the same inverse rate, the common half-minimum-distance condition implies
the corresponding condition in a projected word's smaller domain. -/
theorem local_half_distance_of_lift {dim rate lift eLocal eCommon : ℕ}
    (hLift : lift ≤ dim) (hDisagree : eLocal * 2 ^ lift ≤ eCommon)
    (hCommon : 2 * eCommon < 2 ^ (dim + rate) - 2 ^ dim + 1) :
    2 * eLocal < 2 ^ (dim - lift + rate) - 2 ^ (dim - lift) + 1 := by
  have hDim : (dim - lift) + lift = dim := Nat.sub_add_cancel hLift
  have hLength : (dim - lift + rate) + lift = dim + rate := by omega
  have hScale : 2 ^ (dim + rate) - 2 ^ dim + 1 ≤
      (2 ^ (dim - lift + rate) - 2 ^ (dim - lift) + 1) * 2 ^ lift := by
    rw [Nat.add_mul, Nat.sub_mul, ← pow_add, ← pow_add, Nat.one_mul, hLength, hDim]
    exact Nat.add_le_add_left (Nat.two_pow_pos lift) _
  have hScaled : (2 * eLocal) * 2 ^ lift <
      (2 ^ (dim - lift + rate) - 2 ^ (dim - lift) + 1) * 2 ^ lift := by
    rw [Nat.mul_assoc]
    exact ((Nat.mul_le_mul_left 2 hDisagree).trans_lt hCommon).trans_le hScale
  exact Nat.lt_of_mul_lt_mul_right hScaled

/-- The common column distance yields the local unique-decoding condition for a
lifted Reed–Solomon word. The columns may have different alphabets. -/
theorem local_half_hammingDist_lt_of_common {A B : Type*} [DecidableEq A] [DecidableEq B]
    {dim rate lift : ℕ} (hLift : lift ≤ dim)
    (u v : Fin (2 ^ (dim + rate - lift)) → A)
    (received encoded : Fin (2 ^ (dim + rate)) → B)
    (project : Fin (2 ^ (dim + rate)) → B → A)
    (hReceived : ∀ i, project i (received i) =
      u (dropLowOfLe (by omega : lift ≤ dim + rate) i))
    (hEncoded : ∀ i, project i (encoded i) =
      v (dropLowOfLe (by omega : lift ≤ dim + rate) i))
    (hNear : 2 * hammingDist received encoded < 2 ^ (dim + rate) - 2 ^ dim + 1) :
    2 * hammingDist u v < 2 ^ (dim - lift + rate) - 2 ^ (dim - lift) + 1 :=
  local_half_distance_of_lift hLift
    (mul_local_hammingDist_le_common (by omega) u v received encoded project hReceived hEncoded)
    hNear

/-- If translating the evaluation domain leaves the received word unchanged, a codeword
within its unique-decoding radius is unchanged by the same translation. -/
theorem reedSolomon_fixed_of_near_translation {I F : Type*} [Fintype I] [Field F] [DecidableEq F]
    (domain : I ↪ F) (k : ℕ) (e : Equiv.Perm I) (shift : F) (u v : I → F)
    (hDomain : ∀ i, domain (e i) = domain i + shift) (hReceived : u ∘ e = u)
    (hv : v ∈ ReedSolomon.code domain k)
    (hNear : 2 * hammingDist u v < Code.dist (ReedSolomon.code domain k : Set (I → F))) :
    v ∘ e = v := by
  have hTranslated : v ∘ e ∈ ReedSolomon.code domain k := by
    obtain ⟨p, hDegree, hEvaluation⟩ := ReedSolomon.mem_code_iff_eval.mp hv
    let q : Polynomial F := Polynomial.X + Polynomial.C shift
    have hDegreeQ : 0 < q.degree := by simp [q]
    refine ReedSolomon.mem_code_iff_eval.mpr ⟨p.comp q, ?_, ?_⟩
    · simpa [q, Polynomial.degree_comp hDegreeQ] using hDegree
    · intro i
      simpa only [q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, Function.comp_apply, hDomain] using hEvaluation (e i)
  have hDistance : hammingDist u (v ∘ e) = hammingDist u v := by
    simpa only [hReceived] using hammingDist_comp_equiv e u v
  apply Code.eq_of_lt_dist hTranslated hv
  calc
    hammingDist (v ∘ e) v ≤ hammingDist (v ∘ e) u + hammingDist u v :=
      hammingDist_triangle _ _ _
    _ = 2 * hammingDist u v := by rw [hammingDist_comm (v ∘ e) u, hDistance, two_mul]
    _ < _ := hNear

private theorem gaoMateerPoint_xor (n i j : ℕ) (hWidth : n ≤ 128) :
    gaoMateerPoint n (i ^^^ j) = gaoMateerPoint n i + gaoMateerPoint n j := by
  simp only [gaoMateerPoint, gaoMateerBasisSum_eq_sum _ (Nat.zero_add n ▸ hWidth),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.testBit_xor]
  cases i.testBit k.val <;> cases j.testBit k.val <;> simp [CharTwo.add_self_eq_zero]

private def xorIndex {n : ℕ} (mask : Fin (2 ^ n)) : Equiv.Perm (Fin (2 ^ n)) where
  toFun i := ⟨i.val ^^^ mask.val, Nat.xor_lt_two_pow i.isLt mask.isLt⟩
  invFun i := ⟨i.val ^^^ mask.val, Nat.xor_lt_two_pow i.isLt mask.isLt⟩
  left_inv i := Fin.ext (by simp)
  right_inv i := Fin.ext (by simp)

/-- A nearby Gao–Mateer codeword is constant on the lift fibers of a repeated received word.
The projected values are determined by the codeword at one representative of each fiber. -/
theorem exists_eq_comp_dropLowOfLe_of_rs_close {width lift : ℕ}
    (hWidth : width ≤ 128) (hLift : lift ≤ width) (domain : Fin (2 ^ width) ↪ Ghash)
    (hDomain : ∀ i, domain i = gaoMateerPoint width i.val)
    (k : ℕ) (uLocal : Fin (2 ^ (width - lift)) → Ghash) (v : Fin (2 ^ width) → Ghash)
    (hv : v ∈ ReedSolomon.code domain k)
    (hNear : 2 * hammingDist (uLocal ∘ dropLowOfLe hLift) v <
      Code.dist (ReedSolomon.code domain k : Set (Fin (2 ^ width) → Ghash))) :
    ∃ vLocal : Fin (2 ^ (width - lift)) → Ghash, v = vLocal ∘ dropLowOfLe hLift := by
  have hFiber (i j : Fin (2 ^ width)) (h : dropLowOfLe hLift i = dropLowOfLe hLift j) :
      v i = v j := by
    let mask : Fin (2 ^ width) := ⟨i.val ^^^ j.val, Nat.xor_lt_two_pow i.isLt j.isLt⟩
    have hDiv : i.val / 2 ^ lift = j.val / 2 ^ lift := congrArg Fin.val h
    have hMask : mask.val < 2 ^ lift := by
      apply (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos lift)).mp
      simp [mask, Nat.xor_div_two_pow, hDiv]
    let e := xorIndex mask
    have hTranslate (p : Fin (2 ^ width)) :
        domain (e p) = domain p + gaoMateerPoint width mask.val := by
      simp only [hDomain]
      exact gaoMateerPoint_xor _ _ _ hWidth
    let u := uLocal ∘ dropLowOfLe hLift
    have hReceived : u ∘ e = u := by
      funext p
      apply congrArg uLocal
      apply Fin.ext
      change (p.val ^^^ mask.val) / 2 ^ lift = p.val / 2 ^ lift
      simp [Nat.xor_div_two_pow, Nat.div_eq_of_lt hMask]
    have hFixed := reedSolomon_fixed_of_near_translation domain k e _ u v
      hTranslate hReceived hv hNear
    have hImage : e i = j := Fin.ext (by simp [e, xorIndex, mask])
    exact (congrFun hFixed i).symm.trans (congrArg v hImage)
  let rep (i : Fin (2 ^ (width - lift))) : Fin (2 ^ width) :=
    (splitLiftIndex hLift).symm (i, (0 : Fin (2 ^ lift)))
  have hRep (i : Fin (2 ^ (width - lift))) : dropLowOfLe hLift (rep i) = i :=
    congrArg Prod.fst ((splitLiftIndex hLift).apply_symm_apply (i, 0))
  exact ⟨v ∘ rep, funext fun i => hFiber i _ (hRep _).symm⟩

end Binius.Binius64.Encoding
