/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Fri.Batch
public import CompPoly.Multilinear.Basic
import ArkLib.ProofSystem.Binius.Binius64.Encoding.LaneFolding
import Mathlib.Data.Fintype.BigOperators

/-!
# Boolean-table weights for batched Binius64 FRI

Lane folding evaluates a little-endian Boolean table. Splitting the challenge coordinates
into two windows splits the equality weight into low-bit and high-bit factors.

## Main statements

* `oracleWeight_eq_prod`
* `evalMle_eq_oracleWeight_sum`
* `foldLanes_eq_sum`
* `oracleWeight_append`
* `weighted_sum_append`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

open scoped BigOperators
open CompPoly

namespace Binius.Binius64.AdditiveFri.Batch

variable {F : Type} [CommRing F]

private theorem array_foldl_mul_eq_prod {α : Type} (entries : Array α) (f : α → F) :
    entries.foldl (fun a x => a * f x) 1 = ∏ i : Fin entries.size, f entries[i] := by
  rw [← Array.foldl_toList, ← List.foldl_map (f := f) (g := (· * ·)), ← List.prod_eq_foldl]
  rw [show entries.toList = List.ofFn (fun i : Fin entries.size => entries[i.val]) by
    rw [← Array.toList_ofFn, Array.ofFn_getElem]]
  simp [List.map_ofFn, List.prod_ofFn]

/-- The weight of one Boolean index is the product of its coordinate weights. -/
theorem oracleWeight_eq_prod (coordinates : Array F) (index : Nat) :
    oracleWeight coordinates index =
      ∏ j : Fin coordinates.size,
        if index.testBit j.val then coordinates[j] else 1 - coordinates[j] := by
  unfold oracleWeight
  rw [array_foldl_mul_eq_prod]
  refine Fintype.prod_equiv (finCongr Array.size_zipIdx) _ _ ?_
  intro j
  simp [Array.getElem_zipIdx]

/-- Evaluate a Boolean table as a sum against multilinear equality weights. -/
theorem evalMle_eq_oracleWeight_sum (coordinates : Array F)
    (f : Fin (2 ^ coordinates.size) → F) :
    CMlPolynomialEval.evalMle (Vector.ofFn f)
        (Vector.ofFn fun j : Fin coordinates.size => coordinates.getD j.val 0) =
      ∑ i : Fin (2 ^ coordinates.size), f i * oracleWeight coordinates i.val := by
  rw [CMlPolynomialEval.eval_mle_eq_eval, CMlPolynomialEval.eval,
    Vector.dotProduct_eq_root_dotProduct]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [Vector.get_ofFn, oracleWeight_eq_prod]
  apply congrArg (f i * ·)
  have hBasis := CMlPolynomialEval.lagrangeBasis_getElem
    (w := Vector.ofFn (fun j : Fin coordinates.size => coordinates.getD j.val 0)) i
  simp only [Fin.getElem_fin] at hBasis
  rw [Vector.get_eq_getElem, hBasis]
  simp only [Vector.getElem_ofFn, BitVec.getLsb_eq_getElem, Fin.getElem_fin, BitVec.getElem_ofFin]
  apply Finset.prod_congr rfl
  intro j _
  have hj : coordinates.getD j.val 0 = coordinates[j] := by
    simp [Array.getD_eq_getD_getElem?, j.isLt]
  rw [hj]
  rfl

/-- Lane folding is evaluation of its Boolean table against the challenge weights. -/
theorem foldLanes_eq_sum (coords table : Array F) (hSize : table.size = 2 ^ coords.size) :
    AdditiveFri.foldLanes table coords =
      ∑ i : Fin (2 ^ coords.size), table[i.val]'(hSize.symm ▸ i.isLt) *
        oracleWeight coords i.val := by
  let f : Fin (2 ^ coords.size) → F := fun i => table[i.val]'(hSize.symm ▸ i.isLt)
  have hTable : Array.ofFn f = table := by
    apply Array.ext
    · simp [hSize]
    · intro j _ _
      simp [f]
  have hLanes := Encoding.foldLanes_eq_evalMle coords f
  rw [hTable] at hLanes
  rw [hLanes, ← show (fun j : Fin coords.size => coords.getD j.val 0) =
    (fun j : Fin coords.size => coords[j.val]?.getD 0) from
      funext fun _ => Array.getD_eq_getD_getElem?]
  exact evalMle_eq_oracleWeight_sum coords f

/-- Split the weight of a combined index into its low-bit and high-bit factors. -/
theorem oracleWeight_append (low high : Array F) (a b : Nat)
    (ha : a < 2 ^ low.size) :
    oracleWeight (low ++ high) (2 ^ low.size * b + a) =
      oracleWeight low a * oracleWeight high b := by
  simp only [oracleWeight_eq_prod]
  let weight : Fin (low.size + high.size) → F := fun j =>
    let c := (low ++ high)[j.val]'(by simp)
    if (2 ^ low.size * b + a).testBit j.val then c else 1 - c
  trans ∏ j : Fin (low.size + high.size), weight j
  · refine Fintype.prod_equiv (finCongr Array.size_append) _ _ ?_
    intro j
    rfl
  rw [Fin.prod_univ_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    have hBit := Nat.testBit_two_pow_mul_add b ha j.val
    simp only [j.isLt, ite_true] at hBit
    simp [weight, hBit, Array.getElem_append_left j.isLt]
  · apply Finset.prod_congr rfl
    intro j _
    have hLe : low.size ≤ low.size + j.val := Nat.le_add_right _ _
    have hBit := Nat.testBit_two_pow_mul_add b ha (low.size + j.val)
    simp only [Nat.not_lt.mpr hLe, ite_false, Nat.add_sub_cancel_left] at hBit
    simp [weight, hBit, Array.getElem_append_right hLe]

/-- Reindex a weighted sum over concatenated coordinates as two nested sums. -/
theorem weighted_sum_append (low high : Array F) (f : Nat → F) :
    (∑ i : Fin (2 ^ (low ++ high).size), f i.val * oracleWeight (low ++ high) i.val) =
      ∑ a : Fin (2 ^ low.size), ∑ b : Fin (2 ^ high.size),
        f (2 ^ low.size * b.val + a.val) *
          (oracleWeight low a.val * oracleWeight high b.val) := by
  let e : Fin (2 ^ low.size) × Fin (2 ^ high.size) ≃ Fin (2 ^ (low ++ high).size) :=
    (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr (by rw [Array.size_append,
      pow_add, Nat.mul_comm])))
  have hIndex (a : Fin (2 ^ low.size)) (b : Fin (2 ^ high.size)) :
      (e (a, b)).val = 2 ^ low.size * b.val + a.val := by
    change a.val + 2 ^ low.size * b.val = 2 ^ low.size * b.val + a.val
    omega
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp_rw [hIndex]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [oracleWeight_append low high a.val b.val a.isLt]

private theorem evalMle_const {n : Nat} (point : Vector F n) (value : F) :
    CMlPolynomialEval.evalMle (Vector.ofFn (fun _ : Fin (2 ^ n) => value)) point = value := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [CMlPolynomialEval.evalMle_succ]
    have hStep : CMlPolynomialEval.evalMleLayer (Vector.ofFn (fun _ : Fin (2 ^ (n + 1)) =>
        value)) point.head = Vector.ofFn (fun _ : Fin (2 ^ n) => value) := by
      apply Vector.ext
      intro i hi
      rw [← Vector.get_eq_getElem _ ⟨i, hi⟩, CMlPolynomialEval.evalMleLayer_get]
      simp [Vector.get_ofFn]
      ring
    rw [hStep]
    exact ih point.tail

/-- The equality weights on the Boolean cube sum to one. -/
theorem sum_oracleWeight (point : Array F) :
    ∑ i : Fin (2 ^ point.size), oracleWeight point i.val = 1 := by
  have h := evalMle_eq_oracleWeight_sum point (fun _ => (1 : F))
  rw [evalMle_const] at h
  simpa using h.symm

/-- Fold a Boolean table given by an index function. -/
theorem foldLanes_ofFn_eq_sum (coords : Array F) (f : Fin (2 ^ coords.size) → F) :
    AdditiveFri.foldLanes (Array.ofFn f) coords =
      ∑ i : Fin (2 ^ coords.size), f i * oracleWeight coords i.val := by
  rw [foldLanes_eq_sum coords (Array.ofFn f) Array.size_ofFn]
  simp

/-- If the table ignores its low-bit coordinates, folding those coordinates has no effect. -/
theorem ignored_low_bits_fold (low high : Array F) (f : Nat → F) :
    AdditiveFri.foldLanes (Array.ofFn fun i : Fin (2 ^ (low ++ high).size) =>
      f (i.val / 2 ^ low.size)) (low ++ high) =
    AdditiveFri.foldLanes (Array.ofFn fun i : Fin (2 ^ high.size) => f i.val) high := by
  rw [foldLanes_ofFn_eq_sum, foldLanes_ofFn_eq_sum]
  refine (weighted_sum_append low high (fun i => f (i / 2 ^ low.size))).trans ?_
  have hDiv (a : Fin (2 ^ low.size)) (b : Fin (2 ^ high.size)) :
      (2 ^ low.size * b.val + a.val) / 2 ^ low.size = b.val := by
    rw [Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt a.isLt, Nat.add_zero]
  simp_rw [hDiv]
  calc
    _ = ∑ a : Fin (2 ^ low.size), oracleWeight low a.val *
        ∑ b : Fin (2 ^ high.size), f b.val * oracleWeight high b.val := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by rw [← Finset.sum_mul, sum_oracleWeight, one_mul]

/-- A constant lane table folds to its common value. -/
theorem foldLanes_ofFn_const (point : Array F) (value : F) :
    AdditiveFri.foldLanes (Array.ofFn fun _ : Fin (2 ^ point.size) => value) point = value := by
  rw [Encoding.foldLanes_eq_evalMle, evalMle_const]

end Binius.Binius64.AdditiveFri.Batch
