/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import ArkLib.ToCompPoly.Univariate.ArithmeticConvolutionCost
public import VCVio.OracleComp.QueryTracking.RunLog

/-!
# The coefficient windows of raw multiplication

`mulRawFast_eq_entrySums` unfolds CompPoly's loop as one left fold per output position.
`runLog_mulRaw` gives the whole log of the measured program on those same windows.
It fixes the two read addresses, the operands of each multiplication and addition, and
the position of each metadata tick. Each pair of stored indices occurs once
(`Convolution.flatten_windows_perm`). The equations concern the Lean definitions.
They give no cost for allocating arrays, computing indices or executing a field operation.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace CompPoly.Arithmetic
open OracleComp OracleSpec

namespace Convolution

variable {R : Type} [Zero R] [Add R] [Mul R]

/-- Start each output entry at zero, then add its products from left to right. -/
def entrySums (p q : Array R) (rows : List (List (ℕ × ℕ))) : Array R :=
  (rows.map fun row ↦ row.foldl (fun s t ↦ s + p.getD t.1 0 * q.getD t.2 0) 0).toArray

private theorem terms_succ (k lo len : ℕ) :
    terms k lo (len + 1) = terms k lo len ++ [(lo + len, k - (lo + len))] := by
  simp only [terms, List.range'_1_concat, List.map_append, List.map_singleton]

private theorem fold_terms (p q : Array R) (k lo len : ℕ) :
    (terms k lo len).foldl (fun s t ↦ s + p.getD t.1 0 * q.getD t.2 0) 0 =
      len.fold (fun t _ s ↦ s + p.getD (lo + t) 0 * q.getD (k - (lo + t)) 0) 0 := by
  induction len with
  | zero => simp [terms]
  | succ len ih =>
    rw [terms_succ, List.foldl_append, ih, Nat.fold_succ]
    rfl

/-- List the measured instructions in one row, with `s` the sum so far. -/
def rowOps (p q : Array R) : List (ℕ × ℕ) → R → List (ArithmeticOp R)
  | [], _ => []
  | (i, j) :: ts, s =>
    let a := p.getD i 0
    let b := q.getD j 0
    .metadata :: .coefficientRead p i :: .coefficientRead q j ::
      .mul a b :: .add s (a * b) :: rowOps p q ts (s + a * b)

/-- Emit a tick before each row and one final tick. Every row starts at zero. -/
def entryOps (p q : Array R) (rows : List (List (ℕ × ℕ))) : List (ArithmeticOp R) :=
  (rows.flatMap fun row ↦ .metadata :: rowOps p q row 0) ++ [.metadata]

private theorem rowOps_append (p q : Array R) (xs ys : List (ℕ × ℕ)) (s : R) :
    rowOps p q (xs ++ ys) s = rowOps p q xs s ++
      rowOps p q ys (xs.foldl (fun acc t ↦ acc + p.getD t.1 0 * q.getD t.2 0) s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨i, j⟩
    simp only [List.cons_append, rowOps, List.foldl_cons, ih]

end Convolution

open Convolution

/-- CompPoly's raw multiplication loop adds the products in each window to zero. -/
theorem mulRawFast_eq_entrySums {R : Type} [Semiring R] (p q : CPolynomial.Raw R) :
    CPolynomial.Raw.mulRawFast p q = entrySums p q (windows p.size q.size) := by
  by_cases hp : p.size = 0
  · rw [Array.eq_empty_of_size_eq_zero (by simp [hp] :
        (CPolynomial.Raw.mulRawFast p q).size = 0)]
    simp [windows, hp, entrySums]
  rw [mulRawFast_eq_ofFn q hp]
  simp only [entrySums, windows, ite_eq_right hp, List.map_ofFn, Function.comp_def,
    window, fold_terms, List.toArray_ofFn]

section Log
variable {F : Type} [Zero F] [Add F] [Sub F] [Mul F] [Inv F] [DecidableEq F]

private theorem log_tick : runLog (arithmeticAnswer (F := F)) tick = [⟨.metadata, ()⟩] :=
  runLog_query arithmeticAnswer .metadata

private theorem log_certifiedMap {A B : Type} (f : A → B)
    (step : (a : A) → OracleComp (ArithmeticSpec F) {b : B // b = f a}) (xs : List A) :
    runLog arithmeticAnswer (certifiedMap f step xs) =
      (xs.flatMap fun a ↦ ⟨.metadata, ()⟩ :: runLog arithmeticAnswer (step a)) ++
        [⟨.metadata, ()⟩] := by
  induction xs with
  | nil => simp [certifiedMap, log_tick]
  | cons x xs ih => simp [certifiedMap, log_tick, runLog_bind, ih]

private theorem log_convolutionEntry (p q : CPolynomial.Raw F) (k lo len : ℕ) :
    runLog arithmeticAnswer (convolutionEntry p q k lo len) =
      (rowOps p q (terms k lo len) 0).map fun op ↦ ⟨op, arithmeticAnswer op⟩ := by
  induction len with
  | zero => simp [convolutionEntry, terms, rowOps]
  | succ len ih =>
    rw [convolutionEntry, runLog_bind, ih, terms_succ, rowOps_append, fold_terms]
    have h := (evalWithAnswerFn arithmeticAnswer (convolutionEntry p q k lo len)).property
    rw [List.map_append, List.append_cancel_left_eq]
    simp only [rowOps, Array.getD_eq_getD_getElem?]
    simp only [runLog_bind, log_tick, runLog_pure, List.append_nil]
    rw [h]
    erw [runLog_query arithmeticAnswer (.coefficientRead p (lo + len)),
      runLog_query arithmeticAnswer (.coefficientRead q (k - (lo + len))),
      runLog_query arithmeticAnswer (.mul _ _), runLog_query arithmeticAnswer (.add _ _)]
    rfl

end Log

/-- The query log of measured multiplication lists the requests and certified answers for the
windows in `mulRawFast_eq_entrySums`. The full instruction set requires subtraction, inversion
and decidable equality. The log contains only reads, products, sums and metadata. -/
theorem runLog_mulRaw {F : Type} [Semiring F] [Sub F] [Inv F] [DecidableEq F]
    (p q : CPolynomial.Raw F) :
    runLog arithmeticAnswer (mulRaw p q) =
      (entryOps p q (windows p.size q.size)).map fun op ↦ ⟨op, arithmeticAnswer op⟩ := by
  by_cases hp : p.size = 0
  · simp [mulRaw, hp, log_tick, windows, entryOps]
  simp [mulRaw, hp, certifiedOfFn, log_certifiedMap, log_convolutionEntry,
    entryOps, windows, window, List.ofFn_eq_map, List.map_flatMap, List.flatMap_map]

end CompPoly.Arithmetic
