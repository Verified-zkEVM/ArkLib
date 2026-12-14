/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ToCompPoly.Univariate.ArithmeticMeasured
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Gaussian elimination for several right-hand sides

The algorithm stores the matrix by columns. Once a pivot has been used, its column is
the corresponding column of the identity. If a remaining column has no pivot, it is a
linear combination of those identity columns. Each step applies the same invertible row
operation to the matrix and to all right-hand sides.

Each step returns a vector of vectors so that Lean computes its entries before the next
pivot. Returning a function here can defer the entire update until each lookup, causing
repeated evaluation of all preceding steps.

## Main definitions

* `Whir.solveLinearMulti` reduces a square matrix and all right-hand sides together.
* `Whir.solveLinearMultiBudgetedProgram` charges arithmetic instructions and traversal ticks.

## Main statements

* `Whir.solveLinearMulti_spec` recovers every supplied solution of an injective system.
* `Whir.solveLinearMulti_of_singular` rules out success for a singular matrix.
* `Whir.profileArithmetic_solveLinearMultiProgram_le` bounds every cost coordinate.

## References

* `ArkLib.ToCompPoly.Univariate.ArithmeticMeasured` defines the cost model.
-/

@[expose] public section

namespace Whir

open CompPoly OracleComp PFunctor.FreeM

variable {F : Type} [Field F] [DecidableEq F] {N M : ℕ}

namespace Elimination

/-- Read a materialized block by column and row index. -/
def readBlock (C : Vector (Vector F N) M) (j : Fin M) (i : Fin N) : F :=
  (C.get j).get i

@[simp] private theorem get_ofFn {α : Type} (f : Fin N → α) (i : Fin N) :
    (Vector.ofFn f).get i = f i := by
  simp [Vector.get]
  rfl

/-- First remaining row with a nonzero entry in the current column. -/
def pivot (todo : List (Fin N)) (a : Fin N → F) : Option (Fin N) :=
  todo.find? fun i => !decide (a i = 0)

/-- Swap the pivot row into slot `k`, normalize it and clear the column. -/
def reduce (k p : Fin N) (a : Fin N → F) (b : F) (v : Fin N → F) : Vector F N :=
  let t := b * v p
  Vector.ofFn fun i => if i = k then t else
    v (Equiv.swap k p i) - a (Equiv.swap k p i) * t

/-- Apply the same pivot operation to each column of a block. -/
def step (k p : Fin N) (a : Fin N → F) (b : F)
    (C : Fin M → Fin N → F) : Vector (Vector F N) M :=
  Vector.ofFn fun j => reduce k p a b (C j)

/-- Reduce the columns indexed by the remaining list, carrying the right-hand sides along. -/
def loop : List (Fin N) → (Fin N → Fin N → F) → (Fin M → Fin N → F) →
    Option (Fin M → Fin N → F)
  | [], _, B => some B
  | k :: ks, C, B => do
    let p ← pivot (k :: ks) (C k)
    let b := (C k p)⁻¹
    let D := step k p (C k) b C
    let Y := step k p (C k) b B
    loop ks (readBlock D) (readBlock Y)

private def combine (C : Fin N → Fin N → F) (x : Fin N → F) (i : Fin N) : F :=
  ∑ j, C j i * x j

private def unitCol (k i : Fin N) : F := if i = k then 1 else 0

private theorem pivot_exists {C : Fin N → Fin N → F} {k : Fin N} {ks : List (Fin N)}
    (hinj : Function.Injective (combine C))
    (h : ∀ j, j ∉ k :: ks → C j = unitCol j) :
    ∃ p ∈ k :: ks, C k p ≠ 0 ∧ pivot (k :: ks) (C k) = some p := by
  cases hp : pivot (k :: ks) (C k) with
  | some p =>
    exact ⟨p, List.mem_of_find?_eq_some hp, by simpa using List.find?_some hp, rfl⟩
  | none =>
    have hz : ∀ i ∈ k :: ks, C k i = 0 := by
      simpa using List.find?_eq_none.mp hp
    let x : Fin N → F := fun j => if j ∈ k :: ks then 0 else C k j
    have he : combine C x = combine C (unitCol k) := by
      funext i
      have hx (j : Fin N) : C j i * x j = unitCol j i * x j := by
        by_cases hj : j ∈ k :: ks
        · simp only [x, ite_eq_left hj, mul_zero]
        · rw [h j hj]
      unfold combine
      simp_rw [hx]
      simp [unitCol, ite_mul, mul_ite]
      by_cases hi : i ∈ k :: ks
      · simp [x, hz i hi]
      · simp only [x, ite_eq_right hi]
    have := congrFun (hinj he) k
    simp [x, unitCol] at this

omit [DecidableEq F] in
private theorem reduce_injective (k p : Fin N) (a : Fin N → F) {b : F} (hb : b ≠ 0) :
    Function.Injective (fun v => (reduce k p a b v).get) := by
  intro x y h
  have ht := congrFun h k
  simp only [reduce, get_ofFn, ite_true] at ht
  funext i
  by_cases hi : i = p
  · exact hi.symm ▸ mul_left_cancel₀ hb ht
  · have hj : Equiv.swap k p i ≠ k := by
      simpa using (Equiv.swap k p).injective.ne hi
    simpa [reduce, hj, ht] using congrFun h (Equiv.swap k p i)

omit [DecidableEq F] in
private theorem combine_step (k p : Fin N) (a : Fin N → F) (b : F)
    (C : Fin N → Fin N → F) (x : Fin N → F) :
    combine (readBlock (step k p a b C)) x = (reduce k p a b (combine C x)).get := by
  funext i
  by_cases hi : i = k <;>
    simp [combine, readBlock, step, reduce, hi, sub_mul, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_assoc]

omit [DecidableEq F] in
private theorem step_unit {k p : Fin N} {ks : List (Fin N)} {C : Fin N → Fin N → F}
    (hp : p ∈ k :: ks) (hn : C k p ≠ 0)
    (h : ∀ j, j ∉ k :: ks → C j = unitCol j) :
    ∀ j, j ∉ ks → readBlock (step k p (C k) (C k p)⁻¹ C) j = unitCol j := by
  intro j hj
  funext i
  by_cases hkj : j = k
  · subst j
    by_cases hi : i = k <;> simp [readBlock, step, reduce, unitCol, hi, inv_mul_cancel₀ hn]
  · have hpj : p ≠ j := by rintro rfl; simp [hkj, hj] at hp
    have hswap : Equiv.swap k p i = j ↔ i = j := by
      rw [← Equiv.eq_symm_apply]
      simp [Equiv.swap_apply_of_ne_of_ne hkj hpj.symm]
    rw [readBlock, step, get_ofFn, h j (by simp [hkj, hj])]
    by_cases hi : i = k
    · subst i
      simp [reduce, unitCol, hpj, Ne.symm hkj]
    · simp [reduce, unitCol, hi, hpj, hswap]

private theorem loop_spec (todo : List (Fin N)) (C : Fin N → Fin N → F)
    (B X : Fin M → Fin N → F)
    (hinj : Function.Injective (combine C)) (h : ∀ j, j ∉ todo → C j = unitCol j)
    (hs : ∀ r, combine C (X r) = B r) : loop todo C B = some X := by
  induction todo generalizing C B with
  | nil =>
    have hC : C = unitCol := funext fun j => h j (by simp)
    have he : X = B := by
      funext r i
      simpa [combine, hC, unitCol, ite_mul] using congrFun (hs r) i
    rw [loop, he]
  | cons k ks ih =>
    obtain ⟨p, hp, hn, he⟩ := pivot_exists hinj h
    simp only [loop, he, Option.bind_some, Option.bind_eq_bind]
    apply ih
    · intro x y heq
      rw [combine_step, combine_step] at heq
      exact hinj (reduce_injective _ _ _ (inv_ne_zero hn) heq)
    · exact step_unit hp hn h
    · intro r
      funext i
      rw [combine_step, hs, readBlock, step, get_ofFn]

private theorem injective_of_success (todo : List (Fin N)) (C : Fin N → Fin N → F)
    (B X : Fin M → Fin N → F) (h : ∀ j, j ∉ todo → C j = unitCol j)
    (hs : loop todo C B = some X) : Function.Injective (combine C) := by
  induction todo generalizing C B with
  | nil =>
    have hC : C = unitCol := funext fun j => h j (by simp)
    intro x y he
    funext i
    simpa [combine, hC, unitCol, ite_mul] using congrFun he i
  | cons k ks ih =>
    cases he : pivot (k :: ks) (C k) with
    | none => simp [loop, he] at hs
    | some p =>
      have hp := List.mem_of_find?_eq_some he
      have hn : C k p ≠ 0 := by simpa using List.find?_some he
      simp only [loop, he, Option.bind_some, Option.bind_eq_bind] at hs
      intro x y hxy
      apply ih _ _ (step_unit hp hn h) hs
      rw [combine_step, combine_step, hxy]

end Elimination

open Elimination

/-- Solve all columns of `B` by one Gauss-Jordan reduction of `A`. The first index of
`B` and of the solution selects the right-hand side. A missing pivot returns `none`. -/
def solveLinearMulti (A : Fin N → Fin N → F) (B : Fin M → Fin N → F) :
    Option (Fin M → Fin N → F) :=
  loop (List.finRange N) (fun j i => A i j) B

/-- For an injective coefficient matrix the solver returns the given simultaneous solution. -/
theorem solveLinearMulti_spec (A : Fin N → Fin N → F) (B X : Fin M → Fin N → F)
    (hinj : ∀ x y : Fin N → F, (∀ i, ∑ j, A i j * x j = ∑ j, A i j * y j) → x = y)
    (hs : ∀ r i, ∑ j, A i j * X r j = B r i) :
    solveLinearMulti A B = some X :=
  loop_spec _ _ _ _ (fun {x y} h => hinj x y (congrFun h))
    (by simp) (fun r => funext (hs r))

/-- A singular matrix yields no result, even when all right-hand sides are consistent. -/
theorem solveLinearMulti_of_singular (A : Fin N → Fin N → F) (B : Fin M → Fin N → F)
    (hs : ¬ Function.Injective (fun x : Fin N → F => fun i => ∑ j, A i j * x j)) :
    solveLinearMulti A B = none := by
  cases he : solveLinearMulti A B with
  | none => rfl
  | some X =>
    exact (hs (injective_of_success (List.finRange N) (fun j i => A i j) B X (by simp) he)).elim

namespace Elimination

/-- A certified table of entries computed by arithmetic programs. -/
def tableProgram {α : Type} (f : Fin N → α)
    (cell : (i : Fin N) → OracleComp (ArithmeticSpec F) {x // x = f i}) :
    OracleComp (ArithmeticSpec F) {t // t = Vector.ofFn f} := do
  let xs ← Arithmetic.certifiedMap f cell (List.finRange N)
  let v : Vector α N := ⟨xs.val.toArray, by simp [xs.property]⟩
  pure ⟨v, by
    apply Vector.toArray_inj.mp
    simp [v, xs.property, ← List.ofFn_eq_map]⟩

private theorem table_bound {α : Type} (f : Fin N → α)
    (cell : (i : Fin N) → OracleComp (ArithmeticSpec F) {x // x = f i})
    (q : ArithmeticCostKind) (d : ℕ) (h : ∀ i, (profileArithmetic (cell i)).2 q ≤ d) :
    (profileArithmetic (tableProgram f cell)).2 q ≤ N * d + (N + 1) := by
  have aux (l : List (Fin N)) :
      (l.map fun i => (profileArithmetic (cell i)).2 q).sum ≤ l.length * d := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm _ d]
      exact Nat.add_le_add (h i) ih
  simp only [tableProgram, profileArithmetic_bind_certified, profileArithmetic_pure, add_zero,
    Arithmetic.profileArithmetic_certifiedMap, List.length_finRange]
  exact Nat.add_le_add (by simpa using aux (List.finRange N)) (by split <;> omega)

/-- Pivot search charges one field comparison per visited row. -/
def pivotProgram (a : Fin N → F) : (l : List (Fin N)) →
    OracleComp (ArithmeticSpec F) {p // p = pivot l a}
  | [] => pure ⟨none, rfl⟩
  | i :: l => do
    let z ← Arithmetic.eq (a i) 0
    if hz : z.val = true then
      let p ← pivotProgram a l
      pure ⟨p.val, by
        rw [p.property]
        simp [pivot, ← z.property, hz]⟩
    else
      pure ⟨some i, by simp [pivot, ← z.property, hz]⟩

private theorem pivot_bound (a : Fin N → F) (l : List (Fin N)) (q : ArithmeticCostKind) :
    (profileArithmetic (pivotProgram a l)).2 q ≤ l.length := by
  induction l with
  | nil => simp [pivotProgram]
  | cons i l ih =>
    simp only [pivotProgram, profileArithmetic_bind_certified, profileArithmetic_eq,
      List.length_cons, Pi.add_apply, arithmeticCost, ArithmeticOp.costKind]
    by_cases hz : decide (a i = 0) = true <;> simp only [hz, dite_true, dite_false,
      Bool.false_eq_true, profileArithmetic_bind_certified, profileArithmetic_pure,
      add_zero, Pi.zero_apply] <;> cases q <;> simp <;> omega

/-- Clear a single entry using the normalized pivot entry `t`. -/
def entryProgram (k p i : Fin N) (a v : Fin N → F) (t : F) :
    OracleComp (ArithmeticSpec F) {x // x = if i = k then t else
      v (Equiv.swap k p i) - a (Equiv.swap k p i) * t} := do
  if h : i = k then
    pure ⟨t, by rw [ite_eq_left h]⟩
  else
    let u ← Arithmetic.mul (a (Equiv.swap k p i)) t
    let x ← Arithmetic.sub (v (Equiv.swap k p i)) u.val
    pure ⟨x.val, by rw [ite_eq_right h, x.property, u.property]⟩

omit [Field F] [DecidableEq F] in
private theorem unit_bound (op : ArithmeticOp F) (q : ArithmeticCostKind) :
    arithmeticCost op q ≤ 1 := by
  unfold arithmeticCost
  split <;> decide

private theorem entry_bound (k p i : Fin N) (a v : Fin N → F) (t : F)
    (q : ArithmeticCostKind) : (profileArithmetic (entryProgram k p i a v t)).2 q ≤ 2 := by
  unfold entryProgram
  split <;> simp only [profileArithmetic_bind_certified, profileArithmetic_pure,
    profileArithmetic_mul, profileArithmetic_sub, add_zero, Pi.add_apply, Pi.zero_apply]
  · exact Nat.zero_le _
  · exact Nat.add_le_add (unit_bound _ _) (unit_bound _ _)

/-- Normalize one pivot entry and clear its column. -/
def reduceProgram (k p : Fin N) (a : Fin N → F) (b : F) (v : Fin N → F) :
    OracleComp (ArithmeticSpec F) {x // x = reduce k p a b v} := do
  let t ← Arithmetic.mul b (v p)
  let x ← tableProgram (fun i => if i = k then t.val else
    v (Equiv.swap k p i) - a (Equiv.swap k p i) * t.val)
    (fun i => entryProgram k p i a v t.val)
  pure ⟨x.val, by rw [x.property, t.property]; rfl⟩

private theorem reduce_bound (k p : Fin N) (a : Fin N → F) (b : F) (v : Fin N → F)
    (q : ArithmeticCostKind) :
    (profileArithmetic (reduceProgram k p a b v)).2 q ≤ 1 + (N * 2 + (N + 1)) := by
  simp only [reduceProgram, profileArithmetic_bind_certified, profileArithmetic_pure, add_zero,
    profileArithmetic_mul, Pi.add_apply]
  exact Nat.add_le_add (unit_bound _ _) (table_bound _ _ q 2
    (fun i => entry_bound k p i a v _ q))

/-- Apply a pivot to all columns in one block, reusing the supplied inverse. -/
def stepProgram (k p : Fin N) (a : Fin N → F) (b : F) (C : Fin M → Fin N → F) :
    OracleComp (ArithmeticSpec F) {x // x = step k p a b C} :=
  tableProgram _ fun j => reduceProgram k p a b (C j)

private theorem step_bound (k p : Fin N) (a : Fin N → F) (b : F) (C : Fin M → Fin N → F)
    (q : ArithmeticCostKind) :
    (profileArithmetic (stepProgram k p a b C)).2 q ≤ M * (1 + (N * 2 + (N + 1))) + (M + 1) :=
  table_bound _ _ q _ (fun j => reduce_bound k p a b (C j) q)

/-- One pivot search and one inversion serve both blocks in each successful round. -/
def loopProgram : (l : List (Fin N)) → (C : Fin N → Fin N → F) → (B : Fin M → Fin N → F) →
    OracleComp (ArithmeticSpec F) {x // x = loop l C B}
  | [], _, B => pure ⟨some B, rfl⟩
  | k :: ks, C, B => do
    let z ← pivotProgram (C k) (k :: ks)
    match hz : z.val with
    | none => pure ⟨none, by simp [loop, ← z.property, hz]⟩
    | some p =>
      let b ← Arithmetic.inv (C k p)
      let D ← stepProgram k p (C k) b.val C
      let Y ← stepProgram k p (C k) b.val B
      let x ← loopProgram ks (readBlock D.val) (readBlock Y.val)
      pure ⟨x.val, by
        rw [x.property, D.property, Y.property, b.property]
        simp [loop, ← z.property, hz]⟩

end Elimination

/-- A uniform bound per cost coordinate. Each of `N` pivots visits at most `N` rows,
inverts one entry and updates `N + M` columns of length `N`. Index operations, array
access, allocation and field bit complexity are outside the arithmetic model. -/
def solveLinearMultiCost (N M : ℕ) : ArithmeticCost :=
  fun _ => 3 * N ^ 3 + 3 * N ^ 2 * M + 4 * N ^ 2 + 3 * N * M + 3 * N

private def pivotBudget (N M : ℕ) : ℕ :=
  let column := 1 + (N * 2 + (N + 1))
  let block := fun n => n * column + (n + 1)
  N + 1 + block N + block M

private theorem loop_bound (l : List (Fin N)) (C : Fin N → Fin N → F) (B : Fin M → Fin N → F)
    (hl : l.length ≤ N) (q : ArithmeticCostKind) :
    (profileArithmetic (loopProgram l C B)).2 q ≤ l.length * pivotBudget N M := by
  induction l generalizing C B with
  | nil => simp [loopProgram]
  | cons k ks ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    dsimp only [pivotBudget] at ih ⊢
    simp only [loopProgram, profileArithmetic_bind_certified, Pi.add_apply]
    have hp := (pivot_bound (C k) (k :: ks) q).trans hl
    split
    · simp only [profileArithmetic_pure, Pi.zero_apply]; omega
    · rename_i p _
      simp only [profileArithmetic_bind_certified, profileArithmetic_inv, profileArithmetic_pure,
        add_zero, Pi.add_apply]
      have hc := step_bound k p (C k) (C k p)⁻¹ C q
      have hb := step_bound k p (C k) (C k p)⁻¹ B q
      have hi := ih (readBlock (step k p (C k) (C k p)⁻¹ C))
        (readBlock (step k p (C k) (C k p)⁻¹ B))
        (Nat.le_of_succ_le hl)
      have hv : arithmeticCost (ArithmeticOp.inv (C k p)) q ≤ 1 := unit_bound _ _
      omega

/-- The arithmetic program computes the simultaneous solution, including the failure case. -/
def solveLinearMultiProgram (A : Fin N → Fin N → F) (B : Fin M → Fin N → F) :
    OracleComp (ArithmeticSpec F) {x // x = solveLinearMulti A B} :=
  loopProgram (List.finRange N) (fun j i => A i j) B

/-- Each arithmetic coordinate costs at most the cubic budget, including on singular inputs. -/
theorem profileArithmetic_solveLinearMultiProgram_le (A : Fin N → Fin N → F)
    (B : Fin M → Fin N → F) :
    (profileArithmetic (solveLinearMultiProgram A B)).2 ≤ solveLinearMultiCost N M := by
  intro q
  refine (loop_bound (List.finRange N) (fun j i => A i j) B (by simp) q).trans_eq ?_
  rw [List.length_finRange]
  unfold pivotBudget solveLinearMultiCost
  ring

/-- The solver with its cost guarantee on every completed execution path. -/
def solveLinearMultiBudgetedProgram (F : Type) [Field F] [DecidableEq F] (N M : ℕ) :
    BudgetedProgram (fun x : (Fin N → Fin N → F) × (Fin M → Fin N → F) =>
      solveLinearMulti x.1 x.2) ArithmeticCost :=
  arithmeticBudgetedProgram _ (fun x => solveLinearMultiProgram x.1 x.2)
    (solveLinearMultiCost N M) fun x => profileArithmetic_solveLinearMultiProgram_le x.1 x.2

/-- The packaged solver exposes the same polynomial budget at every input. -/
@[simp]
theorem solveLinearMultiBudgetedProgram_budget (F : Type) [Field F] [DecidableEq F] (N M : ℕ) :
    (solveLinearMultiBudgetedProgram F N M).budget = solveLinearMultiCost N M :=
  rfl

end Whir
