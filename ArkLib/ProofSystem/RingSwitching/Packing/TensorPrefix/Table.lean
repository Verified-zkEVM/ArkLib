/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao, Alexander Hicks
-/
module

public import ArkLib.Data.MvPolynomial.Multilinear
public import Mathlib.Algebra.BigOperators.Fin
import Batteries.Data.Vector.Lemmas

/-!
# Boolean tables for tensor-prefix packing

Index a vector by little-endian Boolean tuples, materialize a function for repeated
lookups, and evaluate an equality-kernel weight without constructing a polynomial.

## Main definitions

* `RingSwitching.Packing.TensorPrefix.Computable.Cube`: low-bit-first Boolean index tuples.
* `RingSwitching.Packing.TensorPrefix.Computable.eqWeight`: computable equality-kernel weight.
* `RingSwitching.Packing.TensorPrefix.Computable.vectorTable`,
  `RingSwitching.Packing.TensorPrefix.Computable.MaterializedTable`,
  `RingSwitching.Packing.TensorPrefix.Computable.materializeTable`,
  `RingSwitching.Packing.TensorPrefix.Computable.materialize`: tabulated Boolean-function helpers.

## Main statements

* `RingSwitching.Packing.TensorPrefix.Computable.eqWeight_eq`: `eqWeight` agrees with
  `MvPolynomial.eqTilde`.
* `RingSwitching.Packing.TensorPrefix.Computable.vectorTable_ofFn`,
  `RingSwitching.Packing.TensorPrefix.Computable.materialize_eq`: tabulation preserves function
  values.

## References

* [Diamond, B. E. and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace RingSwitching.Packing.TensorPrefix.Computable

open MvPolynomial
open scoped BigOperators

/-- Boolean index tuples in low-coordinate-first order. -/
abbrev Cube (n : ℕ) := Fin n → Fin 2

variable {L : Type} [CommRing L] {κ : ℕ}

/-- One equality-kernel weight, evaluated without constructing a polynomial. -/
def eqWeight {n : ℕ} (y : Cube n) (r : Fin n → L) : L :=
  ∏ i, if y i = 0 then 1 - r i else r i

/-- The computable equality weight agrees with `MvPolynomial.eqTilde`. -/
theorem eqWeight_eq {n : ℕ} (y : Cube n) (r : Fin n → L) :
    eqWeight y r = eqTilde (y : Fin n → L) r := by
  rw [eqWeight, eqTilde_eq_prod]
  apply Finset.prod_congr rfl
  intro i _
  generalize y i = b
  fin_cases b <;> simp

/-- Read the vector by its Boolean index rather than its numeric array position. -/
def vectorTable {R : Type} (state : Vector R (2 ^ κ)) : Cube κ → R :=
  fun u => state.get (finFunctionFinEquiv u)

/-- The result of tabulation, kept separate from an individual table lookup. -/
structure MaterializedTable (R : Type) (n : ℕ) where
  /-- Read one entry of the materialized table. -/
  read : Cube n → R

/-- Allocate the vector before returning its lookup closure. The structure result keeps Lean's
compiler from adding the lookup point to this function's arguments. -/
@[noinline]
def materializeTable {R : Type} (table : Cube κ → R) : MaterializedTable R κ :=
  ⟨vectorTable (Vector.ofFn fun j => table (finFunctionFinEquiv.symm j))⟩

/-- Materialize a table once so that subsequent reads do not recompute entries. -/
@[macro_inline]
def materialize {R : Type} (table : Cube κ → R) : Cube κ → R :=
  (materializeTable table).read

/-- Reading a `Vector.ofFn` table through `vectorTable` recovers the original function. -/
theorem vectorTable_ofFn {R : Type} (table : Cube κ → R) :
    vectorTable (Vector.ofFn fun j => table (finFunctionFinEquiv.symm j)) = table := by
  funext u
  simp [vectorTable]

/-- Reading a materialized table recovers the original Boolean function. -/
@[simp] theorem materializeTable_read {R : Type} (table : Cube κ → R) :
    (materializeTable table).read = table :=
  vectorTable_ofFn table

/-- Materializing a Boolean table is extensionally the identity. -/
@[simp] theorem materialize_eq {R : Type} (table : Cube κ → R) : materialize table = table :=
  materializeTable_read table

end RingSwitching.Packing.TensorPrefix.Computable
