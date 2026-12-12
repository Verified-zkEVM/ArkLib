/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import VCVio.OracleComp.SimSemantics.Append

/-! # Forward and inverse permutation oracle specifications -/

@[expose] public section

open OracleSpec OracleComp

namespace OracleSpec

/-- The specification for forward permutation queries on `α`. -/
@[reducible]
def forwardPermutationOracle (α : Type*) : OracleSpec α := α →ₒ α

/-- The specification for inverse permutation queries on `α`. -/
@[reducible]
def backwardPermutationOracle (α : Type*) : OracleSpec α := α →ₒ α

/-- The sum of forward and inverse permutation queries. -/
@[reducible]
def permutationOracle (α : Type*) : OracleSpec (α ⊕ α) :=
  forwardPermutationOracle α + backwardPermutationOracle α

/-- Answer queries with one fixed permutation `p`: `p(x)` for forward input `x` and `p⁻¹(y)`
for inverse input `y`. Both directions use the same permutation. -/
def permutationOracleImpl {α : Type} (p : Equiv.Perm α) : QueryImpl (permutationOracle α) Id where
  toFun
  | Sum.inl state => p state
  | Sum.inr state => p.symm state

@[simp] theorem permutationOracleImpl_inl {α : Type} (p : Equiv.Perm α) (x : α) :
    permutationOracleImpl p (Sum.inl x) = p x := rfl

@[simp] theorem permutationOracleImpl_inr {α : Type} (p : Equiv.Perm α) (y : α) :
    permutationOracleImpl p (Sum.inr y) = p.symm y := rfl

/-- `permutationOracleImpl p` as a deterministic `ProbComp` interpreter. -/
def permutationOracleQueryImpl {α : Type} (p : Equiv.Perm α) :
    QueryImpl (permutationOracle α) ProbComp where
  toFun q := pure (permutationOracleImpl p q)

@[simp] theorem permutationOracleQueryImpl_inl {α : Type} (p : Equiv.Perm α) (x : α) :
    permutationOracleQueryImpl p (Sum.inl x) = pure (p x) := rfl

@[simp] theorem permutationOracleQueryImpl_inr {α : Type} (p : Equiv.Perm α) (y : α) :
    permutationOracleQueryImpl p (Sum.inr y) = pure (p.symm y) := rfl

end OracleSpec
