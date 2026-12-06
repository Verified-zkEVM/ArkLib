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

/-- For a fixed permutation `p`, reply with `p(x)` to forward input `x` and `p⁻¹(y)` to
inverse input `y`. -/
@[simps]
def permutationOracleQueryImpl {α : Type} (p : Equiv.Perm α) :
    QueryImpl (permutationOracle α) ProbComp where
  toFun
  | Sum.inl state => pure (p state)
  | Sum.inr state => pure (p.symm state)

end OracleSpec
