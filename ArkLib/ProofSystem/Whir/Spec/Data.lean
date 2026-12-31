/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Data.CodingTheory.ReedSolomon.Constrained
public import ArkLib.Relation.OracleInterface

/-! # WHIR: statements, oracle statements and witnesses -/

@[expose]
public section Public

namespace Whir.Spec

section Definitions

open MvPolynomial

abbrev WeightPolynomial
  (F : Type) [Field F]
  (num_vars degZ degX : ℕ) :
  Type :=
  {w : MvPolynomial (Fin (num_vars + 1)) F //
    degreeOf 0 w ≤ degZ ∧ ∀ i : Fin num_vars, degreeOf i.succ w ≤ degX}

structure Statement
  (F : Type) [Field F]
  (num_vars : ℕ) -- m
  (degZ degX : ℕ)
where
  target : F
  weightPolynomial : WeightPolynomial F num_vars degZ degX

section Oracles

-- The Oracles before the Sumcheck step
section OraclesPre

abbrev OracleIdx := Fin 1
abbrev OracleIdx.CodeWord : OracleIdx := 0

@[reducible]
def OracleStatement
    {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (_domain : Domain.SmoothCosetFftDomain log_order F)
  (_ : OracleIdx) :
  Type := Fin (2 ^ log_order) → F

open MvPolynomial in
instance oracleInterface
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (idx : OracleIdx) :
  OracleInterface (OracleStatement domain idx) where
  Query := match idx with
      | .CodeWord => Fin (2 ^ log_order)
  spec := fun _ => F
  answer := match idx with
    | .CodeWord => fun (codeword : Fin (2 ^ log_order) → F) (i : Fin (2 ^ log_order)) => codeword i

end OraclesPre

/- The sumcheck step keeps the oracles unchanged. The final sumcheck round polynomial `h_k` is not
an oracle: the verifier only needs `h_k(α_k)`, which the sumcheck output statement carries as its
target. -/

end Oracles

open MvPolynomial in
structure Witness
  (F : Type) [Field F]
  (num_vars : ℕ)
where
  f_hat : F⦃≤ 1⦄[X Fin num_vars]

end Definitions

section Helpers

namespace Statement

variable {F : Type} [Field F]
  {num_vars degZ degX : ℕ}

end Statement

/-- The Boolean domain `{0, 1}`, over which the WHIR sumcheck is performed. -/
def booleanDomain (F : Type) [Field F] : Fin 2 ↪ F :=
  ⟨fun i ↦ i.val, by
    intros i i' h
    fin_cases i, i' <;> grind⟩

abbrev code {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  {num_vars degZ degX : ℕ}
  (statement : Statement F num_vars degZ degX) :
  Set (Fin (2^log_order) → F) :=
  ReedSolomon.constrainedCode
    domain
    num_vars
    statement.weightPolynomial.val
    statement.target

end Helpers

end Whir.Spec

end Public
