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

abbrev OracleIdxPre := Fin 1
abbrev OracleIdxPre.CodeWord : OracleIdxPre := 0

@[reducible]
def OracleStatementPre
    {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (idx : OracleIdxPre) :
  Type :=
  match idx with
  | .CodeWord => domain.toFinset → F

open MvPolynomial in
instance oracleInterfacePre
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (idx : OracleIdxPre) :
  OracleInterface (OracleStatementPre domain idx) where
  Query := match idx with
      | .CodeWord => domain.toFinset
  spec := fun _ => F
  answer := match idx with
    | .CodeWord => fun (codeword : domain.toFinset → F) (point : domain.toFinset) => codeword point

end OraclesPre

/- The sumcheck step keeps the oracles unchanged. The final sumcheck round polynomial `h_k` is not
an oracle: the verifier only needs `h_k(α_k)`, which the sumcheck output statement carries as its
target. -/

end Oracles


open MvPolynomial in
structure WitnessPreSumcheck
  (F : Type) [Field F]
  (num_vars : ℕ)
where
  f_hat : F⦃≤ 1⦄[X Fin num_vars]

end Definitions


section Helpers

namespace Statement

variable {F : Type} [Field F]
  {num_vars degZ degX : ℕ}

abbrev num_weight_poly_vars
  (_statement : Statement F num_vars degZ degX) :
  ℕ :=
  num_vars + 1

end Statement

/-- The Boolean domain `{0, 1}`, over which the WHIR sumcheck is performed. -/
def booleanDomain (F : Type) [Field F] : Fin 2 ↪ F :=
  ⟨fun i ↦ i.1, by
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
