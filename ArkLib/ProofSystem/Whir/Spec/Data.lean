/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Data.CodingTheory.ReedSolomon.Constrained
public import ArkLib.ProofSystem.Fri.Spec.SingleRound
public import ArkLib.ProofSystem.Sumcheck.Spec.SingleRound
public import ArkLib.ProofSystem.Sumcheck.Spec.General

@[expose]
public section Public

namespace Whir.Spec

section Definitions

open MvPolynomial

structure Statement
  (F : Type) [Field F]
  (num_vars : ℕ) -- m
  (deg : ℕ)
where
  target : F
  weightPolynomial : F⦃≤ deg⦄[X Fin (num_vars + 1)]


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
  (idx : OracleIdxPre)
: Type
:= match idx with
  | .CodeWord => domain.toFinset → F

open MvPolynomial in
instance oracleInterfacePre
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (idx : OracleIdxPre)
: OracleInterface (OracleStatementPre domain idx) where
  Query := match idx with
      | .CodeWord => domain.toFinset
  toOC.spec := fun _ => F
  toOC.impl input := do
    let oracle_statement ← read
    match h : idx with
      | .CodeWord =>
        let point : domain.toFinset := cast (by {
          rw! [h]
          rfl
        }) input
        let codeword : domain.toFinset → F := cast (by {
          rw! [h]
          rfl
        }) oracle_statement
        return codeword point

end OraclesPre

-- The Oracles after the Sumcheck step
section OraclesMid

abbrev OracleIdxMid := Fin 2
abbrev OracleIdxMid.CodeWord : OracleIdxMid := 0
abbrev OracleIdxMid.SumcheckResult : OracleIdxMid := 1

open Polynomial in
@[reducible]
def OracleStatementMid
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (deg : ℕ)
  (idx : OracleIdxMid)
: Type
:= match idx with
    -- f
  | .CodeWord => OracleStatementPre domain .CodeWord
    -- h_k
  | .SumcheckResult => F⦃≤ 2 * deg⦄[X]

open Polynomial in
instance oracleInterfaceMid
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (deg : ℕ)
  (idx : OracleIdxMid)
: OracleInterface (OracleStatementMid domain deg idx) where
  Query := match idx with
    | .CodeWord => (oracleInterfacePre domain .CodeWord).Query
    | .SumcheckResult => F
  toOC.spec := match idx with
    | .CodeWord => (oracleInterfacePre domain .CodeWord).toOC.spec
    | .SumcheckResult => F →ₒ F
  toOC.impl input := match idx with
    | .CodeWord => (oracleInterfacePre domain .CodeWord).toOC.impl input
    | .SumcheckResult => do
      let vals : F := input
      let poly : F⦃≤ 2 * deg⦄[X] ← read
      return Polynomial.eval vals poly

end OraclesMid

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
  {num_vars deg : ℕ}

abbrev num_weight_poly_vars
  (_statement : Statement F num_vars deg)
: ℕ :=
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
  {num_vars deg : ℕ}
  (statement : Statement F num_vars deg)
: Set (Fin (2^log_order) → F) :=
  ReedSolomon.constrainedCode
    domain
    num_vars
    statement.weightPolynomial
    statement.target

end Helpers


end Whir.Spec

end Public
