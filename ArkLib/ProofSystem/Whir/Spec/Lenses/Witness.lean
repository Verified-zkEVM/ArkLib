/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Sumcheck.Spec.SingleRound
public import ArkLib.ProofSystem.Whir.Spec.Data
public import ArkLib.ProofSystem.Whir.Spec.Utils

/-! # WHIR: witness lens into sumcheck -/

@[expose]
public section Public

namespace Whir.Spec.Witness

open MvPolynomial in
noncomputable def composePolynomials
  {F : Type} [Field F]
  {num_vars degZ degX : ℕ}
  (f : F⦃≤ 1⦄[X Fin num_vars])
  (w : WeightPolynomial F num_vars degZ degX) :
  F⦃≤ degZ + degX⦄[X Fin num_vars] :=
  ⟨
    w.val.eval₂ MvPolynomial.C (Fin.cases f.val MvPolynomial.X),
    by exact Utils.composePolynomials_degree f w --defeq times out without the by exact
  ⟩

noncomputable def sumcheckLens
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  {degZ degX : ℕ}
  (num_sumcheck_rounds : (Fin (num_vars + 1))) :
  Witness.Lens
  (OuterStmtIn :=
    Statement F num_vars degZ degX × ((idx : OracleIdxPre) → OracleStatementPre domain idx))
  (InnerStmtOut :=
    Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds ×
    (∀ i, Sumcheck.Spec.OracleStatement F num_vars (degZ + degX) i)
  )
  (OuterWitIn := WitnessPreSumcheck F num_vars)
  (InnerWitIn := Unit)
  (InnerWitOut := Unit)
  (OuterWitOut := WitnessPreSumcheck F num_vars)
where
  toFunA _ := ()
  toFunB outerIns _ := outerIns.2

end Whir.Spec.Witness

end Public
