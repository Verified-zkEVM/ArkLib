/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.Data
public import ArkLib.ProofSystem.Whir.Spec.Utils
public import ArkLib.OracleReduction.LiftContext.Lens
public import ArkLib.ProofSystem.Whir.Spec.Lenses.Statement

@[expose]
public section Public

namespace Whir.Spec.Witness

open MvPolynomial in
noncomputable def composePolynomials
  {F : Type} [Field F]
  {num_vars deg : ℕ}
  (f : F⦃≤ 1⦄[X Fin num_vars])
  (w : F⦃≤ deg⦄[X Fin (num_vars + 1)])
:
  F⦃≤ 2 * deg⦄[X Fin num_vars]
:=
  ⟨
    w.val.eval₂ MvPolynomial.C (Fin.cases f.val MvPolynomial.X),
    by exact Utils.composePolynomials_degree f w --defeq times out without the by exact
  ⟩

open MvPolynomial in
lemma eval_composePolynomials
  {F : Type} [Field F]
  {num_vars deg : ℕ}
  {points : Fin num_vars → F}
  {f}
  {w : F⦃≤ deg⦄[X Fin (num_vars + 1)]}
:
  (composePolynomials f w).val.eval points =
  let f_val := f.val.eval points
  w.val.eval (Fin.cases f_val points)
:= by
  unfold composePolynomials
  simp only [MvPolynomial.eval_eval₂]
  rw [MvPolynomial.map_mvPolynomial_eq_eval₂]
  simp [
    MvPolynomial.eval₂,
    Fin.prod_univ_succ
  ]

noncomputable def sumcheckLens
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  {deg : ℕ}
  (num_sumcheck_rounds : (Fin (num_vars + 1)))
: Witness.Lens
  (OuterStmtIn := Statement F num_vars deg × ((idx : OracleIdxPre) → OracleStatementPre domain idx))
  (InnerStmtOut :=
    Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds ×
    (∀ i, Sumcheck.Spec.OracleStatementRound F num_vars (deg := 2 * deg) num_sumcheck_rounds i)
  )
  (OuterWitIn := WitnessPreSumcheck F num_vars)
  (InnerWitIn := Sumcheck.Spec.WitnessPoly F num_vars (2 * deg))
  (InnerWitOut := Sumcheck.Spec.WitnessPoly F num_vars (2 * deg))
  (OuterWitOut := WitnessPreSumcheck F num_vars)
where
  toFunA outerIns := composePolynomials outerIns.2.f_hat outerIns.1.1.weightPolynomial
  toFunB outerIns _ := outerIns.2

end Whir.Spec.Witness

end Public
