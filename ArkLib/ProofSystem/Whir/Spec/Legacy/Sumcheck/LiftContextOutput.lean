/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.Legacy.Lenses.OracleContext
public import ArkLib.ProofSystem.Whir.Spec.Legacy.Sumcheck.Utils

/-! # WHIR: output oracles of the lifted sumcheck verifier -/

@[expose]
public section

namespace Whir

namespace Spec

section Composition

def output
    {ι : Type} (oSpec : OracleSpec ι)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  {degZ degX : ℕ}
  (num_sumcheck_rounds : Fin (num_vars + 1)) :
  OracleVerifier.LiftContextOutput
  (OracleContext.sumcheckLens domain num_vars num_sumcheck_rounds).stmt
  (sumcheckRounds oSpec F (booleanDomain F) num_vars (degZ + degX) num_sumcheck_rounds).verifier
where
  outputOracle := Sum.inr {
    materializeOutput _ oracleStatement _ oracleIdx := match oracleIdx with
      | .CodeWord => oracleStatement .CodeWord
    simulateOutputQuery _ := ⟨fun query =>
      let ⟨queryIdx, queryData⟩ := query
      match queryIdx with
        | .CodeWord => OracleComp.queryBind (Sum.inr (Sum.inl ⟨.CodeWord, queryData⟩)) (pure ·)⟩
    simulateOutputQuery_eq _ _ _ q := by
      obtain ⟨queryIdx, queryData⟩ := q
      fin_cases queryIdx
      rfl
  }

  materialize_eq := by
    intro _ _ _ _
    funext idx
    fin_cases idx
    rfl

end Composition

end Spec

end Whir

end
