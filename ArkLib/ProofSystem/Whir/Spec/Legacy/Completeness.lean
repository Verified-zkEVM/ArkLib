/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.Legacy.Reduction
public import ArkLib.ProofSystem.Whir.Spec.Shared.Transition

/-! # WHIR: perfect completeness -/

@[expose]
public section

namespace Whir

namespace Spec

namespace Completeness

open OracleComp OracleSpec ProtocolSpec

variable {F : Type} [Field F] [DecidableEq F] [SampleableType F]
  {log_order : ℕ}
  {num_vars degZ degX : ℕ}

/-- `IsHonest` before the sumcheck. -/
def relationPre
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (num_vars : ℕ) :
    Set
      (
        (Statement F num_vars degZ degX × ∀ i, OracleStatementPre domain i) ×
        WitnessPreSumcheck F num_vars
      ) :=
  { x |
    IsHonest domain 0 x.1.1 x.1.1.target Fin.elim0
      (OracleStatement.codewordWord domain (x.1.2 .CodeWord)) x.2.f_hat }

/-- `IsHonest` after the sumcheck. -/
def relationMid
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (num_vars : ℕ)
    (num_sumcheck_rounds : Fin (num_vars + 1)) :
    Set
      (
        (
          (Statement F num_vars degZ degX ×
            Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds) ×
          ∀ i, OracleStatementPre domain i
        ) ×
        WitnessPreSumcheck F num_vars
      ) :=
  { x |
    IsHonest domain num_sumcheck_rounds x.1.1.1 x.1.1.2.target x.1.1.2.challenges
      (OracleStatement.codewordWord domain (x.1.2 .CodeWord)) x.2.f_hat }

variable {ι : Type} {oSpec : OracleSpec ι} {σ : Type}
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

/-- Perfect completeness of the sumcheck step. -/
theorem sumcheckReduction_perfectCompleteness
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (h_domain : num_vars ≤ log_order) :
    (sumcheckReduction oSpec domain num_vars (degZ := degZ) (degX := degX) k).perfectCompleteness
      init impl (relationPre domain num_vars) (relationMid domain num_vars k) := by
  sorry

/-- Perfect completeness of the fold step. -/
theorem foldReduction_perfectCompleteness
    [Inhabited F] [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (h_domain : num_vars ≤ log_order) :
    (foldReduction oSpec domain num_vars (degZ := degZ) (degX := degX) k t).perfectCompleteness
      init impl (relationMid domain num_vars k)
      (relationPre (domain.subdomain k) (num_vars - k)) := by
  sorry

/-- Perfect completeness of the final step. -/
theorem reductionFinal_perfectCompleteness
    [Inhabited F]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (params : FoldingParams num_vars)
    (h_domain : num_vars ≤ log_order) :
    (reductionFinal (degZ := degZ) (degX := degX) oSpec domain params).perfectCompleteness
      init impl
      (relationMid
        (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
        (numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds)
        ⟨params.num_sumcheck_rounds params.num_whir_rounds,
          params.num_sumcheck_rounds_lt (round := Fin.last _)⟩)
      Set.univ := by
  sorry

/-- Perfect completeness of WHIR. -/
theorem reductionFinalFull_perfectCompleteness
    [Inhabited F] [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (params : FoldingParams num_vars)
    (h_domain : num_vars ≤ log_order) :
    (reductionFinalFull (degZ := degZ) (degX := degX) oSpec domain params).perfectCompleteness
      init impl (relationPre domain num_vars) Set.univ := by
  sorry

end Completeness

end Spec

end Whir

end
