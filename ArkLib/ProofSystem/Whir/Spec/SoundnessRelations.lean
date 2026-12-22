/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Data.CodingTheory.ProximityGap.Folding
public import ArkLib.ProofSystem.Whir.Spec.General.Reduction


@[expose]
public section

namespace Whir

namespace Spec

namespace Soundness

open NNReal

variable {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {num_vars degZ degX : ℕ}

def relationPre
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (num_vars : ℕ)
    (δ : ℝ≥0) :
    Set
      (
        (Statement F num_vars degZ degX × ∀ i, OracleStatementPre domain i) ×
        WitnessPreSumcheck F num_vars
      ) :=
  { ⟨⟨statement, oracleStatement⟩, _⟩ |
    δᵣ(OracleStatement.codewordWord domain (oracleStatement .CodeWord), code domain statement) ≤ δ }


def relationMid
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (num_vars : ℕ)
    (num_sumcheck_rounds : Fin (num_vars + 1))
    (δ : ℝ≥0) :
    Set
      (
        (
          (Statement F num_vars degZ degX ×
            Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds) ×
          ∀ i, OracleStatementPre domain i
        ) ×
        WitnessPreSumcheck F num_vars
      ) :=
  { ⟨⟨⟨statement, sumcheckStatement⟩, oracleStatement⟩, _⟩ |
    δᵣ(
      ProximityGap.iteratedFoldWord
        domain
        (OracleStatement.codewordWord domain (oracleStatement .CodeWord))
        num_sumcheck_rounds
        sumcheckStatement.challenges,
      ReedSolomon.constrainedCode
        (domain.subdomain num_sumcheck_rounds)
        (num_vars - num_sumcheck_rounds)
        (Utils.foldWeight statement.weightPolynomial.val sumcheckStatement.challenges)
        sumcheckStatement.target
    ) ≤ δ }

def relationRound
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (params : FoldingParams num_vars)
    (δ : ℕ → ℝ≥0)
    (round : Fin (params.num_whir_rounds + 1)) :
    Set
      (
        (
          StatementRound F num_vars degZ degX params.num_sumcheck_rounds round ×
          ∀ i, OracleStatementRound domain params.num_sumcheck_rounds round i
        ) ×
        WitnessRound F num_vars params.num_sumcheck_rounds round
      ) :=
  relationPre
    (subdomainRec domain params.num_sumcheck_rounds round)
    (numVarsRec num_vars params.num_sumcheck_rounds round)
    (δ round)

def relationLastRound
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (params : FoldingParams num_vars)
    (δ : ℕ → ℝ≥0) :
    letI round := params.num_whir_rounds
    letI remaining_vars := numVarsRec num_vars params.num_sumcheck_rounds round
    letI last_num_sumcheck_rounds : Fin (remaining_vars + 1) :=
      ⟨params.num_sumcheck_rounds round, params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
    letI domainRound := subdomainRec domain params.num_sumcheck_rounds round
    Set
      (
        (
          (StatementRound F num_vars degZ degX params.num_sumcheck_rounds (Fin.last round) ×
            Sumcheck.Spec.StatementRound F remaining_vars last_num_sumcheck_rounds) ×
          ∀ i, OracleStatementPre domainRound i
        ) ×
        WitnessPreSumcheck F remaining_vars
      ) :=
  relationMid
    (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
    (numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds)
    ⟨
      params.num_sumcheck_rounds params.num_whir_rounds,
      params.num_sumcheck_rounds_lt (round := Fin.last _)
    ⟩
    (δ params.num_whir_rounds)

/-- The output relation of the final step: the final verifier accepted. -/
def relationFinal
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (params : FoldingParams num_vars) :
    letI round := params.num_whir_rounds
    letI remaining_vars := numVarsRec num_vars params.num_sumcheck_rounds round
    letI last_num_sumcheck_rounds : Fin (remaining_vars + 1) :=
      ⟨params.num_sumcheck_rounds round, params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
    letI domainRound := subdomainRec domain params.num_sumcheck_rounds round
    Set
      (
        (
          (StatementRound F num_vars degZ degX params.num_sumcheck_rounds (Fin.last round) ×
            Sumcheck.Spec.StatementRound F remaining_vars last_num_sumcheck_rounds) ×
          ∀ i, OracleStatementPre domainRound i
        ) ×
        WitnessPreSumcheck F remaining_vars
      ) :=
  Set.univ

end Soundness

end Spec

end Whir

end
