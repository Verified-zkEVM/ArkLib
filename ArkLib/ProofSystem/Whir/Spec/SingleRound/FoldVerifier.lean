/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Sumcheck.Spec.SingleRound
public import ArkLib.ProofSystem.Whir.Spec.Data
public import ArkLib.ProofSystem.Whir.Spec.SingleRound.FoldPSpec
public import ArkLib.ProofSystem.Whir.Spec.SingleRound.Folding
public import ArkLib.ProofSystem.Whir.Spec.Utils

/-! # WHIR: verifier of the fold phase -/

@[expose]
public section

namespace Whir

namespace Spec

section Accessors

variable {OSpecIdx : Type} {oSpec : OracleSpec OSpecIdx}
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ} {domain : Domain.SmoothCosetFftDomain log_order F}
  {num_vars deg : ℕ} {num_sumcheck_rounds : Fin (num_vars + 1)} {num_queries : ℕ}

abbrev Oracle
  (oSpec : OracleSpec OSpecIdx)
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (deg : ℕ)
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (num_queries : ℕ) :=
  OracleComp (
    oSpec +
    ([OracleStatementMid domain deg]ₒ +
    [(foldPSpec domain num_sumcheck_rounds num_queries).Message]ₒ)
  )

namespace Oracle

/-- `fᵢ₋₁(x)` -/
def codeWord (x : domain) : Oracle oSpec domain deg num_sumcheck_rounds num_queries F :=
  OracleComp.queryBind (Sum.inr (Sum.inl ⟨.CodeWord, x⟩)) pure

/-- `hᵢ₋₁,ₖᵢ₋₁(x)` -/
def sumcheckResult (x : F) : Oracle oSpec domain deg num_sumcheck_rounds num_queries F :=
  OracleComp.queryBind (Sum.inr (Sum.inl ⟨.SumcheckResult, x⟩)) pure

/-- `yᵢ,₀` -/
def outOfDomainAnswer : Oracle oSpec domain deg num_sumcheck_rounds num_queries F :=
  OracleComp.queryBind (Sum.inr (Sum.inr ⟨foldPSpec.outOfDomainAnswer, ()⟩)) pure

end Oracle

namespace Challenges

def shiftQueries (challenges : (foldPSpec domain num_sumcheck_rounds num_queries).Challenges) :
    Fin num_queries → Fin (2 ^ (log_order - num_sumcheck_rounds)) :=
  (challenges foldPSpec.shiftQueriesAndCombinationRandomness).1

def combinationRandomness
    (challenges : (foldPSpec domain num_sumcheck_rounds num_queries).Challenges) : F :=
  (challenges foldPSpec.shiftQueriesAndCombinationRandomness).2

end Challenges

end Accessors

open Polynomial MvPolynomial in
noncomputable def foldVerifier
  {OSpecIdx : Type} (oSpec : OracleSpec OSpecIdx)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  {deg : ℕ} [NeZero deg]
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (num_queries : ℕ) :
  OracleVerifier
    oSpec
    (Statement F num_vars deg × Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds)
    (OracleStatementMid domain deg)
    (Statement F (num_vars - num_sumcheck_rounds) deg)
    (OracleStatementPre (Domain.CosetFftDomain.subdomain domain num_sumcheck_rounds.1))
    (foldPSpec domain num_sumcheck_rounds num_queries) :=
    letI Pythia := Oracle oSpec domain deg num_sumcheck_rounds num_queries
    {
      verify statement challenges :=
      /-
        2. Check main loop: For i = 1, ..., M - 1:
      -/
      let (whirStatement, sumcheckStatement) := statement
      let f_sub_i_sub_one : Fin (2 ^ log_order) → Pythia _ := fun i ↦
        Oracle.codeWord ⟨domain i, Domain.CosetFftDomain.mem_toFinset_self⟩
      /-
        a) Let gᵢ₋₁ := Fold(fᵢ₋₁, αᵢ₋₁).
      -/
      let g :=
        foldAtPointRec
          domain -- Lᵢ₋₁
          f_sub_i_sub_one -- fᵢ₋₁
          sumcheckStatement.challenges -- αᵢ₋₁

      /-
        b) ... appropriate locations.
        NB: Technically, the appropriate locations are `f i` and `f (i + half)` in `foldAtPoint`.
      -/
      let shiftPoints := Challenges.shiftQueries challenges
      do
        /-
          Compute the points {gᵢ₋₁(zᵢ,ⱼ)}ⱼ∈[tᵢ₋₁] by querying fᵢ₋₁
        -/
        let gMapShiftpoints ← (Vector.finRange num_queries).mapM fun j ↦ g (shiftPoints j)
        let γᵢ : F := Challenges.combinationRandomness challenges
        let yᵢ₀ : F ← (Oracle.outOfDomainAnswer : Pythia _)
        let αs : Fin num_sumcheck_rounds → F := sumcheckStatement.challenges
        let αs_poly : Fin num_sumcheck_rounds → F[X Fin (num_vars - num_sumcheck_rounds + 1)] :=
          fun i => MvPolynomial.C (αs i)
        let w_hat_vars : Fin (num_vars + 1) → _ := Fin.cases
          (MvPolynomial.X 0)
          (fun (x : Fin num_vars) => if h: x.val < num_sumcheck_rounds
            then αs_poly ⟨x.val, h⟩
            else  MvPolynomial.X (Fin.mk (x.val - num_sumcheck_rounds + 1) (by grind))
          )
        let w_hat : F[X Fin (num_vars - num_sumcheck_rounds + 1)] :=
          MvPolynomial.eval₂ MvPolynomial.C w_hat_vars whirStatement.weightPolynomial.val
        let z0 := challenges foldPSpec.outOfDomainSample
        let zs : Fin (num_queries + 1) → F :=
          Fin.cases z0 (domain.subdomain num_sumcheck_rounds ∘ shiftPoints)
        let γ_poly : F[X Fin (num_vars - num_sumcheck_rounds + 1)] := MvPolynomial.C γᵢ
        let eq :
          Fin (num_queries + 1) → F[X Fin (num_vars - num_sumcheck_rounds + 1)] :=
        fun i =>
          ∏ (j : Fin (num_vars - num_sumcheck_rounds)), (
            let b := (MvPolynomial.C ((zs i)^(2^j.val)))
            let z := (MvPolynomial.X j.succ)
            b*z + (1 - b) * (1 - z)
          )
        let sum : F[X Fin (num_vars - num_sumcheck_rounds + 1)] :=
          ∑ (i: Fin (num_queries + 1)), γ_poly^(i.val + 1) * eq i
        let w_hat' : F[X Fin (num_vars - num_sumcheck_rounds + 1)] := w_hat + MvPolynomial.X 0 * sum
        return {
          /-
            `ĥᵢ₋₁,ₖᵢ₋₁(αᵢ₋₁,ₖᵢ₋₁) + γᵢ · yᵢ,₀ + ∑_{j=1}^{tᵢ₋₁} γᵢ^{j+1} · gᵢ₋₁(zᵢ,ⱼ)`
          -/
          target :=
            sumcheckStatement.target +
            γᵢ * yᵢ₀ +
            ∑ j : Fin num_queries, γᵢ ^ (j.1 + 2) * gMapShiftpoints.get j
            --                          ^^^^^^^^ `γᵢ` from the previous summand holds `^1`
          weightPolynomial :=
            ⟨
              w_hat',
              Utils.whirWeightPolynomial_mem_restrictDegree _ whirStatement.weightPolynomial.2
                αs (fun i j => zs i ^ 2 ^ j.val) γᵢ
            ⟩
        }

      outputOracle := Sum.inr {
        materializeOutput challenges oracles messages oracleIdx := match oracleIdx with
          | .CodeWord => messages ⟨0, rfl⟩
        simulateOutputQuery challenges query := match query with
          | ⟨.CodeWord, x⟩ => OracleComp.queryBind
            (Sum.inr (Sum.inr ⟨⟨0, rfl⟩, x⟩))
            (fun result => do return result)
        simulateOutputQuery_eq := by
          intro challenges oStmt messages q
          rcases q with ⟨⟨_ | n, hn⟩, args⟩
          · rfl
          · omega
      }
    }

end Spec

end Whir

end
