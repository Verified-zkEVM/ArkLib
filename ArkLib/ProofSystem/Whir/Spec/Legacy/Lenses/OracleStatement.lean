/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Sumcheck.Spec.SingleRound
public import ArkLib.ProofSystem.Whir.Spec.Shared.Data
public import ArkLib.ProofSystem.Whir.Spec.Legacy.Lenses.Witness

/-! # WHIR: oracle statement lens into sumcheck -/

@[expose]
public section Public

namespace Whir.Spec.OracleStatement

/-- The codeword as a word indexed by the evaluation domain. -/
def codewordWord
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (codeword : OracleStatementPre domain .CodeWord) :
  Fin (2 ^ log_order) → F :=
  fun i => codeword ⟨domain i, Domain.CosetFftDomain.mem_toFinset_self⟩

/-- Query the codeword at the `i`-th point of the evaluation domain. -/
def queryCodeword
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (i : Fin (2 ^ log_order)) :
  OracleComp [OracleStatementPre domain]ₒ F :=
  OracleComp.queryBind (spec := [OracleStatementPre domain]ₒ)
    ⟨.CodeWord, ⟨domain i, Domain.CosetFftDomain.mem_toFinset_self⟩⟩ (fun y => pure y)

lemma simulateQ_queryCodeword
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (oStmt : ∀ idx, OracleStatementPre domain idx)
  (i : Fin (2 ^ log_order)) :
  simulateQ (OracleInterface.simOracle0 (OracleStatementPre domain) oStmt)
    (queryCodeword domain i) = pure (codewordWord domain (oStmt .CodeWord) i) :=
  rfl

open MvPolynomial in
/-- A multilinear polynomial whose smooth Reed–Solomon encoding is the given word, or `0` if the
word is not a codeword. -/
noncomputable def decodeMle
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  (word : Fin (2 ^ log_order) → F) :
  F⦃≤ 1⦄[X Fin num_vars] :=
  haveI := Classical.propDecidable
  if h : word ∈ ReedSolomon.code (domain : Fin (2 ^ log_order) ↪ F) (2 ^ num_vars) then
    Classical.choose ((ReedSolomon.mem_rs_code_iff_exists_mle _).1 h)
  else 0

open MvPolynomial in
/-- The sumcheck polynomial `w(f̂(X), X)`, where `f̂` is decoded from the codeword. -/
noncomputable def sumcheckPolynomial
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  {num_vars degZ degX : ℕ}
  (statement : Statement F num_vars degZ degX)
  (word : Fin (2 ^ log_order) → F) :
  F⦃≤ degZ + degX⦄[X Fin num_vars] :=
  Witness.composePolynomials (decodeMle domain num_vars word) statement.weightPolynomial

/-- Evaluate the sumcheck polynomial at `point` by reading the whole codeword. -/
noncomputable def evalSumcheckPolynomial
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  {num_vars degZ degX : ℕ}
  (statement : Statement F num_vars degZ degX)
  (point : Fin num_vars → F) :
  OracleComp [OracleStatementPre domain]ₒ F := do
  let word ← (Vector.finRange (2 ^ log_order)).mapM (queryCodeword domain)
  return (sumcheckPolynomial domain statement word.get).val.eval point

lemma simulateQ_evalSumcheckPolynomial
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  {num_vars degZ degX : ℕ}
  (statement : Statement F num_vars degZ degX)
  (oStmt : ∀ idx, OracleStatementPre domain idx)
  (point : Fin num_vars → F) :
  simulateQ (OracleInterface.simOracle0 (OracleStatementPre domain) oStmt)
    (evalSumcheckPolynomial domain statement point) =
  pure ((sumcheckPolynomial domain statement
    (codewordWord domain (oStmt .CodeWord))).val.eval point) := by
  rw [evalSumcheckPolynomial, simulateQ_bind, Utils.simulateQ_vector_mapM_of_pure _ _ _
    (simulateQ_queryCodeword domain oStmt)]
  have hword : (Vector.map (codewordWord domain (oStmt .CodeWord))
      (Vector.finRange (2 ^ log_order))).get = codewordWord domain (oStmt .CodeWord) := by
    funext i
    simp [Vector.get_eq_getElem]
  simp [hword]

noncomputable def sumcheckExecutableLens
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  {degZ degX : ℕ}
  (num_sumcheck_rounds : (Fin (num_vars + 1))) :
  OracleStatement.ExecutableLens
  (OuterStmtIn := Statement F num_vars degZ degX)
  (InnerStmtIn := Sumcheck.Spec.StatementRound F num_vars 0)
  (InnerStmtOut := Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds)
  (OuterStmtOut :=
    (Statement F num_vars degZ degX) ×
    (Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds)
  )
  (OuterOStmtIn := OracleStatementPre domain)
  (InnerOStmtIn := Sumcheck.Spec.OracleStatement F num_vars (degZ + degX))
  (InnerOStmtOut := Sumcheck.Spec.OracleStatement F num_vars (degZ + degX))
  (OuterOStmtOut := OracleStatementPre domain)
where
  -- Create the sumcheck starting statement from the whir statement
  projStmt whirStatement := {
    target := whirStatement.target
    challenges := !v[]
  }
  -- The sumcheck polynomial is decoded from the codeword and composed with the weight polynomial
  materializeInput whirStatement whirOStatement _ :=
    sumcheckPolynomial domain whirStatement (codewordWord domain (whirOStatement .CodeWord))

  -- An evaluation of the sumcheck polynomial reads the whole codeword
  simulateInput whirStatement :=
    ⟨fun ⟨_, point⟩ => evalSumcheckPolynomial domain whirStatement point⟩

  simulateInput_eq := by
    intro whirStatement whirOStatement ⟨_, data⟩
    exact simulateQ_evalSumcheckPolynomial domain whirStatement whirOStatement data

  liftStmt whirStatementIn sumcheckStatementOut :=
    (whirStatementIn, sumcheckStatementOut)

  materializeOutput whirOracle _ idx := match idx with
    | .CodeWord => whirOracle .CodeWord

  simulateOutput := ⟨fun query =>
    let ⟨queryIdx, queryData⟩ := query
    let bindQuery := match queryIdx with
      | .CodeWord => Sum.inl ⟨.CodeWord, queryData⟩
    OracleComp.queryBind bindQuery (fun x => do
      return (cast (by fin_cases queryIdx; rfl) x)
    )⟩

  simulateOutput_eq := by
    intro outerOStmt innerOStmt q
    obtain ⟨i, q⟩ := q
    fin_cases i
    rfl


end Whir.Spec.OracleStatement

end Public
