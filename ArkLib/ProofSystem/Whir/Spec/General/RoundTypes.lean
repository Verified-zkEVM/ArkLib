/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.SingleRound.Composition
public import ArkLib.Data.CodingTheory.ProximityGap.Folding

@[expose]
public section Public

namespace Whir

namespace Spec

section RecForDefeq

variable {F : Type} [Field F] {log_order : ℕ} {step : ℕ → ℕ}

def subdomainRec_aux (log_order : ℕ) (step : ℕ → ℕ) : ℕ → ℕ
  | 0         => log_order
  | round + 1 => subdomainRec_aux log_order step round - (step round)

def subdomainRec
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (step : ℕ → ℕ)
:
  (round : ℕ) → Domain.SmoothCosetFftDomain (subdomainRec_aux log_order step round) F
  | 0         => domain
  | round + 1 => (subdomainRec domain step round).subdomain (step round)

@[simp, grind =]
lemma subdomainRec_zero {domain : Domain.SmoothCosetFftDomain log_order F} :
   subdomainRec domain step 0 = domain := rfl

@[simp, grind =]
lemma subdomainRec_succ {domain : Domain.SmoothCosetFftDomain log_order F} {round : ℕ} :
   subdomainRec domain step (round + 1) = (subdomainRec domain step round).subdomain (step round)
:= rfl

@[simp, grind =]
lemma subdomainRec_aux_eq {log_order round : ℕ} :
  subdomainRec_aux log_order step round = log_order - ∑ (i : Fin round), step i := by
  fun_induction subdomainRec_aux
  · grind [Fin.sum_univ_zero]
  · grind [
      Fin.sum_univ_add,
      Finset.univ_unique
    ]

@[grind =]
lemma subdomainRec_heq_subdomain
  {domain : Domain.SmoothCosetFftDomain log_order F} {round : ℕ} :
  subdomainRec domain step round ≍ domain.subdomain (∑ (i : Fin round), step i) := by
  fun_induction subdomainRec
  · grind [Fin.sum_univ_zero]
  · grind [
      Fin.sum_univ_add,
      Finset.univ_unique
    ]

lemma subdomainRec_add {domain : Domain.SmoothCosetFftDomain log_order F} {a b : ℕ} :
    subdomainRec domain step (a + b) ≍
    (subdomainRec (subdomainRec domain step a) (fun x => step (x + a)) b) := by
  apply HEq.trans subdomainRec_heq_subdomain
  symm
  apply HEq.trans subdomainRec_heq_subdomain
  rewrite [Fin.sum_univ_add]
  apply HEq.trans _ Domain.CosetFftDomain.subdomain_subdomain
  congr
  · exact subdomainRec_aux_eq
  · exact subdomainRec_heq_subdomain
  · grind

def numVarsRec (num_vars : ℕ) (k : ℕ → ℕ) : ℕ → ℕ
  | 0         => num_vars
  | round + 1 => numVarsRec num_vars k round - k round

@[simp, grind =]
lemma numVarsRec_zero {num_vars : ℕ} {k : ℕ → ℕ} : numVarsRec num_vars k 0 = num_vars := rfl

@[simp, grind =]
lemma numVarsRec_succ {num_vars : ℕ} {k : ℕ → ℕ} {round : ℕ} :
  numVarsRec num_vars k (round + 1) = numVarsRec num_vars k round - k round := rfl

/-- `mᵢ = num_vars - Σ_{j < i} kⱼ`. -/
lemma numVarsRec_eq {num_vars : ℕ} {k : ℕ → ℕ} {round : ℕ} :
  numVarsRec num_vars k round = num_vars - ∑ j : Fin round, k j := by
  induction round with
  | zero => simp
  | succ round ih =>
    rw [numVarsRec_succ, ih, Fin.sum_univ_castSucc, Nat.sub_sub]
    rfl

@[simp]
lemma numVarsRec_const_eq {num_vars k round : ℕ} :
  numVarsRec num_vars (fun _ ↦ k) round = num_vars - round * k := by
  rw [numVarsRec_eq]
  simp

end RecForDefeq

section Types

variable
  {F : Type} [Field F]
  {log_order : ℕ}
  {num_rounds : ℕ}

abbrev StatementRound
  (F : Type) [Field F]
  (num_vars : ℕ)
  (num_sumcheck_rounds : ℕ → ℕ)
  (round : Fin num_rounds) : Type :=
  Statement F (numVarsRec num_vars num_sumcheck_rounds round.val)

abbrev OracleStatementRound
  [DecidableEq F]
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_sumcheck_rounds : ℕ → ℕ)
  (round : Fin num_rounds)
  (idx : OracleIdxPre) : Type :=
  OracleStatementPre (subdomainRec domain num_sumcheck_rounds round.val) idx

abbrev WitnessRound
  (F : Type) [Field F]
  (num_vars : ℕ)
  (num_sumcheck_rounds : ℕ → ℕ)
  (round : Fin num_rounds) : Type :=
  WitnessPreSumcheck F (numVarsRec num_vars num_sumcheck_rounds round.val)

end Types

-- section DomRoundTypes

-- abbrev StatementRoundDom
--   (F : Type) [Field F]
--   (num_vars : ℕ)
--   (num_sumcheck_rounds : ℕ)
--   {num_rounds : ℕ}
--   (round : Fin num_rounds)
-- :
--   Type
-- :=
--   Statement F (num_vars - round.val * num_sumcheck_rounds)

-- abbrev OracleStatementRoundDom
--   {F : Type} [Field F] [DecidableEq F]
--   {log_order : ℕ}
--   (domain : Domain.SmoothCosetFftDomain log_order F)
--   {num_rounds : ℕ}
--   (round : Fin num_rounds)
--   (idx : OracleIdxPre)
-- :
--   Type
-- :=
--   OracleStatementPre (domain.subdomain round.val) idx

-- abbrev WitnessRoundDom
--   (F : Type) [Field F]
--   (num_vars : ℕ)
--   (num_sumcheck_rounds : ℕ)
--   {num_rounds : ℕ}
--   (round : Fin num_rounds)
-- :
--   Type
-- :=
--   WitnessPreSumcheck F (num_vars - round.val * num_sumcheck_rounds)

-- variable
--   {F : Type} [Field F]
--   {log_order : ℕ}
--   {num_rounds num_vars : ℕ}
--   {domain : Domain.SmoothCosetFftDomain log_order F}
--   {round : Fin num_rounds}
--   {num_sumcheck_rounds : ℕ}
--   {idx : OracleIdxPre}

-- lemma statementRound_eq_dom :
--   StatementRound F num_vars (fun _ ↦ num_sumcheck_rounds) round =
--   StatementRoundDom F num_vars num_sumcheck_rounds round := by
--   unfold StatementRound StatementRoundDom
--   rw [numVarsRec_const_eq]

-- -- lemma oracleStatementRound_eq_dom [DecidableEq F] :
-- --   OracleStatementRound domain round idx =
-- --   OracleStatementRoundDom domain round idx := by
-- --   unfold OracleStatementRound OracleStatementRoundDom
-- --   rw! (castMode := .all) [subdomainRec_heq_subdomain, subdomainRec_aux_eq]
-- --   rfl

-- lemma witnessRound_eq_dom :
--   WitnessRound F num_vars (fun _ ↦ num_sumcheck_rounds) round =
--   WitnessRoundDom F num_vars num_sumcheck_rounds round := by
--   change WitnessPreSumcheck F (numVarsRec num_vars (fun _ ↦ num_sumcheck_rounds) round.val) = _
--   rw [numVarsRec_const_eq]

-- end DomRoundTypes

-- @[grind .]
-- lemma round_succ_mul_le
--   {num_vars : ℕ}
--   {num_sumcheck_rounds : Fin (num_vars + 1)}
--   {round : Fin (num_vars / num_sumcheck_rounds)}
--   (h_num_sumcheck_rounds : num_sumcheck_rounds > 0) :
--   (round.val + 1) * num_sumcheck_rounds ≤ num_vars
-- := (Nat.le_div_iff_mul_le (by grind)).1 round.isLt

-- @[grind .]
-- lemma num_sumcheck_rounds_lt_remaining
--   {num_vars : ℕ}
--   {num_sumcheck_rounds : Fin (num_vars + 1)}
--   {round : Fin (num_vars / num_sumcheck_rounds)}
--   (h_num_sumcheck_rounds : num_sumcheck_rounds > 0)
-- :
--   num_sumcheck_rounds.val < num_vars - round.val * num_sumcheck_rounds.val + 1
-- := by
--   have h := round_succ_mul_le (round := round) h_num_sumcheck_rounds
--   grind

end Spec

end Whir

end Public
