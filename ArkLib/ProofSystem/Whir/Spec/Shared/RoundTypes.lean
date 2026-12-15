/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Data.Domain.CosetFftDomain.Subdomain
public import ArkLib.ProofSystem.Whir.Spec.Shared.Data

/-! # WHIR: per-round domains, statements and witnesses -/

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
  (step : ℕ → ℕ) :
  (round : ℕ) → Domain.SmoothCosetFftDomain (subdomainRec_aux log_order step round) F
  | 0         => domain
  | round + 1 => (subdomainRec domain step round).subdomain (step round)

@[simp, grind =]
lemma subdomainRec_zero {domain : Domain.SmoothCosetFftDomain log_order F} :
    subdomainRec domain step 0 = domain := rfl

@[simp, grind =]
lemma subdomainRec_succ {domain : Domain.SmoothCosetFftDomain log_order F} {round : ℕ} :
    subdomainRec domain step (round + 1) =
      (subdomainRec domain step round).subdomain (step round) :=
  rfl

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

@[grind .]
lemma lt_numVarsRec_add_one_of_sum {num_vars M : ℕ} {k : ℕ → ℕ} {i : Fin M}
    (h : ∑ j : Fin M, k j ≤ num_vars) : k i < numVarsRec num_vars k i + 1 := by
  rw [numVarsRec_eq, Fin.sum_univ_eq_sum_range k i]
  rw [Fin.sum_univ_eq_sum_range k M] at h
  have h_prefix : ∑ j ∈ Finset.range (i.val + 1), k j ≤ ∑ j ∈ Finset.range M, k j :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr i.isLt)
  rw [Finset.sum_range_succ] at h_prefix
  omega
end RecForDefeq

section Types

variable
  {F : Type} [Field F]
  {log_order : ℕ}
  {num_rounds : ℕ}

abbrev StatementRound
  (F : Type) [Field F]
  (num_vars degZ degX : ℕ)
  (num_sumcheck_rounds : ℕ → ℕ)
  (round : Fin num_rounds) : Type :=
  Statement F (numVarsRec num_vars num_sumcheck_rounds round.val) degZ degX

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

end Spec

end Whir

end Public
