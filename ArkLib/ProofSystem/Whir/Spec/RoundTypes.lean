/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Data.Domain.CosetFftDomain.Subdomain
public import ArkLib.ProofSystem.Whir.Spec.Data

/-! # WHIR: per-round domains, statements and witnesses

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose]
public section Public

namespace Whir

namespace Spec

section RecForDefeq

variable {F : Type} [Field F] {logOrder : ℕ} {step : ℕ → ℕ}

def subdomainRecAux (logOrder : ℕ) (step : ℕ → ℕ) : ℕ → ℕ
  | 0         => logOrder
  | round + 1 => subdomainRecAux logOrder step round - (step round)

def subdomainRec
    (domain : Domain.SmoothCosetFftDomain logOrder F)
  (step : ℕ → ℕ) :
  (round : ℕ) → Domain.SmoothCosetFftDomain (subdomainRecAux logOrder step round) F
  | 0         => domain
  | round + 1 => (subdomainRec domain step round).subdomain (step round)

@[simp, grind =]
lemma subdomainRec_zero {domain : Domain.SmoothCosetFftDomain logOrder F} :
    subdomainRec domain step 0 = domain := rfl

@[simp, grind =]
lemma subdomainRec_succ {domain : Domain.SmoothCosetFftDomain logOrder F} {round : ℕ} :
    subdomainRec domain step (round + 1) =
      (subdomainRec domain step round).subdomain (step round) :=
  rfl

@[simp, grind =]
lemma subdomainRecAux_eq {logOrder round : ℕ} :
    subdomainRecAux logOrder step round = logOrder - ∑ (i : Fin round), step i := by
  fun_induction subdomainRecAux
  · grind [Fin.sum_univ_zero]
  · grind [
      Fin.sum_univ_add,
      Finset.univ_unique
    ]

def numVarsRec (numVars : ℕ) (k : ℕ → ℕ) : ℕ → ℕ
  | 0         => numVars
  | round + 1 => numVarsRec numVars k round - k round

@[simp, grind =]
lemma numVarsRec_zero {numVars : ℕ} {k : ℕ → ℕ} : numVarsRec numVars k 0 = numVars := rfl

@[simp, grind =]
lemma numVarsRec_succ {numVars : ℕ} {k : ℕ → ℕ} {round : ℕ} :
    numVarsRec numVars k (round + 1) = numVarsRec numVars k round - k round := rfl

/-- `mᵢ = numVars - Σ_{j < i} kⱼ`. -/
lemma numVarsRec_eq {numVars : ℕ} {k : ℕ → ℕ} {round : ℕ} :
    numVarsRec numVars k round = numVars - ∑ j : Fin round, k j := by
  induction round with
  | zero => simp
  | succ round ih =>
    rw [numVarsRec_succ, ih, Fin.sum_univ_castSucc, Nat.sub_sub]
    rfl

@[grind .]
lemma lt_numVarsRec_add_one_of_sum {numVars M : ℕ} {k : ℕ → ℕ} {i : Fin M}
    (h : ∑ j : Fin M, k j ≤ numVars) : k i < numVarsRec numVars k i + 1 := by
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
  {logOrder : ℕ}
  {num_rounds : ℕ}

abbrev StatementRound
  (F : Type) [Field F]
  (numVars degZ degX : ℕ)
  (numSumcheckRounds : ℕ → ℕ)
  (round : Fin num_rounds) : Type :=
  Statement F (numVarsRec numVars numSumcheckRounds round.val) degZ degX

end Types

end Spec

end Whir

end Public
