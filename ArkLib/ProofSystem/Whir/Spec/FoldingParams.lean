/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.RoundTypes

/-! # WHIR: folding parameters -/

@[expose]
public section Public

namespace Whir

namespace Spec

section FoldingParams

@[grind cases]
structure FoldingParams (num_vars : ℕ) where
  num_whir_rounds : ℕ
  num_sumcheck_rounds : ℕ → ℕ
  -- `Σ_{i = 0}^{M - 1} kᵢ ≤ m`
  sum_num_sumcheck_rounds_le : ∑ j : Fin (num_whir_rounds + 1), num_sumcheck_rounds j ≤ num_vars
  num_queries : ℕ → ℕ

namespace FoldingParams

variable {num_vars : ℕ}

@[grind .]
lemma num_sumcheck_rounds_lt
    {params : FoldingParams num_vars} {round : Fin (params.num_whir_rounds + 1)} :
  params.num_sumcheck_rounds round < numVarsRec num_vars params.num_sumcheck_rounds round + 1 :=
  lt_numVarsRec_add_one_of_sum params.sum_num_sumcheck_rounds_le

end FoldingParams

/-- The evaluation domains `Lᵢ` of the words `fᵢ`, with `|Lᵢ| ≥ 2^(mᵢ)`. -/
structure Domains (F : Type) [Field F] {num_vars : ℕ} (params : FoldingParams num_vars) where
  log_order : ℕ → ℕ
  domain : (round : ℕ) → Domain.SmoothCosetFftDomain (log_order round) F
  numVarsRec_le :
    ∀ round, numVarsRec num_vars params.num_sumcheck_rounds round ≤ log_order round

/-- `|Lᵢ^(2^kᵢ)| ≥ 2^(mᵢ₊₁)` when `|L₀| ≥ 2^m`. -/
lemma numVarsRec_le_subdomainRec_aux {num_vars log_order : ℕ} (h : num_vars ≤ log_order)
    (step : ℕ → ℕ) (round : ℕ) :
    numVarsRec num_vars step round ≤ subdomainRec_aux log_order step round := by
  rw [numVarsRec_eq, subdomainRec_aux_eq]
  exact Nat.sub_le_sub_right h _

/-- The domains `Lᵢ₊₁ = Lᵢ^(2^kᵢ)`. -/
def Domains.ofSubdomains {F : Type} [Field F] {num_vars log_order : ℕ}
    (params : FoldingParams num_vars)
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (h : num_vars ≤ log_order) :
    Domains F params where
  log_order := subdomainRec_aux log_order params.num_sumcheck_rounds
  domain := subdomainRec domain params.num_sumcheck_rounds
  numVarsRec_le := numVarsRec_le_subdomainRec_aux h params.num_sumcheck_rounds

end FoldingParams

end Spec

end Whir

end Public
