/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.RoundTypes

/-! # WHIR: folding parameters

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose]
public section Public

namespace Whir

namespace Spec

section FoldingParams

@[grind cases]
structure FoldingParams (numVars : ℕ) where
  numWhirRounds : ℕ
  numSumcheckRounds : ℕ → ℕ
  -- `Σ_{i = 0}^{M - 1} kᵢ ≤ m`
  sum_numSumcheckRounds_le : ∑ j : Fin (numWhirRounds + 1), numSumcheckRounds j ≤ numVars
  numQueries : ℕ → ℕ

namespace FoldingParams

variable {numVars : ℕ}

@[grind .]
lemma numSumcheckRounds_lt
    {params : FoldingParams numVars} {round : Fin (params.numWhirRounds + 1)} :
  params.numSumcheckRounds round < numVarsRec numVars params.numSumcheckRounds round + 1 :=
  lt_numVarsRec_add_one_of_sum params.sum_numSumcheckRounds_le

end FoldingParams

/-- The evaluation domains `Lᵢ` of the words `fᵢ`, with `|Lᵢ| ≥ 2^(mᵢ)`. -/
structure Domains (F : Type) [Field F] {numVars : ℕ} (params : FoldingParams numVars) where
  logOrder : ℕ → ℕ
  domain : (round : ℕ) → Domain.SmoothCosetFftDomain (logOrder round) F
  numVarsRec_le :
    ∀ round, numVarsRec numVars params.numSumcheckRounds round ≤ logOrder round

/-- `|Lᵢ^(2^kᵢ)| ≥ 2^(mᵢ₊₁)` when `|L₀| ≥ 2^m`. -/
lemma numVarsRec_le_subdomainRecAux {numVars logOrder : ℕ} (h : numVars ≤ logOrder)
    (step : ℕ → ℕ) (round : ℕ) :
    numVarsRec numVars step round ≤ subdomainRecAux logOrder step round := by
  rw [numVarsRec_eq, subdomainRecAux_eq]
  exact Nat.sub_le_sub_right h _

/-- The domains `Lᵢ₊₁ = Lᵢ^(2^kᵢ)`. -/
def Domains.ofSubdomains {F : Type} [Field F] {numVars logOrder : ℕ}
    (params : FoldingParams numVars)
    (domain : Domain.SmoothCosetFftDomain logOrder F)
    (h : numVars ≤ logOrder) :
    Domains F params where
  logOrder := subdomainRecAux logOrder params.numSumcheckRounds
  domain := subdomainRec domain params.numSumcheckRounds
  numVarsRec_le := numVarsRec_le_subdomainRecAux h params.numSumcheckRounds

end FoldingParams

end Spec

end Whir

end Public
