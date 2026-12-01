/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.General.RoundTypes
public import ArkLib.ProofSystem.Whir.Spec.General.PSpec

@[expose]
public section Public

namespace Whir

namespace Spec

section FoldingParams

@[grind cases]
structure FoldingParams (num_vars : ℕ) where
  num_whir_rounds : ℕ
  num_sumcheck_rounds : ℕ → ℕ
  num_sumcheck_rounds_pos : ∀ i ≤ num_whir_rounds, 0 < num_sumcheck_rounds i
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

end FoldingParams

end Spec

end Whir

end Public
