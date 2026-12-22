/-
Copyright (c) 2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Structured
public import ArkLib.Data.MvPolynomial.EvalExcept

/-!
# Round polynomial for structured sumcheck

`getSumcheckRoundPoly` computes the prover's univariate round polynomial by summing the
residual witness polynomial over the domain of the coordinates after the current one.
The result has the same degree bound as the residual polynomial.
-/

@[expose] public section

namespace Sumcheck.Structured

open Finset Polynomial MvPolynomial

noncomputable section

section RoundPoly

variable {L : Type} [CommRing L] (ℓ : ℕ) [NeZero ℓ] (D : SumcheckDomain L ℓ)

/- `H_i(X_i, ..., X_{ℓ-1})` -> `g_i(X)` derivation. Degree-generic: the round polynomial
`h` and the resulting univariate `g_i` share the degree bound `d` (inferred from `h`). -/
def getSumcheckRoundPoly {d : ℕ} (i : Fin ℓ)
    (h : ↥L⦃≤ d⦄[X Fin (ℓ - ↑i.castSucc)]) : L⦃≤ d⦄[X] :=
  ⟨∑ x ∈ (D.drop (i + 1)).cube,
      h.val.evalExcept ⟨0, by have := i.isLt; simp only [Fin.val_castSucc]; omega⟩
        (x ∘ Fin.cast (by simp only [Fin.val_castSucc]; omega)),
    Submodule.sum_mem _ fun _ _ => MvPolynomial.evalExcept_mem_degreeLE _ _ h.property⟩

end RoundPoly
end

end Sumcheck.Structured
