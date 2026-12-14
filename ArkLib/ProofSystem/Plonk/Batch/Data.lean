/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Plonk.GrandProduct.Data
public import ArkLib.Data.CodingTheory.ProximityGenerator.ZeroEvading

/-! # Plonk batching data

Three residuals of degree at most `D` combine into a polynomial with the same inclusive degree
bound. The row domain is `rootsOfUnityPoints ω hω`, and
`EvaluationDomain.vanishes_iff_zeroOn` interprets vanishing on it.
-/

@[expose] public section

namespace Plonk.Batch

open CompPoly CoreDefinitions

variable {F : Type} [Field F] [DecidableEq F] {n d : ℕ}

/-- Repackage the component's actual batch with the exact inclusive residual budget. -/
def batch (f : Fin 3 → GeneratorBatch.Poly F (d + 1)) (α : F) :
    FiniteDomainQuotient.Poly F d :=
  ⟨(GeneratorBatch.batch f (powerBatchGenerator F 3 α)).val, by
    rw [GeneratorBatch.batch, CPolynomial.DegreeLT.val_castLE]
    exact GeneratorBatch.sum_smul_mem_degreeLT f (powerBatchGenerator F 3 α)⟩

/-- Tightening the degree proof preserves the component's polynomial value. -/
theorem batch_val (f : Fin 3 → GeneratorBatch.Poly F (d + 1)) (α : F) :
    (batch f α).val = (GeneratorBatch.batch f (powerBatchGenerator F 3 α)).val := rfl

end Plonk.Batch
