/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tonerio
-/
module

public import ArkLib.Data.CodingTheory.ProximityGap.CapacityBounds.RandomDomain
public import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Capacity

/-!
# A different route to capacity for random domains

The gap-only [DKT26] bound holds for every evaluation domain under a characteristic and a
block-length condition. Reindexing gives probability one on uniform subsets. This does not
supply the constants or the field range of a random-code theorem such as [ABF26, Theorem 4.15].


## References

* [Arnon, G., Boneh, D., and Fenzi, G., *Open Problems in List Decoding and Correlated
    Agreement*][ABF26]
* [DKT26], Section 5.5, Theorem 5.7.

Parts of this file were produced with ChatGPT (OpenAI).
-/

@[expose] public section

namespace CodingTheory

open CoreDefinitions ReedSolomon
open scoped ProbabilityTheory

variable {F : Type} [Field F] [Fintype F] [SampleableType F] {η : ℝ} {n k : ℕ}

/-- Reindex exact capacity line agreement to any finite evaluation type of size `n`. -/
theorem rs_mcaError_le_of_capacityLineAgreement {ι : Type} [Fintype ι] (domain : ι ↪ F)
    (hc : Fintype.card ι = n) {N : ℕ} {E : ℕ → ℝ}
    (h : HasCapacityLineAgreement.{0} η N E) (hn : N ≤ n) (hk : 0 < k)
    (hchar : ringChar F = 0 ∨ k - 1 < ringChar F) :
    mcaError (AffineLineGenerator F) (code domain k) (1 - (k : ℝ) / n - η) ≤
      ENNReal.ofReal (E n / Fintype.card F) := by
  let e := (Fintype.equivFinOfCardEq hc).symm
  rw [← mcaError_comp_equiv (AffineLineGenerator F) (code domain k)
    (code (e.toEmbedding.trans domain) k) e (mem_code_comp_equiv e domain k)]
  exact (h.mcaError_le hn hk hchar (e.toEmbedding.trans domain)).1

open Classical in
/-- At the capacity radius the [DKT26] bound holds with probability one, with its own
length and characteristic hypotheses. The error estimate is nontrivial when the exceptional
count in the numerator is smaller than `|F|`. -/
theorem rs_random_domain_mcaError_le_capacity (hη : 0 < η)
    (hn : capacityLineLength η ≤ n) (hk : 0 < k)
    (hchar : ringChar F = 0 ∨ k - 1 < ringChar F)
    [Nonempty {S : Finset F // S.card = n}] :
    Pr{let S ← $ᵗ {S : Finset F // S.card = n}}[
      mcaError (AffineLineGenerator F)
        (code (Function.Embedding.subtype (fun x : F => x ∈ (S : Finset F))) k)
        (1 - (k : ℝ) / n - η) ≤
      ENNReal.ofReal (capacityLineConstant η * (n : ℝ) ^ (capacityLineDerivativeOrder η + 1) /
        Fintype.card F)] = 1 := by
  apply (SampleableType.prEvent_uniformSample_eq_one_iff _).mpr
  intro S
  exact rs_mcaError_le_of_capacityLineAgreement _ ((Fintype.card_coe _).trans S.property)
    (capacity_lineAgreement hη) hn hk hchar

end CodingTheory
