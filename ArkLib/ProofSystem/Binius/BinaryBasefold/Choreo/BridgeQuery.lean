/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao, Alexander Hicks
-/
module

public import ArkLib.ProofSystem.Binius.BinaryBasefold.Choreo.Bridge
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Soundness.QueryPhaseSoundness

/-!
# The query phase of Binary Basefold against the legacy logical check

This file finishes the bridge of `ArkLib.ProofSystem.Binius.BinaryBasefold.Choreo.Bridge` for the
query phase. It proves that the checks of one query repetition of the new protocol,
`queryChecks β w r' c v`, all pass iff the legacy logical check
`QueryPhase.LogicalCheckSingleRepetition` accepts at the point of `v` in `S⁽⁰⁾`. It then transports
the legacy bound on one repetition, `prob_logicalCheckSingleRepetition_le`, to the uniform query
vector `v : Fin (ℓ + R) → Fin 2` that the new verifier draws. Numbered references are to the
May 2026 revision of [DP24] (ePrint 2024/504). The checks are those of [DP24], Construction 4.12,
query step 4, and the bound is the bound on one iteration in the proof of [DP24],
Proposition 4.24.

The statements are for `ℓ = ϑ · (k + 1)`, the number of rounds of `basefold` with `k + 1` blocks
of `ϑ` rounds, in the strict range `ϑ · (k + 1) + R < d` of the legacy domains.

## Main definitions

* `legacyOracles 𝔽q h w`: the words `w` of the new protocol as the legacy oracle statements after
  the last round. Oracle `j` is `w j` restricted to `S⁽ʲᶿ⁾`.
* `legacyFinalStatement r' s c`: the legacy statement after the final Sum-check step, with the
  challenges `r'`, the final constant `c` and the Sum-check target `s`. The query phase does not
  read `s`.

## Main statements

* `iteratedQuotientMap_sDomainPoint`: the iterated quotient map from `S⁽⁰⁾` to `S⁽ʲ⁾` sends the
  point of `v` to the point of `v` in `S⁽ʲ⁾`. This is the legacy suffix of a query point.
* `prob_sDomainPoint_zero`: for a uniform vector `v`, the point of `v` in `S⁽⁰⁾` is uniform
  ([DP24], Construction 4.12, query step 2).
* `logicalCheckSingleRepetition_iff_all_queryChecks`: the legacy logical check accepts at the
  point of `v` iff every check of `queryChecks` passes.
* `prob_all_queryChecks_le`: suppose the words `w` are noncompliant, that is, their legacy oracles
  are not consistent with the final statement, and no folding bad event occurs. Then all checks of
  one repetition pass at a uniform `v` with probability at most `1/2 + 1/(2 · 2^R)`.

## Implementation notes

* **Indices.** The legacy check indexes blocks by `Fin (ℓ / ϑ)`, and `ϑ · (k + 1) / ϑ` is equal,
  not definitionally equal, to `k + 1`. The step lemmas take the legacy index `j` together with
  new indices `b b' : Fin (k + 1)` and the equations between their values, so that no lemma casts
  between `Fin (ϑ · (k + 1) / ϑ)` and `Fin (k + 1)`.
* **Hypotheses.** The legacy query phase takes `[Fact (β' 0 = 1)]`, `[DecidableEq 𝔽q]`,
  `[NeZero ϑ]` and `[NeZero R]`, and so do the statements here. `instFactDvdMulSucc` supplies its
  hypothesis `Fact (ϑ ∣ ℓ)`.
* **Sampling.** `Pr` over `S⁽⁰⁾` uses the scoped sampler
  `ProbabilityTheory.instSampleableTypeSubtype`, as `prob_logicalCheckSingleRepetition_le` does.

## References

* [Diamond, B. E. and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary Towers*][DP24]
-/

@[expose] public section

namespace Binius.BinaryBasefold.Choreo

open AdditiveNTT Polynomial
open Interactive.Choreo (VerifierCheck)
open Binius.BinaryBasefold.QueryPhase
open OracleComp
open scoped ProbabilityTheory

variable {L : Type} [Field L] [Fintype L] [DecidableEq L]
variable (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q] [hF₂ : Fact (Fintype.card 𝔽q = 2)] [Algebra 𝔽q L]

omit [Fintype 𝔽q] hF₂ in
/-- The characteristic of `𝔽q` is a prime, as CompPoly's domains require. -/
local instance instFactPrimeRingCharBridgeQuery [Finite 𝔽q] : Fact (Nat.Prime (ringChar 𝔽q)) :=
  ⟨CharP.prime_ringChar 𝔽q⟩

variable {d : ℕ} [NeZero d] {β' : Fin d → L} [Fact (LinearIndependent 𝔽q β')] {β : ℕ → L}
variable [Fact (β' 0 = 1)] {ℓ R : ℕ} [NeZero R]

/-- **The suffix of a domain point**: the legacy iterated quotient map from `S⁽⁰⁾` to `S⁽ᵈᵉˢᵗ⁾`
sends the point of `v` to the point of `v` in `S⁽ᵈᵉˢᵗ⁾`. Both have the coordinates
`v dest, v (dest + 1), …` in `sDomain_basis` (`getSDomainBasisCoeff_of_iteratedQuotientMap`,
`repr_sDomainPoint`). -/
theorem iteratedQuotientMap_sDomainPoint (hb : ∀ j : Fin d, β j = β' j) (h : ℓ + R < d)
    {dest : Fin d} (hle : (dest : ℕ) ≤ ℓ) (v : Fin (ℓ + R) → Fin 2) :
    iteratedQuotientMap 𝔽q β' h (i := 0) (k := dest) (by simp) hle
        (sDomainPoint 𝔽q hb h 0 v) =
      sDomainPoint 𝔽q hb h dest v := by
  have hR := NeZero.pos R
  apply (sDomain_basis 𝔽q β' h dest (by omega)).repr.injective
  ext j
  have e := getSDomainBasisCoeff_of_iteratedQuotientMap 𝔽q β' h 0 dest
    (by simp) hle (sDomainPoint 𝔽q hb h 0 v) j
  rw [e, repr_sDomainPoint, repr_sDomainPoint]
  congr 2
  ext
  simp only [Fin.val_zero]
  omega

omit [Fact (β' 0 = 1)] in
open Classical in
/-- **A uniform query vector gives a uniform point of `S⁽⁰⁾`**: the probability of an event of the
point of a uniform `v : Fin (ℓ + R) → Fin 2` in `S⁽⁰⁾` is its probability for a uniform point of
`S⁽⁰⁾`. The map is a bijection (`sDomainPoint_zero_bijective`). -/
theorem prob_sDomainPoint_zero (hb : ∀ j : Fin d, β j = β' j) (h : ℓ + R < d)
    (P : sDomain 𝔽q β' h 0 → Prop) :
    Pr{let v ← $ᵗ (Fin (ℓ + R) → Fin 2)}[P (sDomainPoint 𝔽q hb h 0 v)] =
      Pr{let y ← $ᵗ sDomain 𝔽q β' h 0}[P y] :=
  SampleableType.prEvent_uniformSample_comp_of_bijective
    (sDomainPoint_zero_bijective 𝔽q hb h (by have := NeZero.pos R; omega)) P

section QueryPhase

variable {ϑ k : ℕ}

/-- `ϑ` divides `ϑ · (k + 1)`, as the legacy query phase requires of `ℓ = ϑ · (k + 1)`. -/
instance instFactDvdMulSucc : Fact (ϑ ∣ ϑ * (k + 1)) := ⟨Dvd.intro _ rfl⟩

omit [NeZero R] in
/-- After the last of `ϑ · (k + 1)` rounds, the legacy protocol holds `k + 1` oracles. -/
theorem toOutCodewordsCount_last_mul_succ [NeZero ϑ] :
    toOutCodewordsCount (ϑ * (k + 1)) ϑ (Fin.last (ϑ * (k + 1))) = k + 1 := by
  rw [toOutCodewordsCount_last, Nat.mul_div_cancel_left _ (Nat.pos_of_neZero ϑ)]

/-- **The words as legacy oracles**: the words `w` of `basefold` as the legacy oracle statements
after the last round. Oracle `j` is `w j` restricted to `S⁽ʲᶿ⁾`. -/
def legacyOracles [NeZero ϑ] (h : ϑ * (k + 1) + R < d) (w : Fin (k + 1) → L → L) :
    ∀ j, OracleStatement 𝔽q β' (h_ℓ_add_R_rate := h) ϑ (Fin.last (ϑ * (k + 1))) j :=
  fun j x => w ⟨j, j.isLt.trans_eq toOutCodewordsCount_last_mul_succ⟩ x

/-- **The legacy final statement**: the statement after the final Sum-check step, with the
Sum-check target `s`, the challenges `r'` and the final constant `c`. The query phase reads only
`r'`. -/
def legacyFinalStatement (r' : Fin (ϑ * (k + 1)) → L) (s c : L) :
    FinalSumcheckStatementOut (L := L) (ℓ := ϑ * (k + 1)) where
  sumcheck_target := s
  challenges := fun i => r' ⟨i, i.isLt⟩
  finalConstant := c

variable [NeZero ϑ]

/-- **The value a block carries forward is `blockFold`**: the legacy fold of oracle `b` on its
fiber, at the point of `v` in `S⁽⁰⁾`, is the value `blockFold` folds from word `b` at `v`. -/
theorem logicalComputeFoldedValue_sDomainPoint (hb : ∀ j : Fin d, β j = β' j)
    (h : ϑ * (k + 1) + R < d) (w : Fin (k + 1) → L → L) (r' : Fin (ϑ * (k + 1)) → L) (s c : L)
    (v : Fin (ϑ * (k + 1) + R) → Fin 2) (b : Fin (ϑ * (k + 1) / ϑ)) :
    logicalComputeFoldedValue 𝔽q β' (h_ℓ_add_R_rate := h) b (sDomainPoint 𝔽q hb h 0 v)
        (legacyFinalStatement r' s c)
        (logicalQueryFiberPoints 𝔽q β' (legacyOracles 𝔽q h w) b
          (sDomainPoint 𝔽q hb h 0 v)) =
      blockFold β w r' v
        ⟨b, b.isLt.trans_eq (Nat.mul_div_cancel_left _ (Nat.pos_of_neZero ϑ))⟩ := by
  have hb' : (b : ℕ) < k + 1 := b.isLt.trans_eq (Nat.mul_div_cancel_left _ (Nat.pos_of_neZero ϑ))
  have hle : (b : ℕ) * ϑ + ϑ ≤ ϑ * (k + 1) := by
    have := Nat.mul_le_mul_left ϑ hb'; rw [Nat.mul_comm] at this; nlinarith
  erw [logicalComputeFoldedValue_eq_iteratedFold]
  have hy : getChallengeSuffix 𝔽q β' (h_ℓ_add_R_rate := h) b
      (sDomainPoint 𝔽q hb h 0 v) = sDomainPoint 𝔽q hb h ⟨b * ϑ + ϑ, by omega⟩ v :=
    iteratedQuotientMap_sDomainPoint 𝔽q hb h (dest := ⟨b * ϑ + ϑ, by omega⟩) hle v
  rw [hy, blockFold_eq_iteratedFold 𝔽q hb h w r' v ⟨b, hb'⟩ ⟨b * ϑ, by omega⟩
    ⟨b * ϑ + ϑ, by omega⟩ (by simp [Nat.mul_comm]) rfl hle]
  congr 1
  funext j
  simp only [legacyFinalStatement, blockChallenges]
  congr 2
  simp [Nat.mul_comm]

variable [DecidableEq 𝔽q]

/-- **The point of the guard is the next domain point**: the value of the legacy oracle `b` at the
point of its fiber that the guard reads is `w b` at `domainPoint β (ϑ · b) v`. -/
theorem logicalQueryFiberPoints_extractMiddleFinMask (hb : ∀ j : Fin d, β j = β' j)
    (h : ϑ * (k + 1) + R < d) (w : Fin (k + 1) → L → L)
    (v : Fin (ϑ * (k + 1) + R) → Fin 2) (b : Fin (ϑ * (k + 1) / ϑ)) (hi : (b : ℕ) * ϑ < d) :
    logicalQueryFiberPoints 𝔽q β' (legacyOracles 𝔽q h w) b (sDomainPoint 𝔽q hb h 0 v)
        (extractMiddleFinMask 𝔽q β' (h_ℓ_add_R_rate := h) (sDomainPoint 𝔽q hb h 0 v)
          ⟨b * ϑ, hi⟩ ϑ) =
      w ⟨b, b.isLt.trans_eq (Nat.mul_div_cancel_left _ (Nat.pos_of_neZero ϑ))⟩
        (domainPoint β (ϑ * b) v) := by
  have hb' : (b : ℕ) < k + 1 := b.isLt.trans_eq (Nat.mul_div_cancel_left _ (Nat.pos_of_neZero ϑ))
  have hle : (b : ℕ) * ϑ + ϑ ≤ ϑ * (k + 1) := by
    have := Nat.mul_le_mul_left ϑ hb'; rw [Nat.mul_comm] at this; nlinarith
  simp only [logicalQueryFiberPoints]
  erw [getFiberPoint_eq_quotientFiber]
  unfold getChallengeSuffix extractSuffixFromChallenge
  erw [← iteratedQuotientMap_eq_quotientFiber_extractMiddleFinMask]
  erw [iteratedQuotientMap_sDomainPoint 𝔽q hb h (dest := ⟨b * ϑ, hi⟩) (by simp only; omega) v]
  simp only [legacyOracles, coe_sDomainPoint, Nat.mul_comm]

/-- **A middle step of the legacy check**: for `0 < j < k + 1`, the legacy step condition `j` holds
iff the value folded from word `j - 1` is word `j` at `domainPoint β (ϑ · j) v`. The indices
`b = j - 1` and `b' = j` are given as elements of `Fin (k + 1)`. -/
theorem logicalStepCondition_iff_of_pos (hb : ∀ j : Fin d, β j = β' j)
    (h : ϑ * (k + 1) + R < d) (w : Fin (k + 1) → L → L) (r' : Fin (ϑ * (k + 1)) → L) (s c : L)
    (v : Fin (ϑ * (k + 1) + R) → Fin 2) (j : Fin (ϑ * (k + 1) / ϑ + 1)) (b b' : Fin (k + 1))
    (hj : (j : ℕ) = b + 1) (hb' : (b' : ℕ) = j) :
    LogicalStepCondition 𝔽q β' (h_ℓ_add_R_rate := h) (legacyOracles 𝔽q h w) j
        (sDomainPoint 𝔽q hb h 0 v) (legacyFinalStatement r' s c) c ↔
      blockFold β w r' v b = w b' (domainPoint β (ϑ * j) v) := by
  have hn : ϑ * (k + 1) / ϑ = k + 1 := Nat.mul_div_cancel_left _ (Nat.pos_of_neZero ϑ)
  have hlt : (j : ℕ) < ϑ * (k + 1) / ϑ := by omega
  have hpos : (j : ℕ) * ϑ > 0 := Nat.mul_pos (by omega) (Nat.pos_of_neZero ϑ)
  unfold LogicalStepCondition LogicalCheckSingleFoldingStep
  simp only [hlt, hpos, ↓reduceDIte]
  rw [logicalComputeFoldedValue_sDomainPoint, logicalQueryFiberPoints_extractMiddleFinMask]
  have hj' : (j : ℕ) < k + 1 := hlt.trans_eq hn
  rw [show b = ⟨(j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj'⟩ from Fin.ext (by
      simp only; omega),
    show b' = ⟨j, hj'⟩ from Fin.ext hb']

/-- The legacy step condition `0` always holds: block `0` has no guard. -/
theorem logicalStepCondition_zero (hb : ∀ j : Fin d, β j = β' j)
    (h : ϑ * (k + 1) + R < d) (w : Fin (k + 1) → L → L) (r' : Fin (ϑ * (k + 1)) → L) (s c : L)
    (v : Fin (ϑ * (k + 1) + R) → Fin 2) (j : Fin (ϑ * (k + 1) / ϑ + 1)) (hj : (j : ℕ) = 0) :
    LogicalStepCondition 𝔽q β' (h_ℓ_add_R_rate := h) (legacyOracles 𝔽q h w) j
        (sDomainPoint 𝔽q hb h 0 v) (legacyFinalStatement r' s c) c := by
  have hn : ϑ * (k + 1) / ϑ = k + 1 := Nat.mul_div_cancel_left _ (Nat.pos_of_neZero ϑ)
  have hlt : (j : ℕ) < ϑ * (k + 1) / ϑ := by omega
  have hpos : ¬ (j : ℕ) * ϑ > 0 := by simp [hj]
  unfold LogicalStepCondition LogicalCheckSingleFoldingStep
  simp only [hlt, hpos, ↓reduceDIte]

/-- **The last step of the legacy check**: it holds iff the value folded from the last word is
`c`. -/
theorem logicalStepCondition_iff_last (hb : ∀ j : Fin d, β j = β' j)
    (h : ϑ * (k + 1) + R < d) (w : Fin (k + 1) → L → L) (r' : Fin (ϑ * (k + 1)) → L) (s c : L)
    (v : Fin (ϑ * (k + 1) + R) → Fin 2) :
    LogicalStepCondition 𝔽q β' (h_ℓ_add_R_rate := h) (legacyOracles 𝔽q h w) (Fin.last _)
        (sDomainPoint 𝔽q hb h 0 v) (legacyFinalStatement r' s c) c ↔
      blockFold β w r' v (Fin.last k) = c := by
  have hn : ϑ * (k + 1) / ϑ = k + 1 := Nat.mul_div_cancel_left _ (Nat.pos_of_neZero ϑ)
  unfold LogicalStepCondition
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
  rw [logicalComputeFoldedValue_sDomainPoint]
  rw [show (⟨ϑ * (k + 1) / ϑ - 1, by omega⟩ : Fin (k + 1)) = Fin.last k from
    Fin.ext (by simp only [Fin.val_last]; omega)]

/-- **The checks of the query phase are the legacy logical check**: the legacy
`LogicalCheckSingleRepetition` of the words `w`, the challenges `r'` and the final constant `c`
accepts at the point of `v` in `S⁽⁰⁾` iff every check of `queryChecks β w r' c v` passes. -/
theorem logicalCheckSingleRepetition_iff_all_queryChecks (hb : ∀ j : Fin d, β j = β' j)
    (h : ϑ * (k + 1) + R < d) (w : Fin (k + 1) → L → L) (r' : Fin (ϑ * (k + 1)) → L) (s c : L)
    (v : Fin (ϑ * (k + 1) + R) → Fin 2) :
    LogicalCheckSingleRepetition 𝔽q β' (h_ℓ_add_R_rate := h) (legacyOracles 𝔽q h w)
        (sDomainPoint 𝔽q hb h 0 v) (legacyFinalStatement r' s c) c ↔
      (queryChecks β w r' c v).all VerifierCheck.holds = true := by
  have hn : ϑ * (k + 1) / ϑ = k + 1 := Nat.mul_div_cancel_left _ (Nat.pos_of_neZero ϑ)
  rw [all_queryChecks_iff]
  unfold LogicalCheckSingleRepetition
  constructor
  · intro H
    refine ⟨fun b => ?_, (logicalStepCondition_iff_last 𝔽q hb h w r' s c v).mp (H _)⟩
    exact (logicalStepCondition_iff_of_pos 𝔽q hb h w r' s c v ⟨b + 1, by omega⟩ b.castSucc
      b.succ rfl rfl).mp (H _)
  · rintro ⟨H₁, H₂⟩ j
    rcases Nat.eq_zero_or_pos j with hj | hj
    · exact logicalStepCondition_zero 𝔽q hb h w r' s c v j hj
    by_cases hjn : (j : ℕ) = ϑ * (k + 1) / ϑ
    · rw [show j = Fin.last _ from Fin.ext hjn]
      exact (logicalStepCondition_iff_last 𝔽q hb h w r' s c v).mpr H₂
    have hjk : (j : ℕ) - 1 < k := by omega
    refine (logicalStepCondition_iff_of_pos 𝔽q hb h w r' s c v j (⟨j - 1, hjk⟩ : Fin k).castSucc
      (⟨j - 1, hjk⟩ : Fin k).succ (by simp only [Fin.val_castSucc]; omega)
      (by simp only [Fin.val_succ]; omega)).mpr ?_
    convert H₁ ⟨j - 1, hjk⟩ using 4
    simp only
    omega

omit [DecidableEq 𝔽q] in
open Classical in
/-- **The bound on one query repetition**: suppose the words `w` are noncompliant, that is, their
legacy oracles are not consistent with the final statement (`¬ FinalSumcheckOracleConsistent`),
and no folding bad event occurs (`¬ HasBlockBadEvent`). Then all checks of one repetition pass at
a uniform query vector `v` with probability at most `1/2 + 1/(2 · 2^R)`. This is
`prob_logicalCheckSingleRepetition_le`, through `logicalCheckSingleRepetition_iff_all_queryChecks`
and `prob_sDomainPoint_zero`. -/
theorem prob_all_queryChecks_le (hb : ∀ j : Fin d, β j = β' j)
    (h : ϑ * (k + 1) + R < d) (w : Fin (k + 1) → L → L) (r' : Fin (ϑ * (k + 1)) → L) (s c : L)
    (h_not_consistent : ¬ FinalSumcheckOracleConsistent 𝔽q β' (h_ℓ_add_R_rate := h)
      (stmtOut := legacyFinalStatement r' s c) (oStmtOut := legacyOracles 𝔽q h w))
    (h_no_bad : ¬ HasBlockBadEvent 𝔽q β' (h_ℓ_add_R_rate := h) (stmtIdx := Fin.last _)
      (oracleIdx := OracleFrontierIndex.mkFromStmtIdx (Fin.last _))
      (oStmt := legacyOracles 𝔽q h w) (challenges := (legacyFinalStatement r' s c).challenges)) :
    Pr{let v ← $ᵗ (Fin (ϑ * (k + 1) + R) → Fin 2)}[
        (queryChecks β w r' c v).all VerifierCheck.holds = true] ≤
      queryRbrKnowledgeErrorSingleRepetition (𝓡 := R) := by
  calc _ = Pr{let v ← $ᵗ (Fin (ϑ * (k + 1) + R) → Fin 2)}[
          LogicalCheckSingleRepetition 𝔽q β' (h_ℓ_add_R_rate := h) (legacyOracles 𝔽q h w)
            (sDomainPoint 𝔽q hb h 0 v) (legacyFinalStatement r' s c) c] := by
        congr 2
        funext v
        exact propext (logicalCheckSingleRepetition_iff_all_queryChecks 𝔽q hb h w r' s c v).symm
    _ = _ := prob_sDomainPoint_zero 𝔽q hb h fun y =>
        LogicalCheckSingleRepetition 𝔽q β' (h_ℓ_add_R_rate := h) (legacyOracles 𝔽q h w) y
          (legacyFinalStatement r' s c) c
    _ ≤ _ := prob_logicalCheckSingleRepetition_le 𝔽q β' (h_ℓ_add_R_rate := h)
        (legacyFinalStatement r' s c) (legacyOracles 𝔽q h w) h_not_consistent h_no_bad

end QueryPhase

end Binius.BinaryBasefold.Choreo
