/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
import ArkLib.ProofSystem.Whir.Spec.Interaction.SmallDistance
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
# WHIR: an instance of round-by-round soundness with every error below one

The instance is over `ZMod 97`, on the subgroup of order `16` that `8` generates. It has two
variables, one WHIR round, one sumcheck round in each iteration and two queries, so the codes are
Reed–Solomon codes of dimensions `4` and `2` on `16` and `8` points. The distance is `1 / 32`,
below `1 / 16`.

1. `whir_rbrSoundness_instance`: the hypotheses of `whir_rbrSoundness` hold together, with list
   size `1` and the mutual correlated agreement errors `8 / 97` and `4 / 97`.
2. The input language of the theorem is the language of the constrained code.
3. `whirError_lt_one`: every round-by-round error of the instance is below one.

The last command checks the axioms of the two theorems of the library that the instance uses.
-/

namespace Whir.Spec.SmallDistanceTest

open Domain
open Interactive Interactive.Choreo Interaction OracleComp
open scoped NNReal ENNReal

private instance : Fact (Nat.Prime 97) := ⟨by norm_num⟩

/-- The field of the instance. -/
abbrev K := ZMod 97

/-- The uniform sampler of `K`, named so that instance search finds the samplers of the
challenges of the protocol. -/
instance : SampleableType K := inferInstance

/-- The generator `8` of the subgroup of order `16`. -/
def root : Kˣ := ⟨8, 85, by decide, by decide⟩

/-- The subgroup `⟨8⟩` of order `16`. -/
def domain : SmoothCosetFftDomain 4 K where
  subgroupDomain :=
    { toFun := fun i ↦ root ^ i.toAdd.val
      map_one' := by decide
      map_mul' := by decide }
  subgroupDomain_inj := by decide
  cosetGenerator := 1

/-- Two variables, one WHIR round, one sumcheck round in each iteration and two queries. -/
def params : FoldingParams 2 where
  numWhirRounds := 1
  numSumcheckRounds := fun _ ↦ 1
  sum_numSumcheckRounds_le := by decide
  numQueries := fun _ ↦ 2

/-- The domains of the iterations: `16` points, then `8`. -/
def domains : Domains K params := Domains.ofSubdomains params domain (by decide)

/-- The distance of both iterations. -/
noncomputable def δ₀ : ℕ → ℝ≥0 := fun _ ↦ 1 / 32

/-- The domains have at most `16` points, and each has more points than the code has
coefficients. -/
theorem logOrder_le : ∀ i ≤ 1, domains.logOrder i ≤ 4 ∧
    numVarsRec 2 params.numSumcheckRounds i < domains.logOrder i
  | 0, _ => by decide
  | 1, _ => by decide

/-- Round-by-round soundness of WHIR on the instance, with list size `1`. -/
theorem whir_rbrSoundness_instance :
    (oracleVerifier (whir (degZ := 1) (degX := 1) params domains)).rbrSoundness
      (cRoundLanguage (domains.domain 0) (1 / 32) 0) Set.univ
      (whirError 1 1 params domains δ₀ (fun _ ↦ 1)
        fun i ↦ 2 ^ (domains.logOrder i - 1) / Fintype.card K) :=
  whir_rbrSoundness_of_mul_card_lt_one params domains δ₀ (fun _ _ ↦ by norm_num [δ₀])
    (fun i h_i ↦ by
      have h_L : (2 : ℝ) ^ domains.logOrder i ≤ 2 ^ 4 :=
        pow_le_pow_right₀ one_le_two (logOrder_le i h_i).1
      simp only [δ₀]
      push_cast
      linarith)
    fun i h_i ↦ (logOrder_le i h_i).2

/-- The input language of the theorem is the language of the constrained Reed–Solomon code:
before the first sumcheck round no challenge has been sent. -/
example (statement : CStatement K 2 1 1) (f : Fin (2 ^ 4) → K) :
    ((statement, Fin.elim0), f) ∈ cRoundLanguage (domains.domain 0) (1 / 32) 0 ↔
      (statement, f) ∈ cLanguage (domains.domain 0) (1 / 32) :=
  mem_cRoundLanguage_zero_iff _ _ _ _ _

/-- Every round-by-round error of the instance is below one. The bounds are `11 / 97` at a
sumcheck round, `1 / 97` at the out-of-domain sample, `(31 / 32)² + 3 / 97` at the shift queries
and `(31 / 32)²` at the final queries. -/
theorem whirError_lt_one (c : ChallengeNode oracleRoles (whirProtocolSpec 1 1 params domains)) :
    whirError 1 1 params domains δ₀ (fun _ ↦ 1)
      (fun i ↦ 2 ^ (domains.logOrder i - 1) / Fintype.card K) c < 1 := by
  have h_card : (Fintype.card K : ℝ≥0) = 97 := by simp [ZMod.card]
  have h_sub : (1 : ℝ≥0) - 1 / 32 = 31 / 32 := by
    apply NNReal.eq
    rw [NNReal.coe_sub (by rw [div_le_one (by norm_num)]; norm_num)]
    norm_num
  refine lt_of_le_of_lt (whirError_le (B := ((99 / 100 : ℝ≥0) : ℝ≥0∞)) params domains δ₀ _ _
    (fun i h_i ↦ ENNReal.coe_le_coe.mpr ?_) (fun i h_i ↦ ENNReal.coe_le_coe.mpr ?_)
    (fun i h_i ↦ ENNReal.coe_le_coe.mpr ?_) (ENNReal.coe_le_coe.mpr ?_) c)
    (by exact_mod_cast (by norm_num : (99 / 100 : ℝ≥0) < 1))
  · have h_L : (2 : ℝ≥0) ^ (domains.logOrder i - 1) ≤ 2 ^ 3 :=
      pow_le_pow_right₀ one_le_two (by have := (logOrder_le i h_i).1; omega)
    unfold sumcheckError
    rw [h_card]
    calc _ ≤ ((1 + 1 + 1 : ℕ) : ℝ≥0) * 1 / 97 + 2 ^ 3 / 97 := by gcongr
      _ ≤ 99 / 100 := by rw [← NNReal.coe_le_coe]; push_cast; norm_num
  · obtain rfl : i = 0 := by have : params.numWhirRounds = 1 := rfl; omega
    unfold outOfDomainError
    rw [h_card, ← NNReal.coe_le_coe]
    norm_num [params, numVarsRec]
  · unfold shiftError
    simp only [params, δ₀, h_card, h_sub]
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  · unfold finalError
    simp only [params, δ₀, h_sub]
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num

/-! ### Axioms -/

run_cmd do
  for decl in [``Whir.Spec.whir_rbrSoundness_of_mul_card_lt_one, ``Whir.Spec.whirError_le] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end Whir.Spec.SmallDistanceTest
