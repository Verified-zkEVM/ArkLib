/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Instances
public import ArkLib.ProofSystem.Zook.Interaction.Protocol

/-! # ZOOK: a bound on the round-by-round errors below the distance `1 / |ι|`

The errors of ZOOK [CFW26] are stated with the list size `Λ`, the polynomial-identity error
`ϵ_pil` and the mutual correlated agreement error `ϵ_mca`. This file bounds them over a finite
field when every distance `δ i` is below `1 / |ι i|`, so that a word is close to a codeword only
when it is one. In that regime `Λ ≤ 1`, `ϵ_mca ≤ 1 / |Ch|` and `ϵ_pil(Ch, 1, d) ≤ (d - 1) / |Ch|`.

The bound shows that the error function of `zook_rbrSoundness` is below one on instances. It
says nothing about distances of `1 / |ι|` or more, where the three quantities need the proximity
gaps of the codes.

## Main statements

* `zookError_le`: every round-by-round error of ZOOK is at most
  `max (dₛ / |Ch|) (max (eo / 2) (q + ez))`, where `eo` and `ez` bound the errors of the
  zero-evaders and `q` bounds the spot-check errors `(1 - δ i) ^ t i`.

## Correspondence with [CFW26]

* `zookError_le`: the errors of Theorem 10.2.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Zook

open OracleComp
open scoped ENNReal RightActions

section Field

variable {F : Type} [Field F]

section Closure

variable {ι A κ : Type} [AddCommGroup A] [Module Fᵐᵒᵖ A]

/-- The interleaved code of a code closed under subtraction is closed under subtraction. -/
theorem ic_sub_mem {C : Set (ι → A)} (h_sub : ∀ u ∈ C, ∀ v ∈ C, u - v ∈ C) :
    ∀ u ∈ ic C κ, ∀ v ∈ ic C κ, u - v ∈ ic C κ :=
  fun _ h_u _ h_v k ↦ h_sub _ (h_u k) _ (h_v k)

/-- The interleaved code of a code closed under scalars is closed under scalars. -/
theorem ic_smul_mem {C : Set (ι → A)} (h_smul : ∀ (c : F), ∀ u ∈ C, u <• c ∈ C) :
    ∀ (c : F), ∀ u ∈ ic C κ, u <• c ∈ ic C κ :=
  fun c _ h_u k ↦ h_smul c _ (h_u k)

variable {X : Type} [AddCommMonoid X] [Module Fᵐᵒᵖ X] (L : X →ₗ[Fᵐᵒᵖ] (ι → A))

/-- The image of a linear map is closed under subtraction. -/
theorem range_sub_mem : ∀ u ∈ Set.range L, ∀ v ∈ Set.range L, u - v ∈ Set.range L :=
  fun _ h_u _ h_v ↦ (LinearMap.range L).sub_mem (LinearMap.mem_range.mpr h_u)
    (LinearMap.mem_range.mpr h_v)

/-- The image of a linear map is closed under scalars. -/
theorem range_smul_mem : ∀ (c : F), ∀ u ∈ Set.range L, u <• c ∈ Set.range L :=
  fun c _ h_u ↦ (LinearMap.range L).smul_mem (MulOpposite.op c) (LinearMap.mem_range.mpr h_u)

end Closure

/-- Below the distance `1 / |ι|` the list size of every code is at most one. -/
theorem lambda_le_one {ι A : Type} [Fintype ι] (C : Set (ι → A)) {δ : ℝ}
    (h_δ : δ * Fintype.card ι < 1) : ((Λ(C, δ) : ℕ∞) : ℝ≥0∞) ≤ 1 := by
  simpa using ENat.toENNReal_le.mpr (Code.Lambda_le_one_of_mul_card_lt_one (C := C) h_δ)

section Errors

open Interactive Interactive.Choreo Interaction PFunctor FreeM
open scoped Interactive.Choreo.ProtocolNotation

variable [Finite F] {Ch : Set F} [SampleableType Ch] [Fintype Ch]
  {ι A : Type} [Fintype ι] [AddCommGroup A] [Module Fᵐᵒᵖ A]

omit [AddCommGroup A] [Module Fᵐᵒᵖ A] in
/-- Below the distance `1 / |ι|` the error of the combination randomness is at most `1 / |Ch|`. -/
theorem maskError_le (C : Set (ι → A)) (K : ℕ) {δ : ℝ} (h_δ : δ * Fintype.card ι < 1) :
    maskError F Ch C K δ ≤ 1 / Fintype.card Ch := by
  unfold maskError
  calc _ ≤ 1 * (((2 - 1 : ℕ) : ℝ≥0∞) / Fintype.card Ch) :=
        mul_le_mul' (lambda_le_one _ h_δ) (ϵ_pil_le Ch 2)
    _ = _ := by simp

/-- Below the distance `1 / |ι|` the error of a sumcheck round is at most `dₛ / |Ch|`. -/
theorem roundError_le (C : Set (ι → A)) (h_sub : ∀ u ∈ C, ∀ v ∈ C, u - v ∈ C)
    (h_smul : ∀ (c : F), ∀ u ∈ C, u <• c ∈ C) (K dₛ j : ℕ) (h_d : 1 ≤ dₛ) {δ : ℝ}
    (h_δ : δ * Fintype.card ι < 1) :
    roundError F Ch C K dₛ δ j ≤ (dₛ : ℝ≥0∞) / Fintype.card Ch := by
  unfold roundError
  calc _ ≤ 1 / (Fintype.card Ch : ℝ≥0∞) + 1 * (((dₛ - 1 : ℕ) : ℝ≥0∞) / Fintype.card Ch) :=
        add_le_add (ϵ_mca_le_inv_card Ch _ (ic_sub_mem h_sub) (ic_smul_mem h_smul) h_δ)
          (mul_le_mul' (lambda_le_one _ h_δ) (ϵ_pil_le Ch dₛ))
    _ = _ := by
        rw [one_mul, ← ENNReal.add_div]
        congr 1
        exact_mod_cast (by omega : 1 + (dₛ - 1) = dₛ)


omit [Field F] [Finite F] [Fintype ι] in
/-- When the next distance is below `1 / |ι'|`, the errors of the code switch are at most
`eo / 2` at the out-of-domain sample and `q + ez` at the queries and the batching. -/
theorem codeSwitchError_le {ι' A' Dood Dze : Type} [Fintype ι'] [SampleableType ι]
    [SampleableType Dood] [SampleableType Dze]
    (C' : Set (ι' → A')) (t tood : ℕ) {δ δ' : ℝ} {εood εzero q eo ez : ℝ≥0∞}
    (h_δ' : δ' * Fintype.card ι' < 1) (h_q : ENNReal.ofReal ((1 - δ) ^ t) ≤ q)
    (h_ood : εood ≤ eo) (h_ze : εzero ≤ ez)
    (c : ChallengeNode oracleRoles (codeSwitchProtocolSpec F A' ι ι' Dood Dze t tood)) :
    codeSwitchError F A' ι ι' Dood Dze C' t tood δ δ' εood εzero c ≤ max (eo / 2) (q + ez) := by
  have h_Λ := lambda_le_one C' h_δ'
  unfold codeSwitchError
  split
  · refine le_max_of_le_left ?_
    calc _ ≤ 1 / 2 * eo :=
          mul_le_mul' (ENNReal.div_le_div_right (pow_le_one₀ zero_le h_Λ) 2) h_ood
      _ = _ := by rw [one_div, mul_comm, ← div_eq_mul_inv]
  · refine le_max_of_le_right ?_
    calc _ ≤ q + 1 * ez := add_le_add h_q (mul_le_mul' h_Λ h_ze)
      _ = _ := by rw [one_mul]


/-- Below the distance `1 / |ι|` the errors of the base case are at most `2 / |Ch|` at the
combination randomness and `q` at the spot checks. -/
theorem baseCaseError_le [Nonempty ι] [SampleableType ι] (C : Set (ι → A))
    (h_sub : ∀ u ∈ C, ∀ v ∈ C, u - v ∈ C) (h_smul : ∀ (c : F), ∀ u ∈ C, u <• c ∈ C)
    (ℓ r t : ℕ) {δ : ℝ} {q : ℝ≥0∞} (h_δ : δ * Fintype.card ι < 1)
    (h_q : ENNReal.ofReal ((1 - δ) ^ t) ≤ q)
    (c : ChallengeNode oracleRoles (baseProtocolSpec F F A ι Ch ℓ r t)) :
    baseCaseError F F A ι Ch C ℓ r t δ c ≤ max (2 / (Fintype.card Ch : ℝ≥0∞)) q := by
  unfold baseCaseError
  split
  · refine le_max_of_le_left ?_
    unfold baseError
    calc _ ≤ 1 / (Fintype.card Ch : ℝ≥0∞) + 1 * (((2 - 1 : ℕ) : ℝ≥0∞) / Fintype.card Ch) :=
          add_le_add (ϵ_mca_le_inv_card Ch _ h_sub h_smul h_δ)
            (mul_le_mul' (lambda_le_one _ h_δ) (ϵ_pil_le Ch 2))
      _ = _ := by
          rw [one_mul, ← ENNReal.add_div]
          norm_num
  · exact le_max_of_le_right h_q

/-- The errors of a stage when both distances are below one position. -/
theorem stageError_le {w K' : ℕ} {ι' A₂ Dood Dze : Type} [Fintype ι'] [SampleableType ι]
    [SampleableType Dood] [SampleableType Dze]
    (C : Set (ι → Fin w → F)) (h_sub : ∀ u ∈ C, ∀ v ∈ C, u - v ∈ C)
    (h_smul : ∀ (c : F), ∀ u ∈ C, u <• c ∈ C)
    (C' : Set (ι' → BHypercube K' → A₂)) (K dₛ t tood : ℕ) (h_d : 1 ≤ dₛ)
    {δ δ' : ℝ} {εood εzero q eo ez : ℝ≥0∞}
    (h_δ : δ * Fintype.card ι < 1) (h_δ' : δ' * Fintype.card ι' < 1)
    (h_q : ENNReal.ofReal ((1 - δ) ^ t) ≤ q) (h_ood : εood ≤ eo) (h_ze : εzero ≤ ez) :
    ∀ c, stageError F A₂ ι ι' Dood Dze Ch C C' K dₛ t tood δ δ' εood εzero c ≤
      max ((dₛ : ℝ≥0∞) / Fintype.card Ch) (max (eo / 2) (q + ez)) :=
  combineDraw_le _ _ _ _ _
    (fun _ ↦ le_max_of_le_left ((maskError_le C K h_δ).trans
      (ENNReal.div_le_div_right (by exact_mod_cast h_d) _)))
    fun _ ↦ repeatNodes_le K _ _ _
      (fun j _ ↦ le_max_of_le_left (roundError_le C h_sub h_smul K dₛ j h_d h_δ))
      fun c ↦ le_max_of_le_right (codeSwitchError_le C' t tood h_δ' h_q h_ood h_ze c)


omit [Fintype ι] in
/-- **The errors of ZOOK below the distance `1 / |ι|`.** Over a finite field, let every distance
`δ i` be below `1 / |ι i|`. Let `q` bound the spot-check errors `(1 - δ i) ^ t i`, and let `eo` and
`ez` bound the errors of the zero-evaders. Then every round-by-round error of ZOOK is at most
`max (dₛ / |Ch|) (max (eo / 2) (q + ez))`. -/
theorem zookError_le {dₘ dₛ w : ℕ} {ι Dood Dze : ℕ → Type} {K ℓ a r t tood : ℕ → ℕ}
    [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)] [∀ i, SampleableType (ι i)]
    [∀ i, SampleableType (Dood i)] [∀ i, SampleableType (Dze i)]
    (N : ℕ)
    (Enc : ∀ i, MessageWithRandomness F (ℓ i) (a i) (p dₘ dₛ) (r i) →ₗ[Fᵐᵒᵖ] (ι i → Fin w → F))
    (δ : ℕ → ℝ) (εood εzero : ℕ → ℝ≥0∞) (h_d : 2 ≤ dₛ)
    (h_δ : ∀ i ≤ N, δ i * Fintype.card (ι i) < 1) {q eo ez : ℝ≥0∞}
    (h_q : ∀ i ≤ N, ENNReal.ofReal ((1 - δ i) ^ t i) ≤ q)
    (h_ood : ∀ i < N, εood i ≤ eo) (h_ze : ∀ i < N, εzero i ≤ ez) :
    ∀ c, zookError (Ch := Ch) (Dood := Dood) (Dze := Dze) (K := K) (t := t) (tood := tood)
      N Enc δ εood εzero c ≤
        max ((dₛ : ℝ≥0∞) / Fintype.card Ch) (max (eo / 2) (q + ez)) :=
  repeatNodes_le N _ _ _
    (fun i ↦ stageError_le _ (range_sub_mem (Enc i)) (range_smul_mem (Enc i)) _ (K i) dₛ (t i)
      (tood i) (by omega) (h_δ i i.isLt.le) (h_δ (i + 1) i.isLt) (h_q i i.isLt.le)
      (h_ood i i.isLt) (h_ze i i.isLt))
    fun c ↦ (baseCaseError_le _ (range_sub_mem _) (range_smul_mem _) _ _ (t N) (h_δ N le_rfl)
      (h_q N le_rfl) c).trans (max_le
        (le_max_of_le_left (ENNReal.div_le_div_right (by exact_mod_cast h_d) _))
        (le_max_of_le_right (le_max_of_le_right le_self_add)))

end Errors

end Field

end Zook
