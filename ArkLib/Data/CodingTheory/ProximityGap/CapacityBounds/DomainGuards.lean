/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tonerio
-/
module

public import ArkLib.Data.CodingTheory.ProximityGap.CapacityBounds.RandomDomain
public import ArkLib.Data.CodingTheory.ProximityGap.LineDecoding

/-!
# Two guard checks for affine-line MCA

For a dense evaluation set in odd characteristic the dimension-one code can have MCA
error one *below* capacity. Separately, at radius one a zero code is line-decodable but
the usual conversion to MCA can fail. These test unguarded extensions, not the guarded
random-domain or line-decoding theorems.


## References

* [Arnon, G., Boneh, D., and Fenzi, G., *Open Problems in List Decoding and Correlated
    Agreement*][ABF26]

Parts of this file were produced with ChatGPT (OpenAI).
-/

@[expose] public section

namespace CodingTheory

open CoreDefinitions ProximityGap LinearCode
open scoped NNReal ENNReal ProbabilityTheory

variable {F : Type} [Field F] [Fintype F]

/-- If `2 |S| > |F| + 1`, the involution `x ↦ -a - x` has a nontrivial pair in `S`.
The intersection contains at least two elements and at most one fixed point. -/
theorem exists_distinct_pair_of_dense (S : Finset F) (h₂ : (2 : F) ≠ 0)
    (hS : Fintype.card F + 1 < 2 * S.card) (a : F) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ y = -a - x := by
  classical
  let f : F → F := fun x => -a - x
  have hf : Function.Involutive f := fun x => sub_sub_cancel _ _
  have hcard : 1 < (S ∩ S.image f).card := by
    have h := Finset.card_union_add_card_inter S (S.image f)
    rw [Finset.card_image_of_injective _ hf.injective] at h
    have := Finset.card_le_univ (S ∪ S.image f)
    omega
  have hp (x : F) (hx : x ∈ S ∩ S.image f) : x ∈ S ∧ f x ∈ S := by
    obtain ⟨hxS, hx'⟩ := Finset.mem_inter.mp hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx'
    exact ⟨hxS, by rwa [hf z]⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
  by_cases hfx : x = f x
  · refine ⟨y, (hp y hy).1, f y, (hp y hy).2, ?_, rfl⟩
    intro hfy
    apply hxy
    apply mul_left_cancel₀ h₂
    unfold f at hfx hfy
    linear_combination hfx - hfy
  · exact ⟨x, (hp x hx).1, f x, (hp x hx).2, hfx, rfl⟩

variable [SampleableType F]

/-- At agreement threshold at most two, the rows `x², x` give MCA error one for the
constant code on a dense domain. Every challenge gives a distinct pair with equal folds,
whereas the second row is not constant on that pair. -/
theorem rs_one_mcaError_eq_one_of_dense (S : Finset F) (h₂ : (2 : F) ≠ 0)
    (hS : Fintype.card F + 1 < 2 * S.card) {δ : ℝ} (hδ : (S.card : ℝ) * (1 - δ) ≤ 2) :
    mcaError (AffineLineGenerator F)
      (ReedSolomon.code (Function.Embedding.subtype (fun x : F => x ∈ S)) 1) δ = 1 := by
  classical
  let domain := Function.Embedding.subtype (fun x : F => x ∈ S)
  let C := ReedSolomon.code domain 1
  let U : Fin 2 → ↥S → F := ![fun x => (x : F) ^ 2, fun x => (x : F)]
  refine le_antisymm (mcaError_le_one _ _ _) ?_
  unfold mcaError
  refine le_iSup_of_le U ?_
  apply le_of_eq
  symm
  apply (SampleableType.prEvent_uniformSample_eq_one_iff _).mpr
  intro a
  obtain ⟨x, hx, y, hy, hxy, he⟩ := exists_distinct_pair_of_dense S h₂ hS a
  let i : ↥S := ⟨x, hx⟩
  let j : ↥S := ⟨y, hy⟩
  have hij : i ≠ j := fun h => hxy (congrArg Subtype.val h)
  let T : Finset ↥S := {i, j}
  refine ⟨T, ?_, ?_, 1, ?_⟩
  · simpa [T, hij, Fintype.card_coe] using hδ
  · rw [mem_projectedCodeSubmod_iff]
    refine ⟨ReedSolomon.constantCode (x ^ 2 + a * x) ↥S, ReedSolomon.constantCode_mem_code, ?_⟩
    funext t
    change (∑ l, AffineLineGenerator F a l • U l t.val) = x ^ 2 + a * x
    have ht : t.val = i ∨ t.val = j := by
      simpa only [T, Finset.mem_insert, Finset.mem_singleton] using t.property
    rcases ht with ht | ht
    · rw [ht]
      simp [AffineLineGenerator, U, i, Fin.sum_univ_two]
    · rw [ht]
      simp [AffineLineGenerator, U, j, Fin.sum_univ_two, he]
      ring
  · intro h
    obtain ⟨c, hc, heq⟩ := (mem_projectedCodeSubmod_iff C T _).mp h
    obtain ⟨p, hp, rfl⟩ := ReedSolomon.mem_code_iff_exists_polynomial_of_ne_zero.mp hc
    rw [Polynomial.eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega),
      ReedSolomon.evalOnPoints_C] at heq
    have hi := congrFun heq ⟨i, by simp [T]⟩
    have hj := congrFun heq ⟨j, by simp [T]⟩
    exact hxy (hi.trans hj.symm)

local instance fivePrimeFact : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

open Classical in
/-- `q = 5, n = 4, k = 1, η = 1/4`: all five domains have error one at `1-k/n-η`.
In particular, even `n < q`, `k > 0` and an interior radius do not yield a positive
probability of any bound strictly below one. -/
theorem rs_random_domain_small_field {ε : ENNReal} (hε : ε < 1) :
    let _ : Nonempty {S : Finset (ZMod 5) // S.card = 4} :=
      nonempty_rs_domains (by norm_num [ZMod.card])
    Pr{let S ← $ᵗ {S : Finset (ZMod 5) // S.card = 4}}[
      mcaError (AffineLineGenerator (ZMod 5))
        (ReedSolomon.code
          (Function.Embedding.subtype (fun x : ZMod 5 => x ∈ (S : Finset (ZMod 5)))) 1)
        (1 - (1 : ℝ) / 4 - 1 / 4) ≤ ε] = 0 := by
  intro inst
  apply (SampleableType.prEvent_uniformSample_eq_zero_iff _).mpr
  intro S
  rw [rs_one_mcaError_eq_one_of_dense S.val (by decide) (by norm_num [ZMod.card, S.property])
    (by norm_num [S.property])]
  exact not_le.mpr hε

/-- On a nonempty domain a zero code is `(1,1,b)`-line-decodable for every `b ≤ |F|`. -/
theorem zero_code_lineDecodable_one {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq F]
    {b : ℕ} (hb : b ≤ Fintype.card F) :
    IsLineDecodable (F := F) ((⊥ : LinearCode ι F) : Set (ι → F)) 1 1 b := by
  classical
  intro f g U hU _
  refine ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, ?_⟩
  have hgood (a : F) : U a = 0 := (Submodule.mem_bot F).mp (hU a)
  have he : Pr{let a ← $ᵗ F}[
      δᵣ(f + a • g, U a) ≤ (1 : ℝ≥0) ∧ U a = 0 + a • (0 : ι → F)] = 1 := by
    apply (SampleableType.prEvent_uniformSample_eq_one_iff _).mpr
    intro a
    exact ⟨by exact_mod_cast Code.relHammingDist_le_one, by simp [hgood]⟩
  rw [he]
  rw [ENNReal.div_le_iff (by positivity) (by finiteness), one_mul]
  exact_mod_cast hb

/-- Each evaluation point gives a different bad challenge on a singleton at radius one. -/
theorem zero_code_mcaError_one_lower {ι : Type} [Fintype ι] (domain : ι ↪ F) :
    (Fintype.card ι : ENNReal) / Fintype.card F ≤
      mcaError (AffineLineGenerator F) (⊥ : LinearCode ι F) 1 := by
  classical
  let U : Fin 2 → ι → F := ![fun i => -domain i, fun _ => 1]
  unfold mcaError
  refine le_iSup_of_le U ?_
  rw [SampleableType.prEvent_uniformSample]
  apply ENNReal.div_le_div_right
  have hsub : Finset.univ.image domain ⊆ Finset.univ.filter (fun a =>
      IsMCA (AffineLineGenerator F) (⊥ : LinearCode ι F) a U 1) := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, {i}, by simp, ?_, 1, ?_⟩
    · rw [mem_projectedCodeSubmod_iff]
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      funext t
      have ht : t.val = i := Finset.mem_singleton.mp t.property
      simp [projectedWord, U, AffineLineGenerator, Fin.sum_univ_two, ht]
    · rw [mem_projectedCodeSubmod_iff]
      rintro ⟨c, hc, he⟩
      have hc0 : c = 0 := (Submodule.mem_bot F).mp hc
      have h := congrFun he ⟨i, Finset.mem_singleton_self _⟩
      simp [projectedWord, U, hc0] at h
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ domain.injective, Finset.card_univ] at h
  exact_mod_cast h

/-- The conclusion of `IsLineDecodable.mcaError_le` fails if `δ < 1` is relaxed to `δ ≤ 1`.
This example has `k = 0`, `a = 1`, `b = n+1 = 3`, and `n < q`. -/
theorem rs_line_endpoint_counterexample (domain : Fin 2 ↪ ZMod 3) :
    IsLineDecodable (F := ZMod 3)
      (ReedSolomon.code domain 0 : Set (Fin 2 → ZMod 3)) 1 1 (Fintype.card (Fin 2) + 1) ∧
    ¬ mcaError (AffineLineGenerator (ZMod 3)) (ReedSolomon.code domain 0) 1 ≤
      (1 : ENNReal) / Fintype.card (ZMod 3) := by
  rw [ReedSolomon.code_zero]
  refine ⟨zero_code_lineDecodable_one (by norm_num [ZMod.card]), not_le.mpr ?_⟩
  refine lt_of_lt_of_le ?_ (zero_code_mcaError_one_lower domain)
  exact ENNReal.div_lt_div_right (by positivity) (by finiteness) (by norm_num)

end CodingTheory
