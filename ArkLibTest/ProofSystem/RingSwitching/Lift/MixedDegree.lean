/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
import ArkLib.ProofSystem.RingSwitching.Lift.MixedDegree
import ArkLib.Commitments.Functional.Hachi.Legacy.RingSwitch.Reduction

/-!
# Mixed quadratic and quartic quotient lifts over the field of order 17

The quadratic row is false but passes at three points. The quartic row holds identically.
Choosing the quadratic quotient after seeing the point lets the two rows pass at 15 points.

Parts of this file were produced with OpenAI Codex.
-/

open ArkLib.Lattices ArkLib.Lattices.Ajtai.InnerOuter ArkLib.Lattices.CyclotomicModulus
open RingSwitching RingSwitching.Lift RingSwitching.Lift.RingRow
open CompPoly Polynomial

namespace ArkLibTest.MixedDegree

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private abbrev F := ZMod 17
private abbrev Φ (k : ℕ) := powTwoCyclotomic (R := F) k

private abbrev single (k : ℕ) (m z y : Rq (Φ k)) : RingRow F where
  S := Rq (Φ k)
  P := cyclotomicPresentation (Φ k)
  laws := isPresentation_cyclotomic (Φ k) (by rw [powTwoCyclotomic_natDegree]; positivity)
  n := 1
  width := 1
  M := fun _ _ ↦ m
  z := fun _ ↦ z
  y := fun _ ↦ y
  i := 0

private def reduced (k : ℕ) (p : CPolynomial F) (h : p.toPoly.natDegree < 2 ^ k) : Rq (Φ k) :=
  ⟨p, (Φ k).reduce_eq_self_of_degree_lt (degree_lt_degree (by
    rw [← CPolynomial.natDegree_toPoly (Φ k).φ, Φ, powTwoCyclotomic_natDegree]
    exact h))⟩

private abbrev small : RingRow F :=
  single 1 (reduced 1 (-(CPolynomial.X + CPolynomial.X)) (by
    rw [CPolynomial.toPoly_neg, CPolynomial.toPoly_add, CPolynomial.X_toPoly, natDegree_neg]
    exact lt_of_le_of_lt (natDegree_add_le _ _) (by simp)))
    (reduced 1 1 (by simp [CPolynomial.toPoly_one]))
    (reduced 1 0 (by simp [CPolynomial.toPoly_zero]))

private def large : RingRow F :=
  single 2 (reduced 2 (CPolynomial.X ^ 3) (by
    rw [CPolynomial.toPoly_pow, CPolynomial.X_toPoly, natDegree_X_pow]
    decide))
    (reduced 2 CPolynomial.X (by simp [CPolynomial.X_toPoly]))
    (reduced 2 (-1) (by simp [CPolynomial.toPoly_neg, CPolynomial.toPoly_one]))

private abbrev rows : Bool → RingRow F
  | false => small
  | true => large

private theorem small_degree : small.degree = 2 := powTwoCyclotomic_natDegree (R := F) 1
private theorem large_degree : large.degree = 4 := powTwoCyclotomic_natDegree (R := F) 2

private theorem row_sum (k : ℕ) (m z : Rq (Φ k)) :
    (cyclotomicPresentation (Φ k)).rowSum (n := 1) (μ := 1) (fun _ _ ↦ m) (fun _ ↦ z) 0 =
      m.val.toPoly * z.val.toPoly := by
  change (∑ _ : Fin 1, m.val.toPoly * z.val.toPoly) = _
  rw [Fin.sum_univ_one]

private theorem passes_iff (a : F) (ρ : Bool → Polynomial F) :
    Passes rows ρ (RingHom.id F) a ↔
      -(a + a) = (a ^ 2 + 1) * (ρ false).eval a ∧
      a ^ 3 * a = -1 + (a ^ 4 + 1) * (ρ true).eval a := by
  simp only [Passes, Presentation.RowPassesAt, Bool.forall_bool]
  delta rows
  delta large
  simp only [small, single]
  simp only [row_sum]
  simp [cyclotomicPresentation, reduced, Φ, powTwoCyclotomic_toPoly, evalAt_apply,
    CPolynomial.toPoly_pow, CPolynomial.X_toPoly, CPolynomial.toPoly_neg,
    CPolynomial.toPoly_add, CPolynomial.toPoly_zero, CPolynomial.toPoly_one]

private noncomputable def fixed : Bool → Polynomial F
  | false => -X
  | true => 1

private theorem bounded (b : Bool) : (fixed b).natDegree < (rows b).degree := by
  cases b <;> simp [fixed, rows, small_degree, large_degree]

private theorem degree_bound (b : Bool) : (rows b).degree ≤ 4 := by
  cases b <;> simp [rows, small_degree, large_degree]

private theorem large_true : large.Holds := by
  unfold Holds
  apply large.P.mulVec_eq_of_rowSum_eq (ρ := 1)
  delta large
  simp only [single]
  simp only [row_sum]
  simp [cyclotomicPresentation, reduced, Φ,
    powTwoCyclotomic_toPoly, CPolynomial.toPoly_neg, CPolynomial.toPoly_one,
    CPolynomial.toPoly_pow, CPolynomial.X_toPoly]
  ring

private theorem large_quotient : large.honestQuotient.natDegree ≤ 2 := by
  have h := large.P.natDegree_quotient_le large.M large.z large.y large.i
  rw [← CPolynomial.natDegree_toPoly] at h
  change large.honestQuotient.natDegree ≤ large.degree - 2 at h
  rw [large_degree] at h
  exact h

example (a : F) : Passes (fun _ : Unit ↦ large) (fun _ ↦ large.honestQuotient)
    (RingHom.id F) a :=
  passes_honestQuotient (fun _ ↦ large_true) _ _

example : large.Holds := by
  let fam : Fin (2 * 4) → F := Fin.castLE (show 2 * 4 ≤ 17 by decide)
  refine holds_of_passes (rows := fun _ : Unit ↦ large) (ρ := fun _ ↦ large.honestQuotient)
    (RingHom.id F).injective (fun _ ↦ ?_) (fun _ ↦ large_degree.le) fam
    (Fin.castLE_injective _) ?_ ()
  · rw [large_degree]
    exact large_quotient.trans_lt (by decide)
  · exact fun _ ↦ passes_honestQuotient (fun _ ↦ large_true) _ _

private theorem small_false : ¬ (rows false).Holds := by
  intro h
  have hall : ∀ j, (rows j).Holds := by
    rintro (_ | _)
    · exact h
    · exact large_true
  have hpass := ((passes_iff 4 _).mp (passes_honestQuotient hall (RingHom.id F) 4)).1
  rw [show (4 : F) ^ 2 + 1 = 0 by decide, zero_mul] at hpass
  exact (by decide : -((4 : F) + 4) ≠ 0) hpass

private def points : Finset F := {0, 1, 16}

private theorem fixed_iff (a : F) : Passes rows fixed (RingHom.id F) a ↔ a ∈ points := by
  rw [passes_iff, fixed, fixed, eval_neg, eval_X, eval_one]
  revert a
  decide

example : ¬ Passes rows fixed (RingHom.id F) 2 := (fixed_iff 2).not.mpr (by decide)

private theorem passing (a : F) (ha : a ∈ points) : Passes rows fixed (RingHom.id F) a :=
  (fixed_iff a).mpr ha

example : points.card = 3 ∧ points.card ≤ 2 * (rows false).degree - 1 :=
  ⟨by decide, card_le_of_not_holds (RingHom.id F).injective (bounded false) passing small_false⟩

example : points.card ≤ 7 :=
  card_le_of_exists_not_holds (RingHom.id F).injective bounded passing
    ⟨false, small_false⟩ degree_bound

open scoped ProbabilityTheory

private instance : SampleableType F := inferInstanceAs (SampleableType (Fin 17))

example : Pr{let a ← $ᵗ F}[Passes rows fixed (RingHom.id F) a] ≤ (7 : ENNReal) / 17 := by
  have h := prEvent_passes_le_of_exists_not_holds (RingHom.id F).injective bounded
    ⟨false, small_false⟩ degree_bound
  rw [ZMod.card] at h
  norm_num at h
  exact h

private def stmt : RlinStatement (Φ 1) 1 1 := ⟨small.M, small.y, 1⟩

private def opening : Ajtai.InnerOuter.LiftedWitness (Φ 1) 1 1 where
  z := small.z
  ρ := fun _ ↦ -CPolynomial.X
  hρ := fun _ ↦ by
    rw [CPolynomial.toPoly_neg, CPolynomial.X_toPoly, natDegree_neg, natDegree_X,
      Φ, powTwoCyclotomic_natDegree]
    decide

private theorem hachi_passes (a : F) (ha : a ∈ points) :
    liftCheckAt (Φ 1) 1 (RingHom.id F) stmt a opening := by
  refine ⟨fun i ↦ ?_, le_rfl⟩
  rw [Subsingleton.elim i 0]
  change _ = _ + _ * evalAt _ _ (-CPolynomial.X : CPolynomial F).toPoly
  rw [CPolynomial.toPoly_neg, CPolynomial.X_toPoly]
  exact passing a ha false

example : ¬ liftCheckAt (Φ 1) 2 (RingHom.id F) stmt 0 opening :=
  fun h ↦ (by decide : ¬ 2 ≤ 1) h.2

example : points.card ≤ 3 := by
  let := isPresentation_cyclotomic (Φ 1) (by rw [Φ, powTwoCyclotomic_natDegree]; decide)
  have hne : stmt.M *ᵥ opening.z ≠ stmt.yvec := fun h ↦ small_false (congrFun h 0)
  have h := card_checkAt_le_of_mulVec_ne (RingHom.id F).injective
    (cyclotomicPresentation_modulus_natDegree (Φ 1)) hachi_passes hne
  rw [Φ, powTwoCyclotomic_natDegree] at h
  exact h

private noncomputable def adaptive (a : F) : Bool → Polynomial F
  | false => C (-(a + a) / (a ^ 2 + 1))
  | true => 1

private def adaptivePoints : Finset F := Finset.univ \ {4, 13}

example (a : F) (b : Bool) : (adaptive a b).natDegree < (rows b).degree := by
  cases b <;> simp [adaptive, rows, small_degree, large_degree]

example : adaptivePoints.card = 15 ∧
    ∀ a, Passes rows (adaptive a) (RingHom.id F) a ↔ a ∈ adaptivePoints := by
  constructor
  · decide
  intro a
  rw [passes_iff, adaptive, adaptive, eval_C, eval_one]
  have hmem : ∀ x : F, x ∈ adaptivePoints ↔ x ^ 2 + 1 ≠ 0 := by decide
  rw [hmem]
  by_cases ha : a ^ 2 + 1 = 0
  · have hn : ∀ x : F, x ^ 2 + 1 = 0 → -(x + x) ≠ 0 := by decide
    rw [ha, zero_mul]
    exact iff_of_false (fun h ↦ hn a ha h.1) (fun h ↦ h rfl)
  · rw [mul_div_cancel₀ _ ha]
    exact iff_of_true ⟨rfl, by ring⟩ ha

end ArkLibTest.MixedDegree
