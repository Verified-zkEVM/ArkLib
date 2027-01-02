/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Data.CodingTheory.ReedSolomon.Lift
public import ArkLib.ProofSystem.Binius.BinaryBasefold.LiftedMultiOpening.Encoding
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Scheduled.Soundness

/-!
# Additive-subspace virtual lifting and multi-oracle witness extraction

This module instantiates the domain-agnostic Reed–Solomon lifting theorems of
`ArkLib.Data.CodingTheory.ReedSolomon.Lift` at the Binary Basefold additive-subspace codes
`Binius.BinaryBasefold.code`, and lifts them to multi-oracle witness extraction for
`Binius.BinaryBasefold.LiftedMultiOpening`:

1. **Subspace projection (`sDomainLiftProj`):** maps `S⁽⁰⁾ → S⁽Δ⁾` via `iteratedQuotient β Δ`,
   with constant fiber cardinality `2 ^ Δ` and fiber-transitive additive-shift symmetries
   `x ↦ x + a` (`a ∈ U_Δ`) preserving `BinaryBasefold.code 0`.
2. **Codeword projection (`exists_localCodeword_of_close_lifted`):** instantiates
   `ReedSolomon.exists_eq_comp_of_symmetry_close`, `ReedSolomon.hammingDist_comp_of_fiber_card`,
   and `ReedSolomon.uniqueDecoding_transfer_of_fiber_card` to prove that any `code 0` codeword
   within unique-decoding radius of a lifted word `u ∘ sDomainLiftProj` is itself the lift of a
   `code Δ` codeword within unique-decoding radius of `u` on `S⁽Δ⁾`.
3. **Multi-oracle proximity (`CloseToMultiOracle`):** ties unique-decoding closeness of the
   virtual interleaved oracle (and its 2-lane `(message, mask)` pair in masked mode) to:
   * uniqueness of the extracted `LiftedWitness` (`closeToMultiOracle_unique`),
   * per-oracle unique-decoding closeness on each oracle's own smaller domain `S⁽Δᵢ⁾`
     (`closeToLocalOracle_of_closeToMultiOracle`), and
   * full witness extraction from `CloseToInterleaved` in both unmasked and masked modes.

## Main definitions

* `Binius.BinaryBasefold.LiftedMultiOpening.sDomainLiftProj`: additive-subspace projection
  `S⁽⁰⁾ → S⁽Δ⁾`.
* `Binius.BinaryBasefold.LiftedMultiOpening.pairedSchedule`,
  `Binius.BinaryBasefold.LiftedMultiOpening.virtualMaskedPairWord`,
  `Binius.BinaryBasefold.LiftedMultiOpening.pairedWitnessInput`: 2-lane `(message, mask)` pairing
  reducing the optional 1-bit mask fold to `BinaryBasefold.Scheduled.foldLaneStep`.
* `Binius.BinaryBasefold.LiftedMultiOpening.CloseToMultiOracle`: multi-oracle unique-decoding
  proximity predicate for `LiftedMultiOpening`.

## Main statements

* `Binius.BinaryBasefold.LiftedMultiOpening.exists_localCodeword_of_close_lifted`: unique-decoding
  projection from `BinaryBasefold.code 0` to `BinaryBasefold.code Δ`.
* `Binius.BinaryBasefold.LiftedMultiOpening.closeToMultiOracle_unique`: `CloseToMultiOracle`
  uniquely determines `w : LiftedWitness L cfg`.
* `Binius.BinaryBasefold.LiftedMultiOpening.closeToLocalOracle_of_closeToMultiOracle`: every
  individual committed oracle is within unique-decoding radius on its own smaller domain `S⁽Δᵢ⁾`.
* `Binius.BinaryBasefold.LiftedMultiOpening.exists_witness_of_closeToInterleaved_unmasked`,
  `Binius.BinaryBasefold.LiftedMultiOpening.exists_witness_of_closeToInterleaved_masked`: witness
  extraction feeding `LiftedMultiOpening.Soundness`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Section 4.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.BinaryBasefold.LiftedMultiOpening

open AdditiveNTT Code Finset Polynomial ReedSolomon
open Binius.BinaryBasefold Binius.BinaryBasefold.Scheduled
open Sumcheck (Input)

noncomputable section

variable {L : Type} [Field L] [Fintype L] [DecidableEq L]
variable (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q] [hF₂ : Fact (Fintype.card 𝔽q = 2)] [Algebra 𝔽q L]
variable {d : ℕ} [NeZero d] (β' : Fin d → L) [Fact (LinearIndependent 𝔽q β')]
variable [Fact (β' 0 = 1)]

omit [Fintype 𝔽q] hF₂ in
local instance instFactPrimeRingCharLift [Finite 𝔽q] : Fact (Nat.Prime (ringChar 𝔽q)) :=
  ⟨CharP.prime_ringChar 𝔽q⟩

/-! ### Additive-subspace projection `S⁽⁰⁾ → S⁽Δ⁾` and `ReedSolomon.Lift` instantiation -/

section SubspaceLift

variable {ℓ R : ℕ} [NeZero ℓ] [NeZero R] (hrate : ℓ + R < d)
variable (β : ℕ → L) (hbasis : ∀ j : Fin d, β j = β' j)

omit [Fintype L] [DecidableEq L] in
private theorem charP_two_of_card_two (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q]
    [hF₂ : Fact (Fintype.card 𝔽q = 2)] [Algebra 𝔽q L] : CharP L 2 :=
  (Algebra.charP_iff 𝔽q L 2).mp (charP_of_card_eq_prime hF₂.out)

omit [Fintype L] [DecidableEq L] in
private theorem iteratedQuotient_add (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q]
    [Fact (Fintype.card 𝔽q = 2)] [Algebra 𝔽q L] (β : ℕ → L) (Δ : ℕ) (x y : L) :
    iteratedQuotient β Δ (x + y) = iteratedQuotient β Δ x + iteratedQuotient β Δ y := by
  have : CharP L 2 := charP_two_of_card_two 𝔽q
  induction Δ with
  | zero => rfl
  | succ Δ ih =>
    simp only [iteratedQuotient, iteratedQuotientFrom, Nat.zero_add] at ih ⊢
    rw [ih, quotientMap_add]

omit [Fintype L] [DecidableEq L] in
private theorem iteratedQuotient_sub (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q]
    [Fact (Fintype.card 𝔽q = 2)] [Algebra 𝔽q L] (β : ℕ → L) (Δ : ℕ) (x y : L) :
    iteratedQuotient β Δ (x - y) = iteratedQuotient β Δ x - iteratedQuotient β Δ y := by
  have : CharP L 2 := charP_two_of_card_two 𝔽q
  rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, iteratedQuotient_add 𝔽q β Δ x y]

/-- Canonical coordinate equivalence `(Fin (ℓ + R) → Fin 2) ≃ sDomain 𝔽q β' hrate 0`. -/
def sDomainZeroEquiv : (Fin (ℓ + R) → Fin 2) ≃ sDomain 𝔽q β' hrate 0 :=
  Equiv.ofBijective (sDomainPoint 𝔽q hbasis hrate 0)
    (sDomainPoint_zero_bijective 𝔽q hbasis hrate (by have := NeZero.pos R; omega))

omit [Fact (β' 0 = 1)] [NeZero ℓ] in
private theorem sDomainZeroEquiv_symm_sDomainPoint (v : Fin (ℓ + R) → Fin 2) :
    (sDomainZeroEquiv 𝔽q β' hrate β hbasis).symm (sDomainPoint 𝔽q hbasis hrate 0 v) = v :=
  (sDomainZeroEquiv 𝔽q β' hrate β hbasis).symm_apply_apply v

/-- Additive-subspace projection `S⁽⁰⁾ → S⁽Δ⁾` dropping the lowest `Δ` domain coordinates. -/
def sDomainLiftProj (Δ : ℕ) (hΔ : Δ ≤ ℓ) (x : sDomain 𝔽q β' hrate 0) :
    sDomain 𝔽q β' hrate ⟨Δ, by omega⟩ :=
  sDomainPoint 𝔽q hbasis hrate ⟨Δ, by omega⟩ ((sDomainZeroEquiv 𝔽q β' hrate β hbasis).symm x)

omit [Fact (β' 0 = 1)] [NeZero ℓ] in
/-- On `sDomain 0`, `sDomainLiftProj` evaluates `iteratedQuotient β Δ`. -/
theorem coe_sDomainLiftProj (Δ : ℕ) (hΔ : Δ ≤ ℓ) (x : sDomain 𝔽q β' hrate 0) :
    (sDomainLiftProj 𝔽q β' hrate β hbasis Δ hΔ x : L) = iteratedQuotient β Δ x.val := by
  have : CharP L 2 := charP_two_of_card_two 𝔽q
  set v := (sDomainZeroEquiv 𝔽q β' hrate β hbasis).symm x
  have hv : x = sDomainPoint 𝔽q hbasis hrate 0 v :=
    ((sDomainZeroEquiv 𝔽q β' hrate β hbasis).apply_symm_apply x).symm
  rw [sDomainLiftProj, coe_sDomainPoint, hv, sDomainZeroEquiv_symm_sDomainPoint, coe_sDomainPoint,
    Fin.val_zero, iteratedQuotient_domainPoint]
  intro j hj
  exact subspaceVanishing_self_ne_zero 𝔽q hbasis (by omega)

omit [Fact (β' 0 = 1)] [NeZero ℓ] in
/-- `sDomainLiftProj` is surjective onto `S⁽Δ⁾`. -/
theorem sDomainLiftProj_surjective (Δ : ℕ) (hΔ : Δ ≤ ℓ) :
    Function.Surjective (sDomainLiftProj 𝔽q β' hrate β hbasis Δ hΔ) := by
  intro y
  have hlt : Δ < ℓ + R := by have := NeZero.pos R; omega
  obtain ⟨u, hu⟩ := (sDomainPoint_prependZeros_bijective 𝔽q hbasis hrate (i := ⟨Δ, by omega⟩)
    hlt).surjective y
  refine ⟨sDomainPoint 𝔽q hbasis hrate 0 (prependZeros Δ u), ?_⟩
  unfold sDomainLiftProj
  have hsym : (sDomainZeroEquiv 𝔽q β' hrate β hbasis).symm
      (sDomainPoint 𝔽q hbasis hrate 0 (prependZeros Δ u)) = prependZeros Δ u :=
    (sDomainZeroEquiv 𝔽q β' hrate β hbasis).symm_apply_apply _
  rw [hsym]
  exact hu

omit [Fact (β' 0 = 1)] [NeZero ℓ] in
/-- Every fiber of `sDomainLiftProj Δ` has cardinality `2 ^ Δ`. -/
theorem sDomainLiftProj_fiber_card (Δ : ℕ) (hΔ : Δ ≤ ℓ)
    (y : sDomain 𝔽q β' hrate ⟨Δ, by omega⟩) :
    (Finset.univ.filter fun x : sDomain 𝔽q β' hrate 0 =>
      sDomainLiftProj 𝔽q β' hrate β hbasis Δ hΔ x = y).card = 2 ^ Δ := by
  have hlt : Δ < ℓ + R := by have := NeZero.pos R; omega
  obtain ⟨u, hu⟩ := (sDomainPoint_prependZeros_bijective 𝔽q hbasis hrate (i := ⟨Δ, by omega⟩)
    hlt).surjective y
  let merge : (Fin Δ → Fin 2) → (Fin (ℓ + R) → Fin 2) := fun lo k =>
    if hk : k.val < Δ then lo ⟨k.val, hk⟩
    else u ⟨k.val - Δ, by change k.val - Δ < ℓ + R - Δ; have := k.isLt; omega⟩
  have hbij :
      (Finset.univ.filter fun x : sDomain 𝔽q β' hrate 0 =>
        sDomainLiftProj 𝔽q β' hrate β hbasis Δ hΔ x = y).card =
      (Finset.univ : Finset (Fin Δ → Fin 2)).card := by
    refine (Finset.card_bij (fun lo _ => sDomainPoint 𝔽q hbasis hrate 0 (merge lo))
      ?_ ?_ ?_).symm
    · intro lo _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      unfold sDomainLiftProj
      rw [sDomainZeroEquiv_symm_sDomainPoint, ← hu]
      rw [sDomainPoint_eq_iff 𝔽q hbasis hrate hlt]
      intro k hk
      have hk' : Δ ≤ k.val := hk
      simp only [merge, show ¬ (k.val < Δ) by omega, ↓reduceDIte, prependZeros, hk']
    · intro lo₁ _ lo₂ _ heq
      have hv := (sDomainZeroEquiv 𝔽q β' hrate β hbasis).injective heq
      funext j
      have hval := congrFun hv ⟨j.val, by omega⟩
      simpa only [merge, j.isLt, ↓reduceDIte] using hval
    · intro x hx
      have hpx : sDomainLiftProj 𝔽q β' hrate β hbasis Δ hΔ x = y := (Finset.mem_filter.mp hx).2
      let v := (sDomainZeroEquiv 𝔽q β' hrate β hbasis).symm x
      refine ⟨fun j => v ⟨j.val, by omega⟩, Finset.mem_univ _, ?_⟩
      have hagree := (sDomainPoint_eq_iff 𝔽q hbasis hrate hlt).mp (hpx.trans hu.symm)
      have hv_eq : merge (fun j => v ⟨j.val, by omega⟩) = v := by
        funext k
        by_cases hk : k.val < Δ
        · simp only [merge, hk, ↓reduceDIte]
        · simp only [merge, hk, ↓reduceDIte]
          have hge : Δ ≤ k.val := by omega
          have := hagree k hge
          simpa only [prependZeros, hge, ↓reduceDIte] using this.symm
      rw [hv_eq]
      exact (sDomainZeroEquiv 𝔽q β' hrate β hbasis).apply_symm_apply x
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

omit [Fact (β' 0 = 1)] [NeZero ℓ] in
/-- Folding a function `vLocal ∘ sDomainLiftProj` at zero challenges for `Δ` steps returns
`vLocal`. -/
private theorem iteratedFold_zero_comp_sDomainLiftProj (Δ : ℕ) (hΔ : Δ ≤ ℓ)
    (vLocal : sDomain 𝔽q β' hrate ⟨Δ, by omega⟩ → L) (y : sDomain 𝔽q β' hrate ⟨Δ, by omega⟩) :
    iteratedFold 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 Δ (destIdx := ⟨Δ, by omega⟩)
      (by simp) hΔ (vLocal ∘ sDomainLiftProj 𝔽q β' hrate β hbasis Δ hΔ) (fun _ => 0) y =
      vLocal y := by
  have hlt : Δ < ℓ + R := by have := NeZero.pos R; omega
  obtain ⟨u, rfl⟩ := (sDomainPoint_prependZeros_bijective 𝔽q hbasis hrate (i := ⟨Δ, by omega⟩)
    hlt).surjective y
  let v : Fin (ℓ + R) → Fin 2 := prependZeros Δ u
  rw [← iteratedFoldFiber_sDomainPoint 𝔽q hbasis hrate v Δ 0 ⟨Δ, by omega⟩
    (by simp) hΔ (vLocal ∘ sDomainLiftProj 𝔽q β' hrate β hbasis Δ hΔ) (fun _ => 0)]
  have hconst_fiber : ∀ idx : Fin (2 ^ Δ),
      (vLocal ∘ sDomainLiftProj 𝔽q β' hrate β hbasis Δ hΔ)
        (sDomainPoint 𝔽q hbasis hrate 0 (setBlock v 0 Δ idx)) =
      vLocal (sDomainPoint 𝔽q hbasis hrate ⟨Δ, by omega⟩ v) := by
    intro idx
    simp only [Function.comp_apply, sDomainLiftProj, sDomainZeroEquiv_symm_sDomainPoint]
    congr 1
    rw [sDomainPoint_eq_iff 𝔽q hbasis hrate hlt]
    intro k hk
    have hk' : Δ ≤ k.val := hk
    simp only [setBlock, show ¬ (0 ≤ k.val ∧ k.val < 0 + Δ) by omega, ↓reduceIte]
  have hfold_const : ∀ (i m : ℕ) (him : i + m ≤ ℓ) (c : L),
      iteratedFoldFiber β v i (fun _ : Fin m => (0 : L)) (fun _ => c) = c := by
    intro i m
    induction m generalizing i with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro him c
      simp only [iteratedFoldFiber]
      have hsub : ∀ u : Fin (2 ^ m),
          fiberPoint β v i (m + 1) ⟨2 * u.val + 1, by have := u.isLt; rw [Nat.pow_succ]; omega⟩ -
            fiberPoint β v i (m + 1) ⟨2 * u.val, by have := u.isLt; rw [Nat.pow_succ]; omega⟩ = 1 :=
        fun u => fiberPoint_two_mul_add_one_sub β (by omega)
          (subspaceVanishing_self_ne_zero 𝔽q hbasis (by omega)) v u _ _
      have hpair : ∀ u : Fin (2 ^ m),
          foldFiber (0 : L)
            (fiberPoint β v i (m + 1) ⟨2 * u.val, by have := u.isLt; rw [Nat.pow_succ]; omega⟩)
            (fiberPoint β v i (m + 1) ⟨2 * u.val + 1, by have := u.isLt; rw [Nat.pow_succ]; omega⟩)
            c c = c := fun u => by
        unfold foldFiber
        have hs := hsub u
        linear_combination c * hs
      simp_rw [hpair]
      exact ih (i + 1) (by omega) c
  rw [Fin.val_zero]
  have hrew : (fun idx : Fin (2 ^ Δ) =>
      (vLocal ∘ sDomainLiftProj 𝔽q β' hrate β hbasis Δ hΔ)
        (sDomainPoint 𝔽q hbasis hrate 0 (setBlock v 0 Δ idx))) =
      fun _ => vLocal (sDomainPoint 𝔽q hbasis hrate ⟨Δ, by omega⟩ v) :=
    funext hconst_fiber
  rw [hrew]
  exact hfold_const 0 Δ (by omega) _

omit [NeZero ℓ] in
/-- **Generic additive-subspace unique-decoding projection**: instantiating
`ReedSolomon.exists_eq_comp_of_symmetry_close`, `ReedSolomon.hammingDist_comp_of_fiber_card`, and
`ReedSolomon.uniqueDecoding_transfer_of_fiber_card` at `BinaryBasefold.code`, any level-`0`
codeword `v` within unique-decoding radius of a lifted word `u ∘ sDomainLiftProj Δ` is the lift
of a level-`Δ` codeword `vLocal ∈ code Δ` within unique-decoding radius of `u` on `S⁽Δ⁾`. -/
theorem exists_localCodeword_of_close_lifted (Δ : ℕ) (hΔ : Δ ≤ ℓ)
    (u : sDomain 𝔽q β' hrate ⟨Δ, by omega⟩ → L)
    (v : sDomain 𝔽q β' hrate 0 → L)
    (hv : v ∈ code 𝔽q β' (h_ℓ_add_R_rate := hrate) 0)
    (hnear : 2 * hammingDist (u ∘ sDomainLiftProj 𝔽q β' hrate β hbasis Δ hΔ) v <
      codeDistance 𝔽q β' (h_ℓ_add_R_rate := hrate) 0) :
    ∃ vLocal : sDomain 𝔽q β' hrate ⟨Δ, by omega⟩ → L,
      vLocal ∈ code 𝔽q β' (h_ℓ_add_R_rate := hrate) ⟨Δ, by omega⟩ ∧
      v = vLocal ∘ sDomainLiftProj 𝔽q β' hrate β hbasis Δ hΔ ∧
      2 * hammingDist u vLocal < codeDistance 𝔽q β' (h_ℓ_add_R_rate := hrate) ⟨Δ, by omega⟩ := by
  have : CharP L 2 := charP_two_of_card_two 𝔽q
  let wide : sDomain 𝔽q β' hrate 0 ↪ L := ⟨fun x => x.val, fun _ _ h => Subtype.ext h⟩
  have hv_rs : v ∈ ReedSolomon.code wide (2 ^ ℓ) := hv
  have hsym : ∀ x₁ x₂ : sDomain 𝔽q β' hrate 0,
      sDomainLiftProj 𝔽q β' hrate β hbasis Δ hΔ x₁ =
        sDomainLiftProj 𝔽q β' hrate β hbasis Δ hΔ x₂ →
      ∃ σ : sDomain 𝔽q β' hrate 0 ≃ sDomain 𝔽q β' hrate 0,
        σ x₁ = x₂ ∧
        (∀ x, sDomainLiftProj 𝔽q β' hrate β hbasis Δ hΔ (σ x) =
          sDomainLiftProj 𝔽q β' hrate β hbasis Δ hΔ x) ∧
        v ∘ σ ∈ ReedSolomon.code wide (2 ^ ℓ) := by
    intro x₁ x₂ hπ
    let a : sDomain 𝔽q β' hrate 0 := x₂ - x₁
    refine ⟨Equiv.addRight a, by simp [a], fun x => ?_, ?_⟩
    · apply Subtype.ext
      rw [coe_sDomainLiftProj, coe_sDomainLiftProj]
      change iteratedQuotient β Δ (x.val + (x₂.val - x₁.val)) = iteratedQuotient β Δ x.val
      rw [iteratedQuotient_add 𝔽q β Δ, iteratedQuotient_sub 𝔽q β Δ,
        ← coe_sDomainLiftProj 𝔽q β' hrate β hbasis Δ hΔ x₂,
        ← coe_sDomainLiftProj 𝔽q β' hrate β hbasis Δ hΔ x₁, hπ, sub_self, add_zero]
    · obtain ⟨p, hp_deg, hp_eval⟩ := ReedSolomon.mem_code_iff_eval.mp hv_rs
      let shift : L[X] := Polynomial.X + Polynomial.C a.val
      refine ReedSolomon.mem_code_iff_eval.mpr ⟨p.comp shift, ?_, fun x => ?_⟩
      · by_cases hp0 : p = 0
        · simp only [hp0, Polynomial.zero_comp, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe _
        · by_cases hpc0 : p.comp shift = 0
          · simp only [hpc0, Polynomial.degree_zero]
            exact WithBot.bot_lt_coe _
          · rw [Polynomial.degree_eq_natDegree hp0] at hp_deg
            rw [Polynomial.degree_eq_natDegree hpc0]
            norm_cast at hp_deg ⊢
            calc
              (p.comp shift).natDegree ≤ p.natDegree * shift.natDegree :=
                Polynomial.natDegree_comp_le
              _ ≤ p.natDegree * 1 := Nat.mul_le_mul_left _ (by simp [shift])
              _ < 2 ^ ℓ := by omega
      · rw [Polynomial.eval_comp]
        have hsh : shift.eval (wide x) = wide (x + a) := by
          simp only [shift, wide, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
          rfl
        rw [hsh, Function.comp_apply]
        exact hp_eval (x + a)
  obtain ⟨vLocal, hvEq⟩ := ReedSolomon.exists_eq_comp_of_symmetry_close wide (2 ^ ℓ)
    (sDomainLiftProj 𝔽q β' hrate β hbasis Δ hΔ)
    (sDomainLiftProj_surjective 𝔽q β' hrate β hbasis Δ hΔ) u v hv_rs hsym hnear
  have hvLocal_mem : vLocal ∈ code 𝔽q β' (h_ℓ_add_R_rate := hrate) _ := by
    have hfold := iteratedFold_mem_code 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 Δ
      (destIdx := ⟨Δ, by omega⟩) (by simp) hΔ ⟨v, hv⟩ (fun _ => 0)
    have heq : vLocal = iteratedFold 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 Δ
        (destIdx := ⟨Δ, by omega⟩) (by simp) hΔ v (fun _ => 0) := by
      funext y
      rw [hvEq, iteratedFold_zero_comp_sDomainLiftProj 𝔽q β' hrate β hbasis Δ hΔ vLocal y]
    rwa [heq]
  have hdist_scale : hammingDist (u ∘ sDomainLiftProj 𝔽q β' hrate β hbasis Δ hΔ) v =
      2 ^ Δ * hammingDist u vLocal := by
    rw [hvEq]
    exact ReedSolomon.hammingDist_comp_of_fiber_card (sDomainLiftProj 𝔽q β' hrate β hbasis Δ hΔ)
      (2 ^ Δ) (sDomainLiftProj_fiber_card 𝔽q β' hrate β hbasis Δ hΔ) u vLocal
  have hnear_local : 2 * hammingDist u vLocal <
      codeDistance 𝔽q β' (h_ℓ_add_R_rate := hrate) ⟨Δ, by omega⟩ := by
    rw [codeDistance_eq 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 (Nat.zero_le _),
      Fin.val_zero, Nat.sub_zero, Nat.sub_zero, hdist_scale] at hnear
    rw [codeDistance_eq 𝔽q β' (h_ℓ_add_R_rate := hrate) ⟨Δ, by omega⟩ hΔ]
    have hcard : 2 ^ (ℓ + R) = 2 ^ Δ * 2 ^ (ℓ + R - Δ) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hdeg : 2 ^ ℓ = 2 ^ Δ * 2 ^ (ℓ - Δ) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hΔ]
    rw [hdeg] at hnear
    exact ReedSolomon.uniqueDecoding_transfer_of_fiber_card (Nat.two_pow_pos Δ) hcard hnear
  exact ⟨vLocal, hvLocal_mem, hvEq, hnear_local⟩

/-- Every level-`Δ` codeword in `code Δ` is uniquely the level-`Δ` novel-basis evaluation of a
local coefficient table `Fin (2 ^ (ℓ - Δ)) → L`. -/
theorem exists_unique_localCoeffs_of_mem_code (hbasis : ∀ j : Fin d, β j = β' j)
    (Δ : ℕ) (hΔ : Δ ≤ ℓ)
    {vLocal : sDomain 𝔽q β' hrate ⟨Δ, by omega⟩ → L}
    (hv : vLocal ∈ code 𝔽q β' (h_ℓ_add_R_rate := hrate) ⟨Δ, by omega⟩) :
    ∃! a : Fin (2 ^ (ℓ - Δ)) → L,
      ∀ y : sDomain 𝔽q β' hrate ⟨Δ, by omega⟩,
        vLocal y = novelEval β Δ (ℓ - Δ) (fun j => if h : j < 2 ^ (ℓ - Δ) then a ⟨j, h⟩ else 0)
          y.val := by
  classical
  let padA : (Fin (2 ^ (ℓ - Δ)) → L) → ℕ → L :=
    fun a j => if h : j < 2 ^ (ℓ - Δ) then a ⟨j, h⟩ else 0
  let evalMap : (Fin (2 ^ (ℓ - Δ)) → L) →ₗ[L] (sDomain 𝔽q β' hrate ⟨Δ, by omega⟩ → L) :=
    { toFun := fun a y => novelEval β Δ (ℓ - Δ) (padA a) y.val
      map_add' := fun a b => by
        funext y
        change novelEval β Δ (ℓ - Δ) (padA (a + b)) y.val =
          novelEval β Δ (ℓ - Δ) (padA a) y.val + novelEval β Δ (ℓ - Δ) (padA b) y.val
        have h := novelEval_linear β Δ (ℓ - Δ) 1 1 (padA a) (padA b) y.val
        simp only [one_mul] at h
        rw [← h]
        congr 1; funext j; dsimp only [padA]; split_ifs <;> simp
      map_smul' := fun c a => by
        funext y
        change novelEval β Δ (ℓ - Δ) (padA (c • a)) y.val =
          c * novelEval β Δ (ℓ - Δ) (padA a) y.val
        have h := novelEval_linear β Δ (ℓ - Δ) c 0 (padA a) (fun _ => 0) y.val
        simp only [zero_mul, add_zero] at h
        rw [← h]
        congr 1; funext j; dsimp only [padA]; split_ifs <;> simp }
  let mkStride (a : Fin (2 ^ (ℓ - Δ)) → L) : Input L 1 ℓ :=
    ⟨CPoly.CMvPolynomial.MLE fun b =>
      let j := (finFunctionFinEquiv b).val
      if j % 2 ^ Δ = 0 then padA a (j / 2 ^ Δ) else 0, CPoly.CMvPolynomial.degreeOf_MLE_le _⟩
  have hlag_stride : ∀ (a : Fin (2 ^ (ℓ - Δ)) → L) (j : ℕ) (hj : j < 2 ^ ℓ),
      lagrangeCoeffs (mkStride a) j =
        if j % 2 ^ Δ = 0 then padA a (j / 2 ^ Δ) else 0 := by
    intro a j hj
    rw [lagrangeCoeffs_eq_eval_bitsOfIndex (ω := ⟨j, hj⟩)]
    dsimp only [mkStride]
    rw [CPoly.CMvPolynomial.fromCMvPolynomial_MLE]
    have hbits : bitsOfIndex (L := L) ⟨j, hj⟩ =
        (fun i => ((bitsFin2 (⟨j, hj⟩ : Fin (2 ^ ℓ)) i : Fin 2) : L)) := by
      funext i; simp only [bitsOfIndex, bitsFin2]; cases j.testBit i <;> simp
    rw [hbits, MvPolynomial.MLE_eval_zeroOne, bitsFin2_eq_finFunctionFinEquiv_symm,
      Equiv.apply_symm_apply]
  have hcongr_eval : ∀ (i m : ℕ) (f g : ℕ → L) (z : L),
      (∀ j < 2 ^ m, f j = g j) → novelEval β i m f z = novelEval β i m g z := by
    intro i m
    induction m generalizing i with
    | zero => intro f g z h; exact h 0 (by simp)
    | succ m ih =>
      intro f g z h; simp only [novelEval]
      rw [ih (i + 1) _ _ _ (fun j hj => h (2 * j) (by rw [Nat.pow_succ]; omega)),
        ih (i + 1) _ _ _ (fun j hj => h (2 * j + 1) (by rw [Nat.pow_succ]; omega))]
  have hstr : ∀ (a : Fin (2 ^ (ℓ - Δ)) → L) (y : sDomain 𝔽q β' hrate 0),
      encode β (mkStride a) y.val =
        evalMap a (sDomainLiftProj 𝔽q β' hrate β hbasis Δ hΔ y) := by
    intro a y
    dsimp only [evalMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [coe_sDomainLiftProj 𝔽q β' hrate β hbasis Δ hΔ y]
    unfold encode
    rw [hcongr_eval 0 ℓ _ _ y.val (hlag_stride a), novelEval_stride β Δ ℓ hΔ (padA a) y.val]
  have hmem_range : ∀ a, evalMap a ∈ code 𝔽q β' (h_ℓ_add_R_rate := hrate) _ := by
    intro a
    have henc_mem : (fun y : sDomain 𝔽q β' hrate 0 => encode β (mkStride a) y.val) ∈
        code 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 := by
      rw [encode_eq_polyToOracleFunc 𝔽q hbasis hrate]
      exact (polynomialCodeword 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 _).property
    have hfold := iteratedFold_mem_code 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 Δ
      (destIdx := ⟨Δ, by omega⟩) (by simp) hΔ ⟨_, henc_mem⟩ (fun _ => 0)
    have heq : evalMap a = iteratedFold 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 Δ
        (destIdx := ⟨Δ, by omega⟩) (by simp) hΔ
        (fun y : sDomain 𝔽q β' hrate 0 => encode β (mkStride a) y.val) (fun _ => 0) := by
      funext y
      have hfun : (fun x : sDomain 𝔽q β' hrate 0 => encode β (mkStride a) x.val) =
          evalMap a ∘ sDomainLiftProj 𝔽q β' hrate β hbasis Δ hΔ := funext (hstr a)
      rw [hfun, iteratedFold_zero_comp_sDomainLiftProj 𝔽q β' hrate β hbasis Δ hΔ (evalMap a) y]
    rwa [heq]
  let evalSub : (Fin (2 ^ (ℓ - Δ)) → L) →ₗ[L] code 𝔽q β' (h_ℓ_add_R_rate := hrate) ⟨Δ, by omega⟩ :=
    evalMap.codRestrict _ hmem_range
  have hinj : Function.Injective evalSub := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha' : ∀ y : sDomain 𝔽q β' hrate ⟨Δ, by omega⟩, evalMap a y = 0 := fun y =>
      congrFun (congrArg Subtype.val ha) y
    have hzero : ∀ x : sDomain 𝔽q β' hrate 0,
        encode β (mkStride a) x.val = encode β (mkStride 0) x.val := by
      intro x
      rw [hstr a x, hstr 0 x, ha', map_zero]
      rfl
    have heq_input : mkStride a = mkStride 0 := by
      have hpoly : ∀ y : sDomain 𝔽q β' hrate 0,
          encode β (mkStride a) y.val = encode β (mkStride 0) y.val := hzero
      have hs : ∃ s0 : FoldSchedule, s0.logDimension = ℓ ∧ s0.logInvRate = R :=
        ⟨{ logBatchSize := 0, widths := [], logTerm := ℓ, logInvRate := R, queryCount := 0 },
          by simp [FoldSchedule.logDimension, FoldSchedule.numBlocks, FoldSchedule.prefixWidth],
          rfl⟩
      obtain ⟨s0, hs_dim, hs_R⟩ := hs
      have huniq_aux : ∀ (m R' : ℕ) [NeZero m] [NeZero R'] (hm : m = ℓ) (hR' : R' = R)
          (s : FoldSchedule) (hsd : s.logDimension = m) (hsr : s.logInvRate = R')
          (hr : s.logDimension + s.logInvRate < d) (t₁ t₂ : Input L 1 s.logDimension),
          (∀ y : sDomain 𝔽q β' hr 0, encode β t₁ y.val = encode β t₂ y.val) → t₁ = t₂ := by
        intro m R' _ _ _ _ s hsd hsr hr t₁ t₂ heq
        have : NeZero s.logDimension := hsd ▸ ‹NeZero m›
        have : NeZero s.logInvRate := hsr ▸ ‹NeZero R'›
        exact (exists_unique_input_of_mem_code 𝔽q β' s hr β hbasis (by
          rw [encode_eq_polyToOracleFunc 𝔽q hbasis hr]
          exact (polynomialCodeword 𝔽q β' (h_ℓ_add_R_rate := hr) 0 _).property)).unique
          (fun y => (heq y).symm) (fun _ => rfl)
      have hcast_eq : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (hr₁ : n₁ + R < d) (hr₂ : n₂ + R < d)
          (t₁ t₂ : Input L 1 n₁),
          (∀ y : sDomain 𝔽q β' hr₁ 0, encode β t₁ y.val = encode β t₂ y.val) →
          (∀ y : sDomain 𝔽q β' hr₂ 0,
            encode β (h ▸ t₁) y.val = encode β (h ▸ t₂) y.val) := by
        rintro n₁ _ rfl hr₁ hr₂ t₁ t₂ hEq y; exact hEq y
      have hr0 : s0.logDimension + s0.logInvRate < d := by rw [hs_dim, hs_R]; exact hrate
      have hcast_res := huniq_aux ℓ R rfl rfl s0 hs_dim hs_R hr0
        (hs_dim.symm ▸ mkStride a) (hs_dim.symm ▸ mkStride 0)
        (by
          have hr1 : s0.logDimension + R < d := by rw [hs_dim]; exact hrate
          have h1 := hcast_eq ℓ s0.logDimension hs_dim.symm hrate hr1
            (mkStride a) (mkStride 0) hpoly
          intro y
          cases hs_R
          exact h1 y)
      have hrec : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) {u v : Input L 1 n₁}, h ▸ u = h ▸ v → u = v := by
        rintro n₁ _ rfl _ _ heq; exact heq
      exact hrec hs_dim.symm hcast_res
    funext k
    have hklt : k.val * 2 ^ Δ < 2 ^ ℓ := by
      have hk := k.isLt
      have hpow : 2 ^ ℓ = 2 ^ (ℓ - Δ) * 2 ^ Δ := by rw [← Nat.pow_add, Nat.sub_add_cancel hΔ]
      rw [hpow]
      exact Nat.mul_lt_mul_of_pos_right hk (Nat.two_pow_pos Δ)
    have hcoeff := congrArg (fun t : Input L 1 ℓ => lagrangeCoeffs t (k.val * 2 ^ Δ)) heq_input
    rw [hlag_stride a _ hklt, hlag_stride 0 _ hklt] at hcoeff
    simp only [Nat.mul_mod_left, ↓reduceIte, Nat.mul_div_cancel _ (Nat.two_pow_pos Δ),
      padA, k.isLt, ↓reduceDIte] at hcoeff
    exact hcoeff
  have hcard_eq : Fintype.card (Fin (2 ^ (ℓ - Δ)) → L) =
      Fintype.card (code 𝔽q β' (h_ℓ_add_R_rate := hrate) ⟨Δ, by omega⟩) := by
    have hfinrank_dom : Module.finrank L (Fin (2 ^ (ℓ - Δ)) → L) = 2 ^ (ℓ - Δ) := by
      simp
    have hfinrank_code : Module.finrank L (code 𝔽q β' (h_ℓ_add_R_rate := hrate) ⟨Δ, by omega⟩) =
        2 ^ (ℓ - Δ) := by
      unfold code
      have hcard_sdom : 2 ^ (ℓ - Δ) ≤
          Fintype.card (sDomain 𝔽q β' hrate ⟨Δ, by omega⟩) := by
        have hlt_dom : (⟨Δ, by omega⟩ : Fin d).val < ℓ + R := by
          change Δ < ℓ + R; have := NeZero.pos R; omega
        rw [sDomain_card 𝔽q β' hrate ⟨Δ, by omega⟩ hlt_dom, hF₂.out]
        exact Nat.pow_le_pow_right (by decide) (by change ℓ - Δ ≤ ℓ + R - Δ; omega)
      exact ReedSolomon.dim_eq_deg_of_le hcard_sdom
    have h1 := Module.card_eq_pow_finrank (K := L) (V := Fin (2 ^ (ℓ - Δ)) → L)
    have h2 := Module.card_eq_pow_finrank (K := L)
      (V := code 𝔽q β' (h_ℓ_add_R_rate := hrate) ⟨Δ, by omega⟩)
    rw [h1, h2, hfinrank_dom, hfinrank_code]
  have hbij : Function.Bijective evalSub :=
    (Fintype.bijective_iff_injective_and_card evalSub).mpr ⟨hinj, hcard_eq⟩
  obtain ⟨a, ha⟩ := hbij.surjective ⟨vLocal, hv⟩
  refine ⟨a, fun y => (congrFun (congrArg Subtype.val ha) y).symm, fun b hb => ?_⟩
  apply hinj
  apply Subtype.ext
  funext y
  exact (hb y).symm.trans (congrFun (congrArg Subtype.val ha) y).symm

end SubspaceLift

end

end Binius.BinaryBasefold.LiftedMultiOpening
