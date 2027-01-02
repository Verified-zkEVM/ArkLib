/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.BinaryBasefold.LiftedMultiOpening.Pairing

/-!
# Multi-oracle witness extraction for lifted multi-opening

This module proves multi-oracle witness extraction for
`Binius.BinaryBasefold.LiftedMultiOpening` from `CloseToInterleaved` (unmasked mode) and
`HasCloseInterleavedCodeword` on `virtualMaskedPairWord` (masked mode), together with per-oracle
unique-decoding proximity on each committed oracle's native smaller domain `S⁽Δᵢ⁾`:

* `closeToLocalOracle_of_closeToMultiOracle`: `CloseToMultiOracle` implies every individual
  committed oracle `i` satisfies `CloseToLocalOracle` on `S⁽Δᵢ⁾` (using
  `ReedSolomon.hammingDist_comp_of_fiber_card` and `uniqueDecoding_transfer_of_fiber_card`).
* `exists_witness_of_closeToInterleaved_unmasked`: unmasked witness extraction from
  `CloseToInterleaved` on `virtualInterleavedWord ... none data`.
* `exists_witness_of_hasClose_masked`: masked witness extraction from
  `HasCloseInterleavedCodeword` on `virtualMaskedPairWord`.

## Main statements

* `Binius.BinaryBasefold.LiftedMultiOpening.closeToLocalOracle_of_closeToMultiOracle`: per-oracle
  unique-decoding closeness on `S⁽Δᵢ⁾`.
* `Binius.BinaryBasefold.LiftedMultiOpening.exists_witness_of_closeToInterleaved_unmasked`:
  unmasked witness extraction.
* `Binius.BinaryBasefold.LiftedMultiOpening.exists_witness_of_hasClose_masked`: masked witness
  extraction.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Section 4.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.BinaryBasefold.LiftedMultiOpening

open AdditiveNTT Code Finset ReedSolomon TensorMCA
open Binius.BinaryBasefold Binius.BinaryBasefold.Scheduled
open Sumcheck (Input)

noncomputable section

private theorem mul_add_lt_mul {a b A B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  calc
    a * B + b < a * B + B := Nat.add_lt_add_left hb _
    _ = (a + 1) * B := by ring
    _ ≤ A * B := Nat.mul_le_mul_right B ha

private theorem virtualInterleavedWord_of_lt {L : Type} [Field L] (proj : ℕ → L → L)
    (cfg : LiftedSchedule) (γ : Option L) (data : (multiOracleBundle L cfg).Data) (x : L)
    (u : Fin (2 ^ cfg.suffixSchedule.logBatchSize)) (i : Fin cfg.oracles.length)
    (hmod : u.val % 2 ^ cfg.logOracleCount = i.val) :
    virtualInterleavedWord proj cfg γ data x u =
      readVirtualOracleLane (cfg := cfg) i γ (u.val / 2 ^ cfg.logOracleCount)
        (data i (proj cfg.oracles[i].logLift x)) := by
  unfold virtualInterleavedWord; dsimp only
  have hlt : u.val % 2 ^ cfg.logOracleCount < cfg.oracles.length := hmod ▸ i.isLt
  rw [dite_eq_left hlt]
  generalize u.val % 2 ^ cfg.logOracleCount = k at hmod hlt ⊢
  subst hmod
  rfl

variable {L : Type} [Field L] [Fintype L] [DecidableEq L]
variable (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q] [hF₂ : Fact (Fintype.card 𝔽q = 2)] [Algebra 𝔽q L]
variable {d : ℕ} [NeZero d] (β' : Fin d → L) [Fact (LinearIndependent 𝔽q β')]
variable [Fact (β' 0 = 1)]

omit [Fintype 𝔽q] hF₂ in
local instance instFactPrimeRingCharExtract [Finite 𝔽q] : Fact (Nat.Prime (ringChar 𝔽q)) :=
  ⟨CharP.prime_ringChar 𝔽q⟩

variable (cfg : LiftedSchedule) [NeZero cfg.logDimension] [NeZero cfg.logInvRate]
variable (hrate : cfg.logDimension + cfg.logInvRate < d) (β : ℕ → L)

omit [Field L] [Fintype L] [DecidableEq L] [Field 𝔽q] [Fintype 𝔽q] hF₂ [Algebra 𝔽q L]
  [NeZero d] [Fact (LinearIndependent 𝔽q β')] [Fact (β' 0 = 1)] [NeZero cfg.logInvRate] in
local instance instNeZeroPairedDimExt : NeZero (pairedSchedule cfg).logDimension :=
  pairedSchedule_logDimension_neZero cfg

/-! ### Per-oracle unique-decoding proximity on `S⁽Δᵢ⁾` -/

omit [Fact (β' 0 = 1)] [NeZero cfg.logDimension] in
private theorem localOracle_eq_of_virtual_eq (hbasis : ∀ j : Fin d, β j = β' j)
    (hProfile : cfg.hasOpeningProfile = true)
    (data : (multiOracleBundle L cfg).Data) (w : LiftedWitness L cfg)
    (i : Fin cfg.oracles.length) (x : sDomain 𝔽q β' hrate 0)
    (hEq : ∀ (b : Bool) (u : Fin (2 ^ cfg.suffixSchedule.logBatchSize)),
      (if cfg.isMasked then true else !b) →
      virtualInterleavedWord (iteratedQuotient β) cfg (if b then some 1 else some 0) data x.val u =
      virtualInterleavedWord (iteratedQuotient β) cfg (if b then some 1 else some 0)
        (encodeMultiOracle β cfg w) x.val u) :
    let π := sDomainLiftProj 𝔽q β' hrate β hbasis cfg.oracles[i].logLift
      (cfg.opening_profile_oracle hProfile i).1
    data i (π x).val = encodeLocalOracle β cfg i (w.message i) (w.mask i) (π x).val := by
  have hprof := cfg.opening_profile_oracle hProfile i
  have hLift : cfg.oracles[i].logLift ≤ cfg.logDimension := hprof.1
  have hLater := cfg.logLaterBatchSize_le_maxLater i
  have hcoe : (sDomainLiftProj 𝔽q β' hrate β hbasis cfg.oracles[i].logLift hLift x).val =
      iteratedQuotient β cfg.oracles[i].logLift x.val :=
    coe_sDomainLiftProj 𝔽q β' hrate β hbasis cfg.oracles[i].logLift hLift x
  have hilt : i.val < 2 ^ cfg.logOracleCount := lt_of_lt_of_le i.isLt cfg.numOracles_le_pow
  funext v
  rcases hprof.2 with ⟨he0, _⟩ | ⟨he1, hl0⟩
  · have hbatch : cfg.oracles[i].logBatchSize = cfg.oracles[i].logLaterBatchSize := by
      unfold OracleLayout.logBatchSize; omega
    let later := v.val * 2 ^ (cfg.maxLater - cfg.oracles[i].logLaterBatchSize)
    have hlater_lt : later < 2 ^ cfg.maxLater := by
      have hv : v.val < 2 ^ cfg.oracles[i].logLaterBatchSize := by rw [← hbatch]; exact v.isLt
      have hpow : 2 ^ cfg.maxLater =
          2 ^ cfg.oracles[i].logLaterBatchSize *
            2 ^ (cfg.maxLater - cfg.oracles[i].logLaterBatchSize) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hLater]
      dsimp only [later]; rw [hpow]
      exact Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
    have hu_lt : later * 2 ^ cfg.logOracleCount + i.val < 2 ^ cfg.suffixSchedule.logBatchSize := by
      change _ < 2 ^ (cfg.logOracleCount + cfg.maxLater)
      conv_rhs => rw [Nat.pow_add, Nat.mul_comm]
      exact mul_add_lt_mul hlater_lt hilt
    let u : Fin (2 ^ cfg.suffixSchedule.logBatchSize) :=
      ⟨later * 2 ^ cfg.logOracleCount + i.val, hu_lt⟩
    have hu_eq := hEq false u (by cases cfg.isMasked <;> rfl)
    have hmod : u.val % 2 ^ cfg.logOracleCount = i.val := by
      dsimp only [u]; rw [Nat.mul_comm later, Nat.mul_add_mod, Nat.mod_eq_of_lt hilt]
    have hdiv : u.val / 2 ^ cfg.logOracleCount = later := by
      dsimp only [u]
      rw [Nat.mul_comm later, Nat.mul_add_div (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hilt, Nat.add_zero]
    simp only [Bool.false_eq_true, ↓reduceIte] at hu_eq
    rw [virtualInterleavedWord_of_lt (iteratedQuotient β) cfg (some 0) data x.val u i hmod,
      virtualInterleavedWord_of_lt (iteratedQuotient β) cfg (some 0)
        (encodeMultiOracle β cfg w) x.val u i hmod,
      hdiv] at hu_eq
    unfold readVirtualOracleLane at hu_eq
    have he0' : cfg.oracles[i.val].logEarlyBatchSize = 0 := he0
    have hloc_div : later / 2 ^ (cfg.maxLater - cfg.oracles[i.val].logLaterBatchSize) = v.val := by
      dsimp only [later]; exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)
    have hv' : v.val < 2 ^ cfg.oracles[i.val].logBatchSize := v.isLt
    simp only [Fin.getElem_fin, he0', pow_zero, one_mul, hloc_div, hv', ↓reduceDIte] at hu_eq
    have hcoe' : (sDomainLiftProj 𝔽q β' hrate β hbasis cfg.oracles[i].logLift hLift x).val =
        iteratedQuotient β cfg.oracles[i.val].logLift x.val := hcoe
    change data i _ v = encodeLocalOracle β cfg i (w.message i) (w.mask i) _ v
    rw [hcoe']
    simpa only [encodeMultiOracle, Fin.eta] using hu_eq
  · have hmask_true : cfg.isMasked = true := by
      rw [cfg.isMasked_eq_any hProfile, List.any_eq_true]
      exact ⟨cfg.oracles[i], List.getElem_mem i.isLt, beq_iff_eq.mpr he1⟩
    have hbatch : cfg.oracles[i].logBatchSize = 1 := by unfold OracleLayout.logBatchSize; omega
    let u : Fin (2 ^ cfg.suffixSchedule.logBatchSize) :=
      ⟨i.val, lt_of_lt_of_le hilt (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))⟩
    have hmod : u.val % 2 ^ cfg.logOracleCount = i.val := Nat.mod_eq_of_lt hilt
    have hdiv : u.val / 2 ^ cfg.logOracleCount = 0 := Nat.div_eq_of_lt hilt
    have hv2 : v.val = 0 ∨ v.val = 1 := by
      have hlt : v.val < 2 ^ 1 := Nat.lt_of_lt_of_eq v.isLt (congrArg (2 ^ ·) hbatch)
      omega
    have h0lt : 0 < 2 ^ cfg.oracles[i.val].logBatchSize := by
      change 0 < 2 ^ cfg.oracles[i].logBatchSize; rw [hbatch]; decide
    have h1lt : 1 < 2 ^ cfg.oracles[i.val].logBatchSize := by
      change 1 < 2 ^ cfg.oracles[i].logBatchSize; rw [hbatch]; decide
    have he1' : cfg.oracles[i.val].logEarlyBatchSize = 1 := he1
    have hcoe' : (sDomainLiftProj 𝔽q β' hrate β hbasis cfg.oracles[i].logLift hLift x).val =
        iteratedQuotient β cfg.oracles[i.val].logLift x.val := hcoe
    rcases hv2 with hv0 | hv1
    · have hu_eq := hEq false u (by simp [hmask_true])
      simp only [Bool.false_eq_true, ↓reduceIte] at hu_eq
      rw [virtualInterleavedWord_of_lt (iteratedQuotient β) cfg (some 0) data x.val u i hmod,
        virtualInterleavedWord_of_lt (iteratedQuotient β) cfg (some 0)
          (encodeMultiOracle β cfg w) x.val u i hmod,
        hdiv] at hu_eq
      unfold readVirtualOracleLane at hu_eq
      simp only [Fin.getElem_fin, he1', Nat.zero_div, mul_zero, zero_add, h0lt, h1lt,
        ↓reduceDIte, sub_zero, one_mul, zero_mul, add_zero] at hu_eq
      have hv_eq : v = ⟨0, h0lt⟩ := Fin.ext hv0
      change data i _ v = encodeLocalOracle β cfg i (w.message i) (w.mask i) _ v
      rw [hv_eq, hcoe']
      exact hu_eq
    · have hu_eq := hEq true u (by simp [hmask_true])
      simp only [↓reduceIte] at hu_eq
      rw [virtualInterleavedWord_of_lt (iteratedQuotient β) cfg (some 1) data x.val u i hmod,
        virtualInterleavedWord_of_lt (iteratedQuotient β) cfg (some 1)
          (encodeMultiOracle β cfg w) x.val u i hmod,
        hdiv] at hu_eq
      unfold readVirtualOracleLane at hu_eq
      simp only [Fin.getElem_fin, he1', Nat.zero_div, mul_zero, zero_add, h0lt, h1lt,
        ↓reduceDIte, sub_self, zero_mul, one_mul, zero_add] at hu_eq
      have hv_eq : v = ⟨1, h1lt⟩ := Fin.ext hv1
      change data i _ v = encodeLocalOracle β cfg i (w.message i) (w.mask i) _ v
      rw [hv_eq, hcoe']
      exact hu_eq

omit [Fact (β' 0 = 1)] [NeZero cfg.logDimension] in
/-- Every individual committed oracle `i` satisfies unique-decoding proximity `CloseToLocalOracle`
on its own smaller domain `S⁽Δᵢ⁾` whenever `CloseToMultiOracle` holds. -/
theorem closeToLocalOracle_of_closeToMultiOracle (hbasis : ∀ j : Fin d, β j = β' j)
    (hProfile : cfg.hasOpeningProfile = true)
    {data : (multiOracleBundle L cfg).Data} {w : LiftedWitness L cfg}
    (hclose : CloseToMultiOracle 𝔽q β' cfg hrate β data w) (i : Fin cfg.oracles.length) :
    CloseToLocalOracle 𝔽q β' cfg hrate β data w i
      (cfg.opening_profile_oracle hProfile i).1 := by
  obtain ⟨hw, hc⟩ := hclose
  have hLift : cfg.oracles[i].logLift ≤ cfg.logDimension :=
    (cfg.opening_profile_oracle hProfile i).1
  let π := sDomainLiftProj 𝔽q β' hrate β hbasis cfg.oracles[i].logLift hLift
  have hdist_lift : 2 * hammingDist (fun x : sDomain 𝔽q β' hrate 0 => data i (π x).val)
      (fun x : sDomain 𝔽q β' hrate 0 =>
        encodeLocalOracle β cfg i (w.message i) (w.mask i) (π x).val) <
      codeDistance 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 := by
    cases hm : cfg.isMasked with
    | false =>
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at hc
      refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 ?_) hc
      refine Finset.card_le_card fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro hfun
      apply hx
      refine localOracle_eq_of_virtual_eq 𝔽q β' cfg hrate β hbasis hProfile data w i x ?_
      intro b u hb
      have hb' : b = false := by cases b <;> simp [hm] at hb ⊢
      subst hb'
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h := congrFun hfun u
      rw [virtualInterleavedWord_some_zero, virtualInterleavedWord_some_zero,
        virtualInterleavedWord_encodeMultiOracle β cfg hProfile w hw none]
      exact h
    | true =>
      simp only [hm, ↓reduceIte] at hc
      unfold CloseToInterleaved at hc
      rw [codeDistance_pairedSchedule_zero 𝔽q β' cfg hrate] at hc
      let e := sDomainPairEquiv 𝔽q β' cfg hrate
      refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 ?_) hc
      refine Finset.card_le_card_of_injOn (fun x => e x) (fun x hx => ?_)
        (fun x₁ _ x₂ _ h => e.injective h)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro hfun
      apply hx
      have hxval : (e x).val = x.val := coe_sDomainPairEquiv 𝔽q β' cfg hrate x
      refine localOracle_eq_of_virtual_eq 𝔽q β' cfg hrate β hbasis hProfile data w i x ?_
      intro b u _
      cases b with
      | false =>
        let lane0 : Fin (2 ^ (pairedSchedule cfg).logBatchSize) :=
          ⟨2 * u.val, by
            change 2 * u.val < 2 ^ (cfg.suffixSchedule.logBatchSize + 1)
            rw [Nat.pow_succ]; have := u.isLt; omega⟩
        have h := congrFun hfun lane0
        rw [hxval, encodeInterleaved_pairedWitnessInput β cfg hProfile w hw x.val lane0] at h
        have hp0 : pairedLaneDiv2 cfg lane0 = u :=
          Fin.ext (by simp [pairedLaneDiv2, lane0, Nat.mul_div_right _ (by decide : 0 < 2)])
        simpa [virtualMaskedPairWord, lane0, Nat.mul_mod_right, hp0] using h
      | true =>
        let lane1 : Fin (2 ^ (pairedSchedule cfg).logBatchSize) :=
          ⟨2 * u.val + 1, by
            change 2 * u.val + 1 < 2 ^ (cfg.suffixSchedule.logBatchSize + 1)
            rw [Nat.pow_succ]; have := u.isLt; omega⟩
        have h := congrFun hfun lane1
        rw [hxval, encodeInterleaved_pairedWitnessInput β cfg hProfile w hw x.val lane1] at h
        have hmod1 : (2 * u.val + 1) % 2 ≠ 0 := by omega
        have hp1 : pairedLaneDiv2 cfg lane1 = u :=
          Fin.ext (by simp [pairedLaneDiv2, lane1, show (2 * u.val + 1) / 2 = u.val by omega])
        simpa [virtualMaskedPairWord, lane1, ite_eq_right hmod1, hp1] using h
  have hdist_scale : hammingDist (fun x : sDomain 𝔽q β' hrate 0 => data i (π x).val)
      (fun x : sDomain 𝔽q β' hrate 0 =>
        encodeLocalOracle β cfg i (w.message i) (w.mask i) (π x).val) =
      2 ^ cfg.oracles[i].logLift *
        hammingDist (fun y : sDomain 𝔽q β' hrate ⟨cfg.oracles[i].logLift, by omega⟩ => data i y.val)
          (fun y => encodeLocalOracle β cfg i (w.message i) (w.mask i) y.val) :=
    ReedSolomon.hammingDist_comp_of_fiber_card π (2 ^ cfg.oracles[i].logLift)
      (sDomainLiftProj_fiber_card 𝔽q β' hrate β hbasis cfg.oracles[i].logLift hLift)
      (fun y : sDomain 𝔽q β' hrate ⟨cfg.oracles[i].logLift, by omega⟩ => data i y.val)
      (fun y => encodeLocalOracle β cfg i (w.message i) (w.mask i) y.val)
  unfold CloseToLocalOracle
  rw [codeDistance_eq 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 (Nat.zero_le _),
    Fin.val_zero, Nat.sub_zero, Nat.sub_zero, hdist_scale] at hdist_lift
  rw [codeDistance_eq 𝔽q β' (h_ℓ_add_R_rate := hrate) ⟨cfg.oracles[i].logLift, by omega⟩ hLift]
  have hcard : 2 ^ (cfg.logDimension + cfg.logInvRate) =
      2 ^ cfg.oracles[i].logLift *
        2 ^ (cfg.logDimension + cfg.logInvRate - cfg.oracles[i].logLift) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have hdeg : 2 ^ cfg.logDimension =
      2 ^ cfg.oracles[i].logLift * 2 ^ (cfg.logDimension - cfg.oracles[i].logLift) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hLift]
  rw [hdeg] at hdist_lift
  exact ReedSolomon.uniqueDecoding_transfer_of_fiber_card (Nat.two_pow_pos _) hcard hdist_lift

/-! ### Single-half extraction and unmasked witness extraction -/

private theorem extractLocalOracleCoeffs (hbasis : ∀ j : Fin d, β j = β' j)
    (hProfile : cfg.hasOpeningProfile = true) (γ : Option L)
    (data : (multiOracleBundle L cfg).Data) (t : Input L 1 cfg.totalSuffixRounds)
    (hclose : CloseToInterleaved 𝔽q β' cfg.suffixSchedule hrate β
      (virtualInterleavedWord (iteratedQuotient β) cfg γ data) t)
    (i : Fin cfg.oracles.length) (loc : Fin (2 ^ cfg.oracles[i].logLaterBatchSize)) :
    ∃ a : Fin (2 ^ (cfg.logDimension - cfg.oracles[i].logLift)) → L,
      ∀ (u : Fin (2 ^ cfg.suffixSchedule.logBatchSize)),
        u.val % 2 ^ cfg.logOracleCount = i.val →
        (u.val / 2 ^ cfg.logOracleCount) /
            2 ^ (cfg.maxLater - cfg.oracles[i].logLaterBatchSize) = loc.val →
        ∀ j < 2 ^ cfg.logDimension,
          lagrangeCoeffs (laneSlice cfg.suffixSchedule t u) j =
            if j % 2 ^ cfg.oracles[i].logLift = 0 then
              if h : j / 2 ^ cfg.oracles[i].logLift <
                  2 ^ (cfg.logDimension - cfg.oracles[i].logLift) then
                a ⟨j / 2 ^ cfg.oracles[i].logLift, h⟩
              else 0
            else 0 := by
  have hlane_close : ∀ u : Fin (2 ^ cfg.suffixSchedule.logBatchSize),
      2 * hammingDist
        (fun x : sDomain 𝔽q β' hrate 0 =>
          virtualInterleavedWord (iteratedQuotient β) cfg γ data x.val u)
        (fun x : sDomain 𝔽q β' hrate 0 => encode β (laneSlice cfg.suffixSchedule t u) x.val) <
        codeDistance 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 := by
    intro u
    refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 ?_) hclose
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro hfun; apply hx
    rw [← encodeInterleaved_eq_encode_laneSlice]; exact congrFun hfun u
  have hlane_mem : ∀ u : Fin (2 ^ cfg.suffixSchedule.logBatchSize),
      (fun x : sDomain 𝔽q β' hrate 0 => encode β (laneSlice cfg.suffixSchedule t u) x.val) ∈
        code 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 := fun u => by
    rw [encode_eq_polyToOracleFunc 𝔽q hbasis hrate]
    exact (polynomialCodeword 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 _).property
  have hLift : cfg.oracles[i].logLift ≤ cfg.logDimension :=
    (cfg.opening_profile_oracle hProfile i).1
  have hLater := cfg.logLaterBatchSize_le_maxLater i
  let later0 := loc.val * 2 ^ (cfg.maxLater - cfg.oracles[i].logLaterBatchSize)
  have hlater0_lt : later0 < 2 ^ cfg.maxLater := by
    have hpow : 2 ^ cfg.maxLater =
        2 ^ cfg.oracles[i].logLaterBatchSize *
          2 ^ (cfg.maxLater - cfg.oracles[i].logLaterBatchSize) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hLater]
    dsimp only [later0]; rw [hpow]
    exact Nat.mul_lt_mul_of_pos_right loc.isLt (Nat.two_pow_pos _)
  have hilt : i.val < 2 ^ cfg.logOracleCount := lt_of_lt_of_le i.isLt cfg.numOracles_le_pow
  have hu0_lt : later0 * 2 ^ cfg.logOracleCount + i.val < 2 ^ cfg.suffixSchedule.logBatchSize := by
    change _ < 2 ^ (cfg.logOracleCount + cfg.maxLater)
    conv_rhs => rw [Nat.pow_add, Nat.mul_comm]
    exact mul_add_lt_mul hlater0_lt hilt
  let u0 : Fin (2 ^ cfg.suffixSchedule.logBatchSize) :=
    ⟨later0 * 2 ^ cfg.logOracleCount + i.val, hu0_lt⟩
  let uWord : sDomain 𝔽q β' hrate ⟨cfg.oracles[i].logLift, by omega⟩ → L :=
    fun y => readVirtualOracleLane (cfg := cfg) i γ later0 (data i y.val)
  have hmod0 : u0.val % 2 ^ cfg.logOracleCount = i.val := by
    dsimp only [u0]; rw [Nat.mul_comm later0, Nat.mul_add_mod, Nat.mod_eq_of_lt hilt]
  have hdiv0 : u0.val / 2 ^ cfg.logOracleCount = later0 := by
    dsimp only [u0]
    rw [Nat.mul_comm later0, Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hilt, Nat.add_zero]
  have hu0_eq : (fun x : sDomain 𝔽q β' hrate 0 =>
      virtualInterleavedWord (iteratedQuotient β) cfg γ data x.val u0) =
      uWord ∘ sDomainLiftProj 𝔽q β' hrate β hbasis cfg.oracles[i].logLift hLift := by
    funext x
    rw [virtualInterleavedWord_of_lt (iteratedQuotient β) cfg γ data x.val u0 i hmod0, hdiv0]
    simp only [Function.comp_apply, uWord, coe_sDomainLiftProj]
  have hnear0 := hlane_close u0
  rw [hu0_eq] at hnear0
  obtain ⟨vLocal, hvMem, hvLift, _⟩ := exists_localCodeword_of_close_lifted 𝔽q β' hrate β hbasis
    cfg.oracles[i].logLift hLift uWord _ (hlane_mem u0) hnear0
  obtain ⟨a, ha_eval, _⟩ := exists_unique_localCoeffs_of_mem_code 𝔽q β' hrate β hbasis
    cfg.oracles[i].logLift hLift hvMem
  let padA : ℕ → L := fun k =>
    if h : k < 2 ^ (cfg.logDimension - cfg.oracles[i].logLift) then a ⟨k, h⟩ else 0
  let tStride : Input L 1 cfg.logDimension :=
    inputFromValues fun b =>
      let j := (finFunctionFinEquiv b).val
      if j % 2 ^ cfg.oracles[i].logLift = 0 then padA (j / 2 ^ cfg.oracles[i].logLift) else 0
  have hlag_str : ∀ j < 2 ^ cfg.logDimension,
      lagrangeCoeffs tStride j =
        if j % 2 ^ cfg.oracles[i].logLift = 0 then
          padA (j / 2 ^ cfg.oracles[i].logLift)
        else 0 := by
    intro j hj
    rw [lagrangeCoeffs_inputFromValues (ω := ⟨j, hj⟩), bitsFin2_eq_finFunctionFinEquiv_symm,
      Equiv.apply_symm_apply]
  have henc_str : ∀ x : sDomain 𝔽q β' hrate 0,
      encode β tStride x.val = encode β (laneSlice cfg.suffixSchedule t u0) x.val := by
    intro x
    have hcongr : ∀ (lv m : ℕ) (f g : ℕ → L) (z : L),
        (∀ j < 2 ^ m, f j = g j) → novelEval β lv m f z = novelEval β lv m g z := by
      intro lv m; induction m generalizing lv with
      | zero => intro f g z h; exact h 0 (by simp)
      | succ m ih =>
        intro f g z h; simp only [novelEval]
        rw [ih (lv + 1) _ _ _ (fun j hj => h (2 * j) (by rw [Nat.pow_succ]; omega)),
          ih (lv + 1) _ _ _ (fun j hj => h (2 * j + 1) (by rw [Nat.pow_succ]; omega))]
    unfold encode
    rw [hcongr 0 cfg.logDimension _ _ x.val hlag_str,
      novelEval_stride β cfg.oracles[i].logLift cfg.logDimension hLift padA x.val,
      ← coe_sDomainLiftProj 𝔽q β' hrate β hbasis cfg.oracles[i].logLift hLift x]
    exact (ha_eval _).symm.trans (congrFun hvLift.symm x)
  refine ⟨a, fun u hu_mod hu_loc j hj => ?_⟩
  have hu_same : (fun x : sDomain 𝔽q β' hrate 0 =>
      virtualInterleavedWord (iteratedQuotient β) cfg γ data x.val u) =
      fun x : sDomain 𝔽q β' hrate 0 =>
      virtualInterleavedWord (iteratedQuotient β) cfg γ data x.val u0 := by
    funext x
    have hloc0 : later0 / 2 ^ (cfg.maxLater - cfg.oracles[i].logLaterBatchSize) = loc.val := by
      dsimp only [later0]; exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)
    rw [virtualInterleavedWord_of_lt (iteratedQuotient β) cfg γ data x.val u i hu_mod,
      virtualInterleavedWord_of_lt (iteratedQuotient β) cfg γ data x.val u0 i hmod0, hdiv0]
    unfold readVirtualOracleLane
    dsimp only
    rw [hu_loc, hloc0]
  have hcode_eq : (fun x : sDomain 𝔽q β' hrate 0 =>
        encode β (laneSlice cfg.suffixSchedule t u) x.val) =
      fun x : sDomain 𝔽q β' hrate 0 => encode β (laneSlice cfg.suffixSchedule t u0) x.val := by
    apply Code.eq_of_lt_dist (hlane_mem u) (hlane_mem u0)
    change hammingDist _ _ < codeDistance 𝔽q β' (h_ℓ_add_R_rate := hrate) 0
    have h1 := hlane_close u; rw [hu_same] at h1
    have h2 := hlane_close u0
    have htri := hammingDist_triangle
      (fun x : sDomain 𝔽q β' hrate 0 => encode β (laneSlice cfg.suffixSchedule t u) x.val)
      (fun x : sDomain 𝔽q β' hrate 0 =>
        virtualInterleavedWord (iteratedQuotient β) cfg γ data x.val u0)
      (fun x : sDomain 𝔽q β' hrate 0 => encode β (laneSlice cfg.suffixSchedule t u0) x.val)
    rw [hammingDist_comm
      (fun x : sDomain 𝔽q β' hrate 0 => encode β (laneSlice cfg.suffixSchedule t u) x.val)
      (fun x : sDomain 𝔽q β' hrate 0 =>
        virtualInterleavedWord (iteratedQuotient β) cfg γ data x.val u0)] at htri
    omega
  have hslice_eq : laneSlice cfg.suffixSchedule t u = tStride := by
    obtain ⟨_, _, huniq⟩ := exists_unique_input_of_mem_code 𝔽q β' cfg.suffixSchedule hrate β hbasis
      (hlane_mem u0)
    exact (huniq _ (fun x => (congrFun hcode_eq x).symm)).trans
      (huniq _ (fun x => (henc_str x).symm)).symm
  rw [hslice_eq]
  exact hlag_str j hj

private theorem extractTables_of_closeToInterleaved (hbasis : ∀ j : Fin d, β j = β' j)
    (hProfile : cfg.hasOpeningProfile = true) (γ : Option L)
    (data : (multiOracleBundle L cfg).Data) (t : Input L 1 cfg.totalSuffixRounds)
    (hclose : CloseToInterleaved 𝔽q β' cfg.suffixSchedule hrate β
      (virtualInterleavedWord (iteratedQuotient β) cfg γ data) t) :
    ∃ tbls : (i : Fin cfg.oracles.length) → LocalTable L cfg i,
      t = singleTableInput cfg tbls := by
  have hlocal := extractLocalOracleCoeffs 𝔽q β' cfg hrate β hbasis hProfile γ data t hclose
  choose aLocal haLocal using hlocal
  let tbls : (i : Fin cfg.oracles.length) → LocalTable L cfg i := fun i y =>
    let k : Fin (2 ^ (cfg.logDimension - cfg.oracles[i].logLift)) :=
      ⟨y.val / 2 ^ cfg.oracles[i].logLaterBatchSize, by
        have hy : y.val < 2 ^ (cfg.logDimension - cfg.oracles[i].logLift) *
            2 ^ cfg.oracles[i].logLaterBatchSize :=
          Nat.lt_of_lt_of_eq y.isLt (Nat.pow_add 2 _ _)
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
    let loc : Fin (2 ^ cfg.oracles[i].logLaterBatchSize) :=
      ⟨y.val % 2 ^ cfg.oracles[i].logLaterBatchSize, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    aLocal i loc k
  refine ⟨tbls, input_eq_of_lagrangeCoeffs_eq fun idx => ?_⟩
  have hpos : 0 < 2 ^ cfg.suffixSchedule.logBatchSize := Nat.two_pow_pos _
  let idxV : ℕ := idx.val
  let u : Fin (2 ^ cfg.suffixSchedule.logBatchSize) :=
    ⟨idxV % 2 ^ cfg.suffixSchedule.logBatchSize, Nat.mod_lt _ hpos⟩
  let uV : ℕ := u.val
  let j := idxV / 2 ^ cfg.suffixSchedule.logBatchSize
  have hj : j < 2 ^ cfg.logDimension := by
    dsimp only [j]; rw [Nat.div_lt_iff_lt_mul hpos]
    have hlt : idxV < 2 ^ cfg.logDimension * 2 ^ cfg.suffixSchedule.logBatchSize :=
      Nat.lt_of_lt_of_eq idx.isLt (by
        unfold LiftedSchedule.totalSuffixRounds FoldSchedule.totalRounds
        rw [Nat.pow_add, Nat.mul_comm])
    exact hlt
  have hidx_eq : j * 2 ^ cfg.suffixSchedule.logBatchSize + uV = idxV := by
    dsimp only [j, uV, u]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hlag_t : lagrangeCoeffs t idxV = lagrangeCoeffs (laneSlice cfg.suffixSchedule t u) j := by
    rw [lagrangeCoeffs_laneSlice cfg.suffixSchedule t u hj, hidx_eq]
  rw [show lagrangeCoeffs t idx.val = lagrangeCoeffs t idxV from rfl, hlag_t, singleTableInput,
    lagrangeCoeffs_foldedWitnessInput cfg _ none idx]
  have hpow_b : 2 ^ cfg.suffixSchedule.logBatchSize =
      2 ^ cfg.logOracleCount * 2 ^ cfg.maxLater := by
    change 2 ^ (cfg.logOracleCount + cfg.maxLater) = _; rw [Nat.pow_add]
  have hmod_o : idxV % 2 ^ cfg.logOracleCount = uV % 2 ^ cfg.logOracleCount := by
    rw [← hidx_eq, hpow_b, show j * (2 ^ cfg.logOracleCount * 2 ^ cfg.maxLater) =
      2 ^ cfg.logOracleCount * (j * 2 ^ cfg.maxLater) by ring, Nat.mul_add_mod]
  have hdiv_o : idxV / 2 ^ cfg.logOracleCount =
      j * 2 ^ cfg.maxLater + uV / 2 ^ cfg.logOracleCount := by
    rw [← hidx_eq, hpow_b, show j * (2 ^ cfg.logOracleCount * 2 ^ cfg.maxLater) =
      2 ^ cfg.logOracleCount * (j * 2 ^ cfg.maxLater) by ring,
      Nat.mul_add_div (Nat.two_pow_pos _)]
  dsimp only
  change _ = if h : idxV % 2 ^ cfg.logOracleCount < cfg.oracles.length then
      liftedOracleMessage cfg cfg.oracles[idxV % 2 ^ cfg.logOracleCount]
        (foldedLocalMessage ⟨tbls, fun _ => none⟩ none ⟨idxV % 2 ^ cfg.logOracleCount, h⟩)
        (idxV / 2 ^ cfg.logOracleCount) else 0
  by_cases hor : idxV % 2 ^ cfg.logOracleCount < cfg.oracles.length
  · rw [dite_eq_left hor]
    let i : Fin cfg.oracles.length := ⟨idxV % 2 ^ cfg.logOracleCount, hor⟩
    have hprof := cfg.opening_profile_oracle hProfile i
    have hLift := hprof.1
    have hLater := cfg.logLaterBatchSize_le_maxLater i
    have hu_later_lt : uV / 2 ^ cfg.logOracleCount < 2 ^ cfg.maxLater := by
      have hu : uV < 2 ^ cfg.logOracleCount * 2 ^ cfg.maxLater :=
        Nat.lt_of_lt_of_eq u.isLt hpow_b
      exact Nat.div_lt_of_lt_mul hu
    let locVal := (uV / 2 ^ cfg.logOracleCount) /
      2 ^ (cfg.maxLater - cfg.oracles[i].logLaterBatchSize)
    have hloc_lt : locVal < 2 ^ cfg.oracles[i].logLaterBatchSize := by
      have hpow : 2 ^ cfg.maxLater =
          2 ^ (cfg.maxLater - cfg.oracles[i].logLaterBatchSize) *
            2 ^ cfg.oracles[i].logLaterBatchSize := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hLater]
      rw [hpow] at hu_later_lt
      exact Nat.div_lt_of_lt_mul hu_later_lt
    rw [haLocal i ⟨locVal, hloc_lt⟩ u hmod_o.symm rfl j hj, hdiv_o]
    unfold liftedOracleMessage foldedLocalMessage
    have hunused : cfg.xVariableCount - cfg.messageLogLength cfg.oracles[i] =
        (cfg.maxLater - cfg.oracles[i].logLaterBatchSize) + cfg.oracles[i].logLift := by
      dsimp only [LiftedSchedule.xVariableCount, LiftedSchedule.messageLogLength]; omega
    have hrep : (cfg.xVariableCount - cfg.messageLogLength cfg.oracles[i]) -
        cfg.oracles[i].logLift = cfg.maxLater - cfg.oracles[i].logLaterBatchSize := by omega
    have hpow_max : 2 ^ cfg.maxLater =
        2 ^ cfg.oracles[i].logLaterBatchSize *
          2 ^ (cfg.maxLater - cfg.oracles[i].logLaterBatchSize) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hLater]
    have hdiv_rep : (j * 2 ^ cfg.maxLater + uV / 2 ^ cfg.logOracleCount) /
        2 ^ (cfg.maxLater - cfg.oracles[i].logLaterBatchSize) =
        j * 2 ^ cfg.oracles[i].logLaterBatchSize + locVal := by
      dsimp only [locVal]
      rw [hpow_max, ← Nat.mul_assoc, Nat.mul_comm (j * 2 ^ cfg.oracles[i].logLaterBatchSize),
        Nat.mul_add_div (Nat.two_pow_pos _)]
    have hdiv_un : (j * 2 ^ cfg.maxLater + uV / 2 ^ cfg.logOracleCount) /
        2 ^ ((cfg.maxLater - cfg.oracles[i].logLaterBatchSize) + cfg.oracles[i].logLift) =
        (j * 2 ^ cfg.oracles[i].logLaterBatchSize + locVal) / 2 ^ cfg.oracles[i].logLift := by
      rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, hdiv_rep]
    have hk_lt : j / 2 ^ cfg.oracles[i].logLift <
        2 ^ (cfg.logDimension - cfg.oracles[i].logLift) := by
      have hpow : 2 ^ cfg.logDimension =
          2 ^ cfg.oracles[i].logLift * 2 ^ (cfg.logDimension - cfg.oracles[i].logLift) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hLift]
      rw [hpow] at hj; exact Nat.div_lt_of_lt_mul hj
    have hrec_eq : ∀ (hlat0 : cfg.oracles[i].logLaterBatchSize = 0), locVal = 0 := fun hlat0 => by
      dsimp only [locVal]; rw [hlat0, Nat.sub_zero]; exact Nat.div_eq_of_lt hu_later_lt
    change _ = if ((j * 2 ^ cfg.maxLater + uV / 2 ^ cfg.logOracleCount) /
          2 ^ ((cfg.xVariableCount - cfg.messageLogLength cfg.oracles[i]) -
            cfg.oracles[i].logLift)) % 2 ^ cfg.oracles[i].logLift = 0 then
        if h : (j * 2 ^ cfg.maxLater + uV / 2 ^ cfg.logOracleCount) /
            2 ^ (cfg.xVariableCount - cfg.messageLogLength cfg.oracles[i]) <
            2 ^ cfg.messageLogLength cfg.oracles[i] then
          tbls i ⟨_, h⟩ else 0
      else 0
    rw [hrep, hunused, hdiv_rep, hdiv_un]
    rcases hprof.2 with ⟨_, hlift0 | hlat0⟩ | ⟨_, hlat0⟩
    · have hlt_m : j * 2 ^ cfg.oracles[i].logLaterBatchSize + locVal <
          2 ^ cfg.messageLogLength cfg.oracles[i] := by
        dsimp only [LiftedSchedule.messageLogLength]
        rw [hlift0, Nat.sub_zero, Nat.pow_add]
        exact mul_add_lt_mul hj hloc_lt
      have hd1 : (j * 2 ^ cfg.oracles[i].logLaterBatchSize + locVal) /
          2 ^ cfg.oracles[i].logLaterBatchSize = j := by
        rw [Nat.mul_comm j, Nat.mul_add_div (Nat.two_pow_pos _),
          Nat.div_eq_of_lt hloc_lt, Nat.add_zero]
      have hm1 : (j * 2 ^ cfg.oracles[i].logLaterBatchSize + locVal) %
          2 ^ cfg.oracles[i].logLaterBatchSize = locVal := by
        rw [Nat.mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt hloc_lt]
      simp only [hlift0, pow_zero, Nat.mod_one, ↓reduceIte, Nat.div_one, hlt_m, ↓reduceDIte, tbls]
      have hj_sub : j < 2 ^ (cfg.logDimension - 0) := by simpa using hj
      rw [dite_eq_left hj_sub]
      exact congrArg₂ (aLocal i) (Fin.ext hm1.symm) (Fin.ext hd1.symm)
    all_goals
      have hloc0 := hrec_eq hlat0
      simp only [hlat0, pow_zero, mul_one, hloc0, Nat.add_zero]
      by_cases hmod_l : j % 2 ^ cfg.oracles[i].logLift = 0
      · have hlt_m : j / 2 ^ cfg.oracles[i].logLift < 2 ^ cfg.messageLogLength cfg.oracles[i] := by
          dsimp only [LiftedSchedule.messageLogLength]; rw [hlat0, Nat.add_zero]; exact hk_lt
        simp only [hmod_l, ↓reduceIte, hk_lt, hlt_m, ↓reduceDIte, tbls]
        refine congrArg₂ (aLocal i) ?_ ?_
        · exact Fin.ext (by simp only [hlat0, pow_zero, Nat.mod_one])
        · exact Fin.ext (by simp only [hlat0, pow_zero, Nat.div_one])
      · simp only [hmod_l, ↓reduceIte]
  · rw [dite_eq_right hor]
    have hzero_word : (fun x : sDomain 𝔽q β' hrate 0 =>
        virtualInterleavedWord (iteratedQuotient β) cfg γ data x.val u) = 0 := by
      have hu_not : ¬ u.val % 2 ^ cfg.logOracleCount < cfg.oracles.length := by
        change ¬ uV % 2 ^ cfg.logOracleCount < cfg.oracles.length
        rw [← hmod_o]; exact hor
      funext x; unfold virtualInterleavedWord; simp [hu_not]
    have hnear : 2 * hammingDist
        (fun x : sDomain 𝔽q β' hrate 0 =>
          virtualInterleavedWord (iteratedQuotient β) cfg γ data x.val u)
        (fun x : sDomain 𝔽q β' hrate 0 => encode β (laneSlice cfg.suffixSchedule t u) x.val) <
        codeDistance 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 := by
      refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 ?_) hclose
      refine Finset.card_le_card fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro hfun; apply hx
      rw [← encodeInterleaved_eq_encode_laneSlice]; exact congrFun hfun u
    rw [hzero_word] at hnear
    have hzero_mem : (0 : sDomain 𝔽q β' hrate 0 → L) ∈
        code 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 := Submodule.zero_mem _
    have hlane_mem : (fun x : sDomain 𝔽q β' hrate 0 =>
        encode β (laneSlice cfg.suffixSchedule t u) x.val) ∈
        code 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 := by
      rw [encode_eq_polyToOracleFunc 𝔽q hbasis hrate]
      exact (polynomialCodeword 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 _).property
    have hcode_zero : (fun x : sDomain 𝔽q β' hrate 0 =>
        encode β (laneSlice cfg.suffixSchedule t u) x.val) = 0 := by
      apply Code.eq_of_lt_dist hlane_mem hzero_mem
      change hammingDist _ _ < codeDistance 𝔽q β' (h_ℓ_add_R_rate := hrate) 0
      rw [hammingDist_comm]; omega
    have hzero_enc : ∀ x : sDomain 𝔽q β' hrate 0,
        encode β (ofMultilinearPoly (L := L) (ℓ := cfg.logDimension) 0) x.val = 0 := by
      intro x
      unfold encode
      have hlag0 : ∀ k < 2 ^ cfg.logDimension, lagrangeCoeffs (ofMultilinearPoly (L := L)
          (ℓ := cfg.logDimension) 0) k = 0 := fun k hk => by
        rw [lagrangeCoeffs_eq_eval_bitsOfIndex (ω := ⟨k, hk⟩), ofMultilinearPoly_val,
          CPoly.fromCMvPolynomial_toCMvPolynomial]
        simp
      have hcongr : ∀ (lv m : ℕ) (f : ℕ → L) (z : L),
          (∀ k < 2 ^ m, f k = 0) → novelEval β lv m f z = 0 := by
        intro lv m; induction m generalizing lv with
        | zero => intro f z h; exact h 0 (by simp)
        | succ m ih =>
          intro f z h; simp only [novelEval]
          rw [ih (lv + 1) _ _ (fun k hk => h (2 * k) (by rw [Nat.pow_succ]; omega)),
            ih (lv + 1) _ _ (fun k hk => h (2 * k + 1) (by rw [Nat.pow_succ]; omega))]
          ring
      exact hcongr 0 cfg.logDimension _ x.val hlag0
    obtain ⟨_, _, huniq⟩ := exists_unique_input_of_mem_code 𝔽q β' cfg.suffixSchedule hrate β hbasis
      hzero_mem
    have ht0 : laneSlice cfg.suffixSchedule t u = ofMultilinearPoly 0 :=
      (huniq _ (fun x => (congrFun hcode_zero x).symm)).trans
        (huniq _ (fun x => (hzero_enc x).symm)).symm
    rw [ht0, lagrangeCoeffs_eq_eval_bitsOfIndex (ω := ⟨j, hj⟩), ofMultilinearPoly_val,
      CPoly.fromCMvPolynomial_toCMvPolynomial]
    simp

/-- **Unmasked witness extraction**: when `cfg.isMasked = false`, `CloseToInterleaved` on
`virtualInterleavedWord ... none data` yields a `LiftedWitness w` satisfying
`CloseToMultiOracle ... data w` and `t = foldedWitnessInput cfg w none`. -/
theorem exists_witness_of_closeToInterleaved_unmasked (hbasis : ∀ j : Fin d, β j = β' j)
    (hProfile : cfg.hasOpeningProfile = true) (hUnmasked : cfg.isMasked = false)
    {data : (multiOracleBundle L cfg).Data} {t : Input L 1 cfg.totalSuffixRounds}
    (hclose : CloseToInterleaved 𝔽q β' cfg.suffixSchedule hrate β
      (virtualInterleavedWord (iteratedQuotient β) cfg none data) t) :
    ∃ w : LiftedWitness L cfg,
      CloseToMultiOracle 𝔽q β' cfg hrate β data w ∧ t = foldedWitnessInput cfg w none := by
  obtain ⟨tbls, rfl⟩ := extractTables_of_closeToInterleaved 𝔽q β' cfg hrate β hbasis hProfile
    none data t hclose
  let w : LiftedWitness L cfg := ⟨tbls, fun _ => none⟩
  have hw : w.matchesLayout := by
    intro i
    have hle := cfg.logEarlyBatchSize_le_maxEarly i
    have h1 := cfg.maxEarly_le_one hProfile
    have hne : cfg.maxEarly ≠ 1 := by
      unfold LiftedSchedule.isMasked at hUnmasked; simpa using hUnmasked
    change cfg.oracles[i].logEarlyBatchSize = 0
    omega
  refine ⟨w, ⟨hw, ?_⟩, rfl⟩
  simp only [hUnmasked, Bool.false_eq_true, ↓reduceIte]
  exact hclose

/-! ### Masked witness extraction -/

private theorem unmaskedOracle_tables_eq (hbasis : ∀ j : Fin d, β j = β' j)
    (hProfile : cfg.hasOpeningProfile = true)
    {data : (multiOracleBundle L cfg).Data}
    {msg msk : (i : Fin cfg.oracles.length) → LocalTable L cfg i}
    (hclose0 : CloseToInterleaved 𝔽q β' cfg.suffixSchedule hrate β
      (virtualInterleavedWord (iteratedQuotient β) cfg (some 0) data)
      (singleTableInput cfg msg))
    (hclose1 : CloseToInterleaved 𝔽q β' cfg.suffixSchedule hrate β
      (virtualInterleavedWord (iteratedQuotient β) cfg (some 1) data)
      (singleTableInput cfg msk))
    (i : Fin cfg.oracles.length) (he0 : cfg.oracles[i].logEarlyBatchSize = 0) :
    msg i = msk i := by
  have hlater := cfg.logLaterBatchSize_le_maxLater i
  have hLift := (cfg.opening_profile_oracle hProfile i).1
  funext y
  have hilt : i.val < 2 ^ cfg.logOracleCount := lt_of_lt_of_le i.isLt cfg.numOracles_le_pow
  let locVal := y.val % 2 ^ cfg.oracles[i].logLaterBatchSize
  let kVal := y.val / 2 ^ cfg.oracles[i].logLaterBatchSize
  have hloc_lt : locVal < 2 ^ cfg.oracles[i].logLaterBatchSize :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  have hk_lt : kVal < 2 ^ (cfg.logDimension - cfg.oracles[i].logLift) := by
    have hy : y.val < 2 ^ (cfg.logDimension - cfg.oracles[i].logLift) *
        2 ^ cfg.oracles[i].logLaterBatchSize :=
      Nat.lt_of_lt_of_eq y.isLt (Nat.pow_add 2 _ _)
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  let later0 := locVal * 2 ^ (cfg.maxLater - cfg.oracles[i].logLaterBatchSize)
  have hlater0_lt : later0 < 2 ^ cfg.maxLater := by
    have hpow : 2 ^ cfg.maxLater =
        2 ^ cfg.oracles[i].logLaterBatchSize *
          2 ^ (cfg.maxLater - cfg.oracles[i].logLaterBatchSize) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hlater]
    dsimp only [later0]; rw [hpow]
    exact Nat.mul_lt_mul_of_pos_right hloc_lt (Nat.two_pow_pos _)
  have hu0_lt : later0 * 2 ^ cfg.logOracleCount + i.val < 2 ^ cfg.suffixSchedule.logBatchSize := by
    change _ < 2 ^ (cfg.logOracleCount + cfg.maxLater)
    conv_rhs => rw [Nat.pow_add, Nat.mul_comm]
    exact mul_add_lt_mul hlater0_lt hilt
  let u0 : Fin (2 ^ cfg.suffixSchedule.logBatchSize) :=
    ⟨later0 * 2 ^ cfg.logOracleCount + i.val, hu0_lt⟩
  let u0V : ℕ := u0.val
  have hu0_eq : (fun x : sDomain 𝔽q β' hrate 0 =>
      virtualInterleavedWord (iteratedQuotient β) cfg (some 0) data x.val u0) =
      fun x : sDomain 𝔽q β' hrate 0 =>
      virtualInterleavedWord (iteratedQuotient β) cfg (some 1) data x.val u0 := by
    funext x
    have hmod : u0.val % 2 ^ cfg.logOracleCount = i.val := by
      dsimp only [u0]; rw [Nat.mul_comm later0, Nat.mul_add_mod, Nat.mod_eq_of_lt hilt]
    rw [virtualInterleavedWord_of_lt (iteratedQuotient β) cfg (some 0) data x.val u0 i hmod,
      virtualInterleavedWord_of_lt (iteratedQuotient β) cfg (some 1) data x.val u0 i hmod]
    unfold readVirtualOracleLane; dsimp only
    have he0' : cfg.oracles[i.val].logEarlyBatchSize = 0 := he0
    simp only [Fin.getElem_fin, he0']
  have hslice_eq : laneSlice cfg.suffixSchedule (singleTableInput cfg msg) u0 =
      laneSlice cfg.suffixSchedule (singleTableInput cfg msk) u0 := by
    have hdist_u : ∀ (γ' : Option L) (tU : Input L 1 cfg.totalSuffixRounds),
        CloseToInterleaved 𝔽q β' cfg.suffixSchedule hrate β
          (virtualInterleavedWord (iteratedQuotient β) cfg γ' data) tU →
        2 * hammingDist
          (fun x : sDomain 𝔽q β' hrate 0 =>
            virtualInterleavedWord (iteratedQuotient β) cfg γ' data x.val u0)
          (fun x : sDomain 𝔽q β' hrate 0 => encode β (laneSlice cfg.suffixSchedule tU u0) x.val) <
          codeDistance 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 := by
      intro γ' tU hcU
      refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 ?_) hcU
      refine Finset.card_le_card fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro hf; apply hx; rw [← encodeInterleaved_eq_encode_laneSlice]; exact congrFun hf u0
    have hc0 := hdist_u (some 0) _ hclose0
    have hc1 := hdist_u (some 1) _ hclose1; rw [← hu0_eq] at hc1
    have hmem_u : ∀ tU : Input L 1 cfg.totalSuffixRounds,
        (fun x : sDomain 𝔽q β' hrate 0 => encode β (laneSlice cfg.suffixSchedule tU u0) x.val) ∈
          code 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 := fun tU => by
      rw [encode_eq_polyToOracleFunc 𝔽q hbasis hrate]
      exact (polynomialCodeword 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 _).property
    have hcode_eq : (fun x : sDomain 𝔽q β' hrate 0 =>
        encode β (laneSlice cfg.suffixSchedule (singleTableInput cfg msg) u0) x.val) =
        fun x : sDomain 𝔽q β' hrate 0 =>
          encode β (laneSlice cfg.suffixSchedule (singleTableInput cfg msk) u0) x.val := by
      apply Code.eq_of_lt_dist (hmem_u _) (hmem_u _)
      change hammingDist _ _ < codeDistance 𝔽q β' (h_ℓ_add_R_rate := hrate) 0
      have htri := hammingDist_triangle
        (fun x : sDomain 𝔽q β' hrate 0 =>
          encode β (laneSlice cfg.suffixSchedule (singleTableInput cfg msg) u0) x.val)
        (fun x : sDomain 𝔽q β' hrate 0 =>
          virtualInterleavedWord (iteratedQuotient β) cfg (some 0) data x.val u0)
        (fun x : sDomain 𝔽q β' hrate 0 =>
          encode β (laneSlice cfg.suffixSchedule (singleTableInput cfg msk) u0) x.val)
      rw [hammingDist_comm
        (fun x : sDomain 𝔽q β' hrate 0 =>
          encode β (laneSlice cfg.suffixSchedule (singleTableInput cfg msg) u0) x.val)
        (fun x : sDomain 𝔽q β' hrate 0 =>
          virtualInterleavedWord (iteratedQuotient β) cfg (some 0) data x.val u0)] at htri
      omega
    obtain ⟨_, _, huniq⟩ := exists_unique_input_of_mem_code 𝔽q β' cfg.suffixSchedule hrate β
      hbasis (hmem_u _)
    exact (huniq _ (fun _ => rfl)).trans (huniq _ (fun x => congrFun hcode_eq x)).symm
  let jVal := kVal * 2 ^ cfg.oracles[i].logLift
  have hj_lt : jVal < 2 ^ cfg.logDimension := by
    have hpow : 2 ^ cfg.logDimension =
        2 ^ (cfg.logDimension - cfg.oracles[i].logLift) * 2 ^ cfg.oracles[i].logLift := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hLift]
    dsimp only [jVal]; rw [hpow]
    exact Nat.mul_lt_mul_of_pos_right hk_lt (Nat.two_pow_pos _)
  have hcoeff := congrArg (fun t => lagrangeCoeffs t jVal) hslice_eq
  rw [lagrangeCoeffs_laneSlice cfg.suffixSchedule _ u0 hj_lt,
    lagrangeCoeffs_laneSlice cfg.suffixSchedule _ u0 hj_lt] at hcoeff
  have hidx_lt : jVal * 2 ^ cfg.suffixSchedule.logBatchSize + u0V <
      2 ^ cfg.totalSuffixRounds := by
    unfold LiftedSchedule.totalSuffixRounds FoldSchedule.totalRounds
    conv_rhs => rw [Nat.pow_add, Nat.mul_comm]
    exact mul_add_lt_mul hj_lt u0.isLt
  rw [show jVal * 2 ^ cfg.suffixSchedule.logBatchSize + u0.val =
      jVal * 2 ^ cfg.suffixSchedule.logBatchSize + u0V from rfl,
    singleTableInput, singleTableInput,
    lagrangeCoeffs_foldedWitnessInput cfg _ none ⟨_, hidx_lt⟩,
    lagrangeCoeffs_foldedWitnessInput cfg _ none ⟨_, hidx_lt⟩] at hcoeff
  dsimp only at hcoeff
  have hpow_b : 2 ^ cfg.suffixSchedule.logBatchSize =
      2 ^ cfg.logOracleCount * 2 ^ cfg.maxLater := by
    change 2 ^ (cfg.logOracleCount + cfg.maxLater) = _; rw [Nat.pow_add]
  have hmod_o : (jVal * 2 ^ cfg.suffixSchedule.logBatchSize + u0V) %
      2 ^ cfg.logOracleCount = i.val := by
    rw [hpow_b, show jVal * (2 ^ cfg.logOracleCount * 2 ^ cfg.maxLater) =
      2 ^ cfg.logOracleCount * (jVal * 2 ^ cfg.maxLater) by ring, Nat.mul_add_mod]
    dsimp only [u0V, u0]; rw [Nat.mul_comm later0, Nat.mul_add_mod, Nat.mod_eq_of_lt hilt]
  have hdiv_o : (jVal * 2 ^ cfg.suffixSchedule.logBatchSize + u0V) /
      2 ^ cfg.logOracleCount = jVal * 2 ^ cfg.maxLater + later0 := by
    rw [hpow_b, show jVal * (2 ^ cfg.logOracleCount * 2 ^ cfg.maxLater) =
      2 ^ cfg.logOracleCount * (jVal * 2 ^ cfg.maxLater) by ring,
      Nat.mul_add_div (Nat.two_pow_pos _)]
    dsimp only [u0V, u0]
    rw [Nat.mul_comm later0, Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hilt, Nat.add_zero]
  rw [hmod_o, hdiv_o, dite_eq_left i.isLt, dite_eq_left i.isLt] at hcoeff
  unfold liftedOracleMessage foldedLocalMessage at hcoeff
  have hunused : cfg.xVariableCount - cfg.messageLogLength cfg.oracles[i] =
      (cfg.maxLater - cfg.oracles[i].logLaterBatchSize) + cfg.oracles[i].logLift := by
    dsimp only [LiftedSchedule.xVariableCount, LiftedSchedule.messageLogLength]; omega
  have hrep : (cfg.xVariableCount - cfg.messageLogLength cfg.oracles[i]) -
      cfg.oracles[i].logLift = cfg.maxLater - cfg.oracles[i].logLaterBatchSize := by omega
  have hpow_max : 2 ^ cfg.maxLater =
      2 ^ cfg.oracles[i].logLaterBatchSize *
        2 ^ (cfg.maxLater - cfg.oracles[i].logLaterBatchSize) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hlater]
  have hdiv_rep : (jVal * 2 ^ cfg.maxLater + later0) /
      2 ^ (cfg.maxLater - cfg.oracles[i].logLaterBatchSize) =
      jVal * 2 ^ cfg.oracles[i].logLaterBatchSize + locVal := by
    dsimp only [later0]
    rw [hpow_max, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hdiv_un : (jVal * 2 ^ cfg.maxLater + later0) /
      2 ^ ((cfg.maxLater - cfg.oracles[i].logLaterBatchSize) + cfg.oracles[i].logLift) =
      (jVal * 2 ^ cfg.oracles[i].logLaterBatchSize + locVal) / 2 ^ cfg.oracles[i].logLift := by
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, hdiv_rep]
  simp only [Fin.getElem_fin] at hrep hunused hdiv_rep hdiv_un hcoeff ⊢
  change (if ((jVal * 2 ^ cfg.maxLater + later0) /
        2 ^ ((cfg.xVariableCount - cfg.messageLogLength cfg.oracles[i.val]) -
          cfg.oracles[i.val].logLift)) % 2 ^ cfg.oracles[i.val].logLift = 0 then
      if h : (jVal * 2 ^ cfg.maxLater + later0) /
          2 ^ (cfg.xVariableCount - cfg.messageLogLength cfg.oracles[i.val]) <
          2 ^ cfg.messageLogLength cfg.oracles[i.val] then msg i ⟨_, h⟩ else 0 else 0) =
    (if ((jVal * 2 ^ cfg.maxLater + later0) /
        2 ^ ((cfg.xVariableCount - cfg.messageLogLength cfg.oracles[i.val]) -
          cfg.oracles[i.val].logLift)) % 2 ^ cfg.oracles[i.val].logLift = 0 then
      if h : (jVal * 2 ^ cfg.maxLater + later0) /
          2 ^ (cfg.xVariableCount - cfg.messageLogLength cfg.oracles[i.val]) <
          2 ^ cfg.messageLogLength cfg.oracles[i.val] then msk i ⟨_, h⟩ else 0 else 0) at hcoeff
  rw [hrep, hunused, hdiv_rep, hdiv_un] at hcoeff
  rcases (cfg.opening_profile_oracle hProfile i).2 with ⟨_, hlift0 | hlat0⟩ | ⟨he1, _⟩
  · have hlift0' : cfg.oracles[i.val].logLift = 0 := hlift0
    have hy_eq : jVal * 2 ^ cfg.oracles[i.val].logLaterBatchSize + locVal = y.val := by
      dsimp only [jVal, kVal, locVal]
      simp only [Fin.getElem_fin, hlift0', pow_zero, mul_one]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod _ _
    have hy' : y.val < 2 ^ cfg.messageLogLength cfg.oracles[i.val] := y.isLt
    simp only [hlift0', pow_zero, Nat.mod_one, ↓reduceIte, Nat.div_one, hy_eq, hy', ↓reduceDIte,
      Fin.eta] at hcoeff
    exact hcoeff
  · have hlat0' : cfg.oracles[i.val].logLaterBatchSize = 0 := hlat0
    have hloc0 : locVal = 0 := by
      dsimp only [locVal]; simp only [Fin.getElem_fin, hlat0', pow_zero, Nat.mod_one]
    have hy_eq : kVal = y.val := by
      dsimp only [kVal]; simp only [Fin.getElem_fin, hlat0', pow_zero, Nat.div_one]
    have hy' : y.val < 2 ^ cfg.messageLogLength cfg.oracles[i.val] := y.isLt
    have hmod_l : jVal % 2 ^ cfg.oracles[i.val].logLift = 0 := by
      dsimp only [jVal]; simp only [Fin.getElem_fin]; exact Nat.mul_mod_left _ _
    have hdiv_l : jVal / 2 ^ cfg.oracles[i.val].logLift = y.val := by
      dsimp only [jVal]; simp only [Fin.getElem_fin]
      rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _), hy_eq]
    simp only [hlat0', pow_zero, mul_one, hloc0, Nat.add_zero, hmod_l, ↓reduceIte, hdiv_l, hy',
      ↓reduceDIte, Fin.eta] at hcoeff
    exact hcoeff
  · omega

/-- **Masked witness extraction**: when `cfg.isMasked = true`, `HasCloseInterleavedCodeword` on
the paired `(message, mask)` virtual word yields a `LiftedWitness w` satisfying
`CloseToMultiOracle ... data w`. -/
theorem exists_witness_of_hasClose_masked (hbasis : ∀ j : Fin d, β j = β' j)
    (hProfile : cfg.hasOpeningProfile = true) (hMasked : cfg.isMasked = true)
    {data : (multiOracleBundle L cfg).Data}
    (hclose : HasCloseInterleavedCodeword 𝔽q β' (pairedSchedule cfg) (pairedSchedule_rate cfg hrate)
      0 (Nat.zero_le _) ![] (virtualMaskedPairWord (iteratedQuotient β) cfg data)) :
    ∃ w : LiftedWitness L cfg, CloseToMultiOracle 𝔽q β' cfg hrate β data w := by
  obtain ⟨c, hc_mem, hc_card⟩ := hclose
  have hdec : ∀ lane : Fin (2 ^ (pairedSchedule cfg).logBatchSize),
      ∃ t_l : Input L 1 (pairedSchedule cfg).logDimension,
        ∀ x, c (lane.cast (by simp)) x = encode β t_l x :=
    fun lane => (exists_unique_input_of_mem_code 𝔽q β' (pairedSchedule cfg)
      (pairedSchedule_rate cfg hrate) β hbasis (hc_mem _)).exists
  choose lanes hlanes using hdec
  let tPair : Input L 1 (pairedSchedule cfg).totalRounds := inputOfLanes (pairedSchedule cfg) lanes
  have hclose_pair : CloseToInterleaved 𝔽q β' (pairedSchedule cfg)
      (pairedSchedule_rate cfg hrate) β
      (virtualMaskedPairWord (iteratedQuotient β) cfg data) tPair := by
    rw [CloseToInterleaved, ← udrAgreementThreshold_le_card_iff 𝔽q β' (pairedSchedule cfg)
      (pairedSchedule_rate cfg hrate)]
    refine hc_card.trans (Finset.card_le_card fun x hx => ?_)
    rw [mem_familyAgreementSet] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    funext lane
    have hl := hx (lane.cast (by simp))
    rw [hlanes lane x] at hl
    rw [encodeInterleaved_eq_encode_laneSlice, laneSlice_inputOfLanes]
    exact hl.symm
  let uncastDim : Input L 1 (pairedSchedule cfg).logDimension → Input L 1 cfg.logDimension :=
    fun t => pairedSchedule_logDimension cfg ▸ t
  have henc_uncast : ∀ (t : Input L 1 (pairedSchedule cfg).logDimension) (x : L),
      encode β (uncastDim t) x = encode β t x := by
    intro t x
    have h : ∀ {n₁ n₂ : ℕ} (he : n₁ = n₂) (u : Input L 1 n₁),
        encode β (he ▸ u) x = encode β u x := by
      rintro n₁ _ rfl u; rfl
    exact h (pairedSchedule_logDimension cfg) t
  have hcast_uncast : ∀ t : Input L 1 (pairedSchedule cfg).logDimension,
      castPairedDim cfg (uncastDim t) = t := by
    intro t
    have h : ∀ {n₁ n₂ : ℕ} (he : n₁ = n₂) (u : Input L 1 n₁), he.symm ▸ (he ▸ u) = u := by
      rintro n₁ _ rfl u; rfl
    exact h (pairedSchedule_logDimension cfg) t
  let t0 : Input L 1 cfg.totalSuffixRounds := inputOfLanes cfg.suffixSchedule fun u =>
    uncastDim (lanes ⟨2 * u.val, by
      change 2 * u.val < 2 ^ (cfg.suffixSchedule.logBatchSize + 1)
      rw [Nat.pow_succ]; have := u.isLt; omega⟩)
  let t1 : Input L 1 cfg.totalSuffixRounds := inputOfLanes cfg.suffixSchedule fun u =>
    uncastDim (lanes ⟨2 * u.val + 1, by
      change 2 * u.val + 1 < 2 ^ (cfg.suffixSchedule.logBatchSize + 1)
      rw [Nat.pow_succ]; have := u.isLt; omega⟩)
  let e := sDomainPairEquiv 𝔽q β' cfg hrate
  have hclose_half : ∀ (bit : Fin 2) (γ : L) (tH : Input L 1 cfg.totalSuffixRounds),
      (bit = 0 → γ = 0 ∧ tH = t0) → (bit = 1 → γ = 1 ∧ tH = t1) →
      CloseToInterleaved 𝔽q β' cfg.suffixSchedule hrate β
        (virtualInterleavedWord (iteratedQuotient β) cfg (some γ) data) tH := by
    intro bit γ tH hb0 hb1
    unfold CloseToInterleaved at hclose_pair ⊢
    rw [codeDistance_pairedSchedule_zero 𝔽q β' cfg hrate] at hclose_pair
    refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 ?_) hclose_pair
    refine Finset.card_le_card_of_injOn (fun x => e x) (fun x hx => ?_)
      (fun x₁ _ x₂ _ h => e.injective h)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro hfun; apply hx; funext u
    have hxval : (e x).val = x.val := coe_sDomainPairEquiv 𝔽q β' cfg hrate x
    let lane : Fin (2 ^ (pairedSchedule cfg).logBatchSize) :=
      ⟨2 * u.val + bit.val, by
        change 2 * u.val + bit.val < 2 ^ (cfg.suffixSchedule.logBatchSize + 1)
        rw [Nat.pow_succ]; have := u.isLt; have := bit.isLt; omega⟩
    have h := congrFun hfun lane
    rw [hxval, encodeInterleaved_eq_encode_laneSlice, laneSlice_inputOfLanes] at h
    rw [encodeInterleaved_eq_encode_laneSlice]
    fin_cases bit
    · obtain ⟨rfl, rfl⟩ := hb0 rfl
      rw [laneSlice_inputOfLanes, henc_uncast]
      have hp0 : pairedLaneDiv2 cfg ⟨2 * u.val, by
          change 2 * u.val < 2 ^ (cfg.suffixSchedule.logBatchSize + 1)
          rw [Nat.pow_succ]; have := u.isLt; omega⟩ = u :=
        Fin.ext (by simp [pairedLaneDiv2, Nat.mul_div_right _ (by decide : 0 < 2)])
      simpa [virtualMaskedPairWord, lane, Nat.mul_mod_right, hp0] using h
    · obtain ⟨rfl, rfl⟩ := hb1 rfl
      rw [laneSlice_inputOfLanes, henc_uncast]
      have hmod1 : (2 * u.val + 1) % 2 ≠ 0 := by omega
      have hp1 : pairedLaneDiv2 cfg ⟨2 * u.val + 1, by
          change 2 * u.val + 1 < 2 ^ (cfg.suffixSchedule.logBatchSize + 1)
          rw [Nat.pow_succ]; have := u.isLt; omega⟩ = u :=
        Fin.ext (by simp [pairedLaneDiv2, show (2 * u.val + 1) / 2 = u.val by omega])
      simpa [virtualMaskedPairWord, lane, ite_eq_right hmod1, hp1] using h
  have hclose0 := hclose_half 0 0 t0 (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h)
  have hclose1 := hclose_half 1 1 t1 (fun h => by cases h) (fun _ => ⟨rfl, rfl⟩)
  obtain ⟨msg, ht0_eq⟩ := extractTables_of_closeToInterleaved 𝔽q β' cfg hrate β hbasis hProfile
    (some 0) data t0 hclose0
  obtain ⟨msk, ht1_eq⟩ := extractTables_of_closeToInterleaved 𝔽q β' cfg hrate β hbasis hProfile
    (some 1) data t1 hclose1
  let w : LiftedWitness L cfg :=
    ⟨msg, fun i => if cfg.oracles[i].logEarlyBatchSize = 1 then some (msk i) else none⟩
  have hw : w.matchesLayout := by
    intro i
    rcases (cfg.opening_profile_oracle hProfile i).2 with ⟨he0, _⟩ | ⟨he1, _⟩
    · have he0' : cfg.oracles[i.val].logEarlyBatchSize = 0 := he0
      simp [w, he0']
    · have he1' : cfg.oracles[i.val].logEarlyBatchSize = 1 := he1
      simp [w, he1']
  have hmask_or_msg : w.maskOrMessage = msk := by
    funext i
    rcases (cfg.opening_profile_oracle hProfile i).2 with ⟨he0, _⟩ | ⟨he1, _⟩
    · have he0' : cfg.oracles[i.val].logEarlyBatchSize = 0 := he0
      simp only [LiftedWitness.maskOrMessage, w, Fin.getElem_fin, he0',
        show ¬ (0 = 1) by decide, ↓reduceIte, Option.getD_none]
      exact unmaskedOracle_tables_eq 𝔽q β' cfg hrate β hbasis hProfile
        (ht0_eq ▸ hclose0) (ht1_eq ▸ hclose1) i he0
    · have he1' : cfg.oracles[i.val].logEarlyBatchSize = 1 := he1
      simp [LiftedWitness.maskOrMessage, w, he1']
  have htPair_eq : tPair = pairedWitnessInput cfg w := by
    apply input_eq_of_lagrangeCoeffs_eq
    intro ω
    have hpos : 0 < 2 ^ (pairedSchedule cfg).logBatchSize := Nat.two_pow_pos _
    let lane : Fin (2 ^ (pairedSchedule cfg).logBatchSize) :=
      ⟨ω.val % 2 ^ (pairedSchedule cfg).logBatchSize, Nat.mod_lt _ hpos⟩
    have hdiv : ω.val / 2 ^ (pairedSchedule cfg).logBatchSize <
        2 ^ (pairedSchedule cfg).logDimension := by
      rw [Nat.div_lt_iff_lt_mul hpos]
      have hlt : ω.val < 2 ^ ((pairedSchedule cfg).logBatchSize +
          (pairedSchedule cfg).logDimension) := ω.isLt
      rw [Nat.pow_add, Nat.mul_comm] at hlt; exact hlt
    have hmod : ω.val / 2 ^ (pairedSchedule cfg).logBatchSize *
        2 ^ (pairedSchedule cfg).logBatchSize + lane.val = ω.val := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have h1 := lagrangeCoeffs_laneSlice (pairedSchedule cfg) tPair lane hdiv
    have h2 := lagrangeCoeffs_laneSlice (pairedSchedule cfg) (pairedWitnessInput cfg w) lane hdiv
    rw [hmod] at h1 h2
    rw [← h1, ← h2]
    have hls : laneSlice (pairedSchedule cfg) tPair lane =
        laneSlice (pairedSchedule cfg) (pairedWitnessInput cfg w) lane := by
      dsimp only [tPair, pairedWitnessInput]
      rw [laneSlice_inputOfLanes, laneSlice_inputOfLanes]
      let u := pairedLaneDiv2 cfg lane
      split_ifs with hbit
      · rw [foldedWitnessInput_some_zero_eq, ← ht0_eq]
        dsimp only [t0]; rw [laneSlice_inputOfLanes, hcast_uncast]
        have hl0 : (⟨2 * u.val, by
            change 2 * u.val < 2 ^ (cfg.suffixSchedule.logBatchSize + 1)
            rw [Nat.pow_succ]; have := u.isLt; omega⟩ :
            Fin (2 ^ (pairedSchedule cfg).logBatchSize)) = lane :=
          Fin.ext (by dsimp only [u, pairedLaneDiv2]; omega)
        rw [hl0]
      · rw [foldedWitnessInput_some_one_eq, hmask_or_msg, ← ht1_eq]
        dsimp only [t1]; rw [laneSlice_inputOfLanes, hcast_uncast]
        have hl1 : (⟨2 * u.val + 1, by
            change 2 * u.val + 1 < 2 ^ (cfg.suffixSchedule.logBatchSize + 1)
            rw [Nat.pow_succ]; have := u.isLt; omega⟩ :
            Fin (2 ^ (pairedSchedule cfg).logBatchSize)) = lane :=
          Fin.ext (by dsimp only [u, pairedLaneDiv2]; omega)
        rw [hl1]
    rw [hls]
  refine ⟨w, hw, ?_⟩
  rw [ite_eq_left hMasked]
  exact htPair_eq ▸ hclose_pair

end

end Binius.BinaryBasefold.LiftedMultiOpening
