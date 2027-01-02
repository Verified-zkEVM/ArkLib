/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.BinaryBasefold.LiftedMultiOpening.VirtualLifting

/-!
# 2-lane `(message, mask)` pairing and multi-oracle proximity predicates

This module defines the 2-lane `(message, mask)` pairing that reduces the optional 1-bit blinding
mask of `Binius.BinaryBasefold.LiftedMultiOpening` to a single lane-folding step of
`Binius.BinaryBasefold.Scheduled`:

* `pairedSchedule`: adds one low lane bit (`0` = message, `1` = mask-or-message) to
  `cfg.suffixSchedule` while preserving `logDimension`, `logInvRate`, and `logDomain`.
* `virtualMaskedPairWord`, `foldLaneStep_virtualMaskedPairWord`: folding the paired virtual word
  by `γ` recovers `virtualInterleavedWord proj cfg (some γ) d` identically.
* `MaskStepBadEvent`, `prob_maskStepBadEvent_le`: bounds the 1-bit mask proximity bad event by
  `2 ^ cfg.logDomain / |L|` directly from `BinaryBasefold.Scheduled.prob_laneStepBadEvent_le`.
* `CloseToMultiOracle`, `CloseToLocalOracle`, `closeToMultiOracle_unique`, and
  `closeToInterleaved_of_closeToMultiOracle_masked`: multi-oracle unique-decoding proximity
  predicates and uniqueness of the extracted `LiftedWitness`.

## Main definitions

* `Binius.BinaryBasefold.LiftedMultiOpening.pairedSchedule`,
  `Binius.BinaryBasefold.LiftedMultiOpening.virtualMaskedPairWord`,
  `Binius.BinaryBasefold.LiftedMultiOpening.singleTableInput`,
  `Binius.BinaryBasefold.LiftedMultiOpening.pairedWitnessInput`: 2-lane pairing definitions.
* `Binius.BinaryBasefold.LiftedMultiOpening.CloseToLocalOracle`,
  `Binius.BinaryBasefold.LiftedMultiOpening.CloseToMultiOracle`,
  `Binius.BinaryBasefold.LiftedMultiOpening.MaskStepBadEvent`: proximity predicates and bad event.

## Main statements

* `Binius.BinaryBasefold.LiftedMultiOpening.foldLaneStep_virtualMaskedPairWord`: linearity of
  `virtualInterleavedWord` in the 1-bit mask challenge `γ`.
* `Binius.BinaryBasefold.LiftedMultiOpening.prob_maskStepBadEvent_le`: 1-bit mask proximity error
  bound `≤ 2 ^ cfg.logDomain / |L|`.
* `Binius.BinaryBasefold.LiftedMultiOpening.closeToMultiOracle_unique`: uniqueness of `w`.
* `Binius.BinaryBasefold.LiftedMultiOpening.closeToInterleaved_of_closeToMultiOracle_masked`:
  masked `CloseToMultiOracle` implies `CloseToInterleaved` for every mask challenge `γ`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Section 4.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.BinaryBasefold.LiftedMultiOpening

open AdditiveNTT Code Finset OracleComp ReedSolomon TensorMCA
open Binius.BinaryBasefold Binius.BinaryBasefold.Scheduled
open Sumcheck (Input)
open scoped ENNReal NNReal

noncomputable section

/-! ### 2-lane `(message, mask)` pairing and linearity in `γ` -/

/-- `FoldSchedule` with one extra low lane bit pairing message (`bit = 0`) and mask (`bit = 1`)
for each lane of `cfg.suffixSchedule`. -/
abbrev pairedSchedule (cfg : LiftedSchedule) : FoldSchedule :=
  { cfg.suffixSchedule with logBatchSize := cfg.suffixSchedule.logBatchSize + 1 }

/-- `pairedSchedule` has the same prefix widths as `cfg.suffixSchedule`. -/
theorem pairedSchedule_prefixWidth (cfg : LiftedSchedule) :
    ∀ n, (pairedSchedule cfg).prefixWidth n = cfg.suffixSchedule.prefixWidth n
  | 0 => rfl
  | n + 1 => by
    change (pairedSchedule cfg).prefixWidth n + (pairedSchedule cfg).blockWidth n =
      cfg.suffixSchedule.prefixWidth n + cfg.suffixSchedule.blockWidth n
    rw [pairedSchedule_prefixWidth cfg n]
    rfl

/-- `pairedSchedule` has the same Reed–Solomon `logDimension` as `cfg`. -/
theorem pairedSchedule_logDimension (cfg : LiftedSchedule) :
    (pairedSchedule cfg).logDimension = cfg.logDimension := by
  unfold LiftedSchedule.logDimension FoldSchedule.logDimension
  change (pairedSchedule cfg).prefixWidth cfg.suffixSchedule.numBlocks +
      cfg.suffixSchedule.logTerm = _
  rw [pairedSchedule_prefixWidth]

/-- `pairedSchedule` has the same evaluation `logDomain` as `cfg`. -/
theorem pairedSchedule_logDomain (cfg : LiftedSchedule) :
    (pairedSchedule cfg).logDomain = cfg.logDomain := by
  unfold LiftedSchedule.logDomain FoldSchedule.logDomain
  change (pairedSchedule cfg).logDimension + cfg.suffixSchedule.logInvRate = _
  rw [pairedSchedule_logDimension]

/-- `pairedSchedule` satisfies the same domain rate bound as `cfg`. -/
theorem pairedSchedule_rate {d : ℕ} (cfg : LiftedSchedule)
    (hrate : cfg.logDimension + cfg.logInvRate < d) :
    (pairedSchedule cfg).logDimension + (pairedSchedule cfg).logInvRate < d := by
  rw [pairedSchedule_logDimension]; exact hrate

/-- Cast a `Fin (2 ^ (pairedSchedule cfg).logBatchSize)` lane index to its quotient lane in
`cfg.suffixSchedule`. -/
def pairedLaneDiv2 (cfg : LiftedSchedule) (lane : Fin (2 ^ (pairedSchedule cfg).logBatchSize)) :
    Fin (2 ^ cfg.suffixSchedule.logBatchSize) :=
  ⟨lane.val / 2, by
    have hlt : lane.val < 2 ^ cfg.suffixSchedule.logBatchSize * 2 :=
      Nat.lt_of_lt_of_eq lane.isLt (Nat.pow_succ 2 cfg.suffixSchedule.logBatchSize)
    omega⟩

/-- Transport a multilinear input from `cfg.logDimension` to `(pairedSchedule cfg).logDimension`. -/
def castPairedDim {L : Type} [Field L] (cfg : LiftedSchedule) (t : Input L 1 cfg.logDimension) :
    Input L 1 (pairedSchedule cfg).logDimension :=
  (pairedSchedule_logDimension cfg).symm ▸ t

private theorem encode_castPairedDim_aux {L : Type} [Field L] (β : ℕ → L)
    {n₁ n₂ : ℕ} (h : n₁ = n₂) (t : Input L 1 n₁) (x : L) :
    encode β (h ▸ t) x = encode β t x := by
  subst h; rfl

section PairingAlgebra

variable {L : Type} [Field L]

/-- `encode` commutes with `castPairedDim`. -/
theorem encode_castPairedDim (β : ℕ → L) (cfg : LiftedSchedule) (t : Input L 1 cfg.logDimension)
    (x : L) : encode β (castPairedDim cfg t) x = encode β t x :=
  encode_castPairedDim_aux β (pairedSchedule_logDimension cfg).symm t x

/-- `lagrangeCoeffs` commutes with `castPairedDim`. -/
theorem lagrangeCoeffs_castPairedDim (cfg : LiftedSchedule) (t : Input L 1 cfg.logDimension)
    (j : ℕ) : lagrangeCoeffs (castPairedDim cfg t) j = lagrangeCoeffs t j := by
  have h : ∀ {n₁ n₂ : ℕ} (he : n₁ = n₂) (u : Input L 1 n₁),
      lagrangeCoeffs (he ▸ u) j = lagrangeCoeffs u j := by
    rintro n₁ _ rfl u; rfl
  exact h (pairedSchedule_logDimension cfg).symm t

/-- `castPairedDim` is injective. -/
theorem castPairedDim_injective (cfg : LiftedSchedule) :
    Function.Injective (castPairedDim (L := L) cfg) := by
  have h : ∀ {n₁ n₂ : ℕ} (he : n₁ = n₂) (u v : Input L 1 n₁), he ▸ u = he ▸ v → u = v := by
    rintro n₁ _ rfl u v heq; exact heq
  intro u v heq
  exact h (pairedSchedule_logDimension cfg).symm u v heq

/-- Reading a virtual oracle lane at `γ = some 0` agrees with `γ = none`. -/
theorem readVirtualOracleLane_some_zero (cfg : LiftedSchedule) (i : Fin cfg.oracles.length)
    (later : ℕ) (vals : Fin (2 ^ cfg.oracles[i].logBatchSize) → L) :
    readVirtualOracleLane (cfg := cfg) i (some 0) later vals =
      readVirtualOracleLane (cfg := cfg) i none later vals := by
  unfold readVirtualOracleLane
  dsimp only
  simp only [Fin.getElem_fin]
  generalize cfg.oracles[i.val].logEarlyBatchSize = e
  rcases e with _ | _ | k
  · rfl
  · simp [pow_one]
  · rfl

/-- `virtualInterleavedWord` at `γ = some 0` agrees with `γ = none`. -/
theorem virtualInterleavedWord_some_zero (proj : ℕ → L → L) (cfg : LiftedSchedule)
    (d : (multiOracleBundle L cfg).Data) :
    virtualInterleavedWord proj cfg (some 0) d = virtualInterleavedWord proj cfg none d := by
  funext x lane
  unfold virtualInterleavedWord
  dsimp only
  split_ifs with h
  · exact readVirtualOracleLane_some_zero cfg ⟨_, h⟩ _ _
  · rfl

/-- `readVirtualOracleLane` is affine-linear in the 1-bit mask challenge `γ`. -/
theorem readVirtualOracleLane_linear (cfg : LiftedSchedule) (i : Fin cfg.oracles.length)
    (γ : L) (later : ℕ) (vals : Fin (2 ^ cfg.oracles[i].logBatchSize) → L) :
    (1 - γ) * readVirtualOracleLane (cfg := cfg) i (some 0) later vals +
        γ * readVirtualOracleLane (cfg := cfg) i (some 1) later vals =
      readVirtualOracleLane (cfg := cfg) i (some γ) later vals := by
  unfold readVirtualOracleLane
  dsimp only
  simp only [Fin.getElem_fin]
  cases (cfg.oracles[i.val]'i.isLt).logEarlyBatchSize with
  | zero => simp only; ring
  | succ k =>
    cases k with
    | zero => simp only; ring
    | succ k' => simp only; ring

/-- 2-lane virtual word pairing `virtualInterleavedWord ... (some 0)` (even lanes) and
`virtualInterleavedWord ... (some 1)` (odd lanes). -/
def virtualMaskedPairWord (proj : ℕ → L → L) (cfg : LiftedSchedule)
    (d : (multiOracleBundle L cfg).Data) :
    L → Fin (2 ^ (pairedSchedule cfg).logBatchSize) → L :=
  fun x lane =>
    let u := pairedLaneDiv2 cfg lane
    if lane.val % 2 = 0 then virtualInterleavedWord proj cfg (some 0) d x u
    else virtualInterleavedWord proj cfg (some 1) d x u

/-- Folding `virtualMaskedPairWord` by `γ` via `foldLaneStep` yields
`virtualInterleavedWord ... (some γ)`. -/
theorem foldLaneStep_virtualMaskedPairWord (proj : ℕ → L → L) (cfg : LiftedSchedule)
    (d : (multiOracleBundle L cfg).Data) (γ : L) :
    foldLaneStep γ (fun (k : Fin (2 ^ (cfg.suffixSchedule.logBatchSize + 1))) (x : L) =>
      virtualMaskedPairWord proj cfg d x k) =
    fun u x => virtualInterleavedWord proj cfg (some γ) d x u := by
  funext u x
  unfold foldLaneStep binaryLineFold virtualMaskedPairWord pairedLaneDiv2
  simp only [smul_eq_mul, Nat.mul_mod_right, ↓reduceIte,
    Nat.mul_div_right _ (by decide : 0 < 2),
    show (2 * u.val + 1) % 2 ≠ 0 by omega,
    show (2 * u.val + 1) / 2 = u.val by omega, Fin.eta]
  unfold virtualInterleavedWord
  dsimp only
  split_ifs with h
  · exact readVirtualOracleLane_linear cfg ⟨_, h⟩ γ _ _
  · ring

/-- Helper: `foldedWitnessInput` of a single family of local tables (no mask). -/
def singleTableInput [DecidableEq L] (cfg : LiftedSchedule)
    (tbls : (i : Fin cfg.oracles.length) → LocalTable L cfg i) :
    Input L 1 cfg.totalSuffixRounds :=
  foldedWitnessInput cfg ⟨tbls, fun _ => none⟩ none

/-- `foldedWitnessInput cfg w none` equals `singleTableInput cfg w.message`. -/
theorem foldedWitnessInput_none_eq [DecidableEq L] (cfg : LiftedSchedule)
    (w : LiftedWitness L cfg) :
    foldedWitnessInput cfg w none = singleTableInput cfg w.message := by
  apply input_eq_of_lagrangeCoeffs_eq
  intro idx
  rw [singleTableInput, lagrangeCoeffs_foldedWitnessInput, lagrangeCoeffs_foldedWitnessInput]
  rfl

/-- `foldedWitnessInput cfg w (some 0)` equals `singleTableInput cfg w.message`. -/
theorem foldedWitnessInput_some_zero_eq [DecidableEq L] (cfg : LiftedSchedule)
    (w : LiftedWitness L cfg) :
    foldedWitnessInput cfg w (some 0) = singleTableInput cfg w.message := by
  apply input_eq_of_lagrangeCoeffs_eq
  intro idx
  rw [singleTableInput, lagrangeCoeffs_foldedWitnessInput, lagrangeCoeffs_foldedWitnessInput]
  dsimp only
  split_ifs with h
  · congr 1
    funext x
    unfold foldedLocalMessage
    cases w.mask ⟨_, h⟩ <;> simp
  · rfl

/-- `foldedWitnessInput cfg w (some 1)` equals `singleTableInput cfg w.maskOrMessage`. -/
theorem foldedWitnessInput_some_one_eq [DecidableEq L] (cfg : LiftedSchedule)
    (w : LiftedWitness L cfg) :
    foldedWitnessInput cfg w (some 1) = singleTableInput cfg w.maskOrMessage := by
  apply input_eq_of_lagrangeCoeffs_eq
  intro idx
  rw [singleTableInput, lagrangeCoeffs_foldedWitnessInput, lagrangeCoeffs_foldedWitnessInput]
  dsimp only
  split_ifs with h
  · congr 1
    funext x
    unfold foldedLocalMessage LiftedWitness.maskOrMessage
    cases hm : w.mask ⟨_, h⟩ <;> simp [hm]
  · rfl

/-- Paired `(message, mask)` witness input for `pairedSchedule cfg`. -/
def pairedWitnessInput [DecidableEq L] (cfg : LiftedSchedule) (w : LiftedWitness L cfg) :
    Input L 1 (pairedSchedule cfg).totalRounds :=
  inputOfLanes (pairedSchedule cfg) fun lane =>
    let u := pairedLaneDiv2 cfg lane
    castPairedDim cfg <|
      if lane.val % 2 = 0 then
        laneSlice cfg.suffixSchedule (foldedWitnessInput cfg w (some 0)) u
      else
        laneSlice cfg.suffixSchedule (foldedWitnessInput cfg w (some 1)) u

/-- Honest encoding of `pairedWitnessInput cfg w` equals `virtualMaskedPairWord` of
`encodeMultiOracle β cfg w`. -/
theorem encodeInterleaved_pairedWitnessInput [DecidableEq L] (β : ℕ → L) (cfg : LiftedSchedule)
    (hProfile : cfg.hasOpeningProfile = true) (w : LiftedWitness L cfg) (hw : w.matchesLayout)
    (x : L) (lane : Fin (2 ^ (pairedSchedule cfg).logBatchSize)) :
    encodeInterleaved β (pairedSchedule cfg) (pairedWitnessInput cfg w) x lane =
      virtualMaskedPairWord (iteratedQuotient β) cfg (encodeMultiOracle β cfg w) x lane := by
  rw [encodeInterleaved_eq_encode_laneSlice, pairedWitnessInput, laneSlice_inputOfLanes,
    encode_castPairedDim]
  unfold virtualMaskedPairWord
  dsimp only
  split_ifs
  · rw [← encodeInterleaved_eq_encode_laneSlice,
      virtualInterleavedWord_encodeMultiOracle β cfg hProfile w hw (some 0)]
  · rw [← encodeInterleaved_eq_encode_laneSlice,
      virtualInterleavedWord_encodeMultiOracle β cfg hProfile w hw (some 1)]

end PairingAlgebra

/-! ### Multi-oracle proximity predicates, 1-bit mask error bound, and uniqueness -/

section Proximity

variable {L : Type} [Field L] [Fintype L] [DecidableEq L]
variable (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q] [hF₂ : Fact (Fintype.card 𝔽q = 2)] [Algebra 𝔽q L]
variable {d : ℕ} [NeZero d] (β' : Fin d → L) [Fact (LinearIndependent 𝔽q β')]
variable [Fact (β' 0 = 1)]

omit [Fintype 𝔽q] hF₂ in
local instance instFactPrimeRingCharPair [Finite 𝔽q] : Fact (Nat.Prime (ringChar 𝔽q)) :=
  ⟨CharP.prime_ringChar 𝔽q⟩

variable (cfg : LiftedSchedule) [NeZero cfg.logDimension] [NeZero cfg.logInvRate]
variable (hrate : cfg.logDimension + cfg.logInvRate < d) (β : ℕ → L)

omit [Field L] [Fintype L] [DecidableEq L] [Field 𝔽q] [Fintype 𝔽q] hF₂ [Algebra 𝔽q L]
  [NeZero d] [Fact (LinearIndependent 𝔽q β')] [Fact (β' 0 = 1)] [NeZero cfg.logInvRate] in
/-- `NeZero` witness for `(pairedSchedule cfg).logDimension`. -/
theorem pairedSchedule_logDimension_neZero : NeZero (pairedSchedule cfg).logDimension := by
  rw [pairedSchedule_logDimension]; infer_instance

omit [Field L] [Fintype L] [DecidableEq L] [Field 𝔽q] [Fintype 𝔽q] hF₂ [Algebra 𝔽q L]
  [NeZero d] [Fact (LinearIndependent 𝔽q β')] [Fact (β' 0 = 1)] [NeZero cfg.logInvRate] in
local instance instNeZeroPairedDim : NeZero (pairedSchedule cfg).logDimension :=
  pairedSchedule_logDimension_neZero cfg

/-- Per-oracle unique-decoding proximity on oracle `i`'s native smaller domain `S⁽Δᵢ⁾`. -/
def CloseToLocalOracle (data : (multiOracleBundle L cfg).Data) (w : LiftedWitness L cfg)
    (i : Fin cfg.oracles.length) (hLift : cfg.oracles[i].logLift ≤ cfg.logDimension) : Prop :=
  2 * hammingDist
      (fun y : sDomain 𝔽q β' hrate ⟨cfg.oracles[i].logLift, by omega⟩ => data i y.val)
      (fun y : sDomain 𝔽q β' hrate ⟨cfg.oracles[i].logLift, by omega⟩ =>
        encodeLocalOracle β cfg i (w.message i) (w.mask i) y.val) <
    codeDistance 𝔽q β' (h_ℓ_add_R_rate := hrate) ⟨cfg.oracles[i].logLift, by omega⟩

/-- **Multi-oracle unique-decoding proximity predicate**: `w` matches the mask layout of `cfg`, and
the virtual interleaved word (or 2-lane `(message, mask)` pair when `cfg.isMasked`) is within
unique-decoding radius of the honest encoding of `w` on `S⁽⁰⁾`. -/
def CloseToMultiOracle (data : (multiOracleBundle L cfg).Data) (w : LiftedWitness L cfg) : Prop :=
  w.matchesLayout ∧
    if cfg.isMasked then
      CloseToInterleaved 𝔽q β' (pairedSchedule cfg) (pairedSchedule_rate cfg hrate) β
        (virtualMaskedPairWord (iteratedQuotient β) cfg data) (pairedWitnessInput cfg w)
    else
      CloseToInterleaved 𝔽q β' cfg.suffixSchedule hrate β
        (virtualInterleavedWord (iteratedQuotient β) cfg none data) (foldedWitnessInput cfg w none)

/-- **1-bit mask proximity bad event**: the paired `(message, mask)` virtual word has no close
interleaved codeword in `code 0`, yet folding by `γ` yields a close interleaved codeword. -/
def MaskStepBadEvent (data : (multiOracleBundle L cfg).Data) (γ : L) : Prop :=
  ¬ HasCloseInterleavedCodeword 𝔽q β' (pairedSchedule cfg) (pairedSchedule_rate cfg hrate) 0
      (Nat.zero_le _) ![] (virtualMaskedPairWord (iteratedQuotient β) cfg data) ∧
    HasCloseInterleavedCodeword 𝔽q β' cfg.suffixSchedule hrate 0 (Nat.zero_le _) ![]
      (virtualInterleavedWord (iteratedQuotient β) cfg (some γ) data)

omit [Fintype L] [DecidableEq L] [Fact (β' 0 = 1)] [NeZero cfg.logDimension]
  [NeZero cfg.logInvRate] in
/-- Helper transporting `sDomain ... 0` across equal log-dimensions. -/
def sDomainPairEquivAux {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (hr₁ : n₁ + cfg.logInvRate < d) (hr₂ : n₂ + cfg.logInvRate < d) :
    sDomain 𝔽q β' hr₁ 0 ≃ sDomain 𝔽q β' hr₂ 0 := by
  subst h; exact Equiv.refl _

/-- Canonical equivalence between `sDomain ... hrate 0` and `sDomain ... (pairedSchedule_rate) 0`.
-/
def sDomainPairEquiv :
    sDomain 𝔽q β' hrate 0 ≃ sDomain 𝔽q β' (pairedSchedule_rate cfg hrate) 0 :=
  sDomainPairEquivAux 𝔽q β' cfg (pairedSchedule_logDimension cfg).symm hrate
    (pairedSchedule_rate cfg hrate)

omit hF₂ [Fact (β' 0 = 1)] [NeZero cfg.logDimension] [NeZero cfg.logInvRate] in
/-- `sDomainPairEquiv` preserves the underlying field element in `L`. -/
theorem coe_sDomainPairEquiv (x : sDomain 𝔽q β' hrate 0) :
    ((sDomainPairEquiv 𝔽q β' cfg hrate x : sDomain 𝔽q β' (pairedSchedule_rate cfg hrate) 0) : L) =
      x.val := by
  have h : ∀ {n₁ n₂ : ℕ} (he : n₁ = n₂) (hr₁ : n₁ + cfg.logInvRate < d)
      (hr₂ : n₂ + cfg.logInvRate < d) (z : sDomain 𝔽q β' hr₁ 0),
      ((sDomainPairEquivAux 𝔽q β' cfg he hr₁ hr₂ z : sDomain 𝔽q β' hr₂ 0) : L) = z.val := by
    rintro n₁ _ rfl hr₁ hr₂ z; rfl
  exact h (pairedSchedule_logDimension cfg).symm hrate (pairedSchedule_rate cfg hrate) x

omit hF₂ [Fact (β' 0 = 1)] [NeZero cfg.logDimension] [NeZero cfg.logInvRate] in
/-- `(sDomainPairEquiv).symm` preserves the underlying field element in `L`. -/
theorem coe_sDomainPairEquiv_symm (y : sDomain 𝔽q β' (pairedSchedule_rate cfg hrate) 0) :
    (((sDomainPairEquiv 𝔽q β' cfg hrate).symm y : sDomain 𝔽q β' hrate 0) : L) = y.val := by
  have h := coe_sDomainPairEquiv 𝔽q β' cfg hrate ((sDomainPairEquiv 𝔽q β' cfg hrate).symm y)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

omit [Fact (β' 0 = 1)] [NeZero cfg.logDimension] in
/-- `codeDistance 0` is identical for `pairedSchedule cfg` and `cfg.suffixSchedule`. -/
theorem codeDistance_pairedSchedule_zero :
    codeDistance 𝔽q β' (h_ℓ_add_R_rate := pairedSchedule_rate cfg hrate) 0 =
      codeDistance 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 := by
  rw [codeDistance_eq 𝔽q β' (h_ℓ_add_R_rate := pairedSchedule_rate cfg hrate) 0 (Nat.zero_le _),
    codeDistance_eq 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 (Nat.zero_le _)]
  simp only [Fin.val_zero, Nat.sub_zero, pairedSchedule_logDimension]

omit [Fact (β' 0 = 1)] [NeZero cfg.logDimension] in
/-- `udrAgreementThreshold` is identical for `pairedSchedule cfg` and `cfg.suffixSchedule`. -/
theorem udrAgreementThreshold_pairedSchedule :
    udrAgreementThreshold 𝔽q β' (pairedSchedule cfg) (pairedSchedule_rate cfg hrate) =
      udrAgreementThreshold 𝔽q β' cfg.suffixSchedule hrate := by
  unfold udrAgreementThreshold
  rw [codeDistance_pairedSchedule_zero 𝔽q β' cfg hrate,
    Fintype.card_congr (sDomainPairEquiv 𝔽q β' cfg hrate).symm]

omit [Fact (β' 0 = 1)] [NeZero cfg.logDimension] in
variable [SampleableType L] in
/-- **1-bit mask proximity error bound**: a uniform mask challenge `γ ← $ᵗ L` triggers
`MaskStepBadEvent` with probability at most `2 ^ cfg.logDomain / |L|`, proved directly from
`BinaryBasefold.Scheduled.prob_laneStepBadEvent_le`. -/
theorem prob_maskStepBadEvent_le (data : (multiOracleBundle L cfg).Data) :
    Pr{let γ ← $ᵗ L}[MaskStepBadEvent 𝔽q β' cfg hrate β data γ] ≤
      2 ^ cfg.logDomain / Fintype.card L := by
  have hj : 0 < (pairedSchedule cfg).logBatchSize := by
    change 0 < cfg.suffixSchedule.logBatchSize + 1; omega
  have hpr := prob_laneStepBadEvent_le 𝔽q β' (pairedSchedule cfg) (pairedSchedule_rate cfg hrate)
    hj ![] (virtualMaskedPairWord (iteratedQuotient β) cfg data)
  rw [pairedSchedule_logDomain] at hpr
  refine (prEvent_mono ($ᵗ L) _
    (LaneStepBadEvent 𝔽q β' (pairedSchedule cfg) (pairedSchedule_rate cfg hrate) 0 hj ![]
      (virtualMaskedPairWord (iteratedQuotient β) cfg data)) fun γ hbad => ?_).trans hpr
  refine ⟨hbad.1, ?_⟩
  obtain ⟨c, hc_mem, hc_card⟩ := hbad.2
  have hsub : (pairedSchedule cfg).logBatchSize - 1 = cfg.suffixSchedule.logBatchSize := by
    change cfg.suffixSchedule.logBatchSize + 1 - 1 = _; omega
  let e := sDomainPairEquiv 𝔽q β' cfg hrate
  let cPair : Fin (2 ^ ((pairedSchedule cfg).logBatchSize - 1)) →
      sDomain 𝔽q β' (pairedSchedule_rate cfg hrate) 0 → L :=
    fun u y => c (u.cast (by rw [hsub, Nat.sub_zero])) (e.symm y)
  have hcPair_mem : ∀ u, cPair u ∈
      code 𝔽q β' (h_ℓ_add_R_rate := pairedSchedule_rate cfg hrate) 0 := by
    intro u
    obtain ⟨p, hp_deg, hp_eval⟩ := ReedSolomon.mem_code_iff_eval.mp (hc_mem _)
    refine ReedSolomon.mem_code_iff_eval.mpr ⟨p, ?_, fun y => ?_⟩
    · rw [pairedSchedule_logDimension]; exact hp_deg
    · have hval : (e.symm y).val = y.val := coe_sDomainPairEquiv_symm 𝔽q β' cfg hrate y
      have hev := hp_eval (e.symm y)
      change p.eval y.val = c (u.cast (by rw [hsub, Nat.sub_zero])) (e.symm y)
      rw [← hval]
      exact hev
  refine ⟨cPair, hcPair_mem, ?_⟩
  rw [udrAgreementThreshold_pairedSchedule 𝔽q β' cfg hrate]
  refine hc_card.trans ?_
  refine Finset.card_le_card_of_injOn (fun x => e x) (fun x hx => ?_)
    (fun x₁ _ x₂ _ h => e.injective h)
  rw [Finset.mem_coe, mem_familyAgreementSet] at hx ⊢
  intro u
  have hres : residualLanes (pairedSchedule cfg).logBatchSize
      (fun y : sDomain 𝔽q β' (pairedSchedule_rate cfg hrate) 0 =>
        virtualMaskedPairWord (iteratedQuotient β) cfg data y)
      hj (Fin.snoc ![] γ) u (e x) =
      virtualInterleavedWord (iteratedQuotient β) cfg (some γ) data x.val
        (u.cast (by rw [hsub])) := by
    rw [residualLanes_snoc]
    have hfold := congrFun (congrFun
      (foldLaneStep_virtualMaskedPairWord (iteratedQuotient β) cfg data γ)
      (u.cast (by rw [hsub]))) x.val
    have hxval : (e x).val = x.val := coe_sDomainPairEquiv 𝔽q β' cfg hrate x
    simpa [foldLaneStep, residualLanes, binaryLineFold, hxval] using hfold
  rw [hres]
  have hxu := hx (u.cast (by rw [hsub, Nat.sub_zero]))
  change c (u.cast (by rw [hsub, Nat.sub_zero])) (e.symm (e x)) = _
  rw [Equiv.symm_apply_apply]
  exact hxu

omit [Fintype L] [Fintype 𝔽q] hF₂ [Fact (LinearIndependent 𝔽q β')] [Fact (β' 0 = 1)]
  [NeZero cfg.logDimension] [NeZero cfg.logInvRate] in
/-- `singleTableInput cfg` is injective on families of local tables under `hasOpeningProfile`. -/
theorem singleTableInput_injective (hProfile : cfg.hasOpeningProfile = true)
    {t₁ t₂ : (i : Fin cfg.oracles.length) → LocalTable L cfg i}
    (heq : singleTableInput cfg t₁ = singleTableInput cfg t₂) : t₁ = t₂ := by
  funext i y
  have hprof := cfg.opening_profile_oracle hProfile i
  have hLift : cfg.oracles[i].logLift ≤ cfg.logDimension := hprof.1
  have hLater := cfg.logLaterBatchSize_le_maxLater i
  let unused := cfg.xVariableCount - cfg.messageLogLength cfg.oracles[i]
  let xVal := y.val * 2 ^ unused
  let idxVal := xVal * 2 ^ cfg.logOracleCount + i.val
  have hsum : cfg.messageLogLength cfg.oracles[i] + unused = cfg.xVariableCount := by
    dsimp only [unused, LiftedSchedule.messageLogLength, LiftedSchedule.xVariableCount]; omega
  have hxlt : xVal < 2 ^ cfg.xVariableCount := by
    dsimp only [xVal]; rw [← hsum, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right y.isLt (Nat.two_pow_pos _)
  have hilt : i.val < 2 ^ cfg.logOracleCount := lt_of_lt_of_le i.isLt cfg.numOracles_le_pow
  have hidx_lt : idxVal < 2 ^ cfg.totalSuffixRounds := by
    have htr : cfg.totalSuffixRounds = cfg.logOracleCount + cfg.xVariableCount := by
      dsimp only [LiftedSchedule.totalSuffixRounds, FoldSchedule.totalRounds,
        LiftedSchedule.suffixSchedule, LiftedSchedule.xVariableCount, LiftedSchedule.logDimension]
      omega
    rw [htr, Nat.pow_add, Nat.mul_comm]
    calc
      idxVal < xVal * 2 ^ cfg.logOracleCount + 2 ^ cfg.logOracleCount :=
        Nat.add_lt_add_left hilt _
      _ = (xVal + 1) * 2 ^ cfg.logOracleCount := by ring
      _ ≤ 2 ^ cfg.xVariableCount * 2 ^ cfg.logOracleCount := Nat.mul_le_mul_right _ hxlt
  have hcoeff := congrArg (fun t => lagrangeCoeffs t idxVal) heq
  rw [singleTableInput, singleTableInput,
    lagrangeCoeffs_foldedWitnessInput cfg _ none ⟨idxVal, hidx_lt⟩,
    lagrangeCoeffs_foldedWitnessInput cfg _ none ⟨idxVal, hidx_lt⟩] at hcoeff
  dsimp only at hcoeff
  have hmod : idxVal % 2 ^ cfg.logOracleCount = i.val := by
    dsimp only [idxVal]; rw [Nat.mul_comm xVal, Nat.mul_add_mod, Nat.mod_eq_of_lt hilt]
  have hdiv : idxVal / 2 ^ cfg.logOracleCount = xVal := by
    dsimp only [idxVal]
    rw [Nat.mul_comm xVal, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hilt, Nat.add_zero]
  rw [hmod, hdiv, dite_eq_left i.isLt, dite_eq_left i.isLt] at hcoeff
  have hrep_add : (unused - cfg.oracles[i].logLift) + cfg.oracles[i].logLift = unused := by
    dsimp only [unused, LiftedSchedule.messageLogLength, LiftedSchedule.xVariableCount]; omega
  have hrep_mod : (xVal / 2 ^ (unused - cfg.oracles[i].logLift)) %
      2 ^ cfg.oracles[i].logLift = 0 := by
    have hx_eq : xVal = (y.val * 2 ^ cfg.oracles[i].logLift) *
        2 ^ (unused - cfg.oracles[i].logLift) := by
      dsimp only [xVal]
      conv_lhs => rw [← hrep_add, Nat.pow_add]
      ring
    rw [hx_eq, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.mul_mod_left]
  have hx_div : xVal / 2 ^ unused = y.val := by
    dsimp only [xVal]; exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)
  unfold liftedOracleMessage foldedLocalMessage at hcoeff
  simp only [Fin.getElem_fin] at hrep_mod hx_div hcoeff ⊢
  change (if (xVal / 2 ^ (unused - cfg.oracles[i.val].logLift)) %
        2 ^ cfg.oracles[i.val].logLift = 0 then
      if h : xVal / 2 ^ unused < 2 ^ cfg.messageLogLength cfg.oracles[i.val] then
        t₁ i ⟨xVal / 2 ^ unused, h⟩ else 0
    else 0) =
    (if (xVal / 2 ^ (unused - cfg.oracles[i.val].logLift)) %
        2 ^ cfg.oracles[i.val].logLift = 0 then
      if h : xVal / 2 ^ unused < 2 ^ cfg.messageLogLength cfg.oracles[i.val] then
        t₂ i ⟨xVal / 2 ^ unused, h⟩ else 0
    else 0) at hcoeff
  have hy' : y.val < 2 ^ cfg.messageLogLength cfg.oracles[i.val] := y.isLt
  rw [ite_eq_left hrep_mod, ite_eq_left hrep_mod, hx_div, dite_eq_left hy', dite_eq_left hy']
    at hcoeff
  exact hcoeff

/-- **`CloseToMultiOracle` uniquely determines the witness `w`**. -/
theorem closeToMultiOracle_unique (hbasis : ∀ j : Fin d, β j = β' j)
    (hProfile : cfg.hasOpeningProfile = true)
    {data : (multiOracleBundle L cfg).Data} {w₁ w₂ : LiftedWitness L cfg}
    (h₁ : CloseToMultiOracle 𝔽q β' cfg hrate β data w₁)
    (h₂ : CloseToMultiOracle 𝔽q β' cfg hrate β data w₂) : w₁ = w₂ := by
  obtain ⟨hw₁, hc₁⟩ := h₁
  obtain ⟨hw₂, hc₂⟩ := h₂
  cases hm : cfg.isMasked with
  | false =>
    simp only [hm, Bool.false_eq_true, ↓reduceIte] at hc₁ hc₂
    have ht := closeToInterleaved_unique 𝔽q β' cfg.suffixSchedule hrate β hbasis hc₁ hc₂
    rw [foldedWitnessInput_none_eq, foldedWitnessInput_none_eq] at ht
    have hmsg := singleTableInput_injective cfg hProfile ht
    have hmask : w₁.mask = w₂.mask := by
      funext i
      have h0 : cfg.oracles[i].logEarlyBatchSize = 0 := by
        have hle := cfg.logEarlyBatchSize_le_maxEarly i
        have hmax0 : cfg.maxEarly = 0 := by
          have h1 := cfg.maxEarly_le_one hProfile
          unfold LiftedSchedule.isMasked at hm
          have : cfg.maxEarly ≠ 1 := by simpa using hm
          omega
        omega
      have hn₁ : w₁.mask i = none := by
        cases hmi : w₁.mask i with
        | none => rfl
        | some _ =>
          have h := hw₁ i; rw [hmi] at h
          exact False.elim (Nat.zero_ne_one (h0.symm.trans h))
      have hn₂ : w₂.mask i = none := by
        cases hmi : w₂.mask i with
        | none => rfl
        | some _ =>
          have h := hw₂ i; rw [hmi] at h
          exact False.elim (Nat.zero_ne_one (h0.symm.trans h))
      rw [hn₁, hn₂]
    cases w₁; cases w₂; simp_all
  | true =>
    simp only [hm, ↓reduceIte] at hc₁ hc₂
    have ht := closeToInterleaved_unique 𝔽q β' (pairedSchedule cfg) (pairedSchedule_rate cfg hrate)
      β hbasis hc₁ hc₂
    have hslice : ∀ (bit : Fin 2) (γ : L), (bit = 0 → γ = 0) → (bit = 1 → γ = 1) →
        foldedWitnessInput cfg w₁ (some γ) = foldedWitnessInput cfg w₂ (some γ) := by
      intro bit γ h0 h1
      apply input_eq_of_lagrangeCoeffs_eq
      intro ω
      have hpos : 0 < 2 ^ cfg.suffixSchedule.logBatchSize := Nat.two_pow_pos _
      let u : Fin (2 ^ cfg.suffixSchedule.logBatchSize) :=
        ⟨ω.val % 2 ^ cfg.suffixSchedule.logBatchSize, Nat.mod_lt _ hpos⟩
      have hdiv : ω.val / 2 ^ cfg.suffixSchedule.logBatchSize < 2 ^ cfg.logDimension := by
        rw [Nat.div_lt_iff_lt_mul hpos]
        have hlt : ω.val < 2 ^ (cfg.suffixSchedule.logBatchSize + cfg.logDimension) := ω.isLt
        rw [Nat.pow_add, Nat.mul_comm] at hlt; exact hlt
      let lane : Fin (2 ^ (pairedSchedule cfg).logBatchSize) :=
        ⟨2 * u.val + bit.val, by
          change 2 * u.val + bit.val < 2 ^ (cfg.suffixSchedule.logBatchSize + 1)
          rw [Nat.pow_succ]; have := u.isLt; have := bit.isLt; omega⟩
      have hls := congrArg (fun t => laneSlice (pairedSchedule cfg) t lane) ht
      rw [pairedWitnessInput, pairedWitnessInput, laneSlice_inputOfLanes,
        laneSlice_inputOfLanes] at hls
      have hls_un := castPairedDim_injective cfg hls
      have hls' : laneSlice cfg.suffixSchedule (foldedWitnessInput cfg w₁ (some γ)) u =
          laneSlice cfg.suffixSchedule (foldedWitnessInput cfg w₂ (some γ)) u := by
        fin_cases bit
        · have hγ := h0 rfl; subst hγ
          simpa [lane, pairedLaneDiv2, Nat.mul_mod_right,
            Nat.mul_div_right _ (by decide : 0 < 2), Fin.eta] using hls_un
        · have hγ := h1 rfl; subst hγ
          simpa [lane, pairedLaneDiv2, show (2 * u.val + 1) % 2 ≠ 0 by omega,
            show (2 * u.val + 1) / 2 = u.val by omega, Fin.eta] using hls_un
      have ha := lagrangeCoeffs_laneSlice cfg.suffixSchedule
        (foldedWitnessInput cfg w₁ (some γ)) u hdiv
      have hb := lagrangeCoeffs_laneSlice cfg.suffixSchedule
        (foldedWitnessInput cfg w₂ (some γ)) u hdiv
      rw [hls'] at ha
      have hmod : ω.val / 2 ^ cfg.suffixSchedule.logBatchSize *
          2 ^ cfg.suffixSchedule.logBatchSize + u.val = ω.val := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
      rw [hmod] at ha hb
      exact ha.symm.trans hb
    have hslice0 := hslice 0 0 (fun _ => rfl) (fun h => by cases h)
    have hslice1 := hslice 1 1 (fun h => by cases h) (fun _ => rfl)
    rw [foldedWitnessInput_some_zero_eq, foldedWitnessInput_some_zero_eq] at hslice0
    rw [foldedWitnessInput_some_one_eq, foldedWitnessInput_some_one_eq] at hslice1
    have hmsg := singleTableInput_injective cfg hProfile hslice0
    have hmsk := singleTableInput_injective cfg hProfile hslice1
    have hmask : w₁.mask = w₂.mask := by
      funext i
      have hm1 := hw₁ i; have hm2 := hw₂ i
      cases h1 : w₁.mask i with
      | none =>
        cases h2 : w₂.mask i with
        | none => rfl
        | some _ => simp [h1] at hm1; simp [h2] at hm2; omega
      | some m1 =>
        cases h2 : w₂.mask i with
        | none => simp [h1] at hm1; simp [h2] at hm2; omega
        | some m2 =>
          congr 1
          have hi := congrFun hmsk i
          simpa [LiftedWitness.maskOrMessage, h1, h2] using hi
    cases w₁; cases w₂; simp_all

omit [Fact (β' 0 = 1)] [NeZero cfg.logDimension] in
/-- In masked mode, `CloseToMultiOracle` implies `CloseToInterleaved` after folding by any 1-bit
mask challenge `γ : L`. -/
theorem closeToInterleaved_of_closeToMultiOracle_masked (hProfile : cfg.hasOpeningProfile = true)
    (hMask : cfg.isMasked = true) {data : (multiOracleBundle L cfg).Data}
    {w : LiftedWitness L cfg} (hclose : CloseToMultiOracle 𝔽q β' cfg hrate β data w) (γ : L) :
    CloseToInterleaved 𝔽q β' cfg.suffixSchedule hrate β
      (virtualInterleavedWord (iteratedQuotient β) cfg (some γ) data)
      (foldedWitnessInput cfg w (some γ)) := by
  obtain ⟨hw, hc⟩ := hclose
  simp only [hMask, ↓reduceIte] at hc
  unfold CloseToInterleaved at hc ⊢
  rw [codeDistance_pairedSchedule_zero 𝔽q β' cfg hrate] at hc
  let e := sDomainPairEquiv 𝔽q β' cfg hrate
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 ?_) hc
  refine Finset.card_le_card_of_injOn (fun y => e y) (fun y hy => ?_)
    (fun y₁ _ y₂ _ h => e.injective h)
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  intro heq
  apply hy
  funext u
  have hyval : (e y).val = y.val := coe_sDomainPairEquiv 𝔽q β' cfg hrate y
  have h0 : virtualInterleavedWord (iteratedQuotient β) cfg (some 0) data y.val u =
      encodeInterleaved β cfg.suffixSchedule (foldedWitnessInput cfg w (some 0)) y.val u := by
    let lane0 : Fin (2 ^ (pairedSchedule cfg).logBatchSize) :=
      ⟨2 * u.val, by
        change 2 * u.val < 2 ^ (cfg.suffixSchedule.logBatchSize + 1)
        rw [Nat.pow_succ]; have := u.isLt; omega⟩
    have h := congrFun heq lane0
    rw [hyval, encodeInterleaved_pairedWitnessInput β cfg hProfile w hw y.val lane0] at h
    simpa [virtualMaskedPairWord, pairedLaneDiv2, lane0, Nat.mul_mod_right,
      Nat.mul_div_right _ (by decide : 0 < 2), Fin.eta,
      virtualInterleavedWord_encodeMultiOracle β cfg hProfile w hw (some 0)] using h
  have hmod1 : (2 * u.val + 1) % 2 ≠ 0 := by omega
  have hdiv1 : (2 * u.val + 1) / 2 = u.val := by omega
  have h1 : virtualInterleavedWord (iteratedQuotient β) cfg (some 1) data y.val u =
      encodeInterleaved β cfg.suffixSchedule (foldedWitnessInput cfg w (some 1)) y.val u := by
    let lane1 : Fin (2 ^ (pairedSchedule cfg).logBatchSize) :=
      ⟨2 * u.val + 1, by
        change 2 * u.val + 1 < 2 ^ (cfg.suffixSchedule.logBatchSize + 1)
        rw [Nat.pow_succ]; have := u.isLt; omega⟩
    have h := congrFun heq lane1
    rw [hyval, encodeInterleaved_pairedWitnessInput β cfg hProfile w hw y.val lane1] at h
    have hpair_u : pairedLaneDiv2 cfg lane1 = u := Fin.ext (by simp [pairedLaneDiv2, lane1, hdiv1])
    simp only [virtualMaskedPairWord, lane1, ite_eq_right hmod1, hpair_u] at h
    rw [virtualInterleavedWord_encodeMultiOracle β cfg hProfile w hw (some 1)] at h
    exact h
  have hlhs := congrFun (congrFun
    (foldLaneStep_virtualMaskedPairWord (iteratedQuotient β) cfg data γ) u) y.val
  have hrhs := congrFun (congrFun
    (foldLaneStep_virtualMaskedPairWord (iteratedQuotient β) cfg (encodeMultiOracle β cfg w) γ) u)
    y.val
  rw [← virtualInterleavedWord_encodeMultiOracle β cfg hProfile w hw (some γ) y.val u,
    ← hlhs, ← hrhs]
  have hpair0 : pairedLaneDiv2 cfg ⟨2 * u.val, by
      change 2 * u.val < 2 ^ (cfg.suffixSchedule.logBatchSize + 1)
      rw [Nat.pow_succ]; have := u.isLt; omega⟩ = u :=
    Fin.ext (by simp [pairedLaneDiv2, Nat.mul_div_right _ (by decide : 0 < 2)])
  have hpair1 : pairedLaneDiv2 cfg ⟨2 * u.val + 1, by
      change 2 * u.val + 1 < 2 ^ (cfg.suffixSchedule.logBatchSize + 1)
      rw [Nat.pow_succ]; have := u.isLt; omega⟩ = u :=
    Fin.ext (by simp [pairedLaneDiv2, hdiv1])
  simp only [foldLaneStep, binaryLineFold, smul_eq_mul, virtualMaskedPairWord,
    Nat.mul_mod_right, ↓reduceIte, ite_eq_right hmod1, hpair0, hpair1]
  rw [h0, h1, ← virtualInterleavedWord_encodeMultiOracle β cfg hProfile w hw (some 0),
    ← virtualInterleavedWord_encodeMultiOracle β cfg hProfile w hw (some 1)]

end Proximity

end

end Binius.BinaryBasefold.LiftedMultiOpening
