/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.BinaryBasefold.LiftedMultiOpening.Layout

/-!
# Honest multi-oracle encoding and lifted table identities

This module connects local per-oracle witness tables (`LiftedWitness`) and per-oracle additive-NTT
encodings (`encodeMultiOracle`) to the lifted single-table witness (`foldedWitnessInput`) and
combined multiplier sequence (`combinedMultiplierSeq`) consumed by
`Binius.BinaryBasefold.Scheduled.scheduledBasefold`:

* `foldedWitnessInput` constructs the combined lifted multilinear witness computably via
  `CPoly.CMvPolynomial.MLE`.
* `tableInnerProduct_combinedMultiplier_eq_relationSum` proves that the lifted product-sum matches
  the local relation sum (or its linear 1-bit mask interpolation `(1 - γ) · s + γ · s_mask`).
* `virtualInterleavedWord_encodeMultiOracle` proves that the lazy virtual interleaving of honest
  per-oracle encodings `encodeMultiOracle β cfg w` equals
  `encodeInterleaved β cfg.suffixSchedule (foldedWitnessInput cfg w γ)` pointwise over any field
  `L` and any basis sequence `β : ℕ → L`.

## Main definitions

* `Binius.BinaryBasefold.LiftedMultiOpening.liftedOracleMessage`,
  `Binius.BinaryBasefold.LiftedMultiOpening.liftedOracleTransparent`: lifted per-oracle sequences.
* `Binius.BinaryBasefold.LiftedMultiOpening.foldedLocalMessage`,
  `Binius.BinaryBasefold.LiftedMultiOpening.combinedMultiplierSeq`,
  `Binius.BinaryBasefold.LiftedMultiOpening.foldedWitnessInput`: combined multiplier and witness.
* `Binius.BinaryBasefold.LiftedMultiOpening.encodeLocalOracle`,
  `Binius.BinaryBasefold.LiftedMultiOpening.encodeMultiOracle`: honest per-oracle encoding.

## Main statements

* `Binius.BinaryBasefold.LiftedMultiOpening.sum_liftedOracle_mul`: per-oracle lifted inner product
  equals the local inner product.
* `Binius.BinaryBasefold.LiftedMultiOpening.tableInnerProduct_combinedMultiplier_eq_relationSum`:
  combined lifted inner product equals the local (or mask-folded) relation sum.
* `Binius.BinaryBasefold.LiftedMultiOpening.virtualInterleavedWord_encodeMultiOracle`: virtual
  interleaving of `encodeMultiOracle` equals `encodeInterleaved` of `foldedWitnessInput`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Section 4.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.BinaryBasefold.LiftedMultiOpening

open Binius.BinaryBasefold Binius.BinaryBasefold.Scheduled
open Sumcheck (Input)
open scoped BigOperators

variable {L : Type} [Field L] [DecidableEq L]

/-! ### Lifted multiplier, folded witness, and honest per-oracle encoding -/

/-- Lifted message sequence of one oracle over `(later, j)` coordinates. -/
def liftedOracleMessage (cfg : LiftedSchedule) (layout : OracleLayout)
    (msg : Fin (2 ^ cfg.messageLogLength layout) → L) (x : ℕ) : L :=
  let unused := cfg.xVariableCount - cfg.messageLogLength layout
  let repeated := unused - layout.logLift
  if (x / 2 ^ repeated) % 2 ^ layout.logLift = 0 then
    if h : x / 2 ^ unused < 2 ^ cfg.messageLogLength layout then msg ⟨x / 2 ^ unused, h⟩ else 0
  else 0

/-- Lifted multiplier sequence of one oracle over `(later, j)` coordinates, supported where all
unused lower coordinates are zero. -/
def liftedOracleTransparent (cfg : LiftedSchedule) (layout : OracleLayout)
    (tr : Fin (2 ^ cfg.messageLogLength layout) → L) (x : ℕ) : L :=
  let unused := cfg.xVariableCount - cfg.messageLogLength layout
  if x % 2 ^ unused = 0 then
    if h : x / 2 ^ unused < 2 ^ cfg.messageLogLength layout then tr ⟨x / 2 ^ unused, h⟩ else 0
  else 0

/-- Fold one oracle's local message table with its optional 1-bit mask at challenge `γ`. -/
def foldedLocalMessage {cfg : LiftedSchedule} (w : LiftedWitness L cfg) (γ : Option L)
    (i : Fin cfg.oracles.length) : LocalTable L cfg i :=
  match γ, w.mask i with
  | some g, some m => fun x => (1 - g) * w.message i x + g * m x
  | _, _ => w.message i

/-- Combined multiplier table `A : ℕ → L` fed into `BinaryBasefold.Scheduled.scheduledBasefold`:
low `logOracleCount` bits select the oracle index, remaining bits index `(later, j)`. -/
def combinedMultiplierSeq (cfg : LiftedSchedule) (rel : LiftedRelation L cfg) (idx : ℕ) : L :=
  let width := 2 ^ cfg.logOracleCount
  let oracleIdx := idx % width
  if h : oracleIdx < cfg.oracles.length then
    liftedOracleTransparent cfg cfg.oracles[oracleIdx] (rel.transparent ⟨oracleIdx, h⟩)
      (idx / width)
  else 0

/-- Combined lifted witness `Input L 1 cfg.totalSuffixRounds` after folding the optional 1-bit
blinding mask at challenge `γ`, computably constructed via `CPoly.CMvPolynomial.MLE`. -/
def foldedWitnessInput (cfg : LiftedSchedule) (w : LiftedWitness L cfg) (γ : Option L) :
    Input L 1 cfg.totalSuffixRounds :=
  ⟨CPoly.CMvPolynomial.MLE fun b =>
    let idx := (finFunctionFinEquiv b).val
    let width := 2 ^ cfg.logOracleCount
    let oracleIdx := idx % width
    if h : oracleIdx < cfg.oracles.length then
      liftedOracleMessage cfg cfg.oracles[oracleIdx]
        (foldedLocalMessage w γ ⟨oracleIdx, h⟩) (idx / width)
    else 0, CPoly.CMvPolynomial.degreeOf_MLE_le _⟩

/-- Honest per-oracle interleaved encoding at each oracle's native level `Δᵢ = layout.logLift` and
local lane width `bᵢ = layout.logBatchSize`. -/
def encodeLocalOracle (β : ℕ → L) (cfg : LiftedSchedule) (i : Fin cfg.oracles.length)
    (msg : LocalTable L cfg i) (mask : Option (LocalTable L cfg i))
    (y : L) (lane : Fin (2 ^ cfg.oracles[i].logBatchSize)) : L :=
  let layout := cfg.oracles[i]
  let localDim := cfg.logDimension - layout.logLift
  match layout.logEarlyBatchSize, mask with
  | 1, some m =>
    let tbl := if lane.val % 2 = 0 then msg else m
    let localLater := lane.val / 2
    novelEval β layout.logLift localDim
      (fun j =>
        let idx := j * 2 ^ layout.logLaterBatchSize + localLater
        if h : idx < 2 ^ cfg.messageLogLength layout then tbl ⟨idx, h⟩ else 0) y
  | _, _ =>
    let localLater := lane.val / 2 ^ layout.logEarlyBatchSize
    novelEval β layout.logLift localDim
      (fun j =>
        let idx := j * 2 ^ layout.logLaterBatchSize + localLater
        if h : idx < 2 ^ cfg.messageLogLength layout then msg ⟨idx, h⟩ else 0) y

/-- Honest committed multi-oracle data for a `LiftedWitness`. -/
def encodeMultiOracle (β : ℕ → L) (cfg : LiftedSchedule) (w : LiftedWitness L cfg) :
    (multiOracleBundle L cfg).Data :=
  fun i => encodeLocalOracle β cfg i (w.message i) (w.mask i)

/-! ### Inner-product identities -/

/-- Lagrange coefficients of `foldedWitnessInput` read the lifted oracle message table. -/
theorem lagrangeCoeffs_foldedWitnessInput (cfg : LiftedSchedule)
    (w : LiftedWitness L cfg) (γ : Option L) (idx : Fin (2 ^ cfg.totalSuffixRounds)) :
    lagrangeCoeffs (foldedWitnessInput cfg w γ) idx.val =
      let width := 2 ^ cfg.logOracleCount
      let oracleIdx := idx.val % width
      if h : oracleIdx < cfg.oracles.length then
        liftedOracleMessage cfg cfg.oracles[oracleIdx]
          (foldedLocalMessage w γ ⟨oracleIdx, h⟩) (idx.val / width)
      else 0 := by
  rw [lagrangeCoeffs_eq_eval_bitsOfIndex, foldedWitnessInput]
  dsimp only
  rw [CPoly.CMvPolynomial.fromCMvPolynomial_MLE]
  have hbits : bitsOfIndex idx = (fun i => ((bitsFin2 idx i : Fin 2) : L)) := by
    funext i
    simp only [bitsOfIndex, bitsFin2]
    cases (idx : ℕ).testBit i <;> simp
  rw [hbits, MvPolynomial.MLE_eval_zeroOne, bitsFin2_eq_finFunctionFinEquiv_symm,
    Equiv.apply_symm_apply]

omit [DecidableEq L] in
/-- Inner product of one oracle's lifted message and lifted multiplier equals its local inner
product whenever `layout.logLift ≤ cfg.logDimension`. -/
theorem sum_liftedOracle_mul (cfg : LiftedSchedule) (i : Fin cfg.oracles.length)
    (hLift : cfg.oracles[i].logLift ≤ cfg.logDimension)
    (msg tr : LocalTable L cfg i) :
    (∑ x : Fin (2 ^ cfg.xVariableCount),
      liftedOracleMessage cfg cfg.oracles[i] msg x.val *
        liftedOracleTransparent cfg cfg.oracles[i] tr x.val) =
      ∑ y : Fin (2 ^ cfg.messageLogLength cfg.oracles[i]), msg y * tr y := by
  have hLater := cfg.logLaterBatchSize_le_maxLater i
  let layout := cfg.oracles[i]
  let unused := cfg.xVariableCount - cfg.messageLogLength layout
  have hsum_len : cfg.messageLogLength layout + unused = cfg.xVariableCount := by
    dsimp only [unused, layout, LiftedSchedule.messageLogLength, LiftedSchedule.xVariableCount]
    omega
  let repeated := unused - layout.logLift
  have hrep_add : repeated + layout.logLift = unused := by
    dsimp only [repeated, unused, layout, LiftedSchedule.messageLogLength,
      LiftedSchedule.xVariableCount]
    omega
  have hmul_zero : ∀ x : Fin (2 ^ cfg.xVariableCount),
      liftedOracleMessage cfg layout msg x.val * liftedOracleTransparent cfg layout tr x.val =
        if x.val % 2 ^ unused = 0 then
          if h : x.val / 2 ^ unused < 2 ^ cfg.messageLogLength layout then
            msg ⟨x.val / 2 ^ unused, h⟩ * tr ⟨x.val / 2 ^ unused, h⟩
          else 0
        else 0 := by
    intro x
    unfold liftedOracleMessage liftedOracleTransparent
    dsimp only
    by_cases hmod : x.val % 2 ^ unused = 0
    · have hrep_mod : (x.val / 2 ^ repeated) % 2 ^ layout.logLift = 0 := by
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
        rw [hq, ← hrep_add, Nat.pow_add, Nat.mul_assoc,
          Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.mul_mod_right]
      change (if (x.val / 2 ^ repeated) % 2 ^ layout.logLift = 0 then
          if h : x.val / 2 ^ unused < 2 ^ cfg.messageLogLength layout then
            msg ⟨x.val / 2 ^ unused, h⟩ else 0
        else 0) * (if x.val % 2 ^ unused = 0 then
          if h : x.val / 2 ^ unused < 2 ^ cfg.messageLogLength layout then
            tr ⟨x.val / 2 ^ unused, h⟩ else 0
        else 0) = _
      simp only [hmod, hrep_mod, ↓reduceIte]
      split_ifs <;> ring
    · change (if (x.val / 2 ^ repeated) % 2 ^ layout.logLift = 0 then
          if h : x.val / 2 ^ unused < 2 ^ cfg.messageLogLength layout then
            msg ⟨x.val / 2 ^ unused, h⟩ else 0
        else 0) * (if x.val % 2 ^ unused = 0 then
          if h : x.val / 2 ^ unused < 2 ^ cfg.messageLogLength layout then
            tr ⟨x.val / 2 ^ unused, h⟩ else 0
        else 0) = _
      simp only [hmod, ↓reduceIte, mul_zero]
  classical
  refine (Finset.sum_congr rfl fun x _ => hmul_zero x).trans ?_
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun x : Fin (2 ^ cfg.xVariableCount) =>
        x.val % 2 ^ unused = 0) (Finset.subset_univ _)]
  · refine (Finset.sum_bij
      (fun (y : Fin (2 ^ cfg.messageLogLength layout)) _ =>
        (⟨y.val * 2 ^ unused, by
          have hy := y.isLt
          rw [← hsum_len, Nat.pow_add]
          exact Nat.mul_lt_mul_of_pos_right hy (Nat.two_pow_pos _)⟩ : Fin (2 ^ cfg.xVariableCount)))
      (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.mul_mod_left y.val _⟩)
      (fun y₁ _ y₂ _ heq =>
        Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) (congrArg Fin.val heq)))
      (fun x hx => by
        have hmod : x.val % 2 ^ unused = 0 := (Finset.mem_filter.mp hx).2
        have hdivlt : x.val / 2 ^ unused < 2 ^ cfg.messageLogLength layout := by
          have hxlt : x.val < 2 ^ (cfg.messageLogLength layout + unused) := by
            rw [hsum_len]; exact x.isLt
          rw [Nat.pow_add, Nat.mul_comm] at hxlt
          exact Nat.div_lt_of_lt_mul hxlt
        refine ⟨⟨x.val / 2 ^ unused, hdivlt⟩, Finset.mem_univ _, Fin.ext ?_⟩
        have hdiv := Nat.div_add_mod x.val (2 ^ unused)
        rw [hmod, Nat.add_zero, Nat.mul_comm] at hdiv
        exact hdiv)
      (fun y _ => by
        simp only [Nat.mul_mod_left, ↓reduceIte, Nat.mul_div_cancel _ (Nat.two_pow_pos _),
          y.isLt, ↓reduceDIte]
        rfl)).symm
  · intro x _ hnot
    have hne : x.val % 2 ^ unused ≠ 0 := by simpa [Finset.mem_filter] using hnot
    rw [ite_eq_right hne]

/-- The lifted table inner product equals the sum of local inner products (or their linear
mask-fold interpolation when `γ = some g`). -/
theorem tableInnerProduct_combinedMultiplier_eq_relationSum (cfg : LiftedSchedule)
    (hProfile : cfg.hasOpeningProfile = true) (w : LiftedWitness L cfg)
    (γ : Option L) (rel : LiftedRelation L cfg) :
    tableInnerProduct cfg.totalSuffixRounds (combinedMultiplierSeq cfg rel)
        (foldedWitnessInput cfg w γ) =
      match γ with
      | none => relationSum w.message rel
      | some g => (1 - g) * relationSum w.message rel + g * relationSum w.maskOrMessage rel := by
  have hrounds : cfg.totalSuffixRounds = cfg.logOracleCount + cfg.xVariableCount := by
    dsimp only [LiftedSchedule.totalSuffixRounds, FoldSchedule.totalRounds,
      LiftedSchedule.suffixSchedule, LiftedSchedule.xVariableCount, LiftedSchedule.logDimension]
    omega
  unfold tableInnerProduct
  rw [Finset.sum_range]
  rw [Finset.sum_congr rfl fun idx _ => by
    rw [mul_comm, lagrangeCoeffs_foldedWitnessInput]]
  let e : Fin (2 ^ cfg.logOracleCount) × Fin (2 ^ cfg.xVariableCount) ≃
      Fin (2 ^ cfg.totalSuffixRounds) :=
    { toFun := fun ⟨o, x⟩ =>
        ⟨x.val * 2 ^ cfg.logOracleCount + o.val, by
          have ho := o.isLt; have hx := x.isLt
          have hpow : 2 ^ cfg.totalSuffixRounds =
              2 ^ cfg.xVariableCount * 2 ^ cfg.logOracleCount := by
            rw [hrounds, Nat.pow_add, Nat.mul_comm]
          rw [hpow]
          calc
            x.val * 2 ^ cfg.logOracleCount + o.val
              < x.val * 2 ^ cfg.logOracleCount + 2 ^ cfg.logOracleCount :=
                Nat.add_lt_add_left ho _
            _ = (x.val + 1) * 2 ^ cfg.logOracleCount := by ring
            _ ≤ 2 ^ cfg.xVariableCount * 2 ^ cfg.logOracleCount :=
                Nat.mul_le_mul_right _ hx⟩
      invFun := fun idx =>
        (⟨idx.val % 2 ^ cfg.logOracleCount, Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
         ⟨idx.val / 2 ^ cfg.logOracleCount, by
          have h : idx.val < 2 ^ cfg.logOracleCount * 2 ^ cfg.xVariableCount := by
            have h0 : idx.val < 2 ^ (cfg.logOracleCount + cfg.xVariableCount) := by
              rw [← hrounds]; exact idx.isLt
            rwa [Nat.pow_add] at h0
          exact Nat.div_lt_of_lt_mul h⟩)
      left_inv := fun ⟨o, x⟩ => by
        ext
        · dsimp only
          rw [Nat.mul_comm x.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt o.isLt]
        · dsimp only
          rw [Nat.mul_comm x.val _, Nat.mul_add_div (Nat.two_pow_pos _),
            Nat.div_eq_of_lt o.isLt, Nat.add_zero]
      right_inv := fun idx => by
        ext; dsimp only
        rw [Nat.mul_comm (idx.val / _), Nat.div_add_mod] }
  classical
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hinner : ∀ o : Fin (2 ^ cfg.logOracleCount),
      (∑ x : Fin (2 ^ cfg.xVariableCount),
        (let width := 2 ^ cfg.logOracleCount
         let oracleIdx := (e (o, x)).val % width
         if h : oracleIdx < cfg.oracles.length then
           liftedOracleMessage cfg cfg.oracles[oracleIdx]
             (foldedLocalMessage w γ ⟨oracleIdx, h⟩) ((e (o, x)).val / width)
         else 0) * combinedMultiplierSeq cfg rel (e (o, x)).val) =
      if h : o.val < cfg.oracles.length then
        ∑ y, foldedLocalMessage w γ ⟨o.val, h⟩ y * rel.transparent ⟨o.val, h⟩ y
      else 0 := by
    intro o
    have hmod_div : ∀ x : Fin (2 ^ cfg.xVariableCount),
        (e (o, x)).val % 2 ^ cfg.logOracleCount = o.val ∧
        (e (o, x)).val / 2 ^ cfg.logOracleCount = x.val := fun x => by
      constructor
      · dsimp only [e, Equiv.coe_fn_mk]
        rw [Nat.mul_comm x.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt o.isLt]
      · dsimp only [e, Equiv.coe_fn_mk]
        rw [Nat.mul_comm x.val _, Nat.mul_add_div (Nat.two_pow_pos _),
          Nat.div_eq_of_lt o.isLt, Nat.add_zero]
    by_cases h : o.val < cfg.oracles.length
    · rw [dite_eq_left h]
      have hterm : ∀ x : Fin (2 ^ cfg.xVariableCount),
          (let width := 2 ^ cfg.logOracleCount
           let oracleIdx := (e (o, x)).val % width
           if h' : oracleIdx < cfg.oracles.length then
             liftedOracleMessage cfg cfg.oracles[oracleIdx]
               (foldedLocalMessage w γ ⟨oracleIdx, h'⟩) ((e (o, x)).val / width)
           else 0) * combinedMultiplierSeq cfg rel (e (o, x)).val =
          liftedOracleMessage cfg cfg.oracles[o.val]
            (foldedLocalMessage w γ ⟨o.val, h⟩) x.val *
            liftedOracleTransparent cfg cfg.oracles[o.val] (rel.transparent ⟨o.val, h⟩) x.val := by
        intro x
        obtain ⟨hm, hd⟩ := hmod_div x
        unfold combinedMultiplierSeq
        have hlt' : (e (o, x)).val % 2 ^ cfg.logOracleCount < cfg.oracles.length := hm ▸ h
        rw [dite_eq_left hlt', dite_eq_left hlt', hd]
        generalize (e (o, x)).val % 2 ^ cfg.logOracleCount = k at hm hlt' ⊢
        subst hm
        rfl
      simp_rw [hterm]
      exact sum_liftedOracle_mul cfg ⟨o.val, h⟩
        (cfg.opening_profile_oracle hProfile ⟨o.val, h⟩).1
        (foldedLocalMessage w γ ⟨o.val, h⟩) (rel.transparent ⟨o.val, h⟩)
    · rw [dite_eq_right h]
      refine Finset.sum_eq_zero fun x _ => ?_
      obtain ⟨hm, _⟩ := hmod_div x
      simp only [hm, h, ↓reduceDIte, zero_mul]
  simp_rw [hinner]
  have hsum_oracles :
      (∑ o : Fin (2 ^ cfg.logOracleCount),
        if h : o.val < cfg.oracles.length then
          ∑ y, foldedLocalMessage w γ ⟨o.val, h⟩ y * rel.transparent ⟨o.val, h⟩ y
        else 0) =
      ∑ i : Fin cfg.oracles.length, ∑ y, foldedLocalMessage w γ i y * rel.transparent i y := by
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun o : Fin (2 ^ cfg.logOracleCount) =>
          o.val < cfg.oracles.length) (Finset.subset_univ _)]
    · refine Finset.sum_bij
        (fun o ho => (⟨o.val, (Finset.mem_filter.mp ho).2⟩ : Fin cfg.oracles.length))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ heq => Fin.ext (Fin.mk.inj heq))
        (fun i _ => ⟨⟨i.val, lt_of_lt_of_le i.isLt cfg.numOracles_le_pow⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
        (fun o ho => by simp only [(Finset.mem_filter.mp ho).2, ↓reduceDIte])
    · intro o _ hnot
      have hge : ¬ o.val < cfg.oracles.length := by simpa [Finset.mem_filter] using hnot
      simp only [hge, ↓reduceDIte]
  rw [hsum_oracles]
  cases γ with
  | none =>
    simp only [foldedLocalMessage, relationSum]
  | some g =>
    simp only [relationSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
    unfold foldedLocalMessage LiftedWitness.maskOrMessage
    cases hm : w.mask i with
    | none => simp only [Option.getD_none]; ring
    | some m => simp only [Option.getD_some]; ring

/-! ### Virtual interleaving of honest per-oracle encodings -/

omit [DecidableEq L] in
private theorem novelEval_congr_lt (β : ℕ → L) (i m : ℕ) (a b : ℕ → L) (z : L)
    (h : ∀ j < 2 ^ m, a j = b j) : novelEval β i m a z = novelEval β i m b z := by
  induction m generalizing i a b z with
  | zero => exact h 0 (by simp)
  | succ m ih =>
    simp only [novelEval]
    rw [ih (i + 1) _ _ _ (fun j hj => h (2 * j) (by rw [Nat.pow_succ]; omega)),
      ih (i + 1) _ _ _ (fun j hj => h (2 * j + 1) (by rw [Nat.pow_succ]; omega))]

omit [DecidableEq L] in
private theorem novelEval_zero_coeffs (β : ℕ → L) (i m : ℕ) (z : L) :
    novelEval β i m (fun _ => 0) z = 0 := by
  induction m generalizing i z with
  | zero => rfl
  | succ m ih => simp only [novelEval, ih, mul_zero, add_zero]

omit [DecidableEq L] in
private theorem readVirtualOracleLane_encodeLocalOracle (β : ℕ → L) (cfg : LiftedSchedule)
    (hProfile : cfg.hasOpeningProfile = true) (w : LiftedWitness L cfg) (hw : w.matchesLayout)
    (γ : Option L) (i : Fin cfg.oracles.length) {later : ℕ} (hlater_lt : later < 2 ^ cfg.maxLater)
    (y : L) :
    readVirtualOracleLane (cfg := cfg) i γ later
        (encodeLocalOracle β cfg i (w.message i) (w.mask i) y) =
      novelEval β cfg.oracles[i].logLift (cfg.logDimension - cfg.oracles[i].logLift) (fun k =>
        let layout := cfg.oracles[i]
        let localIdx := k * 2 ^ layout.logLaterBatchSize +
          later / 2 ^ (cfg.maxLater - layout.logLaterBatchSize)
        if hloc : localIdx < 2 ^ cfg.messageLogLength layout then
          foldedLocalMessage w γ i ⟨localIdx, hloc⟩
        else 0) y := by
  let layout := cfg.oracles[i]
  have hprof := cfg.opening_profile_oracle hProfile i
  have hLater : layout.logLaterBatchSize ≤ cfg.maxLater := cfg.logLaterBatchSize_le_maxLater i
  have hMaskI := hw i
  have henc_unmasked : ∀ (h0 : layout.logEarlyBatchSize = 0) (hm : w.mask i = none)
      (u : Fin (2 ^ layout.logBatchSize)),
      encodeLocalOracle β cfg i (w.message i) (w.mask i) y u =
      novelEval β layout.logLift (cfg.logDimension - layout.logLift) (fun j =>
        let idx := j * 2 ^ layout.logLaterBatchSize + u.val
        if h : idx < 2 ^ cfg.messageLogLength layout then w.message i ⟨idx, h⟩ else 0) y := by
    intro h0 hm u
    unfold encodeLocalOracle
    change (match layout.logEarlyBatchSize, w.mask i with
      | 1, some m => _
      | _, _ => novelEval β layout.logLift (cfg.logDimension - layout.logLift) (fun j =>
          let idx := j * 2 ^ layout.logLaterBatchSize + u.val / 2 ^ layout.logEarlyBatchSize
          if h : idx < 2 ^ cfg.messageLogLength layout then w.message i ⟨idx, h⟩ else 0) y) = _
    simp only [h0, hm, pow_zero, Nat.div_one]
  have henc_masked : ∀ (h1 : layout.logEarlyBatchSize = 1) (m : LocalTable L cfg i)
      (hm : w.mask i = some m) (u : Fin (2 ^ layout.logBatchSize)),
      encodeLocalOracle β cfg i (w.message i) (w.mask i) y u =
      novelEval β layout.logLift (cfg.logDimension - layout.logLift) (fun j =>
        let idx := j * 2 ^ layout.logLaterBatchSize + u.val / 2
        if h : idx < 2 ^ cfg.messageLogLength layout then
          (if u.val % 2 = 0 then w.message i else m) ⟨idx, h⟩ else 0) y := by
    intro h1 m hm u
    unfold encodeLocalOracle
    change (match layout.logEarlyBatchSize, w.mask i with
      | 1, some m => novelEval β layout.logLift (cfg.logDimension - layout.logLift) (fun j =>
          let idx := j * 2 ^ layout.logLaterBatchSize + u.val / 2
          if h : idx < 2 ^ cfg.messageLogLength layout then
            (if u.val % 2 = 0 then w.message i else m) ⟨idx, h⟩ else 0) y
      | _, _ => _) = _
    simp only [h1, hm]
  unfold readVirtualOracleLane
  change (match γ, layout.logEarlyBatchSize with
    | some g, 1 =>
      let localLater := later / 2 ^ (cfg.maxLater - layout.logLaterBatchSize)
      let base := 2 * localLater
      let v0 := if h0 : base < 2 ^ layout.logBatchSize then
          encodeLocalOracle β cfg i (w.message i) (w.mask i) y ⟨base, h0⟩ else 0
      let v1 := if h1 : base + 1 < 2 ^ layout.logBatchSize then
          encodeLocalOracle β cfg i (w.message i) (w.mask i) y ⟨base + 1, h1⟩ else 0
      (1 - g) * v0 + g * v1
    | _, _ =>
      let localLater := later / 2 ^ (cfg.maxLater - layout.logLaterBatchSize)
      let idx := 2 ^ layout.logEarlyBatchSize * localLater
      if h : idx < 2 ^ layout.logBatchSize then
        encodeLocalOracle β cfg i (w.message i) (w.mask i) y ⟨idx, h⟩ else 0) = _
  rcases hprof.2 with ⟨hearly0, _⟩ | ⟨hearly1, hlat0⟩
  · have hearly0' : layout.logEarlyBatchSize = 0 := hearly0
    have hmask_none : w.mask i = none := by
      cases hm : w.mask i with
      | none => rfl
      | some _ =>
        have h1 : cfg.oracles[i].logEarlyBatchSize = 1 := by simpa [hm] using hMaskI
        exact absurd (h1.symm.trans hearly0) (by decide)
    have hloc_lt : later / 2 ^ (cfg.maxLater - layout.logLaterBatchSize) <
        2 ^ layout.logLaterBatchSize := by
      have hpow : 2 ^ cfg.maxLater =
          2 ^ (cfg.maxLater - layout.logLaterBatchSize) * 2 ^ layout.logLaterBatchSize := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hLater]
      rw [hpow] at hlater_lt
      exact Nat.div_lt_of_lt_mul hlater_lt
    have hbatch_i : layout.logBatchSize = layout.logLaterBatchSize := by
      unfold OracleLayout.logBatchSize; omega
    have hidx_lt : 2 ^ layout.logEarlyBatchSize *
        (later / 2 ^ (cfg.maxLater - layout.logLaterBatchSize)) < 2 ^ layout.logBatchSize := by
      rw [hearly0', pow_zero, one_mul, hbatch_i]; exact hloc_lt
    cases γ with
    | none =>
      dsimp only
      rw [dite_eq_left hidx_lt, henc_unmasked hearly0' hmask_none]
      simp only [hearly0', pow_zero, one_mul, foldedLocalMessage]
      rfl
    | some g =>
      simp only [hearly0']
      have hidx_lt' : 2 ^ 0 * (later / 2 ^ (cfg.maxLater - layout.logLaterBatchSize)) <
          2 ^ layout.logBatchSize := by rwa [← hearly0']
      rw [dite_eq_left hidx_lt', henc_unmasked hearly0' hmask_none]
      simp only [pow_zero, one_mul, foldedLocalMessage, hmask_none]
      rfl
  · have hearly1' : layout.logEarlyBatchSize = 1 := hearly1
    have hlat0' : layout.logLaterBatchSize = 0 := hlat0
    have hmask_some : ∃ m, w.mask i = some m := by
      cases hm : w.mask i with
      | none =>
        have h0 : cfg.oracles[i].logEarlyBatchSize = 0 := by simpa [hm] using hMaskI
        exact absurd (h0.symm.trans hearly1) (by decide)
      | some m => exact ⟨m, rfl⟩
    obtain ⟨m, hm⟩ := hmask_some
    have hbatch_i : layout.logBatchSize = 1 := by
      unfold OracleLayout.logBatchSize; omega
    have hlater_div : later / 2 ^ (cfg.maxLater - layout.logLaterBatchSize) = 0 := by
      rw [hlat0', Nat.sub_zero]; exact Nat.div_eq_of_lt hlater_lt
    have h0lt : 0 < 2 ^ layout.logBatchSize := by rw [hbatch_i]; decide
    have h1lt : 1 < 2 ^ layout.logBatchSize := by rw [hbatch_i]; decide
    cases γ with
    | none =>
      dsimp only
      rw [hlater_div, mul_zero, dite_eq_left h0lt, henc_masked hearly1' m hm]
      simp only [Nat.zero_div, Nat.zero_mod, ↓reduceIte, foldedLocalMessage]
      rfl
    | some g =>
      simp only [hearly1']
      rw [hlater_div, mul_zero, zero_add, dite_eq_left h0lt, dite_eq_left h1lt,
        henc_masked hearly1' m hm, henc_masked hearly1' m hm, ← novelEval_linear]
      refine novelEval_congr_lt β layout.logLift (cfg.logDimension - layout.logLift) _ _ _
        fun j hj => ?_
      have hloc_lt : j * 2 ^ layout.logLaterBatchSize + 0 < 2 ^ cfg.messageLogLength layout := by
        dsimp only [LiftedSchedule.messageLogLength]; rw [hlat0']; simpa using hj
      simp only [Nat.zero_div, Nat.zero_mod, ↓reduceIte, show (1 : ℕ) / 2 = 0 by decide,
        show ¬ (1 : ℕ) % 2 = 0 by decide, foldedLocalMessage, hm]
      rw [dite_eq_left hloc_lt, dite_eq_left hloc_lt]
      have hloc_lt' : j * 2 ^ cfg.oracles[i].logLaterBatchSize + 0 <
          2 ^ cfg.messageLogLength cfg.oracles[i] := hloc_lt
      rw [dite_eq_left hloc_lt']

/-- Virtual interleaving of honest per-oracle encodings `encodeMultiOracle β cfg w` equals
`encodeInterleaved β cfg.suffixSchedule (foldedWitnessInput cfg w γ)` at every field point `x : L`
and every lane, over any field `L` and any basis sequence `β : ℕ → L`. -/
theorem virtualInterleavedWord_encodeMultiOracle (β : ℕ → L) (cfg : LiftedSchedule)
    (hProfile : cfg.hasOpeningProfile = true) (w : LiftedWitness L cfg)
    (hw : w.matchesLayout) (γ : Option L) (x : L)
    (lane : Fin (2 ^ cfg.suffixSchedule.logBatchSize)) :
    virtualInterleavedWord (iteratedQuotient β) cfg γ (encodeMultiOracle β cfg w) x lane =
      encodeInterleaved β cfg.suffixSchedule (foldedWitnessInput cfg w γ) x lane := by
  unfold virtualInterleavedWord encodeInterleaved
  dsimp only
  let lv : ℕ := lane.val
  let oracleIdx := lv % 2 ^ cfg.logOracleCount
  let later := lv / 2 ^ cfg.logOracleCount
  have hlater_lt : later < 2 ^ cfg.maxLater := by
    have hlt : lv < 2 ^ cfg.logOracleCount * 2 ^ cfg.maxLater :=
      Nat.lt_of_lt_of_eq lane.isLt (Nat.pow_add 2 cfg.logOracleCount cfg.maxLater)
    exact Nat.div_lt_of_lt_mul hlt
  have hidx_parts : ∀ j < 2 ^ cfg.logDimension,
      let idx := j * 2 ^ cfg.suffixSchedule.logBatchSize + lv
      idx < 2 ^ cfg.totalSuffixRounds ∧
      idx % 2 ^ cfg.logOracleCount = oracleIdx ∧
      idx / 2 ^ cfg.logOracleCount = j * 2 ^ cfg.maxLater + later := by
    intro j hj
    have hlt : j * 2 ^ cfg.suffixSchedule.logBatchSize + lv < 2 ^ cfg.totalSuffixRounds := by
      unfold LiftedSchedule.totalSuffixRounds FoldSchedule.totalRounds
      conv_rhs => rw [Nat.pow_add, Nat.mul_comm]
      calc
        j * 2 ^ cfg.suffixSchedule.logBatchSize + lv
          < j * 2 ^ cfg.suffixSchedule.logBatchSize + 2 ^ cfg.suffixSchedule.logBatchSize :=
            Nat.add_lt_add_left lane.isLt _
        _ = (j + 1) * 2 ^ cfg.suffixSchedule.logBatchSize := by ring
        _ ≤ 2 ^ cfg.logDimension * 2 ^ cfg.suffixSchedule.logBatchSize :=
            Nat.mul_le_mul_right _ hj
    have hpow_b : 2 ^ cfg.suffixSchedule.logBatchSize =
        2 ^ cfg.logOracleCount * 2 ^ cfg.maxLater := by
      change 2 ^ (cfg.logOracleCount + cfg.maxLater) = _
      rw [Nat.pow_add]
    have hmul : j * 2 ^ cfg.suffixSchedule.logBatchSize =
        2 ^ cfg.logOracleCount * (j * 2 ^ cfg.maxLater) := by
      rw [hpow_b]; ring
    refine ⟨hlt, ?_, ?_⟩
    · change (j * 2 ^ cfg.suffixSchedule.logBatchSize + lv) % 2 ^ cfg.logOracleCount =
        lv % 2 ^ cfg.logOracleCount
      rw [hmul, Nat.mul_add_mod]
    · change (j * 2 ^ cfg.suffixSchedule.logBatchSize + lv) / 2 ^ cfg.logOracleCount =
        j * 2 ^ cfg.maxLater + lv / 2 ^ cfg.logOracleCount
      rw [hmul, Nat.mul_add_div (Nat.two_pow_pos _)]
  by_cases hor : oracleIdx < cfg.oracles.length
  · rw [dite_eq_left hor]
    let i : Fin cfg.oracles.length := ⟨oracleIdx, hor⟩
    let layout := cfg.oracles[i]
    have hprof := cfg.opening_profile_oracle hProfile i
    have hLift : layout.logLift ≤ cfg.logDimension := hprof.1
    have hLater : layout.logLaterBatchSize ≤ cfg.maxLater := cfg.logLaterBatchSize_le_maxLater i
    have hunused : cfg.xVariableCount - cfg.messageLogLength layout =
        (cfg.maxLater - layout.logLaterBatchSize) + layout.logLift := by
      dsimp only [LiftedSchedule.xVariableCount, LiftedSchedule.messageLogLength]; omega
    have hrep : (cfg.xVariableCount - cfg.messageLogLength layout) - layout.logLift =
        cfg.maxLater - layout.logLaterBatchSize := by omega
    let aLocal : ℕ → L := fun k =>
      let localIdx := k * 2 ^ layout.logLaterBatchSize +
        later / 2 ^ (cfg.maxLater - layout.logLaterBatchSize)
      if hloc : localIdx < 2 ^ cfg.messageLogLength layout then
        foldedLocalMessage w γ i ⟨localIdx, hloc⟩
      else 0
    have hrhs_coeff : ∀ j < 2 ^ cfg.logDimension,
        lagrangeCoeffs (foldedWitnessInput cfg w γ)
          (j * 2 ^ cfg.suffixSchedule.logBatchSize + lane.val) =
        if j % 2 ^ layout.logLift = 0 then aLocal (j / 2 ^ layout.logLift) else 0 := by
      intro j hj
      obtain ⟨hlt, hmod, hdiv⟩ := hidx_parts j hj
      have hlag := lagrangeCoeffs_foldedWitnessInput cfg w γ ⟨_, hlt⟩
      dsimp only at hlag
      rw [hlag, hmod, hdiv, dite_eq_left hor]
      unfold liftedOracleMessage
      change (let unused := cfg.xVariableCount - cfg.messageLogLength layout
        let repeated := unused - layout.logLift
        if ((j * 2 ^ cfg.maxLater + later) / 2 ^ repeated) % 2 ^ layout.logLift = 0 then
          if h : (j * 2 ^ cfg.maxLater + later) / 2 ^ unused < 2 ^ cfg.messageLogLength layout then
            foldedLocalMessage w γ i ⟨(j * 2 ^ cfg.maxLater + later) / 2 ^ unused, h⟩
          else 0
        else 0) = _
      dsimp only [aLocal]
      rw [hrep, hunused]
      have hpow_max : 2 ^ cfg.maxLater =
          2 ^ layout.logLaterBatchSize * 2 ^ (cfg.maxLater - layout.logLaterBatchSize) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hLater]
      have hdiv_rep :
          (j * 2 ^ cfg.maxLater + later) / 2 ^ (cfg.maxLater - layout.logLaterBatchSize) =
          j * 2 ^ layout.logLaterBatchSize +
            later / 2 ^ (cfg.maxLater - layout.logLaterBatchSize) := by
        rw [hpow_max, ← Nat.mul_assoc, Nat.mul_comm (j * 2 ^ layout.logLaterBatchSize),
          Nat.mul_add_div (Nat.two_pow_pos _)]
      rw [hdiv_rep]
      have hdiv_un : (j * 2 ^ cfg.maxLater + later) /
            2 ^ ((cfg.maxLater - layout.logLaterBatchSize) + layout.logLift) =
          (j * 2 ^ layout.logLaterBatchSize +
            later / 2 ^ (cfg.maxLater - layout.logLaterBatchSize)) / 2 ^ layout.logLift := by
        rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, hdiv_rep]
      rw [hdiv_un]
      rcases hprof.2 with ⟨_, hlift0 | hlat0⟩ | ⟨_, hlat0⟩
      · have hlift0' : layout.logLift = 0 := hlift0
        simp only [hlift0', pow_zero, Nat.mod_one, ↓reduceIte, Nat.div_one]
      · have hlat0' : layout.logLaterBatchSize = 0 := hlat0
        have hlater_div : later / 2 ^ (cfg.maxLater - layout.logLaterBatchSize) = 0 := by
          rw [hlat0', Nat.sub_zero]; exact Nat.div_eq_of_lt hlater_lt
        rw [hlater_div]
        simp only [hlat0', pow_zero, mul_one, Nat.add_zero]
      · have hlat0' : layout.logLaterBatchSize = 0 := hlat0
        have hlater_div : later / 2 ^ (cfg.maxLater - layout.logLaterBatchSize) = 0 := by
          rw [hlat0', Nat.sub_zero]; exact Nat.div_eq_of_lt hlater_lt
        rw [hlater_div]
        simp only [hlat0', pow_zero, mul_one, Nat.add_zero]
    rw [novelEval_congr_lt β 0 cfg.logDimension _ _ x hrhs_coeff,
      novelEval_stride β layout.logLift cfg.logDimension hprof.1 aLocal x]
    exact readVirtualOracleLane_encodeLocalOracle β cfg hProfile w hw γ i hlater_lt
      (iteratedQuotient β layout.logLift x)
  · rw [dite_eq_right hor]
    have hzero_coeff : ∀ j < 2 ^ cfg.logDimension,
        lagrangeCoeffs (foldedWitnessInput cfg w γ)
          (j * 2 ^ cfg.suffixSchedule.logBatchSize + lane.val) = 0 := by
      intro j hj
      obtain ⟨hlt, hmod, _⟩ := hidx_parts j hj
      have hlag := lagrangeCoeffs_foldedWitnessInput cfg w γ ⟨_, hlt⟩
      dsimp only at hlag
      rw [hlag, hmod, dite_eq_right hor]
    rw [novelEval_congr_lt β 0 cfg.logDimension _ _ x hzero_coeff]
    exact (novelEval_zero_coeffs β 0 cfg.logDimension x).symm

end Binius.BinaryBasefold.LiftedMultiOpening
