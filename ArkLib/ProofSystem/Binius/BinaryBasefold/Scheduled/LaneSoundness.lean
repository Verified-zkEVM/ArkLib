/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao, Alexander Hicks
-/
module

public import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.CurveUniqueAgreement
public import ArkLib.Data.CodingTheory.ReedSolomon.Interleaved.TensorFoldAgreement
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Knowledge.FinalValue
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Scheduled.Completeness

/-!
# Interleaved lane-folding soundness for generalized Binary Basefold

This module proves the coding-theoretic proximity-preservation step for the `s.logBatchSize`
initial multilinear lane-folding rounds of `Binius.BinaryBasefold.Scheduled.scheduledBasefold`:

* Every codeword of `Binius.BinaryBasefold.code 𝔽q β' hrate 0` is uniquely the encoding
  `encode β t` of a multilinear witness `t : Input L 1 s.logDimension`
  (`exists_unique_input_of_mem_code`).
* Closeness of an interleaved word `w₀ : L → Fin (2 ^ s.logBatchSize) → L` to
  `encodeInterleaved β s t` within the unique-decoding radius of `code 0` (`CloseToInterleaved`)
  uniquely determines `t : Input L 1 s.totalRounds` (`closeToInterleaved_unique`).
* At each lane-folding challenge `j < s.logBatchSize`, a bad event `LaneStepBadEvent` where a
  far residual interleaved word becomes close to an interleaved codeword after folding by a
  uniform challenge `y ← $ᵗ L` occurs with probability at most `2 ^ s.logDomain / |L|`
  (`prob_laneStepBadEvent_le`), proved directly from `ReedSolomon.fullSetLevelWitness_code` and
  `ProximityGap.exists_exactPowerAgreement_unique`.
* Outside `HasLaneBadEvent`, if the final lane-folded word `foldLanes r_lane w₀` is close to a
  codeword `g₀ ∈ code 0`, then `w₀` is close to `encodeInterleaved β s t` for a unique witness
  `t` whose honest level-`0` fold agrees with `g₀` on `S⁽⁰⁾`
  (`exists_closeToInterleaved_of_close_folded`).

## Main definitions

* `Binius.BinaryBasefold.Scheduled.CloseToInterleaved`: unique-decoding closeness of `w₀` to
  `encodeInterleaved β s t` on `S⁽⁰⁾`.
* `Binius.BinaryBasefold.Scheduled.residualLanes`: residual interleaved word after folding the
  first `j` lane bits.
* `Binius.BinaryBasefold.Scheduled.HasCloseInterleavedCodeword`,
  `Binius.BinaryBasefold.Scheduled.LaneStepBadEvent`,
  `Binius.BinaryBasefold.Scheduled.HasLaneBadEvent`: the interleaved proximity bad events.

## Main statements

* `Binius.BinaryBasefold.Scheduled.closeToInterleaved_unique`: `CloseToInterleaved` uniquely
  determines `t`.
* `Binius.BinaryBasefold.Scheduled.prob_laneStepBadEvent_le`: per-challenge lane-folding error
  bound `≤ 2 ^ s.logDomain / |L|`.
* `Binius.BinaryBasefold.Scheduled.exists_closeToInterleaved_of_close_folded`: witness recovery
  through the lane folds outside `HasLaneBadEvent`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Section 4.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.BinaryBasefold.Scheduled

open AdditiveNTT Code Finset OracleComp Polynomial MvPolynomial ReedSolomon TensorMCA
open Binius.BinaryBasefold
open Sumcheck (Input)
open scoped ENNReal NNReal

noncomputable section

variable {L : Type} [Field L] [Fintype L] [DecidableEq L]

/-! ### Residual interleaved lane folding -/

/-- One step of binary line folding on `2 ^ (m + 1)` lane words `v`: folds pairs `(2u, 2u + 1)`
by `(1 - y) • v(2u) + y • v(2u + 1)`. -/
def foldLaneStep {ι : Type*} (y : L) {m : ℕ} (v : Fin (2 ^ (m + 1)) → ι → L) :
    Fin (2 ^ m) → ι → L :=
  fun u => binaryLineFold y
    (v ⟨2 * u.val, by have := u.isLt; rw [Nat.pow_succ]; omega⟩)
    (v ⟨2 * u.val + 1, by have := u.isLt; rw [Nat.pow_succ]; omega⟩)

/-- Residual `2 ^ (b - j)` lane words after folding the initial `2 ^ b` lanes by the first `j`
challenges `r : Fin j → L` (lowest bit folded first, matching `foldLanes`). -/
def residualLanes {ι : Type*} (b : ℕ) (w₀ : ι → Fin (2 ^ b) → L) :
    ∀ {j : ℕ}, j ≤ b → (Fin j → L) → Fin (2 ^ (b - j)) → ι → L
  | 0, _, _, u, x => w₀ x u
  | j + 1, hj, r, u, x =>
    let prev := residualLanes b w₀ (by omega) (Fin.init r)
    let prev' : Fin (2 ^ (b - (j + 1) + 1)) → ι → L :=
      fun k => prev (k.cast (by congr 1; omega))
    foldLaneStep (r (Fin.last j)) prev' u x

omit [Fintype L] [DecidableEq L] in
/-- Folding by `Fin.snoc r y` applies `foldLaneStep y` to `residualLanes b w₀ _ r`. -/
theorem residualLanes_snoc {ι : Type*} (b : ℕ) (w₀ : ι → Fin (2 ^ b) → L)
    {j : ℕ} (hj : j + 1 ≤ b) (r : Fin j → L) (y : L) :
    residualLanes b w₀ hj (Fin.snoc r y) =
      foldLaneStep y (fun k : Fin (2 ^ (b - (j + 1) + 1)) =>
        residualLanes b w₀ (by omega) r (k.cast (by congr 1; omega))) := by
  funext u x
  simp only [residualLanes, Fin.init_snoc, Fin.snoc_last]

omit [Fintype L] [DecidableEq L] in
/-- Folding `residualLanes` by `b - j` remaining challenges agrees with `foldLanes b` on the
initial lanes `w₀ x`. -/
theorem foldLanes_residualLanes {ι : Type*} :
    ∀ (b : ℕ) (w₀ : ι → Fin (2 ^ b) → L) (j : ℕ) (hj : j ≤ b) (r : Fin b → L) (x : ι),
      foldLanes (b - j) (fun k : Fin (b - j) => r ⟨j + k.val, by omega⟩)
          (fun u => residualLanes b w₀ hj (fun k : Fin j => r ⟨k.val, by omega⟩) u x) =
        foldLanes b r (w₀ x)
  | b, w₀, 0, _, r, x => by
    simp only [Nat.sub_zero, Nat.zero_add, residualLanes]
  | b, w₀, j + 1, hj, r, x => by
    have hprev := foldLanes_residualLanes b w₀ j (by omega) r x
    rw [← hprev]
    have hfold : ∀ (n m : ℕ) (hm : n = m + 1) (vals : Fin (2 ^ n) → L) (r_rem : Fin n → L),
        foldLanes n r_rem vals =
          foldLanes m (fun k : Fin m => r_rem ⟨k.val + 1, by omega⟩)
            (fun u => (1 - r_rem ⟨0, by omega⟩) *
                vals ⟨2 * u.val, by
                  have h := u.isLt; rw [hm, Nat.pow_succ]; omega⟩ +
              r_rem ⟨0, by omega⟩ *
                vals ⟨2 * u.val + 1, by
                  have h := u.isLt; rw [hm, Nat.pow_succ]; omega⟩) := by
      intro n m hm vals r_rem
      subst hm
      simp only [foldLanes, Fin.mk_zero']
      rfl
    rw [hfold (b - j) (b - (j + 1)) (by omega)]
    refine congrArg₂ (foldLanes (b - (j + 1))) ?_ ?_
    · funext k; congr 1; apply Fin.ext; dsimp only; omega
    · funext u
      simp only [residualLanes, foldLaneStep, binaryLineFold, smul_eq_mul, Fin.last, Fin.cast]
      congr 2

omit [Fintype L] [DecidableEq L] in
/-- After all `b` challenges, the unique residual lane equals `foldLanes b r (w₀ x)`. -/
theorem residualLanes_full {ι : Type*} (b : ℕ) (w₀ : ι → Fin (2 ^ b) → L)
    (r : Fin b → L) (x : ι) :
    residualLanes b w₀ le_rfl r ⟨0, by simp⟩ x = foldLanes b r (w₀ x) := by
  have h := foldLanes_residualLanes b w₀ b le_rfl r x
  have hzero : ∀ (m : ℕ) (hm : m = 0) (r' : Fin m → L) (vals : Fin (2 ^ m) → L),
      foldLanes m r' vals = vals ⟨0, by subst hm; simp⟩ := by
    rintro _ rfl r' vals; rfl
  rw [hzero (b - b) (Nat.sub_self b)] at h
  exact h

/-! ### Multilinear lane slicing and code-word decoding -/

variable (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q] [hF₂ : Fact (Fintype.card 𝔽q = 2)] [Algebra 𝔽q L]
variable {d : ℕ} [NeZero d] (β' : Fin d → L) [Fact (LinearIndependent 𝔽q β')]
variable [Fact (β' 0 = 1)]

omit [Fintype 𝔽q] hF₂ in
local instance instFactPrimeRingCharLane [Finite 𝔽q] : Fact (Nat.Prime (ringChar 𝔽q)) :=
  ⟨CharP.prime_ringChar 𝔽q⟩

/-- Build a multilinear `Input L 1 m` with specified Boolean-hypercube values `f`. -/
def inputFromValues {m : ℕ} (f : (Fin m → Fin 2) → L) : Input L 1 m :=
  ofMultilinearPoly ⟨MvPolynomial.MLE f, MLE_mem_restrictDegree f⟩

/-- Little-endian binary coordinates of `ω < 2 ^ m` as a `Fin m → Fin 2` vector. -/
def bitsFin2 {m : ℕ} (ω : Fin (2 ^ m)) : Fin m → Fin 2 :=
  fun i => if (ω : ℕ).testBit i then 1 else 0

omit [Fintype L] [DecidableEq L] in
/-- Evaluating `inputFromValues f` at `bitsOfIndex ω` returns `f (bitsFin2 ω)`. -/
theorem lagrangeCoeffs_inputFromValues {m : ℕ} (f : (Fin m → Fin 2) → L) (ω : Fin (2 ^ m)) :
    lagrangeCoeffs (inputFromValues f) ω = f (bitsFin2 ω) := by
  rw [lagrangeCoeffs_eq_eval_bitsOfIndex, inputFromValues, ofMultilinearPoly_val,
    CPoly.fromCMvPolynomial_toCMvPolynomial]
  have hbits : bitsOfIndex ω = (fun i => ((bitsFin2 ω i : Fin 2) : L)) := by
    funext i
    simp only [bitsOfIndex, bitsFin2]
    cases (ω : ℕ).testBit i <;> simp
  rw [hbits]
  exact MvPolynomial.MLE_eval_zeroOne (bitsFin2 ω) f

/-- `bitsFin2` inverts `finFunctionFinEquiv` on `Fin (2 ^ m)`. -/
theorem bitsFin2_eq_finFunctionFinEquiv_symm {m : ℕ} (ω : Fin (2 ^ m)) :
    bitsFin2 ω = finFunctionFinEquiv.symm ω := by
  funext i
  apply Fin.ext
  rw [finFunctionFinEquiv_symm_apply_val]
  simp only [bitsFin2, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  split_ifs with h
  · simp [h]
  · simp [show (ω : ℕ) / 2 ^ (i : ℕ) % 2 = 0 by omega]

omit [Fintype L] [DecidableEq L] in
/-- Two multilinear inputs with equal `lagrangeCoeffs` on all `ω < 2 ^ m` are equal. -/
theorem input_eq_of_lagrangeCoeffs_eq {m : ℕ} {t₁ t₂ : Input L 1 m}
    (h : ∀ ω : Fin (2 ^ m), lagrangeCoeffs t₁ ω = lagrangeCoeffs t₂ ω) : t₁ = t₂ := by
  apply toMultilinearPoly_injective
  apply MvPolynomial.MLEEquiv.injective
  funext x
  let ω : Fin (2 ^ m) := finFunctionFinEquiv x
  have hω : bitsOfIndex ω = (fun i => ((x i : Fin 2) : L)) := by
    have hbits : bitsFin2 ω = x := by
      rw [bitsFin2_eq_finFunctionFinEquiv_symm, Equiv.symm_apply_apply]
    funext i
    have hi := congrFun hbits i
    simp only [bitsOfIndex, bitsFin2] at hi ⊢
    rw [← hi]
    cases (ω : ℕ).testBit i <;> simp
  have := h ω
  rw [lagrangeCoeffs_eq_eval_bitsOfIndex, lagrangeCoeffs_eq_eval_bitsOfIndex, hω] at this
  exact this

/-- Slice `lane` of `t : Input L 1 s.totalRounds` as a multilinear in `s.logDimension` variables. -/
def laneSlice (s : FoldSchedule) (t : Input L 1 s.totalRounds)
    (lane : Fin (2 ^ s.logBatchSize)) : Input L 1 s.logDimension :=
  inputFromValues fun x =>
    lagrangeCoeffs t ((finFunctionFinEquiv x).val * 2 ^ s.logBatchSize + lane.val)

omit [Fintype L] [DecidableEq L] in
/-- The Lagrange coefficients of `laneSlice s t lane` on `j < 2 ^ s.logDimension` are the
`lane`-th interleaved slice of `t`. -/
theorem lagrangeCoeffs_laneSlice (s : FoldSchedule) (t : Input L 1 s.totalRounds)
    (lane : Fin (2 ^ s.logBatchSize)) {j : ℕ} (hj : j < 2 ^ s.logDimension) :
    lagrangeCoeffs (laneSlice s t lane) j =
      lagrangeCoeffs t (j * 2 ^ s.logBatchSize + lane.val) := by
  have h1 := lagrangeCoeffs_inputFromValues (L := L)
    (fun x : Fin s.logDimension → Fin 2 =>
      lagrangeCoeffs t ((finFunctionFinEquiv x).val * 2 ^ s.logBatchSize + lane.val))
    ⟨j, hj⟩
  refine h1.trans ?_
  rw [bitsFin2_eq_finFunctionFinEquiv_symm, Equiv.apply_symm_apply]

omit [Fintype L] [DecidableEq L] in
/-- Lane `lane` of `encodeInterleaved β s t` equals `encode β (laneSlice s t lane)`. -/
theorem encodeInterleaved_eq_encode_laneSlice (β : ℕ → L) (s : FoldSchedule)
    (t : Input L 1 s.totalRounds) (x : L) (lane : Fin (2 ^ s.logBatchSize)) :
    encodeInterleaved β s t x lane = encode β (laneSlice s t lane) x := by
  unfold encodeInterleaved encode
  have hcongr : ∀ (i m : ℕ) (a b : ℕ → L) (z : L),
      (∀ j < 2 ^ m, a j = b j) → novelEval β i m a z = novelEval β i m b z := by
    intro i m
    induction m generalizing i with
    | zero =>
      intro a b z h
      exact h 0 (by simp)
    | succ m ih =>
      intro a b z h
      simp only [novelEval]
      rw [ih (i + 1) _ _ _ (fun j hj => h (2 * j) (by rw [Nat.pow_succ]; omega)),
        ih (i + 1) _ _ _ (fun j hj => h (2 * j + 1) (by rw [Nat.pow_succ]; omega))]
  exact hcongr 0 s.logDimension _ _ x fun j hj => (lagrangeCoeffs_laneSlice s t lane hj).symm

/-- Reassemble `2 ^ s.logBatchSize` lane multilinears into one `Input L 1 s.totalRounds`. -/
def inputOfLanes (s : FoldSchedule)
    (lanes : Fin (2 ^ s.logBatchSize) → Input L 1 s.logDimension) : Input L 1 s.totalRounds :=
  inputFromValues fun x =>
    let idx := (finFunctionFinEquiv x).val
    let lane : Fin (2 ^ s.logBatchSize) := ⟨idx % 2 ^ s.logBatchSize, Nat.mod_lt _ (by positivity)⟩
    lagrangeCoeffs (lanes lane) (idx / 2 ^ s.logBatchSize)

omit [Fintype L] [DecidableEq L] in
/-- Slicing `inputOfLanes s lanes` at `lane` recovers `lanes lane`. -/
theorem laneSlice_inputOfLanes (s : FoldSchedule)
    (lanes : Fin (2 ^ s.logBatchSize) → Input L 1 s.logDimension)
    (lane : Fin (2 ^ s.logBatchSize)) :
    laneSlice s (inputOfLanes s lanes) lane = lanes lane := by
  apply input_eq_of_lagrangeCoeffs_eq
  intro ω
  rw [lagrangeCoeffs_laneSlice s _ lane ω.isLt]
  have hlt : ω.val * 2 ^ s.logBatchSize + lane.val < 2 ^ s.totalRounds := by
    have htr : s.totalRounds = s.logBatchSize + s.logDimension := rfl
    rw [htr, pow_add, mul_comm (2 ^ s.logBatchSize)]
    have h1 := ω.isLt
    have h2 := lane.isLt
    nlinarith
  have h1 := lagrangeCoeffs_inputFromValues (L := L)
    (fun x : Fin s.totalRounds → Fin 2 =>
      let idx := (finFunctionFinEquiv x).val
      let ln : Fin (2 ^ s.logBatchSize) :=
        ⟨idx % 2 ^ s.logBatchSize, Nat.mod_lt _ (by positivity)⟩
      lagrangeCoeffs (lanes ln) (idx / 2 ^ s.logBatchSize))
    ⟨ω.val * 2 ^ s.logBatchSize + lane.val, hlt⟩
  refine h1.trans ?_
  dsimp only
  rw [bitsFin2_eq_finFunctionFinEquiv_symm, Equiv.apply_symm_apply]
  have hpos : 0 < 2 ^ s.logBatchSize := by positivity
  have hmod : (ω.val * 2 ^ s.logBatchSize + lane.val) % 2 ^ s.logBatchSize = lane.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt lane.isLt]
  have hdiv : (ω.val * 2 ^ s.logBatchSize + lane.val) / 2 ^ s.logBatchSize = ω.val := by
    rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt lane.isLt, add_zero]
  rw [hdiv]
  have hfin : (⟨(ω.val * 2 ^ s.logBatchSize + lane.val) % 2 ^ s.logBatchSize,
      Nat.mod_lt _ hpos⟩ : Fin (2 ^ s.logBatchSize)) = lane := Fin.ext hmod
  rw [hfin]

variable (s : FoldSchedule) [NeZero s.logDimension] [NeZero s.logInvRate]
variable (hrate : s.logDimension + s.logInvRate < d) (β : ℕ → L)

/-- Every codeword in `code 0` is uniquely the encoding `encode β t` of an
`Input L 1 s.logDimension`. -/
theorem exists_unique_input_of_mem_code (hbasis : ∀ j : Fin d, β j = β' j)
    {g : sDomain 𝔽q β' hrate 0 → L}
    (hg : g ∈ code 𝔽q β' (h_ℓ_add_R_rate := hrate) 0) :
    ∃! t : Input L 1 s.logDimension, ∀ y, g y = encode β t y := by
  classical
  have hfw : FiberwiseClose 𝔽q β' (h_ℓ_add_R_rate := hrate) (i := 0) 0 rfl (Nat.zero_le _) g := by
    unfold FiberwiseClose
    have hzero : fiberwiseDistance 𝔽q β' (h_ℓ_add_R_rate := hrate) (i := 0) 0 rfl
        (Nat.zero_le _) g = 0 := by
      apply le_antisymm _ bot_le
      unfold fiberwiseDistance
      exact Nat.sInf_le ⟨⟨g, hg⟩, Set.mem_univ _, by
        simp [pairFiberwiseDistance, fiberwiseDisagreementSet]⟩
    rw [hzero]
    simp only [Nat.cast_zero, mul_zero]
    exact_mod_cast codeDistance_pos 𝔽q β' (h_ℓ_add_R_rate := hrate) 0
  obtain ⟨tpoly, htpoly⟩ := extractMlp_zero_isSome_of_fiberwiseClose 𝔽q β'
    (h_ℓ_add_R_rate := hrate) (destIdx := 0) (steps := 0) rfl (Nat.zero_le _) g hfw
  let t : Input L 1 s.logDimension := ofMultilinearPoly tpoly
  have hpair : PairUniqueDecodingClose 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 g
      (fun y => encode β t y) := by
    rw [encode_eq_polyToOracleFunc 𝔽q hbasis hrate t]
    simpa [t] using (extractMlp_eq_some_iff_pairUniqueDecodingClose 𝔽q β'
      (h_ℓ_add_R_rate := hrate) g tpoly).mp htpoly
  have hmem : (fun y : sDomain 𝔽q β' hrate 0 => encode β t y) ∈
      code 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 := by
    rw [encode_eq_polyToOracleFunc 𝔽q hbasis hrate t]
    exact (polynomialCodeword 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 _).property
  have heq : g = fun y : sDomain 𝔽q β' hrate 0 => encode β t y := by
    apply Code.eq_of_lt_dist hg hmem
    unfold PairUniqueDecodingClose at hpair
    change hammingDist g (fun y : sDomain 𝔽q β' hrate 0 => encode β t y) <
      codeDistance 𝔽q β' (h_ℓ_add_R_rate := hrate) 0
    omega
  refine ⟨t, fun y => congrFun heq y, fun t' ht' => ?_⟩
  have hpair' : PairUniqueDecodingClose 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 g
      (fun y => encode β t' y) := by
    unfold PairUniqueDecodingClose
    have : g = fun y : sDomain 𝔽q β' hrate 0 => encode β t' y := funext ht'
    rw [this, hammingDist_self, mul_zero]
    exact codeDistance_pos 𝔽q β' (h_ℓ_add_R_rate := hrate) 0
  have hdec' := (extractMlp_eq_some_iff_pairUniqueDecodingClose 𝔽q β'
    (h_ℓ_add_R_rate := hrate) g (toMultilinearPoly t')).mpr (by
      dsimp only [toMultilinearPoly]
      rw [← encode_eq_polyToOracleFunc 𝔽q hbasis hrate t']
      exact hpair')
  rw [htpoly] at hdec'
  exact toMultilinearPoly_injective (by simpa [t] using Option.some_injective _ hdec'.symm)

/-! ### Closeness to an interleaved commitment and lane bad events -/

/-- Unique-decoding agreement threshold on `S⁽⁰⁾`: a word agreeing with a codeword on at least
`udrAgreementThreshold` coordinates of `S⁽⁰⁾` has `2 * hammingDist < codeDistance 0`. -/
def udrAgreementThreshold : ℕ :=
  Fintype.card (sDomain 𝔽q β' hrate 0) - (codeDistance 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 - 1) / 2

/-- Closeness of the initial interleaved oracle `w₀` to `encodeInterleaved β s t` within the
unique-decoding radius of `code 0` on `S⁽⁰⁾` (counted by symbol positions in `S⁽⁰⁾`). -/
def CloseToInterleaved (w₀ : L → Fin (2 ^ s.logBatchSize) → L)
    (t : Input L 1 s.totalRounds) : Prop :=
  2 * hammingDist (fun y : sDomain 𝔽q β' hrate 0 => w₀ y)
      (fun y : sDomain 𝔽q β' hrate 0 => encodeInterleaved β s t y) <
    codeDistance 𝔽q β' (h_ℓ_add_R_rate := hrate) 0

omit hF₂ [Fact (β' 0 = 1)] [NeZero s.logDimension] [NeZero s.logInvRate] in
/-- Agreement-set cardinality at least `udrAgreementThreshold` is equivalent to
`2 * hammingDist < codeDistance 0`. -/
theorem udrAgreementThreshold_le_card_iff {α : Type*} [DecidableEq α]
    (u v : sDomain 𝔽q β' hrate 0 → α) :
    udrAgreementThreshold 𝔽q β' s hrate ≤ (Finset.univ.filter fun y => u y = v y).card ↔
      2 * hammingDist u v < codeDistance 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 := by
  have hdpos := codeDistance_pos 𝔽q β' (h_ℓ_add_R_rate := hrate) 0
  have hsum : (Finset.univ.filter fun y => u y = v y).card + hammingDist u v =
      Fintype.card (sDomain 𝔽q β' hrate 0) := by
    rw [hammingDist, ← Finset.card_union_of_disjoint]
    · convert Finset.card_univ
      ext y
      simp [em]
    · rw [Finset.disjoint_filter]
      intro y _ h1 h2
      exact h2 h1
  unfold udrAgreementThreshold
  omega

/-- **`CloseToInterleaved` uniquely determines the witness `t`**. -/
theorem closeToInterleaved_unique (hbasis : ∀ j : Fin d, β j = β' j)
    {w₀ : L → Fin (2 ^ s.logBatchSize) → L} {t₁ t₂ : Input L 1 s.totalRounds}
    (h₁ : CloseToInterleaved 𝔽q β' s hrate β w₀ t₁)
    (h₂ : CloseToInterleaved 𝔽q β' s hrate β w₀ t₂) : t₁ = t₂ := by
  apply input_eq_of_lagrangeCoeffs_eq
  intro ω
  have hpos : 0 < 2 ^ s.logBatchSize := by positivity
  let lane : Fin (2 ^ s.logBatchSize) := ⟨ω.val % 2 ^ s.logBatchSize, Nat.mod_lt _ hpos⟩
  have hdiv : ω.val / 2 ^ s.logBatchSize < 2 ^ s.logDimension := by
    rw [Nat.div_lt_iff_lt_mul hpos]
    have hlt : ω.val < 2 ^ (s.logBatchSize + s.logDimension) := ω.isLt
    rw [pow_add, mul_comm] at hlt
    exact hlt
  have hlane_eq : laneSlice s t₁ lane = laneSlice s t₂ lane := by
    have hclose : ∀ t, CloseToInterleaved 𝔽q β' s hrate β w₀ t →
        PairUniqueDecodingClose 𝔽q β' (h_ℓ_add_R_rate := hrate) 0
          (fun y => w₀ y lane) (fun y => encode β (laneSlice s t lane) y) := by
      intro t ht
      unfold PairUniqueDecodingClose
      refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 ?_) ht
      refine Finset.card_le_card fun y hy => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      intro hfun
      apply hy
      rw [← encodeInterleaved_eq_encode_laneSlice]
      exact congrFun hfun lane
    have hc₁ := hclose t₁ h₁
    have hc₂ := hclose t₂ h₂
    have hm₁ : (fun y : sDomain 𝔽q β' hrate 0 => encode β (laneSlice s t₁ lane) y) ∈
        code 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 := by
      rw [encode_eq_polyToOracleFunc 𝔽q hbasis hrate]
      exact (polynomialCodeword 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 _).property
    have hm₂ : (fun y : sDomain 𝔽q β' hrate 0 => encode β (laneSlice s t₂ lane) y) ∈
        code 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 := by
      rw [encode_eq_polyToOracleFunc 𝔽q hbasis hrate]
      exact (polynomialCodeword 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 _).property
    have hcode_eq : (fun y : sDomain 𝔽q β' hrate 0 => encode β (laneSlice s t₁ lane) y) =
        fun y : sDomain 𝔽q β' hrate 0 => encode β (laneSlice s t₂ lane) y := by
      apply Code.eq_of_lt_dist hm₁ hm₂
      change hammingDist
        (fun y : sDomain 𝔽q β' hrate 0 => encode β (laneSlice s t₁ lane) y)
        (fun y : sDomain 𝔽q β' hrate 0 => encode β (laneSlice s t₂ lane) y) <
        codeDistance 𝔽q β' (h_ℓ_add_R_rate := hrate) 0
      have htri := hammingDist_triangle
        (fun y : sDomain 𝔽q β' hrate 0 => encode β (laneSlice s t₁ lane) y)
        (fun y : sDomain 𝔽q β' hrate 0 => w₀ y lane)
        (fun y : sDomain 𝔽q β' hrate 0 => encode β (laneSlice s t₂ lane) y)
      rw [hammingDist_comm (fun y : sDomain 𝔽q β' hrate 0 => encode β (laneSlice s t₁ lane) y)
        (fun y : sDomain 𝔽q β' hrate 0 => w₀ y lane)] at htri
      unfold PairUniqueDecodingClose at hc₁ hc₂
      omega
    obtain ⟨_, _, huniq⟩ := exists_unique_input_of_mem_code 𝔽q β' s hrate β hbasis hm₁
    exact (huniq (laneSlice s t₁ lane) (fun _ => rfl)).trans
      (huniq (laneSlice s t₂ lane) (fun y => congrFun hcode_eq y)).symm
  have h1 := lagrangeCoeffs_laneSlice s t₁ lane hdiv
  have h2 := lagrangeCoeffs_laneSlice s t₂ lane hdiv
  rw [hlane_eq] at h1
  have hmod : ω.val / 2 ^ s.logBatchSize * 2 ^ s.logBatchSize + lane.val = ω.val := by
    rw [mul_comm]
    exact Nat.div_add_mod ω.val (2 ^ s.logBatchSize)
  rw [hmod] at h1 h2
  exact h1.symm.trans h2

/-- Every residual lane word at step `j ≤ s.logBatchSize` has a close interleaved codeword in
`code 0`. -/
def HasCloseInterleavedCodeword (j : ℕ) (hj : j ≤ s.logBatchSize) (r_lane : Fin j → L)
    (w₀ : L → Fin (2 ^ s.logBatchSize) → L) : Prop :=
  ∃ c : Fin (2 ^ (s.logBatchSize - j)) → sDomain 𝔽q β' hrate 0 → L,
    (∀ u, c u ∈ code 𝔽q β' (h_ℓ_add_R_rate := hrate) 0) ∧
    udrAgreementThreshold 𝔽q β' s hrate ≤
      (familyAgreementSet c
        (residualLanes s.logBatchSize (fun y : sDomain 𝔽q β' hrate 0 => w₀ y) hj r_lane)).card

/-- **Fresh lane-folding bad event at round `j < s.logBatchSize`**: the residual interleaved word
has no close interleaved codeword before challenge `y`, and acquires one after folding by `y`. -/
def LaneStepBadEvent (j : ℕ) (hj : j < s.logBatchSize) (r_lane : Fin j → L)
    (w₀ : L → Fin (2 ^ s.logBatchSize) → L) (y : L) : Prop :=
  ¬ HasCloseInterleavedCodeword 𝔽q β' s hrate j hj.le r_lane w₀ ∧
    HasCloseInterleavedCodeword 𝔽q β' s hrate (j + 1) hj (Fin.snoc r_lane y) w₀

/-- **Cumulative lane-folding bad event** before challenge `j ≤ s.logBatchSize`: some earlier lane
round `i < j` triggered `LaneStepBadEvent`. -/
def HasLaneBadEvent (j : ℕ) (r_lane : Fin j → L) (w₀ : L → Fin (2 ^ s.logBatchSize) → L) : Prop :=
  ∃ i : Fin j, ∃ hi : (i : ℕ) < s.logBatchSize,
    LaneStepBadEvent 𝔽q β' s hrate i hi (challengeSlice r_lane 0 i (by omega)) w₀ (r_lane i)

omit hF₂ [Fact (β' 0 = 1)] [NeZero s.logDimension] [NeZero s.logInvRate] in
/-- No lane bad event can occur before round `0`. -/
theorem not_hasLaneBadEvent_zero (r_lane : Fin 0 → L)
    (w₀ : L → Fin (2 ^ s.logBatchSize) → L) :
    ¬ HasLaneBadEvent 𝔽q β' s hrate 0 r_lane w₀ := by
  rintro ⟨i, -⟩
  exact i.elim0

omit hF₂ [Fact (β' 0 = 1)] [NeZero s.logDimension] [NeZero s.logInvRate] in
/-- `HasLaneBadEvent` after appending challenge `y` at round `j < s.logBatchSize`. -/
theorem hasLaneBadEvent_snoc_iff {j : ℕ} (hj : j < s.logBatchSize) (r_lane : Fin j → L) (y : L)
    (w₀ : L → Fin (2 ^ s.logBatchSize) → L) :
    HasLaneBadEvent 𝔽q β' s hrate (j + 1) (Fin.snoc r_lane y) w₀ ↔
      HasLaneBadEvent 𝔽q β' s hrate j r_lane w₀ ∨
        LaneStepBadEvent 𝔽q β' s hrate j hj r_lane w₀ y := by
  unfold HasLaneBadEvent
  rw [Fin.exists_fin_succ']
  refine or_congr (exists_congr fun i => ?_) ?_
  · simp only [Fin.val_castSucc, Fin.snoc_castSucc]
    refine exists_congr fun hi => ?_
    rw [challengeSlice_snoc_of_le r_lane y 0 i (by omega) (by omega)]
  · simp only [Fin.val_last, Fin.snoc_last, exists_prop_of_true hj]
    have hslice : challengeSlice (Fin.snoc r_lane y) 0 j (by omega) = r_lane := by
      funext k
      simp only [challengeSlice, Nat.zero_add]
      exact Fin.snoc_castSucc (α := fun _ => L) (p := r_lane) (x := y) k
    rw [hslice]

/-! ### Proximity-gap bound and witness recovery through the lane folds -/

omit [Fact (β' 0 = 1)] [NeZero s.logDimension] in
/-- **Full-set level witness for `code 0` at `udrAgreementThreshold`** with exceptional set size
at most `|S⁽⁰⁾| = 2 ^ s.logDomain`. -/
theorem fullSetLevelWitness_code_zero :
    FullSetLevelWitness (code 𝔽q β' (h_ℓ_add_R_rate := hrate) 0)
      (udrAgreementThreshold 𝔽q β' s hrate)
      (Fintype.card (sDomain 𝔽q β' hrate 0)) := by
  classical
  let dom : sDomain 𝔽q β' hrate 0 ↪ L := ⟨Subtype.val, fun _ _ h => Subtype.ext h⟩
  have hcard : Fintype.card (sDomain 𝔽q β' hrate 0) = 2 ^ s.logDomain := by
    have hR : s.logInvRate ≠ 0 := NeZero.ne s.logInvRate
    have hsc := sDomain_card 𝔽q β' hrate 0 (by simp; omega)
    rw [hF₂.out] at hsc
    simpa [FoldSchedule.logDomain] using hsc
  have hdeg_le : 2 ^ s.logDimension ≤ Fintype.card (sDomain 𝔽q β' hrate 0) := by
    rw [hcard]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  let d₀ := codeDistance 𝔽q β' (h_ℓ_add_R_rate := hrate) 0
  have hd₀_eq : d₀ = Fintype.card (sDomain 𝔽q β' hrate 0) - 2 ^ s.logDimension + 1 := by
    have h := codeDistance_eq 𝔽q β' (h_ℓ_add_R_rate := hrate) (i := 0) (by simp)
    simpa [d₀, hcard, FoldSchedule.logDomain] using h
  have hthresh_ge : 2 ^ s.logDimension ≤ udrAgreementThreshold 𝔽q β' s hrate := by
    unfold udrAgreementThreshold
    omega
  have hcard_pos : (0 : ℝ) < Fintype.card (sDomain 𝔽q β' hrate 0) := by
    rw [hcard]; positivity
  let r₀ : ℕ := (d₀ - 1) / 2
  let δ : ℝ≥0 := ⟨(r₀ : ℝ) / (Fintype.card (sDomain 𝔽q β' hrate 0) : ℝ), by positivity⟩
  have hδ : δ ≤ relativeUniqueDecodingRadius
      (ReedSolomon.code dom (2 ^ s.logDimension) : Set (sDomain 𝔽q β' hrate 0 → L)) := by
    have hne : NeZero (2 ^ s.logDimension) := ⟨by positivity⟩
    rw [ReedSolomon.relativeUniqueDecodingRadius_RS_eq (n := 2 ^ s.logDimension) hdeg_le]
    rw [← NNReal.coe_le_coe]
    have hfrac_le : ((2 ^ s.logDimension : ℕ) : ℝ≥0) /
        (Fintype.card (sDomain 𝔽q β' hrate 0)) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast hdeg_le) (by positivity)
    rw [NNReal.coe_div, NNReal.coe_sub hfrac_le, NNReal.coe_one, NNReal.coe_div,
      NNReal.coe_natCast, NNReal.coe_natCast, NNReal.coe_ofNat]
    change (r₀ : ℝ) / (Fintype.card (sDomain 𝔽q β' hrate 0) : ℝ) ≤ _
    have hr₀_le : (2 * r₀ : ℝ) ≤
        (Fintype.card (sDomain 𝔽q β' hrate 0) : ℝ) - ((2 ^ s.logDimension : ℕ) : ℝ) := by
      have hnat : 2 * r₀ + 2 ^ s.logDimension ≤ Fintype.card (sDomain 𝔽q β' hrate 0) := by
        dsimp only [r₀]; omega
      have hcast : ((2 * r₀ + 2 ^ s.logDimension : ℕ) : ℝ) ≤
          (Fintype.card (sDomain 𝔽q β' hrate 0) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast
      linarith
    rw [div_le_iff₀ hcard_pos]
    have hmul : ((1 - ((2 ^ s.logDimension : ℕ) : ℝ) /
        Fintype.card (sDomain 𝔽q β' hrate 0)) / 2) *
        Fintype.card (sDomain 𝔽q β' hrate 0) =
        ((Fintype.card (sDomain 𝔽q β' hrate 0) : ℝ) - ((2 ^ s.logDimension : ℕ) : ℝ)) / 2 := by
      field_simp [hcard_pos.ne']
    rw [hmul]
    linarith
  have hceil : ⌈(Fintype.card (sDomain 𝔽q β' hrate 0) : ℝ) * (1 - (δ : ℝ))⌉₊ =
      udrAgreementThreshold 𝔽q β' s hrate := by
    have hr₀_le_card : r₀ ≤ Fintype.card (sDomain 𝔽q β' hrate 0) := by
      dsimp only [r₀]
      have : d₀ - 1 ≤ Fintype.card (sDomain 𝔽q β' hrate 0) := by
        rw [hd₀_eq, Nat.add_sub_cancel]
        exact Nat.sub_le _ _
      omega
    have hval : (Fintype.card (sDomain 𝔽q β' hrate 0) : ℝ) * (1 - (δ : ℝ)) =
        ((udrAgreementThreshold 𝔽q β' s hrate : ℕ) : ℝ) := by
      change (Fintype.card (sDomain 𝔽q β' hrate 0) : ℝ) *
          (1 - (r₀ : ℝ) / (Fintype.card (sDomain 𝔽q β' hrate 0) : ℝ)) = _
      unfold udrAgreementThreshold
      rw [Nat.cast_sub hr₀_le_card]
      change _ = (Fintype.card (sDomain 𝔽q β' hrate 0) : ℝ) - (r₀ : ℝ)
      field_simp [hcard_pos.ne']
    rw [hval, Nat.ceil_natCast]
  refine ReedSolomon.fullSetLevelWitness_code dom (fun w => ?_) hthresh_ge
  obtain ⟨E, hE, hgood⟩ := ProximityGap.exists_exactPowerAgreement_unique
    (ℓ := 1) dom w hdeg_le δ hδ
  refine ⟨E, by simpa using hE, fun z hz Q hQ hA => ?_⟩
  exact hgood z hz Q hQ (by rwa [hceil])

omit [Fact (β' 0 = 1)] [NeZero s.logDimension] in
variable [SampleableType L] in
/-- **Per-challenge lane-folding error bound**: for `j < s.logBatchSize`, a uniform challenge `y`
triggers `LaneStepBadEvent` with probability at most `2 ^ s.logDomain / |L|`. -/
theorem prob_laneStepBadEvent_le {j : ℕ} (hj : j < s.logBatchSize) (r_lane : Fin j → L)
    (w₀ : L → Fin (2 ^ s.logBatchSize) → L) :
    Pr{let y ← $ᵗ L}[LaneStepBadEvent 𝔽q β' s hrate j hj r_lane w₀ y] ≤
      2 ^ s.logDomain / Fintype.card L := by
  classical
  let prev := residualLanes s.logBatchSize (fun y : sDomain 𝔽q β' hrate 0 => w₀ y) hj.le r_lane
  let prev' : Fin (2 ^ (s.logBatchSize - (j + 1) + 1)) → sDomain 𝔽q β' hrate 0 → L :=
    fun k => prev (k.cast (by congr 1; omega))
  let u₀ : Fin (2 ^ (s.logBatchSize - (j + 1))) → sDomain 𝔽q β' hrate 0 → L :=
    fun u => prev' ⟨2 * u.val, by have := u.isLt; rw [Nat.pow_succ]; omega⟩
  let u₁ : Fin (2 ^ (s.logBatchSize - (j + 1))) → sDomain 𝔽q β' hrate 0 → L :=
    fun u => prev' ⟨2 * u.val + 1, by have := u.isLt; rw [Nat.pow_succ]; omega⟩
  obtain ⟨bad, hbad_card, hbad_spec⟩ :=
    fullSetLevelWitness_code_zero 𝔽q β' s hrate (Fin (2 ^ (s.logBatchSize - (j + 1)))) u₀ u₁
  have hsub : ∀ y, LaneStepBadEvent 𝔽q β' s hrate j hj r_lane w₀ y → y ∈ bad := by
    intro y ⟨hnot, ⟨c, hc_mem, hc_card⟩⟩
    by_contra hy
    have hfold_eq : residualLanes s.logBatchSize (fun z : sDomain 𝔽q β' hrate 0 => w₀ z)
        hj (Fin.snoc r_lane y) = fun u => binaryLineFold y (u₀ u) (u₁ u) := by
      rw [residualLanes_snoc]
      rfl
    rw [hfold_eq] at hc_card
    obtain ⟨c₀, c₁, hc₀, hc₁, _, hset⟩ := hbad_spec y hy c hc_mem hc_card
    apply hnot
    have hpow : 2 ^ (s.logBatchSize - j) = 2 ^ (s.logBatchSize - (j + 1)) * 2 := by
      rw [show s.logBatchSize - j = s.logBatchSize - (j + 1) + 1 by omega, Nat.pow_succ]
    let cPrev : Fin (2 ^ (s.logBatchSize - j)) → sDomain 𝔽q β' hrate 0 → L := fun k =>
      let idx : Fin (2 ^ (s.logBatchSize - (j + 1))) := ⟨k.val / 2, by have := k.isLt; omega⟩
      if k.val % 2 = 0 then c₀ idx else c₁ idx
    refine ⟨cPrev, fun k => by dsimp only [cPrev]; split_ifs <;> [exact hc₀ _; exact hc₁ _], ?_⟩
    refine hc_card.trans (Finset.card_le_card fun x hx => ?_)
    rw [hset, Finset.mem_inter, mem_familyAgreementSet, mem_familyAgreementSet] at hx
    rw [mem_familyAgreementSet]
    intro k
    dsimp only [cPrev]
    split_ifs with hmod
    · have hk : 2 * (k.val / 2) = k.val := by omega
      have := hx.1 ⟨k.val / 2, by have := k.isLt; omega⟩
      simpa [u₀, prev', prev, Fin.cast, hk] using this
    · have hk : 2 * (k.val / 2) + 1 = k.val := by omega
      have := hx.2 ⟨k.val / 2, by have := k.isLt; omega⟩
      simpa [u₁, prev', prev, Fin.cast, hk] using this
  have hcard : Fintype.card (sDomain 𝔽q β' hrate 0) = 2 ^ s.logDomain := by
    have hR : s.logInvRate ≠ 0 := NeZero.ne s.logInvRate
    have hsc := sDomain_card 𝔽q β' hrate 0 (by simp; omega)
    rw [hF₂.out] at hsc
    simpa [FoldSchedule.logDomain] using hsc
  refine (prEvent_mono ($ᵗ L) _ (fun y => y ∈ bad) hsub).trans ?_
  rw [SampleableType.prEvent_uniformSample]
  have hfilt : (Finset.univ.filter fun y : L => y ∈ bad).card = bad.card := by
    simp
  rw [hfilt]
  gcongr
  exact_mod_cast hbad_card.trans_eq hcard

/-- **Witness recovery through the lane folds**: outside `HasLaneBadEvent`, if the final
lane-folded word `foldLanes r_lane w₀` is within unique-decoding radius of a codeword `g₀ ∈ code 0`,
then there is a unique witness `t : Input L 1 s.totalRounds` such that `CloseToInterleaved w₀ t`
and `g₀` equals `scheduledHonestWord β s t (i := 0) r_lane` on `S⁽⁰⁾`. -/
theorem exists_closeToInterleaved_of_close_folded (hbasis : ∀ j : Fin d, β j = β' j)
    (w₀ : L → Fin (2 ^ s.logBatchSize) → L) (r_lane : Fin s.logBatchSize → L)
    (g₀ : sDomain 𝔽q β' hrate 0 → L)
    (hg₀ : g₀ ∈ code 𝔽q β' (h_ℓ_add_R_rate := hrate) 0)
    (hclose : PairUniqueDecodingClose 𝔽q β' (h_ℓ_add_R_rate := hrate) 0
      (fun y => foldLanes s.logBatchSize r_lane (w₀ y)) g₀)
    (hnoBad : ¬ HasLaneBadEvent 𝔽q β' s hrate s.logBatchSize r_lane w₀) :
    ∃ t : Input L 1 s.totalRounds,
      CloseToInterleaved 𝔽q β' s hrate β w₀ t ∧
      ∀ y : sDomain 𝔽q β' hrate 0, g₀ y = scheduledHonestWord β s t (i := 0) r_lane y := by
  classical
  have hfull : HasCloseInterleavedCodeword 𝔽q β' s hrate s.logBatchSize le_rfl r_lane w₀ := by
    refine ⟨fun _ => g₀, fun _ => hg₀, ?_⟩
    have hcard := (udrAgreementThreshold_le_card_iff 𝔽q β' s hrate
      (fun y : sDomain 𝔽q β' hrate 0 => g₀ y)
      (fun y : sDomain 𝔽q β' hrate 0 => foldLanes s.logBatchSize r_lane (w₀ y))).mpr
      (by
        rw [hammingDist_comm]
        exact hclose)
    refine hcard.trans (Finset.card_le_card fun y hy => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [mem_familyAgreementSet]
    intro u
    have hu_lt : u.val < 1 := by
      have h1 := u.isLt
      have h0 : 2 ^ (s.logBatchSize - s.logBatchSize) = 1 := by simp
      omega
    have hu : u = ⟨0, by simp⟩ := Fin.ext (show u.val = 0 by omega)
    rw [hu, residualLanes_full]
    exact hy
  have hback : ∀ (j : ℕ) (hj : j ≤ s.logBatchSize),
      HasCloseInterleavedCodeword 𝔽q β' s hrate j hj
        (challengeSlice r_lane 0 j (by omega)) w₀ →
      HasCloseInterleavedCodeword 𝔽q β' s hrate 0 (Nat.zero_le _) ![] w₀ := by
    intro j
    induction j with
    | zero =>
      intro _ h0
      have hnil : challengeSlice r_lane 0 0 (by omega) = ![] := by
        funext k; exact k.elim0
      rwa [hnil] at h0
    | succ j ih =>
      intro hj hsucc
      apply ih (by omega)
      by_contra hnot
      apply hnoBad
      refine ⟨⟨j, hj⟩, hj, hnot, ?_⟩
      have hsnoc : Fin.snoc (challengeSlice r_lane 0 j (by omega)) (r_lane ⟨j, hj⟩) =
          challengeSlice r_lane 0 (j + 1) (by omega) := by
        funext k
        induction k using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last]
          simp [challengeSlice]
        | cast k =>
          rw [Fin.snoc_castSucc]
          simp [challengeSlice]
      rwa [hsnoc]
  have hslice_all : challengeSlice r_lane 0 s.logBatchSize (by omega) = r_lane := by
    funext k; simp [challengeSlice]
  have hzero : HasCloseInterleavedCodeword 𝔽q β' s hrate 0 (Nat.zero_le _) ![] w₀ :=
    hback s.logBatchSize le_rfl (by rwa [hslice_all])
  obtain ⟨c, hc_mem, hc_card⟩ := hzero
  have hdec : ∀ u : Fin (2 ^ s.logBatchSize),
      ∃ t_u : Input L 1 s.logDimension, ∀ y, c (u.cast (by simp)) y = encode β t_u y :=
    fun u => (exists_unique_input_of_mem_code 𝔽q β' s hrate β hbasis (hc_mem _)).exists
  choose lanes hlanes using hdec
  let t : Input L 1 s.totalRounds := inputOfLanes s lanes
  have hclose_t : CloseToInterleaved 𝔽q β' s hrate β w₀ t := by
    rw [CloseToInterleaved, ← udrAgreementThreshold_le_card_iff 𝔽q β' s hrate]
    refine hc_card.trans (Finset.card_le_card fun y hy => ?_)
    rw [mem_familyAgreementSet] at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    funext u
    have hu := hy (u.cast (by simp))
    rw [hlanes u y] at hu
    rw [encodeInterleaved_eq_encode_laneSlice, laneSlice_inputOfLanes]
    exact hu.symm
  have hfold_close : PairUniqueDecodingClose 𝔽q β' (h_ℓ_add_R_rate := hrate) 0
      (fun y => foldLanes s.logBatchSize r_lane (w₀ y))
      (fun y => scheduledHonestWord β s t (i := 0) r_lane y) := by
    unfold PairUniqueDecodingClose
    refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 ?_) hclose_t
    refine Finset.card_le_card fun y hy => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    intro heq
    apply hy
    rw [← foldLanes_encodeInterleaved, heq]
  have hmem_honest : (fun y : sDomain 𝔽q β' hrate 0 =>
      scheduledHonestWord β s t (i := 0) r_lane y) ∈
      code 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 := by
    have hlin : (fun y : sDomain 𝔽q β' hrate 0 => scheduledHonestWord β s t (i := 0) r_lane y) =
        ∑ u : Fin (2 ^ s.logBatchSize),
          (∏ k : Fin s.logBatchSize,
            if u.val.testBit k then r_lane k else 1 - r_lane k) •
          (fun y : sDomain 𝔽q β' hrate 0 => encode β (lanes u) y) := by
      funext y
      rw [← foldLanes_encodeInterleaved]
      have hfold_sum : ∀ (b : ℕ) (r : Fin b → L) (vals : Fin (2 ^ b) → L),
          foldLanes b r vals =
            ∑ u : Fin (2 ^ b),
              (∏ k : Fin b, if u.val.testBit k then r k else 1 - r k) * vals u := by
        intro b
        induction b with
        | zero =>
          intro r vals
          simp [foldLanes]
        | succ b ih =>
          intro r vals
          simp only [foldLanes, ih (Fin.tail r)]
          let e : Fin (2 ^ b) × Fin 2 ≃ Fin (2 ^ (b + 1)) :=
            { toFun := fun ⟨u, bit⟩ =>
                ⟨2 * u.val + bit.val, by
                  have := u.isLt; have := bit.isLt; rw [Nat.pow_succ]; omega⟩
              invFun := fun v =>
                (⟨v.val / 2, by
                  have h1 := v.isLt; have h2 : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b; omega⟩,
                  ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩)
              left_inv := fun ⟨u, bit⟩ => by
                ext
                · dsimp; omega
                · dsimp; have := bit.isLt; omega
              right_inv := fun v => by
                ext; dsimp; omega }
          rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Fin.sum_univ_two]
          simp only [e, Equiv.coe_fn_mk, Fin.val_zero, add_zero, Fin.val_one, Fin.tail,
            Fin.prod_univ_succ, Fin.val_succ, testBit_two_mul_zero, testBit_two_mul_add_one_zero,
            testBit_two_mul_succ, testBit_two_mul_add_one_succ, Bool.false_eq_true, ↓reduceIte]
          ring
      rw [hfold_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [encodeInterleaved_eq_encode_laneSlice, laneSlice_inputOfLanes]
    rw [hlin]
    refine Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ ?_
    rw [encode_eq_polyToOracleFunc 𝔽q hbasis hrate]
    exact (polynomialCodeword 𝔽q β' (h_ℓ_add_R_rate := hrate) 0 _).property
  have hcode_eq : g₀ = fun y : sDomain 𝔽q β' hrate 0 =>
      scheduledHonestWord β s t (i := 0) r_lane y := by
    apply Code.eq_of_lt_dist hg₀ hmem_honest
    change hammingDist g₀ (fun y : sDomain 𝔽q β' hrate 0 =>
      scheduledHonestWord β s t (i := 0) r_lane y) <
      codeDistance 𝔽q β' (h_ℓ_add_R_rate := hrate) 0
    have htri := hammingDist_triangle g₀
      (fun y : sDomain 𝔽q β' hrate 0 => foldLanes s.logBatchSize r_lane (w₀ y))
      (fun y : sDomain 𝔽q β' hrate 0 => scheduledHonestWord β s t (i := 0) r_lane y)
    rw [hammingDist_comm g₀
      (fun y : sDomain 𝔽q β' hrate 0 => foldLanes s.logBatchSize r_lane (w₀ y))] at htri
    unfold PairUniqueDecodingClose at hclose hfold_close
    omega
  exact ⟨t, hclose_t, fun y => congrFun hcode_eq y⟩

end

end Binius.BinaryBasefold.Scheduled
