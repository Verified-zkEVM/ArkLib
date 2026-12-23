/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Batched.Spec
import ArkLib.ProofSystem.Binius.Binius64.Batched.RelationBatching
import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri.Batch.Weights
import ArkLib.ProofSystem.Binius.Binius64.Opening.SpecCorrectness
import ArkLib.ProofSystem.RingSwitching.Packing.ProductSumcheck.Table
import Mathlib.Tactic.Ring

/-!
# Correctness of batched product-sumcheck

The combined Boolean sum equals the opening target, including the optional mask fold.
The batch multiplier evaluator agrees with that multiplier's multilinear extension.
Under the FRI evaluation hypothesis, the verifier therefore accepts the honest sumcheck.

## Main statements

* `profile_logLift_le`
* `messageLogLength_le_xVariableCount`
* `inputsMatch_shapes`
* `sum_booleanTable_eq_openingTarget`
* `evaluateMultiplier_eq_evalTable`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

open scoped BigOperators
open CompPoly

namespace Binius.Binius64.Batched

open AdditiveFri.Batch (Config OracleLayout)
open RingSwitching.Packing.ProductSumcheck

variable {F : Type} [CommRing F]

private theorem sum_lifted_mul (config : Config) (layout : OracleLayout)
    (message transparent : Array F)
    (hUnused : layout.logLift ≤ xVariableCount config - messageLogLength config layout)
    (hSize : messageLogLength config layout ≤ xVariableCount config) :
    (∑ x : Fin (2 ^ xVariableCount config),
      liftedMessage config layout message x * liftedTransparent config layout transparent x) =
    ∑ i : Fin (2 ^ messageLogLength config layout),
      message.getD i.val 0 * transparent.getD i.val 0 := by
  let n := messageLogLength config layout
  let unused := xVariableCount config - n
  let e : Fin (2 ^ n) × Fin (2 ^ unused) ≃ Fin (2 ^ xVariableCount config) :=
    finProdFinEquiv.trans (finCongr (by rw [← pow_add, Nat.add_sub_of_le hSize]))
  rw [← e.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (0 : Fin (2 ^ unused))]
  · have hx : (e (i, 0)).val = 2 ^ unused * i.val := by simp [e, finProdFinEquiv]
    have hPos : 0 < 2 ^ unused := Nat.two_pow_pos _
    have hSplit : 2 ^ unused = 2 ^ (unused - layout.logLift) * 2 ^ layout.logLift := by
      rw [← pow_add, Nat.sub_add_cancel hUnused]
    have hMod : (e (i, 0)).val % 2 ^ unused = 0 := by
      rw [hx, Nat.mul_mod_right]
    have hDiv : (e (i, 0)).val / 2 ^ unused = i.val := by
      rw [hx, Nat.mul_div_cancel_left _ hPos]
    have hLift : ((e (i, 0)).val / 2 ^ (unused - layout.logLift)) %
        2 ^ layout.logLift = 0 := by
      rw [hx, hSplit, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
        Nat.mul_mod_right]
    simp only [liftedMessage, liftedTransparent]
    change (if _ then _ else _) * (if _ then _ else _) = _
    simp [unused, n] at hMod hDiv hLift ⊢
    simp [hMod, hDiv, hLift]
  · intro j _ hj
    have hx : (e (i, j)).val = j.val + 2 ^ unused * i.val := by simp [e, finProdFinEquiv]
    have hMod : (e (i, j)).val % 2 ^ unused = j.val := by
      rw [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    have hNe : j.val ≠ 0 := fun h => hj (Fin.ext h)
    have hz : liftedTransparent config layout transparent (e (i, j)) = 0 := by
      unfold liftedTransparent
      change (if (e (i, j)).val % 2 ^ unused = 0 then _ else _) = 0
      simp [hMod, hNe]
    simp [hz]
  · simp

/-- Each oracle's lift fits in the opening's common Reed–Solomon message dimension. -/
theorem profile_logLift_le (config : Config) (h : hasOpeningProfile config = true)
    (i : Fin config.oracles.size) : config.oracles[i].logLift ≤ config.logDimension := by
  simp only [hasOpeningProfile, Bool.and_eq_true] at h
  have hValid := h.1.1
  simp only [Config.isValid, Bool.and_eq_true] at hValid
  exact of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp hValid.2 _ (Array.getElem_mem _))

/-- Each local table has at most as many variables as the shared table. -/
theorem messageLogLength_le_xVariableCount (config : Config) (i : Fin config.oracles.size) :
    messageLogLength config config.oracles[i] ≤ xVariableCount config := by
  have hLater := config.logLaterBatchSize_le_maxLater i
  unfold messageLogLength xVariableCount
  omega

private theorem sum_booleanTable_mul (config : Config) (messages transparents : Array (Array F)) :
    (∑ b : Fin (sumcheckChallengeCount config) → Fin 2,
      booleanTable config messages liftedMessage b *
      booleanTable config transparents liftedTransparent b) =
    ∑ z : Fin (2 ^ config.logOracleCount), ∑ x : Fin (2 ^ xVariableCount config),
      (match config.oracles[z.val]?, messages[z.val]? with
        | some layout, some table => liftedMessage config layout table x
        | _, _ => 0) *
      (match config.oracles[z.val]?, transparents[z.val]? with
        | some layout, some table => liftedTransparent config layout table x
        | _, _ => 0) := by
  let width := 2 ^ config.logOracleCount
  let e : Fin (2 ^ xVariableCount config) × Fin width ≃
      (Fin (sumcheckChallengeCount config) → Fin 2) :=
    finProdFinEquiv.trans ((finCongr (by
      dsimp [sumcheckChallengeCount, width]; rw [pow_add, mul_comm])).trans
      finFunctionFinEquiv.symm)
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
  have he : (finFunctionFinEquiv (e (x, z))).val = z.val + width * x.val := by
    simp [e, finProdFinEquiv]
  have hw : 0 < width := Nat.two_pow_pos _
  have hMod : (finFunctionFinEquiv (e (x, z))).val % width = z.val := by
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt z.isLt]
  have hDiv : (finFunctionFinEquiv (e (x, z))).val / width = x.val := by
    rw [he, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt z.isLt, zero_add]
  dsimp only [width] at hMod hDiv
  simp only [booleanTable, hMod, hDiv]
  rfl

omit [CommRing F] in
/-- Matching inputs have one message and multiplier of the prescribed size per layout.
The substituted mask has that size too, taking the message for unmasked oracles. -/
theorem inputsMatch_shapes (config : Config) (oracles : Array (RoundOracle F))
    (h : inputsMatch config oracles = true) :
    oracles.size = config.oracles.size ∧
    ∀ i : Fin oracles.size, ∀ j : Fin config.oracles.size, i.val = j.val →
      let n := 2 ^ messageLogLength config config.oracles[j]
      oracles[i].message.size = n ∧ oracles[i].transparent.size = n ∧
      (oracles[i].mask.getD oracles[i].message).size = n := by
  simp only [inputsMatch, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, ?_⟩
  intro i j hij
  let j' : Fin config.oracles.size := ⟨i.val, h.1 ▸ i.isLt⟩
  have hj' : j = j' := Fin.ext hij.symm
  subst j
  have hz : i.val < (config.oracles.zip oracles).size := by simp [← h.1, i.isLt]
  have hp := Array.all_eq_true_iff_forall_mem.mp h.2 _ (Array.getElem_mem hz)
  rw [Array.getElem_zip] at hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  refine ⟨hp.1.1, hp.1.2, ?_⟩
  have hm := hp.2
  cases ho : oracles[i].mask with
  | none => simpa [ho] using hp.1.1
  | some mask =>
    have he : oracles[i.val].mask = some mask := ho
    rw [he] at hm
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp hm).2

private theorem foldedMessage_size (gamma : Option F) (oracle : RoundOracle F) (n : Nat)
    (hm : oracle.message.size = n) (hb : (oracle.mask.getD oracle.message).size = n) :
    (foldedMessage gamma oracle).size = n := by
  cases gamma <;> cases h : oracle.mask <;> simp_all [foldedMessage]

private theorem innerProduct_foldedMessage (gamma : F) (oracle : RoundOracle F) (n : Nat)
    (hm : oracle.message.size = n) (ht : oracle.transparent.size = n)
    (hb : (oracle.mask.getD oracle.message).size = n) :
    innerProduct (foldedMessage (some gamma) oracle) oracle.transparent =
      AdditiveFri.evalBooleanPair gamma (innerProduct oracle.message oracle.transparent)
        (innerProduct (oracle.mask.getD oracle.message) oracle.transparent) := by
  rw [← sum_product_eq_innerProduct _ _ n (foldedMessage_size _ _ _ hm hb) ht,
    ← sum_product_eq_innerProduct _ _ n hm ht, ← sum_product_eq_innerProduct _ _ n hb ht]
  simp only [AdditiveFri.evalBooleanPair]
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hiM : i.val < oracle.message.size := hm.symm ▸ i.isLt
  cases h : oracle.mask with
  | none => simp [foldedMessage, h]
  | some mask =>
    have hb' : mask.size = n := by simpa only [h, Option.getD_some] using hb
    have hiB : i.val < mask.size := hb'.symm ▸ i.isLt
    have hiZip : i.val < (oracle.message.zip mask).size := by simp [hiM, hiB]
    simp only [foldedMessage, h, Option.getD_some, Array.getD_eq_getD_getElem?,
      Array.getElem?_map, getElem?_pos (oracle.message.zip mask) i.val hiZip,
      getElem?_pos oracle.message i.val hiM, getElem?_pos mask i.val hiB,
      Array.getElem_zip, Option.map_some, AdditiveFri.evalBooleanPair]
    ring

private theorem sum_padded_range (n m : Nat) (h : m ≤ n) (f : Nat → F)
    (hf : ∀ j, m ≤ j → j < n → f j = 0) :
    (∑ j : Fin n, f j.val) = ∑ j : Fin m, f j.val := by
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  exact (Finset.sum_subset (Finset.range_mono h) fun j hn hm =>
    hf j (Nat.le_of_not_lt fun hj => hm (Finset.mem_range.mpr hj)) (Finset.mem_range.mp hn)).symm

private theorem sum_booleanTable_mul_eq_rounds (config : Config) (oracles : Array (RoundOracle F))
    (gamma : Option F) (hp : hasOpeningProfile config = true)
    (hm : inputsMatch config oracles = true) :
    (∑ b : Fin (sumcheckChallengeCount config) → Fin 2,
      witnessTable config oracles gamma b *
      multiplierTable config (oracles.map (·.transparent)) b) =
    ∑ i : Fin oracles.size,
      innerProduct (foldedMessage gamma oracles[i]) oracles[i].transparent := by
  rw [witnessTable, multiplierTable, sum_booleanTable_mul]
  obtain ⟨hCount, hShapes⟩ := inputsMatch_shapes config oracles hm
  have hWidth : oracles.size ≤ 2 ^ config.logOracleCount := hCount ▸ config.oracle_count_le_pow
  let contribution (j : Nat) := ∑ x : Fin (2 ^ xVariableCount config),
      (match config.oracles[j]?, (oracles.map (foldedMessage gamma))[j]? with
        | some layout, some table => liftedMessage config layout table x
        | _, _ => 0) *
      (match config.oracles[j]?, (oracles.map (·.transparent))[j]? with
        | some layout, some table => liftedTransparent config layout table x
        | _, _ => 0)
  change (∑ j : Fin (2 ^ config.logOracleCount), contribution j.val) = _
  rw [sum_padded_range _ _ hWidth contribution (fun j hj _ => by
    unfold contribution
    simp [getElem?_neg, show ¬ j < config.oracles.size by omega])]
  refine Finset.sum_congr rfl fun i _ => ?_
  let j : Fin config.oracles.size := ⟨i.val, hCount ▸ i.isLt⟩
  obtain ⟨hs, ht, hb⟩ := hShapes i j rfl
  have hLift := profile_logLift_le config hp j
  have hLater := config.logLaterBatchSize_le_maxLater j
  have hSize := messageLogLength_le_xVariableCount config j
  have hUnused : config.oracles[j].logLift ≤
      xVariableCount config - messageLogLength config config.oracles[j] := by
    unfold messageLogLength xVariableCount
    omega
  unfold contribution
  simp only [Array.getElem?_map, getElem?_pos oracles i.val i.isLt,
    getElem?_pos config.oracles i.val j.isLt, Option.map_some]
  exact (sum_lifted_mul config config.oracles[j] (foldedMessage gamma oracles[i])
    oracles[i].transparent hUnused hSize).trans
      (sum_product_eq_innerProduct _ _ _ (foldedMessage_size gamma oracles[i] _ hs hb) ht)

/-- The combined Boolean product sum equals the opening target, after the optional mask fold. -/
theorem sum_booleanTable_eq_openingTarget (config : Config) (oracles : Array (RoundOracle F))
    (gamma : Option F) (hp : hasOpeningProfile config = true)
    (hm : inputsMatch config oracles = true) :
    openingTarget (honestClaim oracles) gamma (gamma.map fun _ => honestMaskClaim oracles) =
    some (∑ b : Fin (sumcheckChallengeCount config) → Fin 2,
      witnessTable config oracles gamma b *
      multiplierTable config (oracles.map (·.transparent)) b) := by
  rw [sum_booleanTable_mul_eq_rounds config oracles gamma hp hm]
  cases gamma with
  | none => simp [openingTarget, honestClaim, foldl_add_eq_sum, foldedMessage]
  | some gamma =>
    simp only [Option.map_some, openingTarget, honestClaim, honestMaskClaim, foldl_add_eq_sum,
      Option.some.injEq, AdditiveFri.evalBooleanPair]
    rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨hCount, hShapes⟩ := inputsMatch_shapes config oracles hm
    let j : Fin config.oracles.size := ⟨i.val, hCount ▸ i.isLt⟩
    obtain ⟨hs, ht, hb⟩ := hShapes i j rfl
    exact (innerProduct_foldedMessage gamma oracles[i] _ hs ht hb).symm
/-! ### Evaluation and replay correctness -/

private theorem evalTable_eq_sum {n : Nat} (coordinates : Array F) (hSize : coordinates.size = n)
    (f : (Fin n → Fin 2) → F) :
    RingSwitching.Packing.ProductSumcheck.Computable.evalTable f
        (fun j => coordinates.getD j.val 0) =
      ∑ i : Fin (2 ^ n),
        f (finFunctionFinEquiv.symm i) * AdditiveFri.Batch.oracleWeight coordinates i.val := by
  subst n
  rw [RingSwitching.Packing.ProductSumcheck.Computable.evalTable_eq_evalMle,
    AdditiveFri.Batch.evalMle_eq_oracleWeight_sum]

private theorem liftedTransparent_weighted_sum (rho table : Array F) (unused : Nat)
    (hUnused : unused ≤ rho.size) (hTable : table.size = 2 ^ (rho.size - unused)) :
    (∑ i : Fin (2 ^ rho.size), (if i.val % 2 ^ unused = 0 then
      table.getD (i.val / 2 ^ unused) 0 else 0) * AdditiveFri.Batch.oracleWeight rho i.val) =
      AdditiveFri.Batch.oracleWeight (rho.extract 0 unused) 0 *
        AdditiveFri.foldLanes table (rho.extract unused rho.size) := by
  let low := rho.extract 0 unused
  let high := rho.extract unused rho.size
  have hLow : low.size = unused := by simp [low, Array.size_extract_of_le hUnused]
  have hHigh : high.size = rho.size - unused := by simp [high]
  have hConcat : low ++ high = rho := by
    simp [low, high, Array.extract_append_extract]
  have hWidth : table.size = 2 ^ high.size := by simpa only [hHigh] using hTable
  let f (i : Nat) : F := if i % 2 ^ low.size = 0 then table.getD (i / 2 ^ low.size) 0 else 0
  have hExpand := AdditiveFri.Batch.weighted_sum_append low high f
  simp only [hConcat] at hExpand
  have hF (i : Nat) : (if i % 2 ^ unused = 0 then table.getD (i / 2 ^ unused) 0 else 0) =
      f i := by simp [f, hLow]
  simp_rw [hF]
  have hSame :
      (∑ i : Fin (2 ^ rho.size), f i.val * AdditiveFri.Batch.oracleWeight rho i.val) =
      ∑ i : Fin (2 ^ (low ++ high).size), f i.val * AdditiveFri.Batch.oracleWeight rho i.val :=
    Fintype.sum_equiv (finCongr (by rw [hConcat])) _ _ fun _ => rfl
  refine hSame.trans (hExpand.trans ?_)
  change _ = AdditiveFri.Batch.oracleWeight low 0 * AdditiveFri.foldLanes table high
  have hLookup (a : Fin (2 ^ low.size)) (b : Fin (2 ^ high.size)) :
      f (2 ^ low.size * b.val + a.val) =
        if a.val = 0 then table.getD b.val 0 else 0 := by
    have hDiv : (2 ^ low.size * b.val + a.val) / 2 ^ low.size = b.val := by
      rw [Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt a.isLt, Nat.add_zero]
    simp [f, Nat.mod_eq_of_lt a.isLt, hDiv]
  simp_rw [hLookup]
  rw [Finset.sum_eq_single (0 : Fin (2 ^ low.size))]
  · have hZero : (0 : Fin (2 ^ low.size)).val = 0 := by simp
    simp only [hZero, ite_true]
    rw [AdditiveFri.Batch.foldLanes_eq_sum high table hWidth, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have hB : b.val < table.size := by simpa only [hWidth] using b.isLt
    simp [Array.getD_eq_getD_getElem?, hB, mul_left_comm, ← mul_assoc, mul_comm]
  · intro a _ hA
    have hNot : a.val ≠ 0 := fun h => hA (Fin.ext (by simpa using h))
    simp [hNot]
  · simp

private theorem evaluateMultiplier_eq_sum (config : Config) (transparents : Array (Array F))
    (hCount : transparents.size = config.oracles.size) (rho zeta : Array F) :
    evaluateMultiplier config transparents rho zeta =
      ∑ i : Fin config.oracles.size,
        let unused := xVariableCount config - messageLogLength config config.oracles[i]
        AdditiveFri.Batch.oracleWeight zeta i.val *
          AdditiveFri.Batch.oracleWeight (rho.extract 0 unused) 0 *
          AdditiveFri.foldLanes (transparents[i.val]'(hCount.symm ▸ i.isLt))
            (rho.extract unused rho.size) := by
  unfold evaluateMultiplier
  rw [foldl_add_eq_sum]
  have hZip : ((config.oracles.zip transparents).zipIdx).size = config.oracles.size := by
    simp [hCount]
  refine Fintype.sum_equiv (finCongr hZip) _ _ ?_
  intro i
  simp [Array.getElem_zipIdx, Array.getElem_zip]

/-- Evaluating the prepared multipliers separately agrees with the combined multilinear table. -/
theorem evaluateMultiplier_eq_evalTable (config : Config) (transparents : Array (Array F))
    (rho zeta : Array F) (hRho : rho.size = xVariableCount config)
    (hZeta : zeta.size = config.logOracleCount) (hCount : transparents.size = config.oracles.size)
    (hLocal : ∀ i : Fin config.oracles.size,
      messageLogLength config config.oracles[i] ≤ xVariableCount config)
    (hShape : ∀ i : Fin config.oracles.size,
      (transparents[i.val]'(hCount.symm ▸ i.isLt)).size =
        2 ^ messageLogLength config config.oracles[i]) :
    evaluateMultiplier config transparents rho zeta =
      RingSwitching.Packing.ProductSumcheck.Computable.evalTable
        (multiplierTable config transparents)
        (fun i => (zeta ++ rho).getD i.val 0) := by
  have hPoint : (zeta ++ rho).size = sumcheckChallengeCount config := by
    simp [sumcheckChallengeCount, hZeta, hRho]
  symm
  rw [evalTable_eq_sum _ hPoint, evaluateMultiplier_eq_sum config transparents hCount]
  let g (index : Nat) : F :=
    match config.oracles[index % 2 ^ zeta.size]?, transparents[index % 2 ^ zeta.size]? with
    | some layout, some table => liftedTransparent config layout table (index / 2 ^ zeta.size)
    | _, _ => 0
  have hG (i : Fin (2 ^ sumcheckChallengeCount config)) :
      multiplierTable config transparents (finFunctionFinEquiv.symm i) =
        g i.val := by
    simp [multiplierTable, booleanTable, g, hZeta]
    cases config.oracles[i.val % 2 ^ config.logOracleCount]? <;>
      cases transparents[i.val % 2 ^ config.logOracleCount]? <;> rfl
  simp_rw [hG]
  have hSame :
      (∑ i : Fin (2 ^ sumcheckChallengeCount config),
        g i.val * AdditiveFri.Batch.oracleWeight (zeta ++ rho) i.val) =
      ∑ i : Fin (2 ^ (zeta ++ rho).size), g i.val * AdditiveFri.Batch.oracleWeight (zeta ++
        rho) i.val :=
    Fintype.sum_equiv (finCongr (by rw [hPoint])) _ _ fun _ => rfl
  refine hSame.trans ((AdditiveFri.Batch.weighted_sum_append zeta rho g).trans ?_)
  let S (i : Nat) : F := if h : i < config.oracles.size then
      let layout := config.oracles[i]
      let unused := xVariableCount config - messageLogLength config layout
      AdditiveFri.Batch.oracleWeight zeta i *
        AdditiveFri.Batch.oracleWeight (rho.extract 0 unused) 0 *
        AdditiveFri.foldLanes (transparents[i]'(hCount.symm ▸ h)) (rho.extract unused rho.size)
    else 0
  have hTerm (z : Fin (2 ^ zeta.size)) :
      (∑ x : Fin (2 ^ rho.size), g (2 ^ zeta.size * x.val + z.val) *
        (AdditiveFri.Batch.oracleWeight zeta z.val * AdditiveFri.Batch.oracleWeight rho x.val)) =
          S z.val := by
    have hLookup (x : Fin (2 ^ rho.size)) :
        g (2 ^ zeta.size * x.val + z.val) =
          match config.oracles[z.val]?, transparents[z.val]? with
          | some layout, some table => liftedTransparent config layout table x.val
          | _, _ => 0 := by
      have hDiv : (2 ^ zeta.size * x.val + z.val) / 2 ^ zeta.size = x.val := by
        rw [Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt z.isLt, Nat.add_zero]
      simp [g, Nat.mod_eq_of_lt z.isLt, hDiv]
    simp_rw [hLookup]
    by_cases hz : z.val < config.oracles.size
    · have hT : z.val < transparents.size := hCount.symm ▸ hz
      let i : Fin config.oracles.size := ⟨z.val, hz⟩
      let layout := config.oracles[i]
      let unused := xVariableCount config - messageLogLength config layout
      have hU : unused ≤ rho.size := by simp [unused, hRho]
      have hTable : (transparents[z.val]'hT).size = 2 ^ (rho.size - unused) := by
        have hX := hLocal i
        simp only [hRho, unused, layout]
        rw [Nat.sub_sub_self hX]
        exact hShape i
      simp only [getElem?_pos config.oracles z.val hz, getElem?_pos transparents z.val hT,
        S, dite_eq_left hz]
      change _ =
        AdditiveFri.Batch.oracleWeight zeta z.val *
          AdditiveFri.Batch.oracleWeight (rho.extract 0 unused) 0 *
        AdditiveFri.foldLanes transparents[z.val] (rho.extract unused rho.size)
      trans AdditiveFri.Batch.oracleWeight zeta z.val *
        (∑ x : Fin (2 ^ rho.size), liftedTransparent config layout transparents[z.val] x.val *
          AdditiveFri.Batch.oracleWeight rho x.val)
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        change liftedTransparent config layout transparents[z.val] x.val * _ = _
        ring
      · unfold liftedTransparent
        change AdditiveFri.Batch.oracleWeight zeta z.val *
          (∑ x : Fin (2 ^ rho.size), (if x.val % 2 ^ unused = 0 then
            transparents[z.val].getD (x.val / 2 ^ unused) 0 else 0) *
              AdditiveFri.Batch.oracleWeight rho x.val) = _
        rw [liftedTransparent_weighted_sum rho _ unused hU hTable, mul_assoc]
    · simp [S, hz]
  simp_rw [hTerm]
  have hBound : config.oracles.size ≤ 2 ^ zeta.size := by
    simpa only [hZeta] using Config.oracle_count_le_pow config
  have hTrim := sum_padded_range _ _ hBound S (fun j hj _ => by
    simp [S, Nat.not_lt.mpr hj])
  refine hTrim.trans (Finset.sum_congr rfl fun i _ => ?_)
  simp [S, i.isLt]

/-- The honest batch opening accepts if FRI returns the combined witness's evaluation
and the supplied evaluator agrees with the multilinear multiplier at the challenge point. -/
theorem prove_verify_of_fri_evaluation [DecidableEq F] [BEq F] [LawfulBEq F]
    (config : Config) (twiddle : Nat → Nat → F)
    (oracles : Array (RoundOracle F)) (codewords : Array (Array F)) (gamma : Option F)
    (challenges : Array F) (folds : Array (Array F)) (queries : Array Nat)
    (hp : hasOpeningProfile config = true) (hm : inputsMatch config oracles = true)
    (hc : challengesMatch config gamma challenges = true)
    (hf : AdditiveFri.Batch.prove config twiddle codewords (gamma.toArray ++ challenges) =
      some folds)
    (evaluate : Array F → Array F → F)
    (hEval : evaluate (challenges.extract config.logOracleCount challenges.size)
      (challenges.extract 0 config.logOracleCount) =
        Computable.evalTable (multiplierTable config (oracles.map (·.transparent)))
          (fun i => challenges[i.val]?.getD 0))
    (hFri : AdditiveFri.Batch.verify config twiddle codewords (gamma.toArray ++
      challenges) folds queries =
        some (Computable.evalTable
          (witnessTable config oracles gamma)
          (fun i => challenges[i.val]?.getD 0))) :
    ∃ proof, prove config twiddle oracles codewords gamma challenges = some proof ∧
      verify config twiddle (honestClaim oracles) evaluate codewords gamma challenges
        proof queries =
        some (Computable.evalTable
          (witnessTable config oracles gamma)
          (fun i => challenges[i.val]?.getD 0)) := by
  let multiplier := multiplierTable config (oracles.map (·.transparent))
  let witness := witnessTable config oracles gamma
  let rounds := CompressedSumcheck.honestRounds multiplier witness challenges
  let proof : Proof F := ⟨gamma.map fun _ => honestMaskClaim oracles, ⟨rounds, folds⟩⟩
  refine ⟨proof, ?_, ?_⟩
  · unfold prove
    simp only [hp, hm, hc, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false, hf]
    rfl
  · have hSize : challenges.size = sumcheckChallengeCount config := by
      exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc).2
    have hTarget := sum_booleanTable_eq_openingTarget config oracles gamma hp hm
    have hTarget' : openingTarget (honestClaim oracles) gamma proof.maskClaim =
        some (∑ b, multiplier b * witness b) := by
      simpa only [proof, multiplier, witness, mul_comm] using hTarget
    unfold verify verifyWithFri
    simp only [hp, hc, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false, hTarget']
    exact Opening.verifyWithFri_honestRounds multiplier witness challenges hSize
      (fun point => evaluate (point.extract config.logOracleCount point.size)
        (point.extract 0 config.logOracleCount))
      (fun () => AdditiveFri.Batch.verify config twiddle codewords (gamma.toArray ++ challenges)
        folds queries)
      hEval hFri

/-- The executable evaluator agrees with the combined multiplier at the transcript point. -/
theorem evaluateMultiplier_on_challenges_eq_evalTable (config : Config)
    (oracles : Array (RoundOracle F)) (challenges : Array F)
    (hm : inputsMatch config oracles = true)
    (hSize : challenges.size = sumcheckChallengeCount config) :
    evaluateMultiplier config (oracles.map (·.transparent))
      (challenges.extract config.logOracleCount challenges.size)
      (challenges.extract 0 config.logOracleCount) =
      Computable.evalTable (multiplierTable config (oracles.map (·.transparent)))
        (fun i => challenges[i.val]?.getD 0) := by
  obtain ⟨hCount, hShapes⟩ := inputsMatch_shapes config oracles hm
  have hZ : config.logOracleCount ≤ challenges.size := by
    simp [hSize, sumcheckChallengeCount]
  have hRho : (challenges.extract config.logOracleCount challenges.size).size =
      xVariableCount config := by simp [hSize, sumcheckChallengeCount]
  have hZeta : (challenges.extract 0 config.logOracleCount).size = config.logOracleCount := by
    simp [Array.size_extract_of_le hZ]
  have hCount' : (oracles.map RoundOracle.transparent).size = config.oracles.size := by
    simpa using hCount
  have hShape (j : Fin config.oracles.size) :
      ((oracles.map RoundOracle.transparent)[j.val]'(hCount'.symm ▸ j.isLt)).size =
        2 ^ messageLogLength config config.oracles[j] := by
    let i : Fin oracles.size := ⟨j.val, hCount.symm ▸ j.isLt⟩
    rw [Array.getElem_map]
    exact (hShapes i j rfl).2.1
  simpa [Array.extract_append_extract, Nat.max_eq_right hZ, Array.getD_eq_getD_getElem?] using
    evaluateMultiplier_eq_evalTable config _ _ _ hRho hZeta hCount'
      (messageLogLength_le_xVariableCount config) hShape

/-- The executable opening accepts honest messages whenever its batch FRI action returns
the combined multilinear witness evaluation. -/
theorem prove_verify_of_batch_fri_evaluation [DecidableEq F] [BEq F] [LawfulBEq F]
    (config : Config) (twiddle : Nat → Nat → F)
    (oracles : Array (RoundOracle F)) (codewords : Array (Array F)) (gamma : Option F)
    (challenges : Array F) (folds : Array (Array F)) (queries : Array Nat)
    (hp : hasOpeningProfile config = true) (hm : inputsMatch config oracles = true)
    (hc : challengesMatch config gamma challenges = true)
    (hf : AdditiveFri.Batch.prove config twiddle codewords (gamma.toArray ++ challenges) =
      some folds)
    (hFri : AdditiveFri.Batch.verify config twiddle codewords (gamma.toArray ++
      challenges) folds queries =
        some (Computable.evalTable
          (witnessTable config oracles gamma)
          (fun i => challenges[i.val]?.getD 0))) :
    ∃ proof, prove config twiddle oracles codewords gamma challenges = some proof ∧
      verify config twiddle (honestClaim oracles)
        (evaluateMultiplier config (oracles.map (·.transparent)))
        codewords gamma challenges proof queries =
        some (Computable.evalTable
          (witnessTable config oracles gamma)
          (fun i => challenges[i.val]?.getD 0)) :=
  prove_verify_of_fri_evaluation config twiddle oracles codewords gamma challenges folds queries
    hp hm hc hf _ (evaluateMultiplier_on_challenges_eq_evalTable config oracles challenges hm
      (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc).2)) hFri

end Binius.Binius64.Batched
