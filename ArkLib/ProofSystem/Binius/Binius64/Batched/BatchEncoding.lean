/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Batched.Spec
import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.Correctness
import Mathlib.Data.List.Forall2

/-!
# Positional correctness of batched Binius64 encoding

Each encoded word comes from the layout and prepared oracle in the same input
slot. Its length is the one checked by batched FRI.

## Main statements

* `encode_conditions`
* `encode_eq_mapM`
* `encode_size`
* `encode_getElem`
* `encode_inputSizesMatch`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Batched

open AdditiveFri.Batch (Config OracleLayout)

private theorem list_mapM_forall₂ {α β : Type} (f : α → Option β)
    (xs : List α) (ys : List β) (h : xs.mapM f = some ys) :
    List.Forall₂ (fun x y => f x = some y) xs ys := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl : ys = [] := by simpa using h.symm
    exact .nil
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [List.mapM_cons, hx] at h
    | some y =>
      cases hs : xs.mapM f with
      | none => simp [List.mapM_cons, hx, hs] at h
      | some zs =>
        obtain rfl : y :: zs = ys := by simpa [List.mapM_cons, hx, hs] using h
        exact .cons hx (ih zs hs)

private theorem array_mapM_forall₂ {α β : Type} (f : α → Option β)
    (xs : Array α) (ys : Array β) (h : xs.mapM f = some ys) :
    List.Forall₂ (fun x y => f x = some y) xs.toList ys.toList := by
  apply list_mapM_forall₂
  have hm := congrArg (Option.map Array.toList) h
  change Array.toList <$> xs.mapM f = some ys.toList at hm
  rwa [Array.toList_mapM] at hm

/-- Successful encoding checks the opening profile and the prepared table shapes. -/
theorem encode_conditions (config : Config) (oracles : Array (RoundOracle Ghash))
    {encoded : Array (Array Ghash)} (h : encode config oracles = some encoded) :
    hasOpeningProfile config = true ∧ inputsMatch config oracles = true := by
  unfold encode at h
  split at h
  · contradiction
  · rename_i hOk
    simpa [Bool.or_eq_true, not_or] using hOk

/-- Unfold a successful batched encoding into slotwise `mapM encodeSlot`. -/
theorem encode_eq_mapM (config : Config) (oracles : Array (RoundOracle Ghash))
    (hProfile : hasOpeningProfile config = true) (hInputs : inputsMatch config oracles = true) :
    encode config oracles = (config.oracles.zip oracles).mapM (encodeSlot config) := by
  simp only [encode, hProfile, hInputs, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false]

private theorem encode_relation (config : Config) (oracles : Array (RoundOracle Ghash))
    {encoded : Array (Array Ghash)} (h : encode config oracles = some encoded) :
    List.Forall₂ (fun input word => encodeSlot config input = some word)
      (config.oracles.zip oracles).toList encoded.toList := by
  obtain ⟨hProfile, hInputs⟩ := encode_conditions config oracles h
  exact array_mapM_forall₂ _ _ _ ((encode_eq_mapM config oracles hProfile hInputs).symm.trans h)

/-- A successful batch encoding returns one word for each input layout. -/
theorem encode_size (config : Config) (oracles : Array (RoundOracle Ghash))
    {encoded : Array (Array Ghash)} (h : encode config oracles = some encoded) :
    encoded.size = config.oracles.size := by
  have hMatch := (encode_conditions config oracles h).2
  have hCount := (inputsMatch_shapes config oracles hMatch).1
  simpa [Array.size_zip, hCount] using (encode_relation config oracles h).length_eq.symm

/-- The word in slot `i` is the encoding of that slot's exact lane-fast buffer. -/
theorem encode_getElem? (config : Config) (oracles : Array (RoundOracle Ghash))
    {encoded : Array (Array Ghash)} (h : encode config oracles = some encoded)
    (i : Fin config.oracles.size) :
    ∃ oracle word, oracles[i.val]? = some oracle ∧ encoded[i.val]? = some word ∧
      Encoding.encodeInterleaved (config.logDimension - config.oracles[i].logLift)
        config.logInvRate config.oracles[i].logBatchSize oracle.encodeBuffer = some word := by
  have hMatch := (encode_conditions config oracles h).2
  have hCount := (inputsMatch_shapes config oracles hMatch).1
  have hOutput := encode_size config oracles h
  have hiInput : i.val < oracles.size := hCount.symm ▸ i.isLt
  have hiOutput : i.val < encoded.size := hOutput.symm ▸ i.isLt
  have hiZip : i.val < (config.oracles.zip oracles).size := by
    simp [Array.size_zip, hCount]
  refine ⟨oracles[i.val], encoded[i.val], getElem?_pos oracles i.val hiInput,
    getElem?_pos encoded i.val hiOutput, ?_⟩
  have hSlot := (encode_relation config oracles h).get
    (show i.val < (config.oracles.zip oracles).toList.length by simpa)
    (show i.val < encoded.toList.length by simpa)
  simpa [encodeSlot] using hSlot

/-- A successful call to the prepared encoder produces precisely the shapes expected
by the batched FRI input readers. -/
theorem encode_inputSizesMatch (config : Config) (oracles : Array (RoundOracle Ghash))
    {encoded : Array (Array Ghash)} (h : encode config oracles = some encoded) :
    AdditiveFri.Batch.inputSizesMatch config encoded = true := by
  have hProfile := (encode_conditions config oracles h).1
  have hCount := encode_size config oracles h
  unfold AdditiveFri.Batch.inputSizesMatch
  refine Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hCount, ?_⟩
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro pair hp
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hp
  let i : Fin config.oracles.size := ⟨j, Array.lt_size_right_of_zip hj⟩
  obtain ⟨oracle, word, _, hAt, hEncode⟩ := encode_getElem? config oracles h i
  have hi : j < encoded.size := Array.lt_size_left_of_zip hj
  have hEq : encoded[j] = word :=
    Option.some.inj ((getElem?_pos encoded j hi).symm.trans hAt)
  have hLift := profile_logLift_le config hProfile i
  have hLog : config.logDimension - config.oracles[i].logLift + config.logInvRate =
      config.toFri.logLength - config.oracles[i].logLift := by
    change _ = config.logDimension + config.logInvRate - config.oracles[i].logLift
    omega
  rw [Array.getElem_zip]
  apply beq_iff_eq.mpr
  change encoded[j].size = config.inputLength config.oracles[i]
  rw [hEq, Encoding.size_of_encodeInterleaved hEncode, hLog]
  rfl

/-! ### Mask arity and batch encoding laws -/
/-- The mask bit, if present, is exactly the early lane coordinate of the layout. -/
theorem inputsMatch_mask_arity {F : Type} (config : Config) (oracles : Array (RoundOracle F))
    (hMatch : inputsMatch config oracles = true) (i : Fin config.oracles.size)
    (oracle : RoundOracle F) (hAt : oracles[i.val]? = some oracle) :
    config.oracles[i].logEarlyBatchSize = if oracle.mask.isSome then 1 else 0 := by
  obtain ⟨hCount, hAll⟩ := Bool.and_eq_true_iff.mp hMatch
  have hSize := beq_iff_eq.mp hCount
  have hi : i.val < oracles.size := hSize.symm ▸ i.isLt
  have hiZip : i.val < (config.oracles.zip oracles).size := by simp [Array.size_zip, hSize]
  have hMask := Array.all_eq_true_iff_forall_mem.mp hAll _ (Array.getElem_mem hiZip)
  have hEq : oracles[i.val] = oracle :=
    Option.some.inj ((getElem?_pos oracles i.val hi).symm.trans hAt)
  rw [Array.getElem_zip] at hMask
  simp only [Bool.and_eq_true] at hMask
  have hMask := hMask.2
  change (match oracles[i.val].mask with
    | none => config.oracles[i].logEarlyBatchSize == 0
    | some mask => config.oracles[i].logEarlyBatchSize == 1 &&
        mask.size == 2 ^ messageLogLength config config.oracles[i]) = true at hMask
  rw [hEq] at hMask
  cases h : oracle.mask with
  | none => simpa [h] using hMask
  | some mask => simpa [h] using (Bool.and_eq_true_iff.mp (show
      (config.oracles[i].logEarlyBatchSize == 1 && mask.size ==
        2 ^ messageLogLength config config.oracles[i]) = true by simpa [h] using hMask)).1

/-- The encoder's flat input contains one coefficient for each lane and message index. -/
theorem encodeBuffer_size {F : Type} (config : Config) (oracles : Array (RoundOracle F))
    (hMatch : inputsMatch config oracles = true) (i : Fin config.oracles.size)
    (oracle : RoundOracle F) (hAt : oracles[i.val]? = some oracle) :
    oracle.encodeBuffer.size = 2 ^ (config.logDimension - config.oracles[i].logLift +
      config.oracles[i].logBatchSize) := by
  obtain ⟨hCount, hShapes⟩ := inputsMatch_shapes config oracles hMatch
  let j : Fin oracles.size := ⟨i.val, hCount.symm ▸ i.isLt⟩
  have hEq : oracles[j] = oracle :=
    Option.some.inj ((getElem?_pos oracles j.val j.isLt).symm.trans hAt)
  obtain ⟨hMsg, _, hMaskSize⟩ := hShapes j i rfl
  change (oracles[j]).message.size = _ at hMsg
  change ((oracles[j]).mask.getD (oracles[j]).message).size = _ at hMaskSize
  rw [hEq] at hMsg hMaskSize
  have hEarly := inputsMatch_mask_arity config oracles hMatch i oracle hAt
  let layout := config.oracles[i]
  change oracle.encodeBuffer.size =
    2 ^ (config.logDimension - layout.logLift + layout.logBatchSize)
  change oracle.message.size = 2 ^ messageLogLength config layout at hMsg
  change (oracle.mask.getD oracle.message).size = 2 ^ messageLogLength config layout at hMaskSize
  change layout.logEarlyBatchSize = _ at hEarly
  cases hMask : oracle.mask with
  | none =>
    have hZero : layout.logEarlyBatchSize = 0 := by simpa [hMask] using hEarly
    simp only [RoundOracle.encodeBuffer, hMask, OracleLayout.logBatchSize]
    rw [hZero, Nat.zero_add]
    exact hMsg
  | some mask =>
    have hOne : layout.logEarlyBatchSize = 1 := by simpa [hMask] using hEarly
    have hMaskLength : mask.size = 2 ^ messageLogLength config layout := by
      simpa [hMask] using hMaskSize
    have hPairs :
        ((oracle.message.zip mask).flatMap fun (value, blinder) => #[value, blinder]).size =
          (oracle.message.zip mask).size * 2 := by
      rw [Array.size_flatMap, ← Array.sum_toList, Array.toList_map]
      simp
    simp only [RoundOracle.encodeBuffer, hMask, hPairs, Array.size_zip, hMsg, hMaskLength,
      Nat.min_self, OracleLayout.logBatchSize]
    rw [hOne, Nat.add_comm 1, ← Nat.add_assoc, pow_succ]
    rfl

private theorem list_mapM_exists {α β : Type} (f : α → Option β) (xs : List α)
    (h : ∀ x ∈ xs, ∃ y, f x = some y) : ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨y, hy⟩ := h x (by simp)
    obtain ⟨ys, hys⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys]⟩

/-- Every matched batch encodes if each unlifted evaluation domain has a supported
positive log length. The common upper bound also bounds every unlifted domain. -/
theorem exists_encode (config : Config) (oracles : Array (RoundOracle Ghash))
    (hProfile : hasOpeningProfile config = true) (hMatch : inputsMatch config oracles = true)
    (hDomain : config.toFri.logLength < 128)
    (hNonempty : ∀ i : Fin config.oracles.size,
      0 < config.logDimension - config.oracles[i].logLift + config.logInvRate) :
    ∃ encoded, encode config oracles = some encoded := by
  let slots := config.oracles.zip oracles
  have hCount := (inputsMatch_shapes config oracles hMatch).1
  have hSlot : ∀ slot ∈ slots.toList, ∃ word, encodeSlot config slot = some word := by
    intro slot hs
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hs)
    let i : Fin config.oracles.size := ⟨j, Array.lt_size_left_of_zip hj⟩
    have hi : j < oracles.size := hCount.symm ▸ i.isLt
    have hAt : oracles[i.val]? = some oracles[j] := getElem?_pos oracles _ hi
    have hSize := encodeBuffer_size config oracles hMatch i oracles[j] hAt
    have hLocal : config.logDimension - config.oracles[i].logLift + config.logInvRate < 128 := by
      change config.logDimension + config.logInvRate < 128 at hDomain
      omega
    have he := Encoding.exists_encodeInterleaved (oracles[j]).encodeBuffer
      (hNonempty i) hLocal hSize
    simpa [slots, encodeSlot, i] using he
  obtain ⟨words, hWords⟩ := list_mapM_exists (encodeSlot config) slots.toList hSlot
  refine ⟨words.toArray, ?_⟩
  have hMap : encode config oracles = slots.mapM (encodeSlot config) :=
    encode_eq_mapM config oracles hProfile hMatch
  rw [hMap, Array.mapM_eq_mapM_toList, hWords]
  rfl

/-- A positive inverse-rate exponent makes each unlifted evaluation domain supported
at the lower end of the allowed range, even when an input has constant message degree. -/
theorem exists_encode_of_rate (config : Config) (oracles : Array (RoundOracle Ghash))
    (hProfile : hasOpeningProfile config = true) (hMatch : inputsMatch config oracles = true)
    (hDomain : config.toFri.logLength < 128) (hRate : 0 < config.logInvRate) :
    ∃ encoded, encode config oracles = some encoded :=
  exists_encode config oracles hProfile hMatch hDomain
    (fun _ => Nat.add_pos_right _ hRate)

end Binius.Binius64.Batched
