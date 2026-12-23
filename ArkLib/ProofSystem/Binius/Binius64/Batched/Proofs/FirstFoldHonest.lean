/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.FirstFold
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.Correctness
import ArkLib.ProofSystem.Binius.Binius64.Batched.BatchEncoding
import ArkLib.ProofSystem.Binius.Binius64.Encoding.Injectivity
import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.MaskSoundness

/-!
# The first fold of honestly encoded batch inputs

An unmasked input uses only the suffix of the later lane challenges. A masked
input uses the early challenge to interpolate its two encodings, giving the
same local word as encoding the already interpolated message.

## Main statements

* `laneChallenges_unmasked`
* `fold_local_masked_eq`
* `exists_foldedMessage_encoding`
* `gamma_size_eq_maxEarly`
* `getD_firstWord_eq_encodeLane_of_encode`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Batched

open Encoding
open AdditiveFri.Batch (Config OracleLayout)

private theorem localLaterChallenges_eq_extract (config : Config) (layout : OracleLayout)
    (challenges : Array Ghash) (hLater : layout.logLaterBatchSize ≤ config.maxLater) :
    localLaterChallenges config layout (laterChallenges config challenges) =
      challenges.extract (config.firstChallengeCount - layout.logLaterBatchSize)
        config.firstChallengeCount := by
  rw [localLaterChallenges, laterChallenges, Array.extract_extract]
  unfold Config.firstChallengeCount
  rw [min_self]
  congr 1
  omega

/-- An unmasked oracle ignores the early challenge window. -/
theorem laneChallenges_unmasked (config : Config) (layout : OracleLayout)
    (challenges : Array Ghash) (hEarly : layout.logEarlyBatchSize = 0)
    (hLater : layout.logLaterBatchSize ≤ config.maxLater) :
    AdditiveFri.Batch.laneChallenges config layout challenges =
      localLaterChallenges config layout (laterChallenges config challenges) := by
  rw [localLaterChallenges_eq_extract config layout challenges hLater]
  simp [AdditiveFri.Batch.laneChallenges, hEarly]

private theorem laneChallenges_masked (config : Config) (layout : OracleLayout)
    (challenges : Array Ghash) (gamma : Ghash) (hEarly : layout.logEarlyBatchSize = 1)
    (hLater : layout.logLaterBatchSize = 0) (hMax : config.maxEarly = 1)
    (hGamma : challenges[0]? = some gamma) :
    AdditiveFri.Batch.laneChallenges config layout challenges = #[gamma] := by
  simp only [AdditiveFri.Batch.laneChallenges, hEarly, hLater, hMax, Nat.sub_self,
    Nat.sub_zero, Array.extract_eq_empty_of_le (Nat.min_le_left _ _), Array.append_empty]
  have hNonempty : 0 < challenges.size := by
    by_contra! h
    rw [getElem?_neg challenges 0 (Nat.not_lt.mpr h)] at hGamma
    contradiction
  apply Array.ext
  · rw [Array.size_extract_of_le (Nat.succ_le_of_lt hNonempty)]
    rfl
  · intro i _ hi
    have hz : i = 0 := by
      have hi' : i < 1 := by simpa using hi
      omega
    subst i
    rw [Array.getElem_extract]
    exact Option.some.inj ((getElem?_pos challenges 0 hNonempty).symm.trans hGamma)

private theorem fold_local_singleton (small : Array Ghash) (q : Nat) :
    AdditiveFri.foldLanes (small.extract q (q + 1)) #[] = small.getD q 0 := by
  simp only [AdditiveFri.foldLanes, Array.size_empty, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.zero_add, Nat.sub_self, Nat.div_one,
    List.range'_zero, List.forIn_nil, Id.run_bind, Id.run_pure]
  rw [Array.getElem?_extract]
  by_cases hq : q < small.size
  · have hIn : 0 < min (q + 1) small.size - q := by omega
    simp only [hIn, ite_true, Nat.add_zero, Array.getD_eq_getD_getElem?]
  · have hNot : ¬ 0 < min (q + 1) small.size - q := by omega
    simp only [hNot, ite_false, Array.getD_eq_getD_getElem?, getElem?_neg small q hq]

/-- Folding an honestly encoded masked lane block equals reading the local
codeword after interpolating its message at the early challenge. -/
theorem fold_local_masked_eq (config : Config) (layout : OracleLayout)
    (challenges : Array Ghash) (gamma : Ghash) (hEarly : layout.logEarlyBatchSize = 1)
    (hLater : layout.logLaterBatchSize = 0) (hMax : config.maxEarly = 1)
    (hGamma : challenges[0]? = some gamma) (hLift : layout.logLift ≤ config.logDimension)
    (hDomain : config.logDimension + config.logInvRate < 128)
    (pairs : Array (Ghash × Ghash)) {original small : Array Ghash}
    (hOriginal : encodeInterleaved (config.logDimension - layout.logLift) config.logInvRate 1
      (pairs.flatMap fun (a, b) => #[a, b]) = some original)
    (hSmall : encodeInterleaved (config.logDimension - layout.logLift) config.logInvRate 0
      (pairs.map fun (a, b) => AdditiveFri.evalBooleanPair gamma a b) = some small)
    (point : Fin (2 ^ (config.logDimension + config.logInvRate))) :
    let index := layout.lowerIndex point.val
    let width := 2 ^ layout.logBatchSize
    let laterWidth := 2 ^ layout.logLaterBatchSize
    AdditiveFri.foldLanes (original.extract (index * width) (index * width + width))
        (AdditiveFri.Batch.laneChallenges config layout challenges) =
      AdditiveFri.foldLanes (small.extract (index * laterWidth) (index * laterWidth + laterWidth))
        (localLaterChallenges config layout (laterChallenges config challenges)) := by
  have hLocalDim : config.logDimension - layout.logLift + config.logInvRate =
      config.logDimension + config.logInvRate - layout.logLift := by omega
  let index : Fin (2 ^ (config.logDimension - layout.logLift + config.logInvRate)) :=
    ⟨layout.lowerIndex point.val, by
      rw [hLocalDim]
      exact layout.lowerIndex_lt (hLift.trans (Nat.le_add_right _ _)) point.isLt⟩
  have hBind := getD_foldInterleaved_encode_pairs
    (show config.logDimension - layout.logLift + config.logInvRate < 128 by omega)
    pairs gamma hOriginal hSmall index
  rw [AdditiveFri.foldInterleaved, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    dite_eq_left index.isLt, Option.getD_some] at hBind
  have hLane := laneChallenges_masked config layout challenges gamma hEarly hLater hMax hGamma
  have hLaterEmpty : localLaterChallenges config layout (laterChallenges config challenges) =
      #[] := by
    rw [localLaterChallenges_eq_extract config layout challenges
      (by simp only [hLater, Nat.zero_le])]
    simp [hLater]
  rw [hLane, hLaterEmpty]
  simp only [OracleLayout.logBatchSize, hEarly, hLater, Nat.add_zero, pow_one, pow_zero,
    Nat.mul_one, fold_local_singleton]
  simpa only [index, Nat.succ_mul, Array.size_singleton, pow_one] using hBind

/-- Every honest local commitment has a later-lane-only encoding with exactly the
same first-fold contribution. A mask is bound to the early challenge before lifting. -/
theorem exists_foldedMessage_encoding (config : Config) (layout : OracleLayout)
    (oracle : RoundOracle Ghash) (challenges : Array Ghash) (gamma : Option Ghash)
    (hLift : layout.logLift ≤ config.logDimension)
    (hLater : layout.logLaterBatchSize ≤ config.maxLater)
    (hDomain : config.logDimension + config.logInvRate < 128)
    (hMessage : oracle.message.size = 2 ^ messageLogLength config layout)
    (hShape : match oracle.mask with
      | none => layout.logEarlyBatchSize = 0
      | some mask => layout.logEarlyBatchSize = 1 ∧ layout.logLaterBatchSize = 0 ∧
        mask.size = 2 ^ messageLogLength config layout)
    (hGamma : layout.logEarlyBatchSize = 1 →
      ∃ r, gamma = some r ∧ config.maxEarly = 1 ∧ challenges[0]? = some r)
    {original : Array Ghash}
    (hOriginal : encodeInterleaved (config.logDimension - layout.logLift) config.logInvRate
      layout.logBatchSize oracle.encodeBuffer = some original) :
    ∃ small, encodeInterleaved (config.logDimension - layout.logLift) config.logInvRate
      layout.logLaterBatchSize (foldedMessage gamma oracle) = some small ∧
      ∀ point : Fin (2 ^ (config.logDimension + config.logInvRate)),
        let index := layout.lowerIndex point.val
        let width := 2 ^ layout.logBatchSize
        let laterWidth := 2 ^ layout.logLaterBatchSize
        AdditiveFri.foldLanes (original.extract (index * width) (index * width + width))
            (AdditiveFri.Batch.laneChallenges config layout challenges) =
          AdditiveFri.foldLanes (small.extract (index * laterWidth) (index *
            laterWidth + laterWidth))
            (localLaterChallenges config layout (laterChallenges config challenges)) := by
  cases hMask : oracle.mask with
  | none =>
    simp only [hMask, RoundOracle.encodeBuffer] at hShape hOriginal
    have hMsg : foldedMessage gamma oracle = oracle.message := by cases gamma <;>
      simp only [foldedMessage, hMask]
    have hBatch : layout.logBatchSize = layout.logLaterBatchSize := by
      simp only [OracleLayout.logBatchSize, hShape, Nat.zero_add]
    refine ⟨original, ?_, fun point => ?_⟩
    · simpa only [hMsg, hBatch] using hOriginal
    · rw [laneChallenges_unmasked config layout challenges hShape hLater, hBatch]
  | some mask =>
    simp only [hMask, RoundOracle.encodeBuffer] at hShape hOriginal
    obtain ⟨hEarly, hLaterZero, hSizeMask⟩ := hShape
    obtain ⟨r, rfl, hMax, hFirst⟩ := hGamma hEarly
    have hBatch : layout.logBatchSize = 1 := by
      simp only [OracleLayout.logBatchSize, hEarly, hLaterZero, Nat.add_zero]
    rw [hBatch] at hOriginal
    obtain ⟨hLocalDomain, hLocalPositive, _⟩ := input_shape_of_encodeInterleaved hOriginal
    let message := (oracle.message.zip mask).map fun (v, b) => AdditiveFri.evalBooleanPair r v b
    have hMsg : foldedMessage (some r) oracle = message := by
      simp only [foldedMessage, hMask, message]
    have hSize : message.size = 2 ^ (config.logDimension - layout.logLift + 0) := by
      simp only [message, Array.size_map, Array.size_zip, hMessage, hSizeMask, min_self,
        messageLogLength, hLaterZero]
    obtain ⟨small, hSmall⟩ := exists_encodeInterleaved message
      hLocalPositive hLocalDomain hSize
    exact ⟨small, by simpa only [hMsg, hLaterZero] using hSmall,
      fold_local_masked_eq config layout challenges r hEarly hLaterZero hMax hFirst hLift
        hDomain (oracle.message.zip mask) hOriginal hSmall⟩

/-! ### Honest first-fold challenge extraction -/
/-- The optional mask challenge occupies the entire early challenge window. -/
theorem gamma_size_eq_maxEarly (config : Config) (hProfile : hasOpeningProfile config = true)
    (gamma : Option Ghash) (challenges : Array Ghash)
    (hChallenges : challengesMatch config gamma challenges = true) :
    gamma.toArray.size = config.maxEarly := by
  have hMax := opening_profile_maxEarly_le config hProfile
  have hSome := (Bool.and_eq_true_iff.mp hChallenges).1
  change (gamma.isSome == (config.maxEarly == 1)) = true at hSome
  cases gamma with
  | none =>
    have hNot : config.maxEarly ≠ 1 := by simpa using hSome
    have hZero : config.maxEarly = 0 := by omega
    simp [hZero]
  | some r =>
    have hOne : config.maxEarly = 1 := by simpa using hSome
    simp [hOne]

/-- The actual first word from an honestly encoded batch is a Gao–Mateer encoding
of the weighted lifted witness restricted at the later lane challenges. -/
theorem getD_firstWord_eq_encodeLane_of_encode (config : Config)
    (hDomain : config.logDimension + config.logInvRate < 128)
    (hProfile : hasOpeningProfile config = true)
    (oracles : Array (RoundOracle Ghash)) (hMatch : inputsMatch config oracles = true)
    (gamma : Option Ghash) (challenges : Array Ghash)
    (hChallenges : challengesMatch config gamma challenges = true)
    {inputs : Array (Array Ghash)} (hEncode : encode config oracles = some inputs)
    {word : Array Ghash} (hWord : AdditiveFri.Batch.firstWord config inputs
      ((gamma.toArray ++ challenges).extract 0 config.firstChallengeCount) = some word)
    (point : Fin (2 ^ (config.logDimension + config.logInvRate))) :
    let first := (gamma.toArray ++ challenges).extract 0 config.firstChallengeCount
    let weights := fun i : Fin config.oracles.size => AdditiveFri.Batch.oracleWeight
      (first.extract config.maxEarly (config.maxEarly + config.logOracleCount)) i.val
    let hOracles : oracles.size = config.oracles.size :=
      (inputsMatch_shapes config oracles hMatch).1
    let messages := fun i : Fin config.oracles.size =>
      foldedMessage gamma (oracles[i.val]'(hOracles.symm ▸ i.isLt))
    word.getD point.val 0 = (encodeLane hDomain (contractLanes config.logDimension
      (weightedLiftedMessageBuffer config weights messages)
      (laterChallenges config first))).getD point.val 0 := by
  intro first weights hOracles messages
  classical
  have hValid : config.isValid = true := by
    have h := hProfile
    simp only [hasOpeningProfile, Bool.and_eq_true] at h
    exact h.1.1
  have hInputs := encode_inputSizesMatch config oracles hEncode
  have hGammaSize := gamma_size_eq_maxEarly config hProfile gamma challenges hChallenges
  have hCount : challenges.size = sumcheckChallengeCount config := by
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp hChallenges).2
  have hBudget : config.firstChallengeCount ≤ (gamma.toArray ++ challenges).size := by
    rw [Array.size_append, hGammaSize, hCount, ← fri_challengeCount]
    exact Nat.le_add_right _ _
  have hFirstSize : first.size = config.firstChallengeCount := by
    simp only [first, Array.size_extract_of_le hBudget, Nat.sub_zero]
  have hLift (i : Fin config.oracles.size) := profile_logLift_le config hProfile i
  have hLater (i : Fin config.oracles.size) := config.logLaterBatchSize_le_maxLater i
  have hLocalProfile (i : Fin config.oracles.size) :
      config.oracles[i].logLift = 0 ∨ config.oracles[i].logLaterBatchSize = 0 := by
    rcases opening_profile_layout config hProfile i with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact Or.inr h
  let slot (i : Fin config.oracles.size) : RoundOracle Ghash :=
    oracles[i.val]'(hOracles.symm ▸ i.isLt)
  have hRaw (i : Fin config.oracles.size) :
      encodeInterleaved (config.logDimension - config.oracles[i].logLift) config.logInvRate
        config.oracles[i].logBatchSize (slot i).encodeBuffer = some (inputs[i.val]?.getD #[]) := by
    obtain ⟨oracle, codeword, hSlot, hCode, hEncoding⟩ := encode_getElem? config oracles hEncode i
    have hSame : oracle = slot i :=
      Option.some.inj (hSlot.symm.trans (getElem?_pos _ _ (hOracles.symm ▸ i.isLt)))
    simpa only [hSame, hCode, Option.getD_some] using hEncoding
  have hPositive : 0 < config.logDimension + config.logInvRate := by
    have hNotEmpty := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hValid).1).1
    have hi : 0 < config.oracles.size := by
      by_contra! h
      have hEmpty := Array.eq_empty_of_size_eq_zero (Nat.eq_zero_of_le_zero h)
      simp [hEmpty] at hNotEmpty
    have hLocalPositive := (input_shape_of_encodeInterleaved (hRaw ⟨0, hi⟩)).2.1
    omega
  have hPrepare (i : Fin config.oracles.size) := by
    let hSize := (inputsMatch_shapes config oracles hMatch).2
      ⟨i.val, hOracles.symm ▸ i.isLt⟩ i rfl
    have hMask := inputsMatch_mask_arity config oracles hMatch i (slot i)
      (getElem?_pos _ _ (hOracles.symm ▸ i.isLt))
    have hShape : match (slot i).mask with
        | none => config.oracles[i].logEarlyBatchSize = 0
        | some mask => config.oracles[i].logEarlyBatchSize = 1 ∧
          config.oracles[i].logLaterBatchSize = 0 ∧
          mask.size = 2 ^ messageLogLength config config.oracles[i] := by
      cases hm : (slot i).mask with
      | none => simpa [hm] using hMask
      | some mask =>
        have hEarly : config.oracles[i].logEarlyBatchSize = 1 := by simpa [hm] using hMask
        refine ⟨hEarly, ?_, ?_⟩
        · rcases opening_profile_layout config hProfile i with ⟨h, _⟩ | ⟨_, h⟩
          · omega
          · exact h
        · have hb : ((slot i).mask.getD (slot i).message).size = _ := hSize.2.2
          simpa only [hm, Option.getD_some] using hb
    have hGamma (hEarly : config.oracles[i].logEarlyBatchSize = 1) :
        ∃ r, gamma = some r ∧ config.maxEarly = 1 ∧ first[0]? = some r := by
      have hMax : config.maxEarly = 1 := (opening_profile_maxEarly_le config hProfile).antisymm
        (hEarly ▸ config.logEarlyBatchSize_le_maxEarly i)
      cases hg : gamma with
      | none => simp [hg, hMax] at hGammaSize
      | some r =>
        refine ⟨r, rfl, hMax, ?_⟩
        have hStart : 0 < config.firstChallengeCount := by
          simp only [Config.firstChallengeCount, hMax]; omega
        simp [first, hg, hStart]
    exact exists_foldedMessage_encoding config config.oracles[i] (slot i) first gamma
      (hLift i) (hLater i) hDomain hSize.1 hShape hGamma (hRaw i)
  choose smalls hSmall hLocal using hPrepare
  exact getD_firstWord_eq_encodeLane config hDomain hPositive inputs first hValid hInputs
    hFirstSize messages smalls hLift hLater hLocalProfile hSmall hLocal hWord point

end Binius.Binius64.Batched
