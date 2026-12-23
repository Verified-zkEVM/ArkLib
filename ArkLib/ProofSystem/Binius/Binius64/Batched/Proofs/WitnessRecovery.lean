/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Batched.RelationBatching
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.VirtualDecoding
import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.Correctness
import ArkLib.ProofSystem.Binius.Binius64.Batched.BatchEncoding
import ArkLib.ProofSystem.Binius.Binius64.Encoding.Injectivity
import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.MaskSoundness

/-!
# Recovering batched round witnesses

A compatible virtual codeword determines the local encoder buffers. The opening
profile determines which buffers store a separate mask: the low bit selects the
message at zero and the mask at one. Splitting the buffers this way yields a
round witness whose executable encoding is the factored codeword.

## Main definitions

* `roundWitnessOfBuffers`

## Main statements

* `exists_roundWitness_of_virtual_codeword`
* `exists_roundWitness_of_virtual_decoding`
* `roundWitness_eq_of_encode_eq`
* `roundWitness_eq_of_virtual_compatible`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Batched

open Encoding AdditiveFri.Batch
open scoped Binius.Binius64

private theorem flatMap_even_odd {n : ℕ} (values : Array Ghash) (hSize : values.size = n * 2) :
    ((Array.ofFn fun i : Fin n => values.getD (2 * i.val) 0).zip
      (Array.ofFn fun i : Fin n => values.getD (2 * i.val + 1) 0)).flatMap
        (fun p => #[p.1, p.2]) = values := by
  let pairs := (Array.ofFn fun i : Fin n => values.getD (2 * i.val) 0).zip
    (Array.ofFn fun i : Fin n => values.getD (2 * i.val + 1) 0)
  have hPairs : pairs.size = n := by simp [pairs]
  change (pairs.flatMap fun p => #[p.1, p.2]) = values
  apply Array.ext_getElem?
  intro i
  let q := i / 2
  have hPos (h : q < n) : q < pairs.size := hPairs.symm ▸ h
  have hNeg (h : ¬ q < n) : ¬ q < pairs.size := fun hi => h (hPairs ▸ hi)
  rcases Nat.mod_two_eq_zero_or_one i with hEven | hOdd
  · have hi : i = 2 * q := by dsimp [q]; omega
    rw [hi, ← Array.getElem?_toList, Array.toList_flatMap]
    rw [(getElem?_flatMap_pair pairs.toList q).1, Array.getElem?_toList]
    by_cases hq : q < n
    · have hV : 2 * q < values.size := by omega
      rw [getElem?_pos pairs q (hPos hq), Option.map_some]
      simp only [pairs, Array.getElem_zip, Array.getElem_ofFn, Array.getD_eq_getD_getElem?,
        getElem?_pos values (2 * q) hV, Option.getD_some]
    · have hV : ¬ 2 * q < values.size := by omega
      simp only [getElem?_neg pairs q (hNeg hq), Option.map_none, getElem?_neg values (2 * q) hV]
  · have hi : i = 2 * q + 1 := by dsimp [q]; omega
    rw [hi, ← Array.getElem?_toList, Array.toList_flatMap]
    rw [(getElem?_flatMap_pair pairs.toList q).2, Array.getElem?_toList]
    by_cases hq : q < n
    · have hV : 2 * q + 1 < values.size := by omega
      rw [getElem?_pos pairs q (hPos hq), Option.map_some]
      simp only [pairs, Array.getElem_zip, Array.getElem_ofFn, Array.getD_eq_getD_getElem?,
        getElem?_pos values (2 * q + 1) hV, Option.getD_some]
    · have hV : ¬ 2 * q + 1 < values.size := by omega
      simp only [getElem?_neg pairs q (hNeg hq), Option.map_none,
        getElem?_neg values (2 * q + 1) hV]

/-- Recover message and optional mask from the committed-order encoder buffers.
On a masked round, the low index bit selects message (`0`) or mask (`1`). -/
def roundWitnessOfBuffers (config : Config) (buffers : Fin config.oracles.size → Array Ghash) :
    RoundWitness Ghash config where
  message i j := (buffers i).getD (2 ^ config.oracles[i].logEarlyBatchSize * j.val) 0
  mask i := if config.oracles[i].logEarlyBatchSize = 1 then
      some (fun j => (buffers i).getD (2 * j.val + 1) 0)
    else none

private theorem roundWitnessOfBuffers_mask (config : Config)
    (buffers : Fin config.oracles.size → Array Ghash) (hProfile : hasOpeningProfile config = true)
    (i : Fin config.oracles.size) : config.oracles[i].logEarlyBatchSize =
      if ((roundWitnessOfBuffers config buffers).mask i).isSome then 1 else 0 := by
  rcases opening_profile_layout config hProfile i with ⟨hEarly, _⟩ | ⟨hEarly, _⟩ <;>
    simp only [roundWitnessOfBuffers, hEarly, Nat.zero_ne_one, ite_false, ite_true,
      Option.isSome_some, Option.isSome_none, Bool.false_eq_true]

private theorem encodeBuffer_roundWitnessOfBuffers (config : Config)
    (buffers : Fin config.oracles.size → Array Ghash) (hProfile : hasOpeningProfile config = true)
    (relation : LiteralRelation Ghash config) (i : Fin config.oracles.size)
    (hSize : (buffers i).size = 2 ^ (config.logDimension - config.oracles[i].logLift +
      config.oracles[i].logBatchSize)) :
    ((prepareRoundOracles (roundWitnessOfBuffers config buffers) relation)[i.val]?).map
      RoundOracle.encodeBuffer = some (buffers i) := by
  simp only [prepareRoundOracles, Array.getElem?_ofFn, dite_eq_left i.isLt, Option.map_some,
    RoundOracle.encodeBuffer, roundWitnessOfBuffers]
  congr 1
  rcases opening_profile_layout config hProfile i with ⟨hEarly, _⟩ | ⟨hEarly, _⟩
  · simp only [hEarly, pow_zero, Nat.one_mul, Nat.zero_ne_one, ite_false, Option.map_none]
    apply Array.ext
    · simp only [Array.size_ofFn, hSize, messageLogLength, OracleLayout.logBatchSize, hEarly,
        Nat.zero_add]
    · intro j _ hj
      rw [Array.getElem_ofFn, Array.getD_eq_getD_getElem?, getElem?_pos (buffers i) j hj,
        Option.getD_some]
  · simp only [hEarly, pow_one, ite_true, Option.map_some]
    apply flatMap_even_odd
    simpa only [messageLogLength, OracleLayout.logBatchSize, hEarly, ← pow_succ,
      ← Nat.add_assoc, Nat.add_comm 1] using hSize

/-- A compatible virtual codeword determines a round witness before any relation
is selected. Its messages and masks are read from their committed lanes. -/
theorem exists_roundWitness_of_virtual_codeword (config : Config) [NeZero config.logInvRate]
    (inputs : Array (Array Ghash))
    (hWidth : config.toFri.logLength < 128) (hProfile : hasOpeningProfile config = true)
    (domain : Fin (2 ^ config.toFri.logLength) ↪ Ghash)
    (hDomain : ∀ i, domain i = gaoMateerPoint config.toFri.logLength i.val)
    {coded : Fin (2 ^ config.toFri.logLength) → Fin (2 ^ config.firstChallengeCount) → Ghash}
    (hNear : LaneCompatible domain (2 ^ config.logDimension) (virtualColumns config inputs) coded) :
    ∃ witness : RoundWitness Ghash config, ∃ codewords : Array (Array Ghash),
      (∀ relation : LiteralRelation Ghash config,
        encode config (prepareRoundOracles witness relation) = some codewords) ∧
      (∀ o, 2 * hammingDist (localColumns config inputs o) (localColumns config codewords o) <
        2 ^ (config.logDimension - config.oracles[o].logLift + config.logInvRate) -
        2 ^ (config.logDimension - config.oracles[o].logLift) + 1) ∧
      coded = virtualColumns config codewords := by
  obtain ⟨codewords, buffers, hCodewords, hBuffers, hClose, hVirtual⟩ :=
    exists_encoded_virtual_decoding config inputs hWidth
      (profile_logLift_le config hProfile) domain hDomain hNear
  let witness := roundWitnessOfBuffers config buffers
  refine ⟨witness, codewords, ?_, hClose, hVirtual⟩
  intro relation
  let prepared := prepareRoundOracles witness relation
  have hMatch : inputsMatch config prepared = true :=
    prepareRoundOracles_inputsMatch witness relation
      (roundWitnessOfBuffers_mask config buffers hProfile)
  have hNonempty (i : Fin config.oracles.size) :
      0 < config.logDimension - config.oracles[i].logLift + config.logInvRate :=
    Nat.add_pos_right _ (NeZero.pos config.logInvRate)
  obtain ⟨candidate, hEncode⟩ := exists_encode config prepared hProfile hMatch hWidth hNonempty
  have hCandidateSize : candidate.size = config.oracles.size := encode_size config prepared hEncode
  have hCodewordsSize : codewords.size = config.oracles.size :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp hCodewords).1
  have hExact : candidate = codewords := by
    apply Array.ext
    · exact hCandidateSize.trans hCodewordsSize.symm
    · intro j hCandidate hWord
      let o : Fin config.oracles.size := ⟨j, hCandidateSize ▸ hCandidate⟩
      obtain ⟨oracle, word, hOracle, hRead, hLocalEncode⟩ :=
        encode_getElem? config prepared hEncode o
      have hBuffer : (prepared[o.val]?).map RoundOracle.encodeBuffer = some (buffers o) :=
        encodeBuffer_roundWitnessOfBuffers config buffers hProfile relation o (hBuffers o).1
      rw [hOracle, Option.map_some] at hBuffer
      rw [Option.some.inj hBuffer, (hBuffers o).2] at hLocalEncode
      exact Option.some.inj ((getElem?_pos candidate j hCandidate).symm.trans
        (hRead.trans (hLocalEncode.symm.trans (getElem?_pos codewords j hWord))))
  exact hEncode.trans (congrArg some hExact)

/-! ### Witness recovery from virtual decoding -/
/-- Specialize relation-independent recovery to the given public multiplier tables. -/
theorem exists_roundWitness_of_virtual_decoding (config : Config) [NeZero config.logInvRate]
    (inputs : Array (Array Ghash)) (relation : LiteralRelation Ghash config)
    (hWidth : config.toFri.logLength < 128) (hProfile : hasOpeningProfile config = true)
    (domain : Fin (2 ^ config.toFri.logLength) ↪ Ghash)
    (hDomain : ∀ i, domain i = gaoMateerPoint config.toFri.logLength i.val)
    {coded : Fin (2 ^ config.toFri.logLength) → Fin (2 ^ config.firstChallengeCount) → Ghash}
    (hNear : LaneCompatible domain (2 ^ config.logDimension) (virtualColumns config inputs) coded) :
    ∃ witness : RoundWitness Ghash config, ∃ codewords : Array (Array Ghash),
      encode config (prepareRoundOracles witness relation) = some codewords ∧
      (∀ o, 2 * hammingDist (localColumns config inputs o) (localColumns config codewords o) <
        2 ^ (config.logDimension - config.oracles[o].logLift + config.logInvRate) -
        2 ^ (config.logDimension - config.oracles[o].logLift) + 1) ∧
      coded = virtualColumns config codewords := by
  obtain ⟨witness, codewords, hEncode, hClose, hVirtual⟩ :=
    exists_roundWitness_of_virtual_codeword config inputs hWidth hProfile domain hDomain hNear
  exact ⟨witness, codewords, hEncode relation, hClose, hVirtual⟩

private theorem getD_interleaved_pair {n : ℕ} (message mask : Fin n → Ghash) (j : Fin n) :
    let pairs := (Array.ofFn message).zip (Array.ofFn mask)
    let buffer := pairs.flatMap (fun p => #[p.1, p.2])
    buffer.getD (2 * j.val) 0 = message j ∧ buffer.getD (2 * j.val + 1) 0 = mask j := by
  let pairs := (Array.ofFn message).zip (Array.ofFn mask)
  let buffer := pairs.flatMap (fun p => #[p.1, p.2])
  change buffer.getD (2 * j.val) 0 = message j ∧ buffer.getD (2 * j.val + 1) 0 = mask j
  have hJ : j.val < pairs.size := by simp [pairs]
  have hPair : pairs[j.val]? = some (message j, mask j) := by
    rw [getElem?_pos pairs j.val hJ]
    simp only [pairs, Array.getElem_zip, Array.getElem_ofFn]
  constructor
  · simp only [buffer, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList,
      Array.toList_flatMap]
    rw [(getElem?_flatMap_pair pairs.toList j.val).1, Array.getElem?_toList, hPair]
    rfl
  · simp only [buffer, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList,
      Array.toList_flatMap]
    rw [(getElem?_flatMap_pair pairs.toList j.val).2, Array.getElem?_toList, hPair]
    rfl

private def preparedSlot {config : Config} (witness : RoundWitness Ghash config)
    (relation : LiteralRelation Ghash config) (i : Fin config.oracles.size) : RoundOracle Ghash :=
  (prepareRoundOracles witness relation)[i.val]'(by simp [prepareRoundOracles])

private theorem preparedSlot_def {config : Config} (witness : RoundWitness Ghash config)
    (relation : LiteralRelation Ghash config) (i : Fin config.oracles.size) :
    preparedSlot witness relation i =
      ⟨Array.ofFn (witness.message i), (witness.mask i).map Array.ofFn,
        Array.ofFn (relation.transparent i)⟩ := by
  simp only [preparedSlot, prepareRoundOracles, Array.getElem_ofFn]

private theorem preparedSlot_getElem? {config : Config} (witness : RoundWitness Ghash config)
    (relation : LiteralRelation Ghash config) (i : Fin config.oracles.size) :
    (prepareRoundOracles witness relation)[i.val]? = some (preparedSlot witness relation i) :=
  getElem?_pos _ _ (by simp [prepareRoundOracles])

private theorem roundWitnessOfBuffers_prepared {config : Config}
    (witness : RoundWitness Ghash config) (relation : LiteralRelation Ghash config)
    (hMask : ∀ i : Fin config.oracles.size, config.oracles[i].logEarlyBatchSize =
      if (witness.mask i).isSome then 1 else 0) :
    roundWitnessOfBuffers config (fun i => (preparedSlot witness relation i).encodeBuffer) =
      witness := by
  let recovered :=
    roundWitnessOfBuffers config (fun i => (preparedSlot witness relation i).encodeBuffer)
  have hMessage : recovered.message = witness.message := by
    funext i j
    have hi := hMask i
    cases h : witness.mask i with
    | none =>
      rw [h] at hi
      change config.oracles[i].logEarlyBatchSize = 0 at hi
      simp only [recovered, roundWitnessOfBuffers, hi, pow_zero, Nat.one_mul, preparedSlot_def,
        RoundOracle.encodeBuffer, h, Option.map_none, Array.getD_eq_getD_getElem?,
        Array.getElem?_ofFn, dite_eq_left j.isLt, Option.getD_some]
    | some mask =>
      rw [h] at hi
      change config.oracles[i].logEarlyBatchSize = 1 at hi
      simp only [recovered, roundWitnessOfBuffers, hi, pow_one, preparedSlot_def,
        RoundOracle.encodeBuffer, h, Option.map_some]
      exact (getD_interleaved_pair (witness.message i) mask j).1
  have hMaskEq : recovered.mask = witness.mask := by
    funext i
    have hi := hMask i
    cases h : witness.mask i with
    | none =>
      rw [h] at hi
      change config.oracles[i].logEarlyBatchSize = 0 at hi
      simp only [recovered, roundWitnessOfBuffers, hi, Nat.zero_ne_one, ite_false]
    | some mask =>
      rw [h] at hi
      change config.oracles[i].logEarlyBatchSize = 1 at hi
      simp only [recovered, roundWitnessOfBuffers, hi, ite_true, preparedSlot_def,
        RoundOracle.encodeBuffer, h, Option.map_some]
      congr 1
      funext j
      exact (getD_interleaved_pair (witness.message i) mask j).2
  change recovered = witness
  cases witness
  exact congrArg₂ RoundWitness.mk hMessage hMaskEq

/-- A successfully encoded tuple determines a unique round witness, even if the
public multiplier tables differ. -/
theorem roundWitness_eq_of_encode_eq {config : Config} {a b : RoundWitness Ghash config}
    {left right : LiteralRelation Ghash config} {codewords : Array (Array Ghash)}
    (ha : encode config (prepareRoundOracles a left) = some codewords)
    (hb : encode config (prepareRoundOracles b right) = some codewords) : a = b := by
  have hMask (witness : RoundWitness Ghash config) (r : LiteralRelation Ghash config)
      (hEncode : encode config (prepareRoundOracles witness r) = some codewords)
      (i : Fin config.oracles.size) : config.oracles[i].logEarlyBatchSize =
        if (witness.mask i).isSome then 1 else 0 := by
    have hMatch := (encode_conditions config _ hEncode).2
    simpa only [preparedSlot_def, Option.isSome_map] using inputsMatch_mask_arity config _
      hMatch i (preparedSlot witness r i) (preparedSlot_getElem? witness r i)
  have hBuffers (i : Fin config.oracles.size) :
      (preparedSlot a left i).encodeBuffer = (preparedSlot b right i).encodeBuffer := by
    obtain ⟨oracleA, wordA, hOracleA, hWordA, hEncA⟩ := encode_getElem? config _ ha i
    obtain ⟨oracleB, wordB, hOracleB, hWordB, hEncB⟩ := encode_getElem? config _ hb i
    rw [preparedSlot_getElem?] at hOracleA hOracleB
    rw [← Option.some.inj hOracleA] at hEncA
    rw [← Option.some.inj hOracleB, Option.some.inj (hWordB.symm.trans hWordA)] at hEncB
    exact encodeInterleaved_inj_of_eq_some hEncA hEncB
  rw [← roundWitnessOfBuffers_prepared a left (hMask a left ha),
    ← roundWitnessOfBuffers_prepared b right (hMask b right hb), funext hBuffers]

/-- The virtual input has at most one compatible round witness, independently of the
public multiplier tables attached to its message and mask. -/
theorem roundWitness_eq_of_virtual_compatible {config : Config} (inputs : Array (Array Ghash))
    (domain : Fin (2 ^ config.toFri.logLength) ↪ Ghash)
    {a b : RoundWitness Ghash config} {left right : LiteralRelation Ghash config}
    {codedA codedB : Array (Array Ghash)}
    (ha : encode config (prepareRoundOracles a left) = some codedA)
    (hb : encode config (prepareRoundOracles b right) = some codedB)
    (hCloseA : LaneCompatible domain (2 ^ config.logDimension) (virtualColumns config inputs)
      (virtualColumns config codedA))
    (hCloseB : LaneCompatible domain (2 ^ config.logDimension) (virtualColumns config inputs)
      (virtualColumns config codedB)) : a = b := by
  have hLength : 2 ^ config.logDimension ≤ Fintype.card (Fin (2 ^ config.toFri.logLength)) := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hVirtual := hCloseA.unique (Nat.two_pow_pos _) hLength hCloseB
  have hProfile := (encode_conditions config _ ha).1
  have hLift (o : Fin config.oracles.size) : config.oracles[o].logLift ≤ config.toFri.logLength :=
    (profile_logLift_le config hProfile o).trans (Nat.le_add_right _ _)
  have hCodes := eq_of_virtualColumns_eq config (encode_inputSizesMatch config _ ha)
    (encode_inputSizesMatch config _ hb) hLift hVirtual
  exact roundWitness_eq_of_encode_eq ha (hCodes.symm ▸ hb)

end Binius.Binius64.Batched
