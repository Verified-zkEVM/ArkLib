/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Batched.Protocol
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.VirtualLaneSoundness
import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.Correctness
import ArkLib.ProofSystem.Binius.Binius64.Batched.BatchEncoding
import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.WitnessRecovery

/-!
# Proximity input relation for the Binius64 batched opening

The input words determine at most one compatible round witness before the relation-batching
challenge. Proximity is measured on the virtual input columns against the witness encoding.
The original claims must all hold on the message tables of that witness.

## Main definitions

* `oracleCompatible`
* `compatibleWitness`
* `proximityRelation`

## Main statements

* `oracleCompatible_iff_encode`
* `oracleCompatible_witness_unique`
* `laneNear_empty_iff_exists_compatible`
* `compatibleWitness_eq_some_iff`
* `compatibleWitness_eq_none_iff`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Batched

open AdditiveNTT Encoding AdditiveFri.Batch Batched
open scoped Binius.Binius64

/-- The virtual input is within the column unique-decoding radius of the encoding of
these message and mask tables, regardless of the public relations. -/
def oracleCompatible (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128)
    (input : InputWords Ghash config) (witness : RoundWitness Ghash config) : Prop :=
  ∃ encoded,
    encode config (prepareRoundOracles witness ⟨0, fun _ _ => 0⟩) = some encoded ∧
    LaneCompatible (Opening.laneDomain (config := config.toFri) hDomain)
      (2 ^ config.logDimension) (virtualColumns config (Array.ofFn fun i => Array.ofFn (input i)))
      (virtualColumns config encoded)

/-- Any public multiplier can be used in the encoder without changing compatibility. -/
theorem oracleCompatible_iff_encode (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128)
    (input : InputWords Ghash config) (witness : RoundWitness Ghash config)
    (relation : LiteralRelation Ghash config) :
    oracleCompatible config hDomain input witness ↔
      ∃ encoded, encode config (prepareRoundOracles witness relation) = some encoded ∧
        LaneCompatible (Opening.laneDomain (config := config.toFri) hDomain)
          (2 ^ config.logDimension)
          (virtualColumns config (Array.ofFn fun i => Array.ofFn (input i)))
          (virtualColumns config encoded) := by
  constructor
  · rintro ⟨encoded, hEncode, hClose⟩
    exact ⟨encoded, encode_prepareRoundOracles_of_eq witness _ relation hEncode, hClose⟩
  · rintro ⟨encoded, hEncode, hClose⟩
    exact ⟨encoded, encode_prepareRoundOracles_of_eq witness relation _ hEncode, hClose⟩

/-- The original typed input words permit at most one compatible witness. -/
theorem oracleCompatible_witness_unique (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128)
    {input : InputWords Ghash config} {a b : RoundWitness Ghash config}
    (ha : oracleCompatible config hDomain input a)
    (hb : oracleCompatible config hDomain input b) : a = b := by
  obtain ⟨_, hEncodeA, hCloseA⟩ := ha
  obtain ⟨_, hEncodeB, hCloseB⟩ := hb
  exact roundWitness_eq_of_virtual_compatible _ _ hEncodeA hEncodeB hCloseA hCloseB

/-- At the empty lane prefix, proximity to the virtual code is equivalent to the
existence of a compatible round witness. -/
theorem laneNear_empty_iff_exists_compatible (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128) (hProfile : hasOpeningProfile config = true)
    (input : InputWords Ghash config) :
    Opening.laneNear hDomain
      (virtualInterleavedInput config (Array.ofFn fun i => Array.ofFn (input i))) #[] ↔
      ∃ witness, oracleCompatible config hDomain input witness := by
  let : NeZero config.logInvRate := inferInstanceAs (NeZero config.toFri.logInvRate)
  let inputs := Array.ofFn fun i => Array.ofFn (input i)
  rw [virtual_laneNear_empty_iff config hDomain inputs]
  constructor
  · rintro ⟨coded, hCoded⟩
    obtain ⟨witness, encoded, hEncode, _, hVirtual⟩ :=
      exists_roundWitness_of_virtual_codeword config inputs hDomain hProfile
        (Opening.laneDomain hDomain) (fun _ => rfl) hCoded
    exact ⟨witness, encoded, hEncode _, hVirtual ▸ hCoded⟩
  · rintro ⟨witness, encoded, _, hClose⟩
    exact ⟨virtualColumns config encoded, hClose⟩

/-- Select the unique compatible witness, if there is one. This proof-level selection
uses only the input oracles; it is not an executable Reed–Solomon decoder. -/
noncomputable def compatibleWitness (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128)
    (input : InputWords Ghash config) : Option (RoundWitness Ghash config) := by
  classical
  exact if h : ∃ witness, oracleCompatible config hDomain input witness then
    some h.choose else none

/-- The selector returns a witness exactly when it is compatible with the input. -/
theorem compatibleWitness_eq_some_iff (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128)
    (input : InputWords Ghash config) (witness : RoundWitness Ghash config) :
    compatibleWitness config hDomain input = some witness ↔
      oracleCompatible config hDomain input witness := by
  classical
  unfold compatibleWitness
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec,
      fun hw => oracleCompatible_witness_unique config hDomain h.choose_spec hw⟩
  · rename_i h
    exact ⟨by simp, fun hw => (h ⟨witness, hw⟩).elim⟩

/-- The selector returns no witness exactly when the input has no compatible encoding. -/
theorem compatibleWitness_eq_none_iff (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128) (input : InputWords Ghash config) :
    compatibleWitness config hDomain input = none ↔
      ¬ ∃ witness, oracleCompatible config hDomain input witness := by
  classical
  unfold compatibleWitness
  split <;> simp_all

/-- The selector fails exactly when the virtual input starts outside the decoding radius. -/
theorem compatibleWitness_eq_none_iff_not_laneNear (config : Config)
    [NeZero config.toFri.logInvRate] (hDomain : config.toFri.logLength < 128)
    (hProfile : hasOpeningProfile config = true) (input : InputWords Ghash config) :
    compatibleWitness config hDomain input = none ↔
      ¬ Opening.laneNear hDomain
        (virtualInterleavedInput config (Array.ofFn fun i => Array.ofFn (input i))) #[] :=
  (compatibleWitness_eq_none_iff config hDomain input).trans
    (not_congr (laneNear_empty_iff_exists_compatible config hDomain hProfile input).symm)

/-- The proximity relation requires compatibility with the original input oracles
and truth of every original product-sum claim. -/
def proximityRelation (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128) : Set (Claim config × RoundWitness Ghash config) :=
  {p | let ⟨⟨relations, input⟩, witness⟩ := p
       (∀ relation ∈ relations, relation.holds witness) ∧
         oracleCompatible config hDomain input witness}

/-- At most one witness can satisfy the proximity input relation. -/
theorem proximityRelation_witness_unique (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128) {claim : Claim config}
    {a b : RoundWitness Ghash config} (ha : (claim, a) ∈ proximityRelation config hDomain)
    (hb : (claim, b) ∈ proximityRelation config hDomain) : a = b :=
  oracleCompatible_witness_unique config hDomain ha.2 hb.2

local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
local instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
local instance : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
  ⟨linearIndependent_gaoMateerBasis⟩

private theorem encoded_virtual_lane_mem (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128) {oracles : Array (RoundOracle Ghash)}
    {encoded : Array (Array Ghash)} (hEncode : encode config oracles = some encoded)
    (lane : Fin (2 ^ config.firstChallengeCount)) :
    (fun i => virtualColumns config encoded i lane) ∈
      ReedSolomon.code (Opening.laneDomain hDomain) (2 ^ config.logDimension) := by
  let N := config.toFri.logLength
  obtain ⟨early, z, later, rfl⟩ := exists_packLane config lane
  by_cases hz : z.val < config.oracles.size
  · let o : Fin config.oracles.size := ⟨z.val, hz⟩
    let lift := config.oracles[o].logLift
    let dim := config.logDimension - lift
    let rate := config.logInvRate
    let j := localLaneOfParts config o early later
    have hProfile := (encode_conditions config oracles hEncode).1
    have hLift : lift ≤ config.logDimension := profile_logLift_le config hProfile o
    have hDim : dim + lift = config.logDimension := Nat.sub_add_cancel hLift
    have hLength : N = dim + rate + lift := by
      change config.logDimension + rate = dim + rate + lift
      omega
    have hSmall : dim + rate < 128 := by omega
    have hCoeff : dim + lift ≤ 128 := by omega
    have hWideLift : lift ≤ N := hLift.trans (Nat.le_add_right _ _)
    obtain ⟨oracle, word, _, hWord, hLocal⟩ := encode_getElem? config oracles hEncode o
    let coeff := laneCoefficients dim config.oracles[o].logBatchSize oracle.encodeBuffer j
    let polynomial := polynomialFromNovelCoeffsF₂ (ZMod 2) gaoMateerBasis (dim + lift) hCoeff
      (strideCoefficients lift coeff)
    have hDeg := Polynomial.mem_degreeLT.mp polynomial.property
    apply ReedSolomon.mem_code_of_polynomial_of_degree_lt_of_eval polynomial.val
      (by simpa only [hDim] using hDeg)
    intro i
    have hz' : z = (⟨o.val, o.isLt.trans_le config.oracle_count_le_pow⟩ :
        Fin (2 ^ config.logOracleCount)) := Fin.ext rfl
    rw [hz', virtualColumns_packLane config encoded o hWideLift]
    unfold localColumns
    rw [hWord, Option.getD_some]
    let pos : Fin (2 ^ (dim + rate)) :=
      Fin.cast (congrArg (fun n : ℕ => 2 ^ n) (by omega : N - lift = dim + rate))
        (dropLowOfLe hWideLift i)
    change word.getD (pos.val * 2 ^ config.oracles[o].logBatchSize + j.val) 0 =
      (polynomialFromNovelCoeffs (ZMod 2) gaoMateerBasis (dim + lift) hCoeff
        (strideCoefficients lift coeff)).eval (gaoMateerPoint N i.val)
    rw [getD_encodeInterleaved_eq_eval hSmall hLocal pos j, eval_strideCoefficients]
    have hPoint := gaoMateerStep_iterate_point (dim + rate) lift i.val (by omega)
    rw [← hLength] at hPoint
    exact congrArg (fun x => (polynomialFromNovelCoeffs (ZMod 2) gaoMateerBasis dim
      (by omega) coeff).eval x) hPoint.symm
  · have hZero : (fun i => virtualColumns config encoded i (packLane config early z later)) =
      fun _ => 0 := funext (virtualColumns_packLane_padding config encoded early z later hz)
    rw [hZero]
    exact (ReedSolomon.code (Opening.laneDomain hDomain) (2 ^ config.logDimension)).zero_mem

/-- Exact encodings satisfy the proximity relation at distance zero. -/
theorem exactEncodingRelation_subset_proximityRelation (config : Config)
    [NeZero config.toFri.logInvRate] (hDomain : config.toFri.logLength < 128) :
    exactEncodingRelation config ⊆ proximityRelation config hDomain := by
  rintro ⟨⟨relations, input⟩, witness⟩ ⟨hClaim, hEncode⟩
  refine ⟨hClaim, _, hEncode, encoded_virtual_lane_mem config hDomain hEncode, ?_⟩
  rw [hammingDist_self, Nat.mul_zero, Fintype.card_fin]
  exact Nat.zero_lt_succ _

end Binius.Binius64.Batched
