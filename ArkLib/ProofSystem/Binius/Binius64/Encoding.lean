/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Domain
public import CompPoly.Fields.Binary.AdditiveNTT.Correctness

/-!
# Interleaved Reed–Solomon encoding

Each lane is an independent Reed–Solomon word over the GHASH field. The low index
bits select the lane. The remaining bits select a novel-basis coefficient in the
input, or a Gao–Mateer domain point in the codeword.

The encoder uses the existing additive NTT once per lane. It takes the message in
oracle buffer order, with no permutation between that buffer and the RS lanes.

## Main definitions

* `laneCoefficients`
* `encodeLane`
* `interleave`
* `encodeInterleaved`

## Main statements

* `exists_encodeInterleaved`
* `size_of_encodeInterleaved`
* `getD_encodeInterleaved`
* `getD_encodeLane_eq_eval`
* `getD_encodeInterleaved_eq_eval`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]
* [Binius64 interleaved Reed–Solomon encoding][binius64-rs]

[binius64-rs]: https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/math/src/reed_solomon.rs

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Encoding

open AdditiveNTT
open scoped Binius.Binius64

/-- Read the novel-basis coefficients for one lane. A missing symbol is read as zero;
the public encoder checks that the message contains every symbol. -/
def laneCoefficients (logDimension logBatchSize : Nat) (message : Array Ghash)
    (lane : Fin (2 ^ logBatchSize)) (coefficient : Fin (2 ^ logDimension)) : Ghash :=
  message.getD (coefficient.val * 2 ^ logBatchSize + lane.val) 0

/-- Encode the coefficients of one lane over the ordered Gao–Mateer domain. -/
def encodeLane {logDimension logInvRate : Nat} (hDomain : logDimension + logInvRate < 128)
    (coefficients : Fin (2 ^ logDimension) → Ghash) : Array Ghash :=
  computableAdditiveNTTFast gaoMateerBasis hDomain coefficients

/-- Encoding of a correctly shaped input. Outputs at the same domain point are adjacent. -/
def interleave {logDimension logInvRate : Nat} (logBatchSize : Nat)
    (hDomain : logDimension + logInvRate < 128) (message : Array Ghash) : Array Ghash :=
  let laneCount := 2 ^ logBatchSize
  let lanes := Array.ofFn fun lane : Fin laneCount =>
    encodeLane hDomain (laneCoefficients logDimension logBatchSize message lane)
  Array.ofFn (n := 2 ^ (logDimension + logInvRate + logBatchSize)) fun index =>
    (lanes.getD (index.val % laneCount) #[]).getD (index.val / laneCount) 0

/-- Encode a lane-fast coefficient buffer. Reject a message of the wrong length or a
domain outside the range supported by the additive NTT. -/
def encodeInterleaved (logDimension logInvRate logBatchSize : Nat) (message : Array Ghash) :
    Option (Array Ghash) :=
  if hDomain : logDimension + logInvRate < 128 then
    if 0 < logDimension + logInvRate ∧ message.size = 2 ^ (logDimension + logBatchSize) then
      some (interleave logBatchSize hDomain message)
    else none
  else none

/-- Every correctly sized buffer has an encoding on a supported Gao–Mateer domain. -/
theorem exists_encodeInterleaved {logDimension logInvRate logBatchSize : Nat}
    (message : Array Ghash) (hNonempty : 0 < logDimension + logInvRate)
    (hDomain : logDimension + logInvRate < 128)
    (hSize : message.size = 2 ^ (logDimension + logBatchSize)) :
    ∃ word, encodeInterleaved logDimension logInvRate logBatchSize message = some word := by
  simp [encodeInterleaved, hNonempty, hDomain, hSize]

/-- A successful encoding contains one symbol per lane and per domain point. -/
theorem size_of_encodeInterleaved {logDimension logInvRate logBatchSize : Nat}
    {message codeword : Array Ghash}
    (h : encodeInterleaved logDimension logInvRate logBatchSize message = some codeword) :
    codeword.size = 2 ^ (logDimension + logInvRate + logBatchSize) := by
  unfold encodeInterleaved at h
  split at h
  · split at h
    · cases h
      simp [interleave]
    · contradiction
  · contradiction

/-- The encoded symbol at a domain point and lane equals the corresponding NTT output. -/
theorem getD_encodeInterleaved {logDimension logInvRate logBatchSize : Nat}
    {message codeword : Array Ghash} (hDomain : logDimension + logInvRate < 128)
    (h : encodeInterleaved logDimension logInvRate logBatchSize message = some codeword)
    (point : Fin (2 ^ (logDimension + logInvRate))) (lane : Fin (2 ^ logBatchSize)) :
    codeword.getD (point.val * 2 ^ logBatchSize + lane.val) 0 =
      (encodeLane hDomain (laneCoefficients logDimension logBatchSize message lane)).getD
        point.val 0 := by
  unfold encodeInterleaved at h
  rw [dite_eq_left hDomain] at h
  split at h
  · cases h
    have hPos : 0 < 2 ^ logBatchSize := by positivity
    have hDiv : (point.val * 2 ^ logBatchSize + lane.val) / 2 ^ logBatchSize =
        point.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hPos, Nat.div_eq_of_lt lane.isLt, Nat.add_zero]
    have hMod : (point.val * 2 ^ logBatchSize + lane.val) % 2 ^ logBatchSize = lane.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt lane.isLt]
    have hIndex : point.val * 2 ^ logBatchSize + lane.val <
        2 ^ (logDimension + logInvRate + logBatchSize) := by
      calc
        _ < point.val * 2 ^ logBatchSize + 2 ^ logBatchSize :=
          Nat.add_lt_add_left lane.isLt _
        _ = (point.val + 1) * 2 ^ logBatchSize := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ 2 ^ (logDimension + logInvRate) * 2 ^ logBatchSize :=
          Nat.mul_le_mul_right _ point.isLt
        _ = _ := (pow_add 2 _ _).symm
    simp [interleave, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hIndex, hDiv, hMod,
      lane.isLt]
  · contradiction

section Correctness

local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
local instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
local instance : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
  ⟨linearIndependent_gaoMateerBasis⟩

private theorem evaluationPointω_zero_eq_gaoMateerPoint {logDimension logInvRate : Nat}
    (hDomain : logDimension + logInvRate < 128)
    (point : Fin (2 ^ (logDimension + logInvRate))) :
    evaluationPointω (ZMod 2) gaoMateerBasis hDomain ⟨0, by decide⟩
        (Nat.zero_le logDimension) point =
      gaoMateerPoint (logDimension + logInvRate) point.val := by
  have hW (x : Ghash) : (normalizedW (ZMod 2) gaoMateerBasis 0).eval x = x := by
    simp [normalizedW_eval_eq_iterate]
  rw [gaoMateerPoint, gaoMateerBasisSum_eq_sum _ (by omega), evaluationPointω]
  simp only [Nat.sub_zero]
  apply Finset.sum_congr rfl
  intro i _
  change (if Nat.getBit i.val point.val = 1 then
    (normalizedW (ZMod 2) gaoMateerBasis 0).eval (gaoMateerBasis ⟨0 + i.val, by omega⟩)
    else 0) = _
  rw [hW, Nat.getBit_eq_testBit]
  cases point.val.testBit i.val <;> rfl

/-- Each lane symbol is the evaluation of its novel-basis polynomial at the indexed
Gao–Mateer domain point. -/
theorem getD_encodeLane_eq_eval {logDimension logInvRate : Nat}
    (hDomain : logDimension + logInvRate < 128)
    (coefficients : Fin (2 ^ logDimension) → Ghash)
    (point : Fin (2 ^ (logDimension + logInvRate))) :
    (encodeLane hDomain coefficients).getD point.val 0 =
      (polynomialFromNovelCoeffs (ZMod 2) gaoMateerBasis logDimension (by omega)
        coefficients).eval (gaoMateerPoint (logDimension + logInvRate) point.val) := by
  let : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩
  change arrayToFinFunction _ (computableAdditiveNTTFast gaoMateerBasis hDomain coefficients)
    point = _
  rw [computableAdditiveNTTFast_eq_additiveNTT (𝔽q := ZMod 2)]
  rw [← evaluationPointω_zero_eq_gaoMateerPoint hDomain point]
  exact additiveNTT_correctness (ZMod 2) gaoMateerBasis hDomain (by omega) coefficients _ rfl point

/-- In a successful interleaved encoding, each symbol evaluates its lane polynomial at the
corresponding domain point. -/
theorem getD_encodeInterleaved_eq_eval {logDimension logInvRate logBatchSize : Nat}
    {message codeword : Array Ghash} (hDomain : logDimension + logInvRate < 128)
    (h : encodeInterleaved logDimension logInvRate logBatchSize message = some codeword)
    (point : Fin (2 ^ (logDimension + logInvRate))) (lane : Fin (2 ^ logBatchSize)) :
    codeword.getD (point.val * 2 ^ logBatchSize + lane.val) 0 =
      (polynomialFromNovelCoeffs (ZMod 2) gaoMateerBasis logDimension (by omega)
        (laneCoefficients logDimension logBatchSize message lane)).eval
        (gaoMateerPoint (logDimension + logInvRate) point.val) := by
  rw [getD_encodeInterleaved hDomain h, getD_encodeLane_eq_eval]

end Correctness

end Binius.Binius64.Encoding
