/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Encoding
import CompPoly.Fields.Binary.AdditiveNTT.CosetBridge

/-!
# Injectivity of interleaved encoding

The inverse additive NTT recovers each lane's coefficients from its encoded symbols.
Together the lanes determine the original coefficient buffer.

## Main statements

* `input_shape_of_encodeInterleaved`
* `eq_of_encodeInterleaved_symbols_eq`
* `encodeInterleaved_inj_of_eq_some`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Encoding

open AdditiveNTT
open scoped Binius.Binius64

/-- A successful encoding uses a supported domain and a correctly sized input buffer. -/
theorem input_shape_of_encodeInterleaved {logDimension logInvRate logBatchSize : Nat}
    {message codeword : Array Ghash}
    (h : encodeInterleaved logDimension logInvRate logBatchSize message = some codeword) :
    logDimension + logInvRate < 128 ∧ 0 < logDimension + logInvRate ∧
      message.size = 2 ^ (logDimension + logBatchSize) := by
  unfold encodeInterleaved at h
  split at h
  · rename_i hDomain
    split at h
    · rename_i hShape
      exact ⟨hDomain, hShape⟩
    · contradiction
  · contradiction

local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
local instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
local instance : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
  ⟨linearIndependent_gaoMateerBasis⟩
local instance : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩

private theorem eq_of_encodeLane_symbols_eq {logDimension logInvRate : Nat}
    (hDomain : logDimension + logInvRate < 128)
    (a b : Fin (2 ^ logDimension) → Ghash)
    (hEq : ∀ point : Fin (2 ^ (logDimension + logInvRate)),
      (encodeLane hDomain a).getD point.val 0 = (encodeLane hDomain b).getD point.val 0) :
    a = b := by
  let basis (j : Nat) : Ghash := if h : j < 128 then gaoMateerBasis ⟨j, h⟩ else 0
  have hBasis (j : Fin 128) : basis j = gaoMateerBasis j := dite_eq_left j.isLt
  let y (j : Nat) : Ghash := (encodeLane hDomain a).getD j 0
  have hNTT (f : Fin (2 ^ logDimension) → Ghash)
      (point : Fin (2 ^ (logDimension + logInvRate))) :
      (encodeLane hDomain f).getD point.val 0 = additiveNTT (ZMod 2) gaoMateerBasis hDomain
        f point := by
    change arrayToFinFunction _ (computableAdditiveNTTFast gaoMateerBasis hDomain f)
      point = _
    rw [computableAdditiveNTTFast_eq_additiveNTT (𝔽q := ZMod 2)]
  have hDecode (f : Fin (2 ^ logDimension) → Ghash)
      (hf : ∀ point : Fin (2 ^ (logDimension + logInvRate)),
        y point = (encodeLane hDomain f).getD point.val 0) (i : Fin (2 ^ logDimension)) :
      Coset.inetwork (Coset.twiddle basis 0) logDimension y i = f i := by
    let d (j : Nat) : Ghash := if h : j < 2 ^ logDimension then f ⟨j, h⟩ else 0
    have hd (j : Fin (2 ^ logDimension)) : d j = f j := dite_eq_left j.isLt
    exact (Coset.inetwork_additiveNTT (𝔽q := ZMod 2) hBasis hDomain f d hd y
      (fun point => (hf point).trans (hNTT f point)) i.isLt).trans (hd i)
  funext i
  exact (hDecode a (fun _ => rfl) i).symm.trans (hDecode b hEq i)

/-- The domain-point and lane symbols of a successful encoding determine its input buffer. -/
theorem eq_of_encodeInterleaved_symbols_eq {logDimension logInvRate logBatchSize : Nat}
    {a b codeA codeB : Array Ghash}
    (ha : encodeInterleaved logDimension logInvRate logBatchSize a = some codeA)
    (hb : encodeInterleaved logDimension logInvRate logBatchSize b = some codeB)
    (hEq : ∀ (point : Fin (2 ^ (logDimension + logInvRate))) (lane : Fin (2 ^ logBatchSize)),
      codeA.getD (point.val * 2 ^ logBatchSize + lane.val) 0 =
        codeB.getD (point.val * 2 ^ logBatchSize + lane.val) 0) :
    a = b := by
  obtain ⟨hDomain, _, hSizeA⟩ := input_shape_of_encodeInterleaved ha
  obtain ⟨_, _, hSizeB⟩ := input_shape_of_encodeInterleaved hb
  have hLane (lane : Fin (2 ^ logBatchSize)) :
      laneCoefficients logDimension logBatchSize a lane =
        laneCoefficients logDimension logBatchSize b lane := by
    apply eq_of_encodeLane_symbols_eq hDomain
    intro point
    simpa only [getD_encodeInterleaved hDomain ha, getD_encodeInterleaved hDomain hb]
      using hEq point lane
  apply Array.ext (hSizeA.trans hSizeB.symm)
  intro i hiA hiB
  have hPos : 0 < 2 ^ logBatchSize := Nat.two_pow_pos _
  let coefficient : Fin (2 ^ logDimension) := ⟨i / 2 ^ logBatchSize,
    (Nat.div_lt_iff_lt_mul hPos).2 (by simpa only [← pow_add, ← hSizeA] using hiA)⟩
  let lane : Fin (2 ^ logBatchSize) := ⟨i % 2 ^ logBatchSize, Nat.mod_lt _ hPos⟩
  have hIndex : coefficient.val * 2 ^ logBatchSize + lane.val = i := by
    dsimp [coefficient, lane]
    rw [Nat.mul_comm, Nat.div_add_mod]
  have h := congrFun (hLane lane) coefficient
  simpa only [laneCoefficients, hIndex, Array.getD_eq_getD_getElem?, getElem?_pos a i hiA,
    getElem?_pos b i hiB, Option.getD_some] using h

/-- A successful interleaved codeword has at most one input buffer. -/
theorem encodeInterleaved_inj_of_eq_some {logDimension logInvRate logBatchSize : Nat}
    {a b codeword : Array Ghash}
    (ha : encodeInterleaved logDimension logInvRate logBatchSize a = some codeword)
    (hb : encodeInterleaved logDimension logInvRate logBatchSize b = some codeword) :
    a = b :=
  eq_of_encodeInterleaved_symbols_eq ha hb (fun _ _ => rfl)

end Binius.Binius64.Encoding
