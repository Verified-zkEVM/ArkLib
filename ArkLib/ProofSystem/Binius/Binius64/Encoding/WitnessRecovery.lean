/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Encoding.InterleavedWitness
import CompPoly.Fields.Binary.AdditiveNTT.CosetBridge

/-!
# Recovering a packed witness from a codeword

The inverse additive NTT recovers the novel coefficients of each codeword lane.
This reconstructs the witness from a known codeword, not from a noisy input oracle.

## Main definitions

* `recoverPackedWitness`

## Main statements

* `exists_encodeWitness_recoverPackedWitness`
* `oracleCompatible_recoverPackedWitness`
* `exists_oracleCompatible_iff_exists_close_codeword`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Encoding

open AdditiveNTT
open scoped Binius.Binius64

private def recoveryBasis (j : ℕ) : Ghash :=
  if h : j < 128 then gaoMateerBasis ⟨j, h⟩ else 0

/-- Recover the coefficient table of a known interleaved Reed–Solomon codeword.
Each inverse transform reads the first message-length symbols of one lane. -/
@[no_expose]
def recoverPackedWitness (config : AdditiveFri.Config) (coded : ColumnWord config) :
    PackedWitness config := fun x =>
  let j := (finFunctionFinEquiv x).val
  let width := 2 ^ config.logBatchSize
  let lane : Fin width := ⟨j % width, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  let values : ℕ → Ghash := fun i =>
    if h : i < 2 ^ config.logLength then coded ⟨i, h⟩ lane else 0
  Coset.inetwork (Coset.twiddle recoveryBasis 0) config.logDimension values (j / width)

private theorem laneCoefficients_recoverPackedWitness (config : AdditiveFri.Config)
    (coded : ColumnWord config) (lane : Fin (2 ^ config.logBatchSize))
    (i : Fin (2 ^ config.logDimension)) :
    Encoding.laneCoefficients config.logDimension config.logBatchSize
      (Array.ofFn (recoverPackedWitness config coded ∘ finFunctionFinEquiv.symm)) lane i =
      Coset.inetwork (Coset.twiddle recoveryBasis 0) config.logDimension
        (fun j => if h : j < 2 ^ config.logLength then coded ⟨j, h⟩ lane else 0) i.val := by
  let width := 2 ^ config.logBatchSize
  have hPos : 0 < width := Nat.two_pow_pos _
  have hIndex : i.val * width + lane.val < 2 ^ config.challengeCount := by
    rw [AdditiveFri.Config.challengeCount, pow_add, mul_comm (2 ^ config.logBatchSize)]
    calc
      _ < i.val * width + width := Nat.add_lt_add_left lane.isLt _
      _ = (i.val + 1) * width := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_right width i.isLt
  have hDiv : (i.val * width + lane.val) / width = i.val := by
    rw [Nat.mul_comm i.val width, Nat.mul_add_div hPos, Nat.div_eq_of_lt lane.isLt, Nat.add_zero]
  have hMod : (i.val * width + lane.val) % width = lane.val := by
    rw [Nat.mul_comm i.val width, Nat.mul_add_mod, Nat.mod_eq_of_lt lane.isLt]
  dsimp only [width] at hIndex hDiv hMod
  simp only [Encoding.laneCoefficients, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    dite_eq_left hIndex, Option.getD_some, Function.comp_apply, recoverPackedWitness,
    Equiv.apply_symm_apply]
  simp only [hDiv, hMod, Fin.eta]

local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
local instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
local instance : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
  ⟨linearIndependent_gaoMateerBasis⟩
local instance : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩

private theorem exists_encodeLane_of_rs {dim rate : ℕ} (hLength : dim + rate < 128)
    (domain : Fin (2 ^ (dim + rate)) ↪ Ghash)
    (hDomain : ∀ i, domain i = gaoMateerPoint (dim + rate) i.val)
    (word : Fin (2 ^ (dim + rate)) → Ghash) (hWord : word ∈ ReedSolomon.code domain (2 ^ dim)) :
    ∃ coefficients : Fin (2 ^ dim) → Ghash, ∀ i,
      (Encoding.encodeLane hLength coefficients).getD i.val 0 = word i := by
  obtain ⟨p, hp, hEval⟩ := ReedSolomon.mem_code_iff_eval.mp hWord
  let hDim : dim ≤ 128 := by omega
  let basis := novelPolynomialBasis (ZMod 2) gaoMateerBasis dim hDim
  let p' : Polynomial.degreeLT Ghash (2 ^ dim) := ⟨p, Polynomial.mem_degreeLT.mpr hp⟩
  let coefficients := basis.equivFun p'
  have hPoly :
      polynomialFromNovelCoeffsF₂ (ZMod 2) gaoMateerBasis dim hDim coefficients = p' := by
    rw [← basis.equivFun.symm_apply_apply p', Module.Basis.equivFun_symm_apply]
    apply Subtype.ext
    simp [coefficients, basis, novelPolynomialBasis_is_basisVectors, basisVectors,
      polynomialFromNovelCoeffsF₂, polynomialFromNovelCoeffs, Polynomial.smul_eq_C_mul]
  refine ⟨coefficients, fun i => ?_⟩
  rw [Encoding.getD_encodeLane_eq_eval, ← hDomain]
  exact (congrArg (fun q : Polynomial.degreeLT Ghash (2 ^ dim) =>
    q.val.eval (domain i)) hPoly).trans (hEval i)

private theorem getD_encodeLane_recovered_of_rs {dim rate : ℕ} (hLength : dim + rate < 128)
    (domain : Fin (2 ^ (dim + rate)) ↪ Ghash)
    (hDomain : ∀ i, domain i = gaoMateerPoint (dim + rate) i.val)
    (word : Fin (2 ^ (dim + rate)) → Ghash) (hWord : word ∈ ReedSolomon.code domain (2 ^ dim))
    (i : Fin (2 ^ (dim + rate))) :
    (Encoding.encodeLane hLength (fun k =>
      Coset.inetwork (Coset.twiddle recoveryBasis 0) dim
        (fun j => if h : j < 2 ^ (dim + rate) then word ⟨j, h⟩ else 0) k.val)).getD i.val 0 =
      word i := by
  obtain ⟨coefficients, hEncoding⟩ := exists_encodeLane_of_rs hLength domain hDomain word hWord
  let d : ℕ → Ghash := fun k => if h : k < 2 ^ dim then coefficients ⟨k, h⟩ else 0
  let y : ℕ → Ghash := fun j => if h : j < 2 ^ (dim + rate) then word ⟨j, h⟩ else 0
  have hNTT (j : Fin (2 ^ (dim + rate))) :
      (Encoding.encodeLane hLength coefficients).getD j.val 0 =
        additiveNTT (ZMod 2) gaoMateerBasis hLength coefficients j := by
    change arrayToFinFunction _ (computableAdditiveNTTFast gaoMateerBasis hLength coefficients)
      j = _
    rw [computableAdditiveNTTFast_eq_additiveNTT (𝔽q := ZMod 2)]
  have hDecode : (fun k : Fin (2 ^ dim) =>
      Coset.inetwork (Coset.twiddle recoveryBasis 0) dim y k.val) = coefficients := by
    funext k
    have hBasis (j : Fin 128) : recoveryBasis j = gaoMateerBasis j := dite_eq_left j.isLt
    have hd (j : Fin (2 ^ dim)) : d j = coefficients j := dite_eq_left j.isLt
    have hy (j : Fin (2 ^ (dim + rate))) :
        y j = additiveNTT (ZMod 2) gaoMateerBasis hLength coefficients j :=
      (dite_eq_left j.isLt).trans ((hEncoding j).symm.trans (hNTT j))
    exact (Coset.inetwork_additiveNTT (𝔽q := ZMod 2) hBasis hLength coefficients d hd y hy
      k.isLt).trans (hd k)
  change (Encoding.encodeLane hLength (fun k => Coset.inetwork _ dim y k.val)).getD i.val 0 = _
  rw [hDecode]
  exact hEncoding i

/-- Reencoding the recovered packed witness yields exactly the supplied interleaved
codeword. The evaluation domain and input size are the ones used by the executable encoder. -/
theorem exists_encodeWitness_recoverPackedWitness (config : AdditiveFri.Config)
    (hLength : config.logLength < 128) (hNonempty : 0 < config.logLength)
    (domain : Fin (2 ^ config.logLength) ↪ Ghash)
    (hDomain : ∀ i, domain i = gaoMateerPoint config.logLength i.val)
    (coded : ColumnWord config) (hCode : coded ∈ interleavedCode config domain) :
    ∃ encoded, encodeWitness config (recoverPackedWitness config coded) = some encoded ∧
      columns config encoded = coded := by
  let recovered := recoverPackedWitness config coded
  let message := Array.ofFn (recovered ∘ finFunctionFinEquiv.symm)
  have hSize : message.size = 2 ^ (config.logDimension + config.logBatchSize) := by
    simp [message, AdditiveFri.Config.challengeCount, Nat.add_comm]
  obtain ⟨out, hOut⟩ := Encoding.exists_encodeInterleaved (logInvRate := config.logInvRate)
    message hNonempty hLength hSize
  obtain ⟨encoded, hEncoded⟩ : ∃ encoded, encodeWitness config recovered = some encoded := by
    unfold encodeWitness
    split
    · rename_i hNone
      exact (Option.some_ne_none _ (hOut.symm.trans hNone)).elim
    · exact ⟨_, rfl⟩
  refine ⟨encoded, hEncoded, ?_⟩
  funext i lane
  obtain ⟨_, hWord, hSymbol⟩ := encodeWitness_getD config recovered hEncoded
  rw [hOut] at hWord
  cases Option.some.inj hWord
  change encoded _ = _
  rw [hSymbol]
  change out.getD (i.val * 2 ^ config.logBatchSize + lane.val) 0 = _
  have hLane :
      Encoding.laneCoefficients config.logDimension config.logBatchSize message lane =
        fun j => Coset.inetwork (Coset.twiddle recoveryBasis 0) config.logDimension
          (fun k => if h : k < 2 ^ config.logLength then coded ⟨k, h⟩ lane else 0) j.val :=
    funext (laneCoefficients_recoverPackedWitness config coded lane)
  exact (Encoding.getD_encodeInterleaved hLength hOut i lane).trans
    ((congrArg (fun f => (Encoding.encodeLane (logInvRate := config.logInvRate) hLength
      f).getD i.val 0) hLane).trans
    (getD_encodeLane_recovered_of_rs hLength domain hDomain (fun j => coded j lane) (hCode lane) i))

/-- A known nearby codeword yields an oracle-compatible packed witness. This theorem
requires a codeword, not an algorithm for finding it from the received word. -/
theorem oracleCompatible_recoverPackedWitness (config : AdditiveFri.Config)
    (hLength : config.logLength < 128) (hNonempty : 0 < config.logLength)
    (domain : Fin (2 ^ config.logLength) ↪ Ghash)
    (hDomain : ∀ i, domain i = gaoMateerPoint config.logLength i.val)
    (input : Fin (2 ^ config.logInputLength) → Ghash) (coded : ColumnWord config)
    (hCode : coded ∈ interleavedCode config domain)
    (hClose : 2 * columnDistance config (columns config input) coded <
      columnMinimumDistance config) :
    oracleCompatible config input (recoverPackedWitness config coded) := by
  obtain ⟨encoded, hEncode, hCols⟩ :=
    exists_encodeWitness_recoverPackedWitness config hLength hNonempty domain hDomain coded hCode
  exact ⟨encoded, hEncode, hCols.symm ▸ hClose⟩

/-- An input oracle admits a compatible packed witness exactly when its columns are
within the unique-decoding radius of an interleaved Reed–Solomon codeword. -/
theorem exists_oracleCompatible_iff_exists_close_codeword (config : AdditiveFri.Config)
    (hLength : config.logLength < 128) (hNonempty : 0 < config.logLength)
    (domain : Fin (2 ^ config.logLength) ↪ Ghash)
    (hDomain : ∀ i, domain i = gaoMateerPoint config.logLength i.val)
    (input : Fin (2 ^ config.logInputLength) → Ghash) :
    (∃ witness, oracleCompatible config input witness) ↔
      ∃ coded ∈ interleavedCode config domain,
        2 * columnDistance config (columns config input) coded < columnMinimumDistance config := by
  constructor
  · rintro ⟨witness, encoded, hEncode, hDist⟩
    exact ⟨columns config encoded,
      columns_encodeWitness_mem config hLength domain hDomain witness hEncode, hDist⟩
  · rintro ⟨coded, hCode, hClose⟩
    exact ⟨recoverPackedWitness config coded, oracleCompatible_recoverPackedWitness
      config hLength hNonempty domain hDomain input coded hCode hClose⟩

end Binius.Binius64.Encoding
