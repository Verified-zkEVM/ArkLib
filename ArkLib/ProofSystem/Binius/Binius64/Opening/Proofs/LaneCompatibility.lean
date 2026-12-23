/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Encoding.WitnessRecovery
public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri.DecodedTrace

/-!
# Lane compatibility at the start of FRI

An oracle-compatible witness determines the nearby interleaved Reed–Solomon codeword.
Contracting the lanes preserves proximity. If the first committed word decodes to a
compatible scalar codeword, uniqueness identifies its decoding with the executable
lane fold of the witness encoding.

## Main statements

* `exists_laneCompatible_residual_empty_iff`
* `exists_encodeInterleaved_decodedArray_eq`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Opening

open Encoding AdditiveFri
open scoped Binius.Binius64

private theorem residualLaneWord_empty_eq_columns (config : Config)
    (input : Fin (2 ^ config.logInputLength) → Ghash) (word : Array Ghash)
    (hSize : word.size = 2 ^ config.logInputLength)
    (hRead : ∀ i : Fin (2 ^ config.logInputLength), input i = word.getD i.val 0) :
    residualLaneWord config word #[] config.logBatchSize = columns config input := by
  funext i j
  rw [residualLaneWord_empty config word hSize, columns, hRead]

private theorem residualLaneWord_empty_ofFn_eq_columns (config : Config)
    (input : Fin (2 ^ config.logInputLength) → Ghash) :
    residualLaneWord config (Array.ofFn input) #[] config.logBatchSize = columns config input := by
  refine residualLaneWord_empty_eq_columns config input (Array.ofFn input) Array.size_ofFn ?_
  intro i
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left i.isLt,
    Option.getD_some, Fin.eta]

private theorem lane_compatible_columns_iff (config : Config)
    (domain : Fin (2 ^ config.logLength) ↪ Ghash)
    (input : Fin (2 ^ config.logInputLength) → Ghash) (coded : ColumnWord config) :
    LaneCompatible domain (2 ^ config.logDimension) (columns config input) coded ↔
      coded ∈ interleavedCode config domain ∧
        2 * columnDistance config (columns config input) coded < columnMinimumDistance config := by
  unfold LaneCompatible columnMinimumDistance
  rw [Fintype.card_fin]
  rfl

/-- Before any lane challenges, the received word is close to an interleaved codeword
exactly when the oracle admits a compatible packed witness. -/
theorem exists_laneCompatible_residual_empty_iff (config : Config)
    (hLength : config.logLength < 128) (hNonempty : 0 < config.logLength)
    (domain : Fin (2 ^ config.logLength) ↪ Ghash)
    (hPoints : ∀ i, domain i = gaoMateerPoint config.logLength i.val)
    (input : Fin (2 ^ config.logInputLength) → Ghash) :
    (∃ c, LaneCompatible domain (2 ^ config.logDimension)
      (residualLaneWord config (Array.ofFn input) #[] config.logBatchSize) c) ↔
      ∃ w, oracleCompatible config input w := by
  rw [residualLaneWord_empty_ofFn_eq_columns]
  have hRel := exists_oracleCompatible_iff_exists_close_codeword
    config hLength hNonempty domain hPoints input
  constructor
  · rintro ⟨c, hc⟩
    exact hRel.mpr ⟨c, (lane_compatible_columns_iff config domain input c).mp hc⟩
  · intro hw
    obtain ⟨c, hc⟩ := hRel.mp hw
    exact ⟨c, (lane_compatible_columns_iff config domain input c).mpr hc⟩

/-- If the first decoded word is compatible with the contracted input, it equals
the executable lane fold of any oracle-compatible witness's encoding. -/
theorem exists_encodeInterleaved_decodedArray_eq (config : Config) [NeZero config.logInvRate]
    (hLength : config.logLength < 128) (domain : Fin (2 ^ config.logLength) ↪ Ghash)
    (hPoints : ∀ i, domain i = gaoMateerPoint config.logLength i.val)
    (input : Fin (2 ^ config.logInputLength) → Ghash) (witness : PackedWitness config)
    (hWitness : oracleCompatible config input witness)
    (laneChallenges : Array Ghash) (hBatch : laneChallenges.size = config.logBatchSize)
    (first : GaoMateerOracle (dim := config.logDimension) (invRate := config.logInvRate) hLength)
    (hFirst : first.level.val = 0)
    (hNear : LaneCompatible domain (2 ^ config.logDimension)
      (residualLaneWord config (Array.ofFn input) laneChallenges 0)
      (firstDecodedLaneWord hLength first hFirst)) :
    ∃ encoded, Encoding.encodeInterleaved config.logDimension config.logInvRate
        config.logBatchSize (Array.ofFn (witness ∘ finFunctionFinEquiv.symm)) = some encoded ∧
      first.decodedArray = foldInterleaved config.logLength encoded laneChallenges := by
  obtain ⟨pointWord, hWitnessEncode, hClose⟩ := hWitness
  obtain ⟨encoded, hEncode, hRead⟩ := encodeWitness_getD config witness hWitnessEncode
  have hSize : encoded.size = 2 ^ config.logInputLength := size_of_encodeInterleaved hEncode
  have hBefore : LaneCompatible domain (2 ^ config.logDimension)
      (residualLaneWord config (Array.ofFn input) #[] config.logBatchSize)
      (residualLaneWord config encoded #[] config.logBatchSize) := by
    rw [residualLaneWord_empty_ofFn_eq_columns,
      residualLaneWord_empty_eq_columns config pointWord encoded hSize hRead]
    exact (lane_compatible_columns_iff config domain input _).mpr
      ⟨columns_encodeWitness_mem config hLength domain hPoints witness hWitnessEncode, hClose⟩
  have hContracted := hBefore.residual config laneChallenges
    (n := 0) ((Nat.zero_add _).trans hBatch)
  have hDim : 2 ^ config.logDimension ≤ Fintype.card (Fin (2 ^ config.logLength)) := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hSame := hNear.unique (by positivity) hDim hContracted
  refine ⟨encoded, hEncode, ?_⟩
  have hLength' : (foldInterleaved config.logLength encoded laneChallenges).size =
      2 ^ config.logLength := by simp [foldInterleaved]
  apply Array.ext
  · simp only [DecodableOracle.decodedArray, Array.size_ofFn, hFirst, Nat.sub_zero]
    exact hLength'.symm
  · intro j hLeft hRight
    let i : Fin (2 ^ config.logLength) := ⟨j, hLength' ▸ hRight⟩
    have hSymbol : first.decodedArray.getD i.val 0 =
        (foldInterleaved config.logLength encoded laneChallenges).getD i.val 0 := by
      rw [getD_first_decodedArray_eq_lane_word hLength first hFirst,
        ← residualLaneWord_full config encoded laneChallenges hSize hBatch]
      exact congrFun (congrFun hSame i) 0
    simpa only [i, Array.getD_eq_getD_getElem?, getElem?_pos first.decodedArray j hLeft,
      getElem?_pos (foldInterleaved config.logLength encoded laneChallenges) j hRight,
      Option.getD_some] using hSymbol

end Binius.Binius64.Opening
