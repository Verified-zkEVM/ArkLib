/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Data.CodingTheory.ReedSolomon.Interleaved
public import ArkLib.ProofSystem.Binius.Binius64.Encoding
public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri
import ArkLib.ProofSystem.Binius.Binius64.Domain.TypedFold
import ArkLib.ProofSystem.Binius.Binius64.Encoding.Injectivity

/-!
# Packed witnesses for interleaved Reed–Solomon words

Each column is a tuple of lane symbols at one evaluation point. Distance counts
points at which any lane differs. An input at strictly less than half the
minimum column distance determines at most one encoded witness.

## Main definitions

* `PackedWitness`
* `ColumnWord`
* `columns`
* `columnDistance`
* `columnMinimumDistance`

## Main statements

* `encodeWitness_getD`
* `columns_encodeWitness_mem`
* `minDist_interleavedCodeSet`
* `eq_of_close_columns`
* `eq_of_encodeWitness_columns_eq`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Encoding

open AdditiveNTT
open scoped Binius.Binius64

/-- The packed Boolean evaluation table used by the opening. -/
abbrev PackedWitness (config : AdditiveFri.Config) : Type :=
  (Fin config.challengeCount → Fin 2) → Ghash

/-- The interleaved oracle word whose index separates into a domain point and a lane. -/
abbrev ColumnWord (config : AdditiveFri.Config) : Type :=
  Matrix (Fin (2 ^ config.logLength)) (Fin (2 ^ config.logBatchSize)) Ghash

/-- Read an interleaved word as a word over lane tuples. The lane occupies the low bits. -/
def columns (config : AdditiveFri.Config) (input : Fin (2 ^ config.logInputLength) → Ghash) :
    ColumnWord config := fun point lane =>
  input ⟨point.val * 2 ^ config.logBatchSize + lane.val, by
    rw [AdditiveFri.Config.logInputLength, pow_add]
    calc
      _ < point.val * 2 ^ config.logBatchSize + 2 ^ config.logBatchSize :=
        Nat.add_lt_add_left lane.isLt _
      _ = (point.val + 1) * 2 ^ config.logBatchSize := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ point.isLt⟩

/-- Count the domain points at which the lane tuples of two words differ. -/
def columnDistance (config : AdditiveFri.Config) (a b : ColumnWord config) : ℕ :=
  hammingDist (β := fun _ : Fin (2 ^ config.logLength) => Fin (2 ^ config.logBatchSize) → Ghash)
    a b

/-- The minimum distance of the interleaved Reed–Solomon code in the column metric. -/
def columnMinimumDistance (config : AdditiveFri.Config) : ℕ :=
  2 ^ config.logLength - 2 ^ config.logDimension + 1

/-- Encode the witness in lane-fast order and return a point-query word. -/
def encodeWitness (config : AdditiveFri.Config) (witness : PackedWitness config) :
    Option (Fin (2 ^ config.logInputLength) → Ghash) :=
  match h : encodeInterleaved config.logDimension config.logInvRate config.logBatchSize
      (Array.ofFn (witness ∘ finFunctionFinEquiv.symm)) with
  | none => none
  | some word =>
    let hSize : word.size = 2 ^ config.logInputLength :=
      Encoding.size_of_encodeInterleaved h
    some fun i => word[i.val]'(hSize.symm ▸ i.isLt)

/-- A point-query encoding returns exactly the symbols of the executable encoder. -/
theorem encodeWitness_getD (config : AdditiveFri.Config) (witness : PackedWitness config)
    {encoded : Fin (2 ^ config.logInputLength) → Ghash}
    (hEncoding : encodeWitness config witness = some encoded) :
    ∃ word, encodeInterleaved config.logDimension config.logInvRate config.logBatchSize
      (Array.ofFn (witness ∘ finFunctionFinEquiv.symm)) = some word ∧
        ∀ i, encoded i = word.getD i.val 0 := by
  unfold encodeWitness at hEncoding
  split at hEncoding
  · contradiction
  · rename_i word hWord
    refine ⟨word, hWord, ?_⟩
    intro i
    have hSize : word.size = 2 ^ config.logInputLength := Encoding.size_of_encodeInterleaved hWord
    have hIndex : i.val < word.size := hSize.symm ▸ i.isLt
    rw [← Option.some.inj hEncoding, Array.getD_eq_getD_getElem?, getElem?_pos word i.val hIndex]
    rfl

/-- The input oracle is strictly within half the minimum column distance of the encoded witness.
This condition is independent of the evaluation claim. -/
def oracleCompatible (config : AdditiveFri.Config)
    (input : Fin (2 ^ config.logInputLength) → Ghash) (witness : PackedWitness config) :
    Prop :=
  ∃ encoded, encodeWitness config witness = some encoded ∧
    2 * columnDistance config (columns config input) (columns config encoded) <
      columnMinimumDistance config

/-- The lane polynomials have degree below the Reed–Solomon message length. -/
noncomputable def interleavedCode (config : AdditiveFri.Config)
    (domain : Fin (2 ^ config.logLength) ↪ Ghash) : Set (ColumnWord config) :=
  Code.interleavedCodeSet (κ := Fin (2 ^ config.logBatchSize))
    (ReedSolomon.code domain (2 ^ config.logDimension) : Set (Fin (2 ^ config.logLength) → Ghash))

local instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
local instance : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
  ⟨linearIndependent_gaoMateerBasis⟩

/-- The executable encoder produces a word of the interleaved Reed–Solomon code over
the ordered Gao–Mateer evaluation domain. -/
theorem columns_encodeWitness_mem (config : AdditiveFri.Config) (hLength : config.logLength < 128)
    (domain : Fin (2 ^ config.logLength) ↪ Ghash)
    (hDomain : ∀ i, domain i = gaoMateerPoint config.logLength i.val)
    (witness : PackedWitness config) {encoded : Fin (2 ^ config.logInputLength) → Ghash}
    (hEncoding : encodeWitness config witness = some encoded) :
    columns config encoded ∈ interleavedCode config domain := by
  obtain ⟨word, hWord, hSymbol⟩ := encodeWitness_getD config witness hEncoding
  let message := Array.ofFn (witness ∘ finFunctionFinEquiv.symm)
  change ∀ lane, (fun point => columns config encoded point lane) ∈ _
  intro lane
  let p := polynomialFromNovelCoeffsF₂ (ZMod 2) gaoMateerBasis config.logDimension
    (by have := hLength; unfold AdditiveFri.Config.logLength at this; omega)
    (Encoding.laneCoefficients config.logDimension config.logBatchSize message lane)
  apply ReedSolomon.mem_code_of_polynomial_of_degree_lt_of_eval p.val
    (Polynomial.mem_degreeLT.mp p.property)
  intro point
  change encoded _ = _
  rw [hSymbol, Encoding.getD_encodeInterleaved_eq_eval hLength hWord point lane, hDomain]
  rfl

/-- At any injective Reed–Solomon evaluation domain of this length, the interleaved code
has the stated minimum column distance. -/
theorem minDist_interleavedCodeSet (config : AdditiveFri.Config)
    (domain : Fin (2 ^ config.logLength) ↪ Ghash) :
    Code.minDist (interleavedCode config domain) = columnMinimumDistance config := by
  let : Nonempty (Fin (2 ^ config.logBatchSize)) := ⟨⟨0, by positivity⟩⟩
  rw [interleavedCode, Code.minDist_interleavedCodeSet, ReedSolomon.minDist_of_le]
  · simp [columnMinimumDistance]
  · rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)

/-- At this radius the nearby interleaved Reed–Solomon codeword is unique. -/
theorem eq_of_close_columns (config : AdditiveFri.Config)
    (domain : Fin (2 ^ config.logLength) ↪ Ghash) (input a b : ColumnWord config)
    (ha : a ∈ interleavedCode config domain) (hb : b ∈ interleavedCode config domain)
    (hA : 2 * columnDistance config input a < columnMinimumDistance config)
    (hB : 2 * columnDistance config input b < columnMinimumDistance config) : a = b := by
  have hDist : Code.dist (interleavedCode config domain) = columnMinimumDistance config :=
    (Code.dist_eq_minDist _).trans (minDist_interleavedCodeSet config domain)
  have hTriangle : columnDistance config a b ≤
      columnDistance config input a + columnDistance config input b := by
    unfold columnDistance
    exact (hammingDist_triangle a input b).trans_eq (congrArg (· + _) (hammingDist_comm a input))
  have h : columnDistance config a b < columnMinimumDistance config := by omega
  exact Code.eq_of_lt_dist ha hb (h.trans_eq hDist.symm)

/-- The columns of a successful encoding determine the full packed witness. -/
theorem eq_of_encodeWitness_columns_eq (config : AdditiveFri.Config) {a b : PackedWitness config}
    {encodedA encodedB : Fin (2 ^ config.logInputLength) → Ghash}
    (ha : encodeWitness config a = some encodedA)
    (hb : encodeWitness config b = some encodedB)
    (hColumns : columns config encodedA = columns config encodedB) :
    a = b := by
  obtain ⟨wordA, hWordA, hSymbolA⟩ := encodeWitness_getD config a ha
  obtain ⟨wordB, hWordB, hSymbolB⟩ := encodeWitness_getD config b hb
  have hMessage := Encoding.eq_of_encodeInterleaved_symbols_eq hWordA hWordB (fun point lane => by
    have h := congrFun (congrFun hColumns point) lane
    unfold columns at h
    rw [hSymbolA, hSymbolB] at h
    exact h)
  have h := congrArg Array.toList hMessage
  simp only [Array.toList_ofFn] at h
  funext i
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
    congrFun (List.ofFn_injective h) (finFunctionFinEquiv i)

/-- A point-query encoding determines the full packed witness. -/
theorem encodeWitness_inj_of_eq_some (config : AdditiveFri.Config) {a b : PackedWitness config}
    {encoded : Fin (2 ^ config.logInputLength) → Ghash}
    (ha : encodeWitness config a = some encoded) (hb : encodeWitness config b = some encoded) :
    a = b :=
  eq_of_encodeWitness_columns_eq config ha hb rfl

/-- At the unique-decoding radius, the oracle determines the full packed witness,
independently of the claimed evaluation. -/
theorem oracleCompatible_witness_unique (config : AdditiveFri.Config)
    {input : Fin (2 ^ config.logInputLength) → Ghash} {a b : PackedWitness config}
    (ha : oracleCompatible config input a) (hb : oracleCompatible config input b) : a = b := by
  obtain ⟨encodedA, hEncodingA, hCloseA⟩ := ha
  obtain ⟨encodedB, hEncodingB, hCloseB⟩ := hb
  obtain ⟨_, hWord, _⟩ := encodeWitness_getD config a hEncodingA
  obtain ⟨hLength, hNonempty, _⟩ := Encoding.input_shape_of_encodeInterleaved hWord
  let domain : Fin (2 ^ config.logLength) ↪ Ghash :=
    ⟨fun i => gaoMateerPoint config.logLength i.val,
      gaoMateerPoint_injective_on_fin config.logLength hLength hNonempty⟩
  have hCodeA := columns_encodeWitness_mem config hLength domain (fun _ => rfl) a hEncodingA
  have hCodeB := columns_encodeWitness_mem config hLength domain (fun _ => rfl) b hEncodingB
  exact eq_of_encodeWitness_columns_eq config hEncodingA hEncodingB
    (eq_of_close_columns config domain (columns config input) _ _ hCodeA hCodeB hCloseA hCloseB)

end Binius.Binius64.Encoding
