/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Fri.FirstQuerySoundness
public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri.Trace

/-!
# Decoded FRI traces

In a compliant trace, folding the decoded source word gives the decoded destination
at each block boundary. If the last oracle is an exact codeword, its residual fold
therefore agrees with the fold of the decoded source over the full interval.

## Main definitions

* `DecodableOracle.decodedArray`

## Main statements

* `getD_first_decodedArray_eq_lane_word`
* `DecodableOracle.decodedArray_eq_of_exact`
* `foldWord_decoded_of_isCompliant`
* `CompliantQueryPath.decoded_foldTrace_last`
* `CompliantQueryPath.fold_terminal_eq_fold_decoded`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.AdditiveFri

open AdditiveNTT BinaryBasefold
open scoped Binius.Binius64

local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
local instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
local instance : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
  ⟨linearIndependent_gaoMateerBasis⟩
local instance : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩

variable {dim invRate : ℕ} [NeZero invRate]

/-- List the decoded oracle's symbols in the executable domain order. -/
noncomputable def DecodableOracle.decodedArray {hDomain : dim + invRate < 128}
    (oracle : GaoMateerOracle hDomain) : Array Ghash :=
  Array.ofFn fun i => oracle.decoded (oracle.point i)

/-- The first decoded array reads the same symbols as the singleton residual lane. -/
theorem getD_first_decodedArray_eq_lane_word {config : Config} [NeZero config.logInvRate]
    (hDomain : config.logLength < 128)
    (first : GaoMateerOracle (dim := config.logDimension) (invRate := config.logInvRate) hDomain)
    (hFirst : first.level.val = 0) (i : Fin (2 ^ config.logLength)) :
    first.decodedArray.getD i.val 0 = firstDecodedLaneWord hDomain first hFirst i 0 := by
  have hi : i.val < 2 ^ (config.logDimension + config.logInvRate - first.level.val) := by
    rw [hFirst, Nat.sub_zero, ← Config.logLength]
    exact i.isLt
  simp only [DecodableOracle.decodedArray, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    dite_eq_left hi, Option.getD_some]
  unfold firstDecodedLaneWord
  rfl

/-- An exact codeword and its decoding have the same executable array. -/
theorem DecodableOracle.decodedArray_eq_of_exact {hDomain : dim + invRate < 128}
    (oracle : GaoMateerOracle hDomain) (word : Array Ghash)
    (hSize : word.size = 2 ^ (dim + invRate - oracle.level.val))
    (hIndexed : ∀ index, oracle.word (oracle.point index) = word.getD index.val 0)
    (hExact : oracle.word ∈ code (ZMod 2) gaoMateerBasis
      (h_ℓ_add_R_rate := hDomain) oracle.level) :
    oracle.decodedArray = word := by
  have hDecoded : oracle.word = oracle.decoded :=
    (uniqueDecodingCodeword_spec (ZMod 2) gaoMateerBasis oracle.level oracle.level_le
      oracle.word oracle.close).2.2 oracle.word hExact (by simp)
  apply Array.ext
  · simp [DecodableOracle.decodedArray, hSize]
  · intro i _ hj
    let j : Fin (2 ^ (dim + invRate - oracle.level.val)) := ⟨i, hSize ▸ hj⟩
    have hSymbol := hIndexed j
    rw [hDecoded, show j.val = i from rfl, Array.getD_eq_getD_getElem?,
      getElem?_pos word i hj, Option.getD_some] at hSymbol
    simpa [DecodableOracle.decodedArray, j] using hSymbol

/-- In a compliant block, the executable fold of the decoded source is the decoded destination. -/
theorem foldWord_decoded_of_isCompliant (hDomain : dim + invRate < 128)
    (source next : GaoMateerOracle hDomain) (challenges : Array Ghash)
    (hLevel : next.level.val = source.level.val + challenges.size)
    (hCompliant : IsCompliant (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
      source.level _ hLevel next.level_le source.word next.word
      (fun j => challenges.getD j.val 0)) :
    foldWord gaoMateerTwiddle (dim + invRate - source.level.val) source.decodedArray challenges =
      next.decodedArray := by
  obtain ⟨_, _, hFold⟩ := hCompliant
  change iteratedFold (ZMod 2) gaoMateerBasis source.level challenges.size hLevel next.level_le
    source.decoded (fun j => challenges.getD j.val 0) = next.decoded at hFold
  have hWidth : dim + invRate - source.level.val - challenges.size =
      dim + invRate - next.level.val := by omega
  apply Array.ext
  · simp [DecodableOracle.decodedArray, hWidth]
  · intro j hj hk
    let output := foldWord gaoMateerTwiddle (dim + invRate - source.level.val)
      source.decodedArray challenges
    let i : Fin (2 ^ (dim + invRate - next.level.val)) := ⟨j, by
      simpa only [DecodableOracle.decodedArray, Array.size_ofFn] using hk⟩
    have hSymbol := iteratedFold_finToSDomain_eq_getD_foldWord hDomain
      source.level source.level_le source.decoded source.decodedArray challenges
      (fun k => by simp [DecodableOracle.decodedArray, DecodableOracle.point,
        Array.getD_eq_getD_getElem?, k.isLt]) next.level hLevel next.level_le i
    rw [hFold] at hSymbol
    change next.decoded (next.point i) = output.getD j 0 at hSymbol
    rw [Array.getD_eq_getD_getElem?, getElem?_pos output j hj,
      Option.getD_some] at hSymbol
    simpa [DecodableOracle.decodedArray, i, output] using hSymbol.symm

/-- The last decoded word on a compliant schedule is the end of the executable fold trace
starting at the decoded source. -/
theorem CompliantQueryPath.decoded_foldTrace_last (hDomain : dim + invRate < 128)
    {read : Nat → Nat → Option Ghash} {challenges : Array Ghash}
    {arities : List Nat} {round consumed : Nat} {source terminal : GaoMateerOracle hDomain}
    (path : CompliantQueryPath hDomain read challenges arities round consumed source terminal) :
    (foldTrace gaoMateerTwiddle challenges arities consumed
      (dim + invRate - source.level.val) source.decodedArray).getLast? =
      some terminal.decodedArray := by
  induction path with
  | nil => simp only [foldTrace, List.getLast?_singleton]
  | @cons arity rest round consumed source next terminal sourceArray hBudget hLevel hSize
      hIndexed hRead hCompliant hNoBad tail ih =>
    have hNext : foldWord gaoMateerTwiddle (dim + invRate - source.level.val)
        source.decodedArray (challenges.extract consumed (consumed + arity)) =
        next.decodedArray :=
      foldWord_decoded_of_isCompliant hDomain source next _ hLevel hCompliant
    have hLength : dim + invRate - source.level.val - arity =
        dim + invRate - next.level.val := by
      rw [Array.size_extract_of_le hBudget] at hLevel
      omega
    rw [foldTrace, hLength, hNext]
    exact (List.getLast?_cons_of_ne_nil (by cases rest <;> simp [foldTrace])).trans ih

/-- When the final oracle is an exact codeword, continuing the fold of that oracle
agrees with folding the decoded source through the whole challenge interval. -/
theorem CompliantQueryPath.fold_terminal_eq_fold_decoded (hDomain : dim + invRate < 128)
    {read : Nat → Nat → Option Ghash} {challenges : Array Ghash}
    {arities : List Nat} {round consumed : Nat} {source terminal : GaoMateerOracle hDomain}
    (path : CompliantQueryPath hDomain read challenges arities round consumed source terminal)
    (terminalArray : Array Ghash)
    (hTerminalSize : terminalArray.size = 2 ^ (dim + invRate - terminal.level.val))
    (hIndexed : ∀ index, terminal.word (terminal.point index) = terminalArray.getD index.val 0)
    (hExact : terminal.word ∈ code (ZMod 2) gaoMateerBasis
      (h_ℓ_add_R_rate := hDomain) terminal.level)
    (stop : ℕ) (hSchedule : consumed + arities.sum ≤ stop) (hStop : stop ≤ challenges.size)
    (hBudget : stop - consumed ≤ dim + invRate - source.level.val) :
    foldWord gaoMateerTwiddle (dim + invRate - source.level.val - arities.sum) terminalArray
        (challenges.extract (consumed + arities.sum) stop) =
      foldWord gaoMateerTwiddle (dim + invRate - source.level.val) source.decodedArray
        (challenges.extract consumed stop) := by
  have hArray := terminal.decodedArray_eq_of_exact terminalArray hTerminalSize hIndexed hExact
  have hFold := foldTrace_terminal gaoMateerTwiddle challenges arities consumed stop
      (dim + invRate - source.level.val) source.decodedArray hSchedule hStop hBudget
  rw [path.decoded_foldTrace_last hDomain, hArray] at hFold
  exact Option.some.inj hFold

end Binius.Binius64.AdditiveFri
