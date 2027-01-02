/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.BinaryBasefold.Soundness.FoldDistance
public import ArkLib.ProofSystem.Binius.Binius64.Domain.TypedFold
public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Fri.QuerySoundness
public import ArkLib.ToMathlib.InformationTheory.Hamming

/-!
# Query rejection in Binius64 FRI

Outside the folding bad event, an accepted opening in a compliant block preserves a
disagreement with the decoded word. The disagreement persists through a compliant suffix
and cannot pass the terminal check when the terminal word is a codeword. At a noncompliant
block, the folded word and the decoded destination word disagree in at least half the
destination code distance.

## Main definitions

* `DecodableOracle`
* `GaoMateerOracle`
* `DecodableOracle.point`
* `DecodableOracle.decoded`
* `CompliantQueryPath`

## Main statements

* `reduce_claimM_run_ne_decoded_of_ne_of_not_badEvent`
* `CompliantQueryPath.reduceOneClaim_ne_decoded`
* `CompliantQueryPath.terminal_check_eq_none`
* `codeDistance_le_two_mul_hammingDist_fold_of_not_isCompliant`
* `CompliantQueryPath.level_eq_add_sum`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.AdditiveFri

variable {F : Type} [CommRing F] [DecidableEq F]

private theorem reduce_claimM_run_eq_of_word (twiddle : Nat → Nat → F)
    (read : Nat → Nat → OptionT Id F) (round logLength index : Nat)
    (word foldChallenges : Array F) (value : F)
    (hArity : foldChallenges.size ≤ logLength) (hSize : word.size = 2 ^ logLength)
    (hIndex : index < word.size) (hRead : ∀ i, read round i = OptionT.mk (pure word[i]?)) :
    (reduceClaimM twiddle read round logLength foldChallenges (index, value)).run =
      if value = word[index] then
        let q := index / 2 ^ foldChallenges.size
        some (q, (foldWord twiddle logLength word foldChallenges).getD q 0)
      else none := by
  rw [reduce_claimM_eq_if_of_word _ _ _ _ _ _ _ _ hArity hSize hIndex hRead]
  split <;> rfl

open AdditiveNTT BinaryBasefold
open scoped Binius.Binius64

local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
local instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
local instance : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
  ⟨linearIndependent_gaoMateerBasis⟩
local instance : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩

variable {dim invRate : ℕ} [NeZero invRate]

/-- At an accepted query step in a compliant block, disagreement with the decoded source word
propagates to the decoded destination word unless the folding bad event occurs. -/
theorem reduce_claimM_run_ne_decoded_of_ne_of_not_badEvent
    (hDomain : dim + invRate < 128) {source target : Fin 128} (hTargetLe : target.val ≤ dim)
    (word : sDomain (ZMod 2) gaoMateerBasis hDomain source → Ghash)
    (nextWord : sDomain (ZMod 2) gaoMateerBasis hDomain target → Ghash)
    (sourceArray challenges : Array Ghash) (hTarget : target.val = source.val + challenges.size)
    (hSize : sourceArray.size = 2 ^ (dim + invRate - source.val))
    (hIndexed : ∀ index, word (finToSDomain (ZMod 2) gaoMateerBasis hDomain source
      (lt_rounds_add_rate_of_le_rounds (by omega)) index) = sourceArray.getD index.val 0)
    (read : Nat → Nat → OptionT Id Ghash) (round : Nat)
    (hRead : ∀ i, read round i = OptionT.mk (pure sourceArray[i]?))
    (index : Fin (2 ^ (dim + invRate - source.val)))
    (q : Fin (2 ^ (dim + invRate - target.val))) (hq : q.val = index.val / 2 ^ challenges.size)
    (value nextValue : Ghash)
    (hStep : (reduceClaimM gaoMateerTwiddle read round (dim + invRate - source.val) challenges
      (index.val, value)).run = some (q.val, nextValue))
    (hClose : FiberwiseClose (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
      source challenges.size hTarget hTargetLe word)
    (hNextClose : UniqueDecodingClose (ZMod 2) gaoMateerBasis
      (h_ℓ_add_R_rate := hDomain) target nextWord)
    (hCompliant : IsCompliant (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
      source challenges.size hTarget hTargetLe word nextWord (fun j => challenges.getD j.val 0))
    (hNoBad : ¬ FoldingBadEvent (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
      source challenges.size hTarget hTargetLe word (fun j => challenges.getD j.val 0)) :
    let x := finToSDomain (ZMod 2) gaoMateerBasis hDomain source
      (lt_rounds_add_rate_of_le_rounds (by omega)) index
    let y := finToSDomain (ZMod 2) gaoMateerBasis hDomain target
      (lt_rounds_add_rate_of_le_rounds hTargetLe) q
    let decoded := uniqueDecodingCodeword (ZMod 2) gaoMateerBasis source (by omega) word
      (uniqueDecodingClose_of_fiberwiseClose (ZMod 2) gaoMateerBasis source challenges.size
        hTarget hTargetLe word hClose)
    let nextDecoded := uniqueDecodingCodeword (ZMod 2) gaoMateerBasis
      target hTargetLe nextWord hNextClose
    value ≠ decoded x → nextValue ≠ nextDecoded y := by
  intro x y decoded nextDecoded hMismatch
  have hSizeIndex : index.val < sourceArray.size := hSize.symm ▸ index.isLt
  rw [reduce_claimM_run_eq_of_word _ read round _ _ sourceArray challenges value
    (by omega) hSize hSizeIndex hRead] at hStep
  split at hStep
  next hValue =>
    have hWord : word x = value := by
      rw [hValue, hIndexed index, Array.getD_eq_getD_getElem?,
        getElem?_pos sourceArray index.val hSizeIndex, Option.getD_some]
    have hFold : iteratedFold (ZMod 2) gaoMateerBasis source challenges.size hTarget hTargetLe
        word (fun j => challenges.getD j.val 0) y = nextValue := by
      rw [iteratedFold_finToSDomain_eq_getD_foldWord hDomain source (by omega)
        word sourceArray challenges hIndexed target hTarget hTargetLe q, hq]
      exact congrArg Prod.snd (Option.some.inj hStep)
    have hFiber : y ∈ fiberwiseDisagreementSet (ZMod 2) gaoMateerBasis source challenges.size
        hTarget hTargetLe word decoded :=
      (mem_fiberwiseDisagreementSet_iff (ZMod 2) gaoMateerBasis source challenges.size
        hTarget hTargetLe word decoded y).mpr
        ⟨x, iteratedQuotientMap_finToSDomain_eq_of_div hDomain challenges.size hTarget hTargetLe
          index q hq, fun h => hMismatch (hWord.symm.trans h)⟩
    unfold FoldingBadEvent at hNoBad
    simp only [hClose, ↓reduceDIte, not_not] at hNoBad
    have hDifferent := hNoBad hFiber
    simp only [disagreementSet, Finset.mem_filter, Finset.mem_univ, true_and, cast_eq] at hDifferent
    obtain ⟨_, _, hDecodedFold⟩ := hCompliant
    change iteratedFold (ZMod 2) gaoMateerBasis source challenges.size hTarget hTargetLe
        decoded (fun j => challenges.getD j.val 0) = nextDecoded at hDecodedFold
    rwa [hFold, hDecodedFold] at hDifferent
  next => simp at hStep

/-- An oracle word at a level where its code has a uniquely decodable neighbor. -/
structure DecodableOracle (dim : Nat) (Domain : Fin 128 → Type)
    (Close : ∀ level, (Domain level → Ghash) → Prop) where
  level : Fin 128
  level_le : level.val ≤ dim
  word : Domain level → Ghash
  close : Close level word

/-- A word within the unique-decoding radius at one level of the Gao–Mateer domain. -/
abbrev GaoMateerOracle (hDomain : dim + invRate < 128) :=
  DecodableOracle dim (fun level => ↥(sDomain (ZMod 2) gaoMateerBasis hDomain level))
    (fun level => UniqueDecodingClose (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain) level)

/-- Interpret an executable index as a point of the oracle's additive domain. -/
noncomputable def DecodableOracle.point {hDomain : dim + invRate < 128}
    (oracle : GaoMateerOracle hDomain) (index : Fin (2 ^ (dim + invRate - oracle.level.val))) :
    sDomain (ZMod 2) gaoMateerBasis hDomain oracle.level :=
  finToSDomain (ZMod 2) gaoMateerBasis hDomain oracle.level
    (lt_rounds_add_rate_of_le_rounds oracle.level_le) index

/-- The codeword uniquely determined by the oracle's proximity condition. -/
noncomputable def DecodableOracle.decoded {hDomain : dim + invRate < 128}
    (oracle : GaoMateerOracle hDomain) :
    sDomain (ZMod 2) gaoMateerBasis hDomain oracle.level → Ghash :=
  uniqueDecodingCodeword (ZMod 2) gaoMateerBasis oracle.level oracle.level_le
    oracle.word oracle.close

/-- The scheduled reader exposes each source word; consecutive words are compliant and
no folding bad event occurs in the indicated blocks. The arithmetic is over the concrete
schedule: the oracle round advances once per block and the challenge cursor by its arity. -/
inductive CompliantQueryPath (hDomain : dim + invRate < 128)
    (read : Nat → Nat → Option Ghash) (challenges : Array Ghash) :
    List Nat → Nat → Nat → GaoMateerOracle hDomain → GaoMateerOracle hDomain → Prop
  | nil (round consumed : Nat) (word : GaoMateerOracle hDomain) :
      CompliantQueryPath hDomain read challenges [] round consumed word word
  | cons {arity : Nat} {rest : List Nat} {round consumed : Nat}
      {source next terminal : GaoMateerOracle hDomain} (sourceArray : Array Ghash)
      (hBudget : consumed + arity ≤ challenges.size)
      (hLevel : next.level.val =
        source.level.val + (challenges.extract consumed (consumed + arity)).size)
      (hSize : sourceArray.size = 2 ^ (dim + invRate - source.level.val))
      (hIndexed : ∀ index, source.word (source.point index) = sourceArray.getD index.val 0)
      (hRead : ∀ i, read round i = sourceArray[i]?)
      (hCompliant : IsCompliant (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
        source.level _ hLevel next.level_le source.word next.word
        (fun j => (challenges.extract consumed (consumed + arity)).getD j.val 0))
      (hNoBad : ¬ FoldingBadEvent (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
        source.level _ hLevel next.level_le source.word
        (fun j => (challenges.extract consumed (consumed + arity)).getD j.val 0))
      (tail : CompliantQueryPath hDomain read challenges rest (round + 1) (consumed + arity)
        next terminal) :
      CompliantQueryPath hDomain read challenges (arity :: rest) round consumed source terminal

/-- An accepted executable query through a compliant suffix cannot erase a disagreement
with the decoded word. The resulting index is on the terminal word's domain. -/
theorem CompliantQueryPath.reduceOneClaim_ne_decoded (hDomain : dim + invRate < 128)
    {read : Nat → Nat → Option Ghash} {challenges : Array Ghash}
    {arities : List Nat} {round consumed : Nat} {source terminal : GaoMateerOracle hDomain}
    (path : CompliantQueryPath hDomain read challenges arities round consumed source terminal)
    (index : Fin (2 ^ (dim + invRate - source.level.val))) (value : Ghash) (result : Nat × Ghash)
    (hRun : reduceOneClaim gaoMateerTwiddle read challenges arities round consumed
      (dim + invRate - source.level.val) (index.val, value) = some result)
    (hDifferent : value ≠ source.decoded (source.point index)) :
    ∃ j : Fin (2 ^ (dim + invRate - terminal.level.val)), result.1 = j.val ∧
      result.2 ≠ terminal.decoded (terminal.point j) := by
  induction path generalizing value result with
  | nil =>
    cases (Option.some.inj hRun).symm
    exact ⟨index, rfl, hDifferent⟩
  | @cons arity rest round consumed source next terminal sourceArray hBudget hLevel hSize
      hIndexed hRead hCompliant hNoBad tail ih =>
    let readers : Nat → Nat → OptionT Id Ghash := read
    let batch := challenges.extract consumed (consumed + arity)
    let width := dim + invRate - source.level.val
    have hBatch : batch.size = arity := by simp [batch, Array.size_extract_of_le hBudget]
    have hArity : batch.size ≤ width := by
      change batch.size ≤ dim + invRate - source.level.val
      have := next.level_le
      change next.level.val = source.level.val + batch.size at hLevel
      omega
    have hRead' : ∀ i, readers round i = OptionT.mk (pure sourceArray[i]?) := hRead
    have hIndex : index.val < sourceArray.size := hSize.symm ▸ index.isLt
    let q := index.val / 2 ^ batch.size
    have hWidth' : width - arity = dim + invRate - next.level.val := by
      dsimp [width]
      change next.level.val = source.level.val + batch.size at hLevel
      omega
    have hIndex' : q < 2 ^ (dim + invRate - next.level.val) := by
      have hPow : 2 ^ (dim + invRate - next.level.val) * 2 ^ batch.size = 2 ^ width := by
        rw [← Nat.pow_add]
        congr 1
        omega
      have hLower : index.val < 2 ^ width := index.isLt
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa only [hPow] using hLower)
    let nextIndex : Fin (2 ^ (dim + invRate - next.level.val)) := ⟨q, hIndex'⟩
    let nextValue := (foldWord gaoMateerTwiddle width sourceArray batch).getD q 0
    have hStep := reduce_claimM_run_eq_of_word gaoMateerTwiddle readers round width index.val
      sourceArray batch value hArity hSize hIndex hRead'
    rw [reduceOneClaim] at hRun
    change Option.bind (reduceClaimM gaoMateerTwiddle readers round width batch
      (index.val, value)).run (fun claim => reduceOneClaim gaoMateerTwiddle read challenges
        rest (round + 1) (consumed + arity) (width - arity) claim) = some result at hRun
    by_cases hEq : value = sourceArray[index.val]
    · have hAccepted :
          (reduceClaimM gaoMateerTwiddle readers round width batch (index.val, value)).run =
            some (nextIndex.val, nextValue) := by
        simpa only [hEq, ↓reduceIte] using hStep
      have hTail : reduceOneClaim gaoMateerTwiddle read challenges rest (round + 1)
          (consumed + arity) (dim + invRate - next.level.val) (nextIndex.val, nextValue) =
          some result := by
        rw [hAccepted] at hRun
        simpa only [Option.bind_some, hWidth'] using hRun
      have hClose := hCompliant.choose
      apply ih nextIndex nextValue result hTail
      exact reduce_claimM_run_ne_decoded_of_ne_of_not_badEvent hDomain next.level_le source.word
        next.word sourceArray batch hLevel hSize hIndexed readers round hRead' index nextIndex rfl
        value nextValue hAccepted hClose next.close hCompliant hNoBad hDifferent
    · have hRejected :
          (reduceClaimM gaoMateerTwiddle readers round width batch (index.val, value)).run =
            none := by
        simpa only [hEq, ↓reduceIte] using hStep
      rw [hRejected] at hRun
      cases hRun

/-! ### Terminal check rejection -/
/-- If the terminal oracle is an exact codeword, its executable array check rejects any
disagreement carried into a compliant suffix. -/
theorem CompliantQueryPath.terminal_check_eq_none (hDomain : dim + invRate < 128)
    {read : Nat → Nat → Option Ghash} {challenges : Array Ghash}
    {arities : List Nat} {round consumed : Nat} {source terminal : GaoMateerOracle hDomain}
    (path : CompliantQueryPath hDomain read challenges arities round consumed source terminal)
    (terminalArray : Array Ghash) (hTerminalSize : terminalArray.size =
      2 ^ (dim + invRate - terminal.level.val))
    (hTerminalIndexed : ∀ index, terminal.word (terminal.point index) =
      terminalArray.getD index.val 0)
    (hTerminalExact : terminal.word ∈ code (ZMod 2) gaoMateerBasis
      (h_ℓ_add_R_rate := hDomain) terminal.level)
    (index : Fin (2 ^ (dim + invRate - source.level.val))) (value : Ghash)
    (hDifferent : value ≠ source.decoded (source.point index)) :
    (reduceOneClaim gaoMateerTwiddle read challenges arities round consumed
      (dim + invRate - source.level.val) (index.val, value)).bind
      (fun (j, result) => if terminalArray[j]? = some result then some () else none) = none := by
  cases hRun : reduceOneClaim gaoMateerTwiddle read challenges arities round consumed
      (dim + invRate - source.level.val) (index.val, value) with
  | none => rfl
  | some result =>
    obtain ⟨j, hIndex, hNe⟩ := path.reduceOneClaim_ne_decoded hDomain index value result
      hRun hDifferent
    have hIn : j.val < terminalArray.size := hTerminalSize.symm ▸ j.isLt
    have hDecoded : terminal.word = terminal.decoded := by
      exact (uniqueDecodingCodeword_spec (ZMod 2) gaoMateerBasis terminal.level terminal.level_le
        terminal.word terminal.close).2.2 terminal.word hTerminalExact (by simp)
    have hSymbol := hTerminalIndexed j
    rw [hDecoded, Array.getD_eq_getD_getElem?, getElem?_pos terminalArray j.val hIn,
      Option.getD_some] at hSymbol
    have hFail : terminalArray[result.1]? ≠ some result.2 := by
      rw [hIndex, getElem?_pos terminalArray j.val hIn, ← hSymbol]
      exact fun h => hNe (Option.some.inj h).symm
    rcases result with ⟨j', result⟩
    exact ite_eq_right hFail

/-- Outside the folding bad event, a noncompliant block with decodable destination
has at least half the destination code distance in executable folded-symbol disagreements. -/
theorem codeDistance_le_two_mul_hammingDist_fold_of_not_isCompliant
    (hDomain : dim + invRate < 128) (source : Fin dim) (next : GaoMateerOracle hDomain)
    (sourceWord : sDomain (ZMod 2) gaoMateerBasis hDomain ⟨source.val, by omega⟩ → Ghash)
    (sourceArray challenges : Array Ghash)
    (hLevel : next.level.val = source.val + challenges.size)
    (hIndexed : ∀ index : Fin (2 ^ (dim + invRate - source.val)),
      sourceWord (finToSDomain (ZMod 2) gaoMateerBasis hDomain
      ⟨source.val, by omega⟩ (lt_rounds_add_rate_of_le_rounds source.isLt.le) index) =
        sourceArray.getD index.val 0)
    (hNoncompliant : ¬ IsCompliant (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
      ⟨source.val, by omega⟩ challenges.size hLevel next.level_le sourceWord next.word
      (fun j => challenges.getD j.val 0))
    (hNoBad : ¬ FoldingBadEvent (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain)
      ⟨source.val, by omega⟩ challenges.size hLevel next.level_le sourceWord
      (fun j => challenges.getD j.val 0)) :
    codeDistance (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain) next.level ≤
      2 * hammingDist
        (fun i => (foldWord gaoMateerTwiddle (dim + invRate - source.val) sourceArray
          challenges).getD i.val 0)
        (fun i => next.decoded (next.point i)) := by
  let start : Fin 128 := ⟨source.val, by omega⟩
  let fold := iteratedFold (ZMod 2) gaoMateerBasis start challenges.size hLevel next.level_le
    sourceWord (fun j => challenges.getD j.val 0)
  have hFar := not_pairUniqueDecodingClose_iteratedFold_of_not_isCompliant (ZMod 2) gaoMateerBasis
    source challenges.size hLevel next.level_le sourceWord next.word
    (fun j => challenges.getD j.val 0) hNoncompliant hNoBad next.close
  change ¬ 2 * hammingDist fold next.decoded <
    codeDistance (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain) next.level at hFar
  let e := (sDomainFinEquiv (ZMod 2) gaoMateerBasis hDomain next.level
    (lt_rounds_add_rate_of_le_rounds next.level_le)).symm
  have hFold : fold ∘ e = fun i => (foldWord gaoMateerTwiddle (dim + invRate - source.val)
      sourceArray challenges).getD i.val 0 := by
    funext i
    exact iteratedFold_finToSDomain_eq_getD_foldWord hDomain start source.isLt.le sourceWord
      sourceArray challenges hIndexed next.level hLevel next.level_le i
  have hDecode : next.decoded ∘ e = fun i => next.decoded (next.point i) := rfl
  rw [← hFold, ← hDecode, hammingDist_comp_equiv]
  exact not_lt.mp hFar

/-- Following the scheduled path advances the level by the sum of its fold arities. -/
theorem CompliantQueryPath.level_eq_add_sum (hDomain : dim + invRate < 128)
    {read : Nat → Nat → Option Ghash} {challenges : Array Ghash}
    {arities : List Nat} {round consumed : Nat} {source terminal : GaoMateerOracle hDomain}
    (path : CompliantQueryPath hDomain read challenges arities round consumed source terminal) :
    terminal.level.val = source.level.val + arities.sum := by
  induction path with
  | nil => simp
  | @cons arity rest round consumed source next terminal sourceArray hBudget hLevel hSize
      hIndexed hRead hCompliant hNoBad tail ih =>
    rw [ih, hLevel]
    simp [Array.size_extract_of_le hBudget, Nat.add_assoc]

/-- The executable query rejects if the suffix index of a designated block sees a
disagreement with the decoded destination word, provided the remaining blocks are
compliant without folding bad events and the terminal word is an exact codeword. -/
theorem checkQuery_eq_none_of_querySuffix_disagreement (hDomain : dim + invRate < 128)
    (config : Config) (hLog : config.logLength = dim + invRate)
    (read : Nat → Nat → Option Ghash) (challenges : Array Ghash)
    (before after : List Nat) (arity : Nat)
    (hSchedule : config.foldArities = before ++ arity :: after)
    (hBudget : config.logBatchSize + before.sum + arity ≤ challenges.size)
    (sourceArray terminalArray : Array Ghash) (next terminal : GaoMateerOracle hDomain)
    (hLevel : next.level.val = before.sum + arity)
    (hSourceSize : sourceArray.size = 2 ^ (config.logLength - before.sum))
    (hRead : ∀ i, read (1 + before.length) i = sourceArray[i]?)
    (hSuffix : CompliantQueryPath hDomain read challenges after (1 + before.length + 1)
      (config.logBatchSize + before.sum + arity) next terminal)
    (hTerminalSize : terminalArray.size = 2 ^ (dim + invRate - terminal.level.val))
    (hTerminalIndexed : ∀ i, terminal.word (terminal.point i) = terminalArray.getD i.val 0)
    (hTerminalExact : terminal.word ∈ code (ZMod 2) gaoMateerBasis
      (h_ℓ_add_R_rate := hDomain) terminal.level)
    (index : Fin (2 ^ (dim + invRate))) :
    let consumed := config.logBatchSize + before.sum
    let batch := challenges.extract consumed (consumed + arity)
    let sourceWidth := config.logLength - before.sum
    let q := querySuffixIndex (next.level_le.trans (Nat.le_add_right _ _)) index
    (foldWord gaoMateerTwiddle sourceWidth sourceArray batch).getD q.val 0 ≠
      next.decoded (next.point q) →
    checkQuery config gaoMateerTwiddle read terminalArray challenges index.val = none := by
  intro consumed batch sourceWidth q hDifferent
  let init := (initialClaimM (m := Id) read config.logLength
    (challenges.extract 0 config.logBatchSize) index.val).run
  let confirm : Nat × Ghash → Option Unit :=
    fun (j, result) => if terminalArray[j]? = some result then some () else none
  have hBatch : batch.size = arity := by simp [batch, consumed, Array.size_extract_of_le hBudget]
  have hRemain : sourceWidth - arity = dim + invRate - next.level.val := by
    dsimp [sourceWidth]
    omega
  have hLevels := next.level_le
  have hBeforeLe : before.sum ≤ config.logLength := by omega
  have hArity : batch.size ≤ sourceWidth := by dsimp [sourceWidth]; omega
  change (init : Option _).bind (fun start =>
    (reduceOneClaim gaoMateerTwiddle read challenges config.foldArities 1
      config.logBatchSize config.logLength start).bind confirm) = none
  simp only [hSchedule, reduceOneClaim_append, Option.bind_assoc]
  cases hInit : (init : Option (Nat × Ghash)) with
  | none => rfl
  | some start =>
    simp only [Option.bind_some]
    let walk := reduceOneClaim gaoMateerTwiddle read challenges before 1 config.logBatchSize
      config.logLength start
    change walk.bind _ = none
    cases hWalk : walk with
    | none => rfl
    | some middle =>
      simp only [Option.bind_some]
      have hStart := initialClaimM_index_of_run_eq_some read config.logLength
        (challenges.extract 0 config.logBatchSize) index.val start hInit
      have hMiddle := reduceOneClaim_index_of_eq_some gaoMateerTwiddle read challenges before 1
        config.logBatchSize config.logLength start middle (by omega) hWalk
      rw [hStart] at hMiddle
      have hDiv : middle.1 / 2 ^ batch.size = q.val := by
        rw [hMiddle, hBatch, Nat.div_div_eq_div_mul, ← pow_add, ← hLevel]
        rfl
      have hBound : middle.1 < sourceArray.size := by
        rw [hSourceSize, hMiddle, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
          Nat.sub_add_cancel hBeforeLe, hLog]
        exact index.isLt
      let step : Option (Nat × Ghash) := (reduceClaimM (m := Id) gaoMateerTwiddle read
        (1 + before.length) sourceWidth batch middle).run
      rw [reduceOneClaim]
      change (step.bind (fun exit => reduceOneClaim gaoMateerTwiddle read challenges after
        (1 + before.length + 1) (consumed + arity) (sourceWidth - arity) exit)).bind confirm = none
      cases hStep : step with
      | none => rfl
      | some exit =>
        simp only [Option.bind_some]
        have hLocal := reduce_claimM_eq_if_of_word (m := Id) gaoMateerTwiddle read
          (1 + before.length) sourceWidth middle.1 sourceArray batch middle.2 hArity
          hSourceSize hBound hRead
        have hUnwrap := congrArg OptionT.run hLocal
        change (step : Option (Nat × Ghash)) = _ at hUnwrap
        rw [hStep] at hUnwrap
        by_cases hValue : middle.2 = sourceArray[middle.1]
        · have hPair : exit = (q.val, (foldWord gaoMateerTwiddle sourceWidth sourceArray batch).getD
              q.val 0) := by
            rw [ite_eq_left hValue] at hUnwrap
            change some exit = some (middle.1 / 2 ^ batch.size, _) at hUnwrap
            simpa only [hDiv] using Option.some.inj hUnwrap
          rw [hPair, hRemain]
          exact hSuffix.terminal_check_eq_none hDomain terminalArray hTerminalSize hTerminalIndexed
            hTerminalExact q _ hDifferent
        · rw [ite_eq_right hValue] at hUnwrap
          cases hUnwrap

end Binius.Binius64.AdditiveFri
