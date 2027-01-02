/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri

/-!
# Consistency of Binius64 FRI oracle reads

The verifier computes the same symbol from an opened block as the prover computes
for the corresponding point of the folded word.

## Main statements

* `List.mapM_eq_pure_map_of_mem`
* `Array.mapM_eq_pure_map_of_mem`
* `read_blockM_eq_extract`
* `initial_claimM_eq_foldInterleaved`
* `reduce_claimM_eq_if_of_word`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.AdditiveFri

variable {F : Type} [CommRing F]
variable {m : Type → Type*} [Monad m] [LawfulMonad m]

/-- Evaluate `List.mapM` as `pure (xs.map g)` when every element step returns `pure (g x)`. -/
theorem List.mapM_eq_pure_map_of_mem {n : Type → Type*} [Monad n] [LawfulMonad n]
    {α β : Type} (xs : List α) (f : α → n β) (g : α → β)
    (h : ∀ x ∈ xs, f x = pure (g x)) : xs.mapM f = pure (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, h x (by simp)]
    simp [ih (fun a ha => h a (by simp [ha]))]

/-- Evaluate `Array.mapM` as `pure (xs.map g)` when every element step returns `pure (g x)`. -/
theorem Array.mapM_eq_pure_map_of_mem {n : Type → Type*} [Monad n] [LawfulMonad n]
    {α β : Type} (xs : Array α) (f : α → n β) (g : α → β)
    (h : ∀ x ∈ xs, f x = pure (g x)) : xs.mapM f = pure (xs.map g) := by
  rw [Array.mapM_eq_mapM_toList, List.mapM_eq_pure_map_of_mem _ _ _ (by simpa)]
  simp [← List.map_toArray]

/-- Reading an in-bounds block from an oracle that answers with a fixed word yields
the same block as slicing that word. -/
theorem read_blockM_eq_extract (read : Nat → Nat → OptionT m F) (round start len : Nat)
    (word : Array F) (hEnd : start + len ≤ word.size)
    (hRead : ∀ i, read round i = OptionT.mk (pure word[i]?)) :
    readBlockM read round start len = pure (word.extract start (start + len)) := by
  let symbol := fun i : Nat => word[i]?.getD 0
  have hMap : (Array.range' start len).map symbol = word.extract start (start + len) := by
    apply Array.ext
    · simp [Array.size_extract_of_le hEnd]
    · intro i hi hi'
      have hIn : start + i < word.size := by
        simp only [Array.size_map, Array.size_range'] at hi
        omega
      simp only [Array.getElem_map, Array.getElem_range', Nat.one_mul, Array.getElem_extract]
      simp [symbol, getElem?_pos word (start + i) hIn]
  rw [readBlockM, Array.mapM_eq_pure_map_of_mem _ _ symbol, hMap]
  intro i hi
  rw [hRead]
  rw [Array.mem_iff_getElem] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  have hIn : start + j < word.size := by
    simp only [Array.size_range'] at hj
    omega
  simp [symbol, Array.getElem_range', getElem?_pos word (start + j) hIn]
  rfl

/-- The verifier's initial claim agrees with the honest lane-folded word. -/
theorem initial_claimM_eq_foldInterleaved (read : Nat → Nat → OptionT m F)
    (logLength index : Nat) (input batchChallenges : Array F)
    (hSize : input.size = 2 ^ logLength * 2 ^ batchChallenges.size) (hIndex : index < 2 ^ logLength)
    (hRead : ∀ i, read 0 i = OptionT.mk (pure input[i]?)) :
    initialClaimM read logLength batchChallenges index =
      pure (index, (foldInterleaved logLength input batchChallenges)[index]?.getD 0) := by
  let width := 2 ^ batchChallenges.size
  have hEnd : index * width + width ≤ input.size := by
    rw [hSize, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right width hIndex
  have hOut : index < (foldInterleaved logLength input batchChallenges).size := by
    simpa [foldInterleaved] using hIndex
  rw [initialClaimM]
  simp only [Nat.not_le.mpr hIndex, ↓reduceIte]
  rw [read_blockM_eq_extract read 0 (index * width) width input hEnd hRead]
  simp only [pure_bind, getElem?_pos (foldInterleaved logLength input batchChallenges) index hOut,
    Option.getD_some, getElem_foldInterleaved, Nat.succ_mul]
  rfl

variable [DecidableEq F]

/-- A fixed-word query step accepts exactly the word's symbol at the incoming index and
returns the folded value at the quotient index. -/
theorem reduce_claimM_eq_if_of_word (twiddle : Nat → Nat → F)
    (read : Nat → Nat → OptionT m F) (round logLength index : Nat)
    (word foldChallenges : Array F) (value : F)
    (hArity : foldChallenges.size ≤ logLength) (hSize : word.size = 2 ^ logLength)
    (hIndex : index < word.size) (hRead : ∀ i, read round i = OptionT.mk (pure word[i]?)) :
    reduceClaimM twiddle read round logLength foldChallenges (index, value) =
      if value = word[index] then
        let q := index / 2 ^ foldChallenges.size
        pure (q, (foldWord twiddle logLength word foldChallenges).getD q 0)
      else failure := by
  let width := 2 ^ foldChallenges.size
  let coset := index / width
  have hWidth : 0 < width := Nat.pow_pos (by decide)
  have hSize' : 2 ^ (logLength - foldChallenges.size) * width = word.size := by
    rw [hSize, ← Nat.pow_add, Nat.sub_add_cancel hArity]
  have hCoset : coset < 2 ^ (logLength - foldChallenges.size) :=
    (Nat.div_lt_iff_lt_mul hWidth).mpr (hSize' ▸ hIndex)
  have hEnd : coset * width + width ≤ word.size := by
    rw [← hSize', ← Nat.succ_mul]
    exact Nat.mul_le_mul_right width hCoset
  have hOffset : index % width < width := Nat.mod_lt _ hWidth
  have hRoute : coset * width + index % width = index := by
    simpa only [coset, Nat.mul_comm] using Nat.div_add_mod index width
  have hSymbol : (word.extract (coset * width) (coset * width + width))[index % width]? =
      some word[index] := by
    apply Array.getElem?_extract_of_lt (by omega) |>.trans
    simp [hRoute]
  have hOut : coset < (foldWord twiddle logLength word foldChallenges).size := by
    simpa using hCoset
  unfold reduceClaimM
  dsimp only
  rw [read_blockM_eq_extract read round (coset * width) width word hEnd hRead]
  dsimp only [coset, width] at hSymbol hOut ⊢
  rw [pure_bind, hSymbol]
  have hPure : (OptionT.mk (pure (some word[index])) : OptionT m F) = pure word[index] := rfl
  rw [hPure, pure_bind]
  by_cases hValue : value = word[index]
  · simp only [hValue, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Array.getD_eq_getD_getElem?, getElem?_pos (foldWord twiddle logLength word foldChallenges)
        (index / 2 ^ foldChallenges.size) hOut, Option.getD_some,
      getElem_foldWord, Nat.succ_mul]
  · have hNe : (word[index] != value) = true := by simpa using Ne.symm hValue
    simp only [hValue, hNe, ↓reduceIte, failure_bind]

/-- When the incoming claim matches the fixed word, the next claim is its folded
symbol at the quotient index. -/
theorem reduce_claimM_eq_foldWord (twiddle : Nat → Nat → F)
    (read : Nat → Nat → OptionT m F) (round logLength index : Nat)
    (word foldChallenges : Array F)
    (hArity : foldChallenges.size ≤ logLength) (hSize : word.size = 2 ^ logLength)
    (hIndex : index < word.size) (hRead : ∀ i, read round i = OptionT.mk (pure word[i]?)) :
    reduceClaimM twiddle read round logLength foldChallenges
        (index, word[index]) =
      let coset := index / 2 ^ foldChallenges.size
      pure (coset, (foldWord twiddle logLength word foldChallenges)[coset]?.getD 0) := by
  simpa [Array.getD_eq_getD_getElem?] using
    reduce_claimM_eq_if_of_word twiddle read round logLength index word foldChallenges
      word[index] hArity hSize hIndex hRead

/-- Reducing claims against the words generated by the prover never causes a consistency
failure. The resulting claims point to symbols of the last generated word. -/
theorem reduce_committed_queriesM_of_foldTrace (twiddle : Nat → Nat → F)
    (read : Nat → Nat → OptionT m F) (challenges : Array F) (arities : List Nat)
    (round consumed logLength : Nat) (word : Array F) (claims : Array (Nat × F))
    (hBudget : consumed + arities.sum ≤ challenges.size) (hArity : arities.sum ≤ logLength)
    (hSize : word.size = 2 ^ logLength)
    (hClaims : ∀ claim ∈ claims, word[claim.1]? = some claim.2)
    (hRead : ∀ k next,
      (foldTrace twiddle challenges arities consumed logLength word)[k]? = some next →
        ∀ i, read (round + k) i = OptionT.mk (pure next[i]?)) :
    ∃ last reduced,
      (foldTrace twiddle challenges arities consumed logLength word).getLast? = some last ∧
      last.size = 2 ^ (logLength - arities.sum) ∧
      reduceCommittedQueriesM arities twiddle read challenges round consumed logLength claims =
        pure reduced ∧ ∀ claim ∈ reduced, last[claim.1]? = some claim.2 := by
  induction arities generalizing round consumed logLength word claims with
  | nil => exact ⟨word, claims, rfl, by simpa using hSize, rfl, hClaims⟩
  | cons arity arities ih =>
    let foldChallenges := challenges.extract consumed (consumed + arity)
    let next := foldWord twiddle logLength word foldChallenges
    let quotient := fun claim : Nat × F => claim.1 / 2 ^ arity
    let nextClaim := fun claim : Nat × F => (quotient claim, next[quotient claim]?.getD 0)
    have hFoldChallenges : foldChallenges.size = arity := by
      have hEnd : consumed + arity ≤ challenges.size := by
        simp only [List.sum_cons] at hBudget
        omega
      simp [foldChallenges, Array.size_extract_of_le hEnd]
    have hArity' : arity ≤ logLength := by
      simp only [List.sum_cons] at hArity
      omega
    have hReadWord : ∀ i, read round i = OptionT.mk (pure word[i]?) := by
      simpa only [Nat.add_zero] using hRead 0 word (by simp [foldTrace])
    have hNextBound (claim : Nat × F) (hClaim : claim ∈ claims) :
        quotient claim < next.size := by
      obtain ⟨hBound, _⟩ := getElem?_eq_some_iff.mp (hClaims claim hClaim)
      have hLi : claim.1 < 2 ^ logLength := hSize ▸ hBound
      have hPow : 2 ^ (logLength - arity) * 2 ^ arity = (2 : Nat) ^ logLength := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hArity']
      simp only [quotient, next, size_foldWord, hFoldChallenges]
      exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (hPow ▸ hLi)
    have hMap : claims.mapM (reduceClaimM twiddle read round logLength foldChallenges) =
        pure (claims.map nextClaim) := by
      apply Array.mapM_eq_pure_map_of_mem
      intro claim hClaim
      obtain ⟨hBound, hVal⟩ := getElem?_eq_some_iff.mp (hClaims claim hClaim)
      rcases claim with ⟨index, value⟩
      simp only at hBound hVal
      rw [← hVal, reduce_claimM_eq_foldWord twiddle read round logLength index word
        foldChallenges (hFoldChallenges ▸ hArity') hSize hBound hReadWord]
      simp [nextClaim, quotient, next, hFoldChallenges]
    have hNextClaims : ∀ claim ∈ claims.map nextClaim, next[claim.1]? = some claim.2 := by
      intro claim hClaim
      obtain ⟨previous, hPrev, rfl⟩ := Array.mem_map.mp hClaim
      simp [nextClaim, getElem?_pos next (quotient previous) (hNextBound previous hPrev)]
    have hNextRead : ∀ k nextWord,
        (foldTrace twiddle challenges arities (consumed + arity) (logLength - arity) next)[k]? =
          some nextWord → ∀ i, read (round + 1 + k) i = OptionT.mk (pure nextWord[i]?) := by
      intro k nextWord hWord i
      have hIndex : round + 1 + k = round + (k + 1) := by omega
      rw [hIndex]
      apply hRead (k + 1) nextWord
      simpa only [foldTrace, List.getElem?_cons_succ] using hWord
    have hRestBudget : consumed + arity + arities.sum ≤ challenges.size := by
      simpa only [List.sum_cons, Nat.add_assoc] using hBudget
    have hRestArity : arities.sum ≤ logLength - arity := by
      simp only [List.sum_cons] at hArity
      omega
    have hNextSize : next.size = 2 ^ (logLength - arity) := by
      simp [next, hFoldChallenges]
    obtain ⟨last, reduced, hLast, hLastSize, hReduced, hReducedClaims⟩ := ih
      (round + 1) (consumed + arity) (logLength - arity) next (claims.map nextClaim)
      hRestBudget hRestArity hNextSize hNextClaims hNextRead
    refine ⟨last, reduced, ?_, ?_, ?_, hReducedClaims⟩
    · change (word :: foldTrace twiddle challenges arities (consumed + arity)
        (logLength - arity) next).getLast? = some last
      rw [List.getLast?_cons, hLast]
      rfl
    · simpa only [List.sum_cons, Nat.sub_sub] using hLastSize
    · simp only [reduceCommittedQueriesM]
      rw [hMap, pure_bind, hReduced]

/-! ### Terminal verification agreement -/
/-- When each reduced claim agrees with the terminal word, the verifier returns the
result of checking the final folded word for repetition. -/
theorem verify_terminalM_eq_checkRepetitionWord (config : Config) (twiddle : Nat → Nat → F)
    (readTerminal : OptionT m (Array F)) (challenges terminal : Array F)
    (claims : Array (Nat × F)) (hRead : readTerminal = pure terminal)
    (hSize : terminal.size = 2 ^ config.logTerminalLength)
    (hClaims : ∀ claim ∈ claims, terminal[claim.1]? = some claim.2) :
    verifyTerminalM config twiddle readTerminal challenges claims =
      let consumed := config.logBatchSize + config.foldArities.sum
      OptionT.mk (pure (checkRepetitionWord (foldWord twiddle config.logTerminalLength terminal
        (challenges.extract consumed challenges.size)))) := by
  have hAll : claims.all (fun (i, value) => terminal[i]? == some value) := by
    rw [Array.all_eq_true_iff_forall_mem]
    intro claim hClaim
    rcases claim with ⟨index, value⟩
    simp [hClaims ⟨index, value⟩ hClaim]
  simp only [verifyTerminalM, terminalRepetitionDecision, hRead, pure_bind, hSize,
    bne_self_eq_false, hAll, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

/-- For honest prover words and in-bounds queries, every consistency check succeeds.
The only remaining decision is whether folding the terminal word gives a repetition word. -/
theorem verifyQueriesM_eq_checkRepetitionWord_of_honestTrace (config : Config)
    (twiddle : Nat → Nat → F) (read : Nat → Nat → OptionT m F)
    (input challenges : Array F) (queries : Array Nat)
    (hConfig : config.isValid) (hInput : input.size = 2 ^ config.logInputLength)
    (hChallenges : challenges.size = config.challengeCount)
    (hQueryCount : queries.size = config.queryCount)
    (hQueries : ∀ q ∈ queries, q < 2 ^ config.logLength)
    (hReadInput : ∀ i, read 0 i = OptionT.mk (pure input[i]?))
    (hRead : ∀ k word, (honestTrace config twiddle input challenges)[k]? = some word →
      ∀ i, read (1 + k) i = OptionT.mk (pure word[i]?)) :
    ∃ terminal,
      (honestTrace config twiddle input challenges).getLast? = some terminal ∧
      verifyQueriesM config twiddle read (pure terminal) challenges queries =
        let consumed := config.logBatchSize + config.foldArities.sum
        OptionT.mk (pure (checkRepetitionWord (foldWord twiddle config.logTerminalLength terminal
          (challenges.extract consumed challenges.size)))) := by
  let batch := challenges.extract 0 config.logBatchSize
  let first := foldInterleaved config.logLength input batch
  let claim := fun q : Nat => (q, first[q]?.getD 0)
  have hArity : config.foldArities.sum ≤ config.logDimension := by
    have h := (Bool.and_eq_true_iff.mp hConfig).2
    simpa using h
  have hArity' : config.foldArities.sum ≤ config.logLength := by
    exact hArity.trans (Nat.le_add_right _ _)
  have hBudget : config.logBatchSize + config.foldArities.sum ≤ challenges.size := by
    rw [hChallenges, Config.challengeCount]
    exact Nat.add_le_add_left hArity _
  have hBatch : batch.size = config.logBatchSize := by
    have hLe : config.logBatchSize ≤ challenges.size := by
      rw [hChallenges, Config.challengeCount]
      exact Nat.le_add_right _ _
    simp [batch, Array.size_extract_of_le hLe]
  have hInput' : input.size = 2 ^ config.logLength * 2 ^ batch.size := by
    rw [hInput, Config.logInputLength, Nat.pow_add, hBatch]
  have hStart : queries.mapM (initialClaimM read config.logLength batch) =
      pure (queries.map claim) := by
    apply Array.mapM_eq_pure_map_of_mem
    intro q hq
    exact initial_claimM_eq_foldInterleaved read config.logLength q input batch hInput'
      (hQueries q hq) hReadInput
  have hFirstSize : first.size = 2 ^ config.logLength := by simp [first, foldInterleaved]
  have hFirstClaims : ∀ c ∈ queries.map claim, first[c.1]? = some c.2 := by
    intro c hc
    obtain ⟨q, hq, rfl⟩ := Array.mem_map.mp hc
    have hBound : q < first.size := hFirstSize.symm ▸ hQueries q hq
    simp [claim, getElem?_pos first q hBound]
  obtain ⟨terminal, reduced, hLast, hSize, hReduced, hReducedClaims⟩ :=
    reduce_committed_queriesM_of_foldTrace twiddle read challenges config.foldArities
      1 config.logBatchSize config.logLength first (queries.map claim) hBudget hArity'
      hFirstSize hFirstClaims hRead
  refine ⟨terminal, hLast, ?_⟩
  simp only [verifyQueriesM, hConfig, Bool.not_true, hChallenges, hQueryCount, bne_self_eq_false,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  change (queries.mapM (initialClaimM read config.logLength batch) >>= _) = _
  rw [hStart, pure_bind, verifyFoldedQueriesM, hReduced, pure_bind]
  simpa only [hChallenges] using
    verify_terminalM_eq_checkRepetitionWord (m := m) config twiddle (pure terminal)
      challenges terminal reduced rfl hSize hReducedClaims

omit [DecidableEq F] in
/-- The prover emits the generated trace for a valid configuration and correctly sized inputs. -/
theorem prove_eq_honestTrace (config : Config) (twiddle : Nat → Nat → F)
    (input challenges : Array F) (hConfig : config.isValid)
    (hInput : input.size = 2 ^ config.logInputLength)
    (hChallenges : challenges.size = config.challengeCount) :
    prove config twiddle input challenges =
      some (honestTrace config twiddle input challenges).toArray := by
  simp [prove, hConfig, hInput, hChallenges]

omit [DecidableEq F] in
/-- Each successive word has the length prescribed by the remaining domain. -/
theorem foldTrace_map_size (twiddle : Nat → Nat → F) (challenges : Array F)
    (arities : List Nat) (consumed logLength : Nat) (word : Array F)
    (hBudget : consumed + arities.sum ≤ challenges.size) (hWord : word.size = 2 ^ logLength) :
    (foldTrace twiddle challenges arities consumed logLength word).map Array.size =
      (arities.scanl (· - ·) logLength).map (2 ^ ·) := by
  induction arities generalizing consumed logLength word with
  | nil => simp [foldTrace, hWord]
  | cons arity arities ih =>
    have hNextBudget : consumed + arity + arities.sum ≤ challenges.size := by
      simpa [Nat.add_assoc] using hBudget
    have hSlice : (challenges.extract consumed (consumed + arity)).size = arity := by
      rw [Array.size_extract_of_le (show consumed + arity ≤ challenges.size by omega)]
      omega
    rw [foldTrace, List.scanl_cons, List.map_cons, List.map_cons, hWord,
      ih _ _ _ hNextBudget (by rw [size_foldWord, hSlice])]

omit [DecidableEq F] in
/-- The explicit verifier's shape check accepts all words generated by the honest trace. -/
theorem foldedWordsMatch_honestTrace (config : Config) (twiddle : Nat → Nat → F)
    (input challenges : Array F) (hConfig : config.isValid)
    (hChallenges : challenges.size = config.challengeCount) :
    config.foldedWordsMatch (honestTrace config twiddle input challenges).toArray = true := by
  have hBudget : config.logBatchSize + config.foldArities.sum ≤ challenges.size := by
    have hArity := (Bool.and_eq_true_iff.mp hConfig).2
    simp only [decide_eq_true_eq] at hArity
    simp [hChallenges, Config.challengeCount, hArity]
  simp only [Config.foldedWordsMatch, honestTrace, Config.foldedLogLengths, List.map_toArray]
  rw [foldTrace_map_size _ _ _ _ _ _ hBudget (by simp [foldInterleaved])]
  simp

/-- On the trace computed by `prove`, the ideal-oracle verifier checks only the final
repetition condition: all point-query checks agree for every in-bounds query list. -/
theorem verifyQueries_eq_checkRepetitionWord_of_prove (config : Config)
    (twiddle : Nat → Nat → F) (input challenges : Array F) (queries : Array Nat)
    (hConfig : config.isValid) (hInput : input.size = 2 ^ config.logInputLength)
    (hChallenges : challenges.size = config.challengeCount)
    (hQueryCount : queries.size = config.queryCount)
    (hQueries : ∀ q ∈ queries, q < 2 ^ config.logLength) :
    ∃ oracles terminal,
      prove config twiddle input challenges = some oracles ∧ oracles.back? = some terminal ∧
      let read := fun round index =>
        match round with
        | 0 => input[index]?
        | r + 1 => oracles[r]?.bind fun word => word[index]?
      verifyQueries config twiddle read terminal challenges queries =
        let consumed := config.logBatchSize + config.foldArities.sum
        checkRepetitionWord (foldWord twiddle config.logTerminalLength terminal
          (challenges.extract consumed challenges.size)) := by
  let oracles := (honestTrace config twiddle input challenges).toArray
  let read : Nat → Nat → Option F := fun round index =>
    match round with
    | 0 => input[index]?
    | r + 1 => oracles[r]?.bind fun word => word[index]?
  have hRead : ∀ k word,
      (honestTrace config twiddle input challenges)[k]? = some word →
      ∀ i, read (1 + k) i = word[i]? := by
    intro k word hk i
    rw [Nat.add_comm 1 k]
    simp [read, oracles, hk]
  obtain ⟨terminal, hLast, hVerify⟩ :=
    verifyQueriesM_eq_checkRepetitionWord_of_honestTrace (m := Id) config twiddle read
      input challenges queries hConfig hInput hChallenges hQueryCount hQueries (fun _ => rfl) hRead
  refine ⟨oracles, terminal, prove_eq_honestTrace _ _ _ _ hConfig hInput hChallenges, ?_, ?_⟩
  · simpa [oracles] using hLast
  · exact hVerify

/-- The explicit verifier accepts the honest trace exactly when folding its terminal word
gives a repetition word. The value returned is the repeated symbol. -/
theorem verify_eq_checkRepetitionWord_of_prove (config : Config) (twiddle : Nat → Nat → F)
    (input challenges : Array F) (queries : Array Nat) (oracles : Array (Array F))
    (hConfig : config.isValid) (hInput : input.size = 2 ^ config.logInputLength)
    (hChallenges : challenges.size = config.challengeCount)
    (hQueryCount : queries.size = config.queryCount)
    (hQueries : ∀ q ∈ queries, q < 2 ^ config.logLength)
    (hProve : prove config twiddle input challenges = some oracles) :
    verify config twiddle input challenges oracles queries =
      oracles.back?.bind fun terminal =>
        let consumed := config.logBatchSize + config.foldArities.sum
        checkRepetitionWord (foldWord twiddle config.logTerminalLength terminal
          (challenges.extract consumed challenges.size)) := by
  obtain ⟨trace, terminal, hTrace, hTerminal, hVerify⟩ :=
    verifyQueries_eq_checkRepetitionWord_of_prove config twiddle input challenges queries
      hConfig hInput hChallenges hQueryCount hQueries
  have hSame : trace = oracles := Option.some.inj (hTrace.symm.trans hProve)
  subst trace
  have hShape : config.foldedWordsMatch oracles = true := by
    rw [prove_eq_honestTrace _ _ _ _ hConfig hInput hChallenges] at hProve
    rw [← Option.some.inj hProve]
    exact foldedWordsMatch_honestTrace _ _ _ _ hConfig hChallenges
  have hReader : (fun (round i : Nat) =>
      if round = 0 then input[i]? else oracles[round - 1]?.bind (·[i]?)) =
      (fun (round i : Nat) =>
        match round with
        | 0 => input[i]?
        | r + 1 => oracles[r]?.bind (·[i]?)) := by
    funext round i
    cases round <;> rfl
  simpa [verify, hInput, hShape, hTerminal, hReader, Nat.succ_sub_one] using hVerify

end Binius.Binius64.AdditiveFri
