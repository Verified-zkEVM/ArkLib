/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Fri.Batch
import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Fri.FirstClaims
import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri.Correctness

/-!
# Consistency of batched Binius64 FRI

On the words computed by the prover, the verifier's initial claims match the
first folded word at the queried positions. The shared FRI folds preserve this
agreement, leaving only the terminal repetition check.

## Main statements

* `exists_prove`
* `firstWord_of_prove`
* `verify_eq_terminal_repetition_of_prove`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.AdditiveFri.Batch

variable {F : Type} [CommRing F]

/-- With matching input words and challenge count, the prover constructs a fold trace. -/
theorem exists_prove (config : Config) (twiddle : Nat → Nat → F)
    (inputs : Array (Array F)) (challenges : Array F) (hConfig : config.isValid = true)
    (hInputs : inputSizesMatch config inputs = true)
    (hChallenges : challenges.size = config.toFri.challengeCount) :
    ∃ folded, prove config twiddle inputs challenges = some folded := by
  have hFirstSize : (challenges.extract 0 config.firstChallengeCount).size =
      config.firstChallengeCount := by
    simp [Array.size_extract, hChallenges, AdditiveFri.Config.challengeCount, Config.toFri]
  simp [prove, hChallenges, firstWord_eq_map_pointwiseClaim config inputs _ hConfig hInputs
    hFirstSize]

variable [DecidableEq F]

omit [DecidableEq F] in
/-- A successful prover run has exactly the scheduled folds of the combined first word. -/
theorem firstWord_of_prove (config : Config) (twiddle : Nat → Nat → F)
    (inputs : Array (Array F)) (challenges : Array F) (folded : Array (Array F))
    (hProve : prove config twiddle inputs challenges = some folded) :
    challenges.size = config.toFri.challengeCount ∧
    ∃ first, firstWord config inputs (challenges.extract 0 config.firstChallengeCount) =
      some first ∧ folded = (foldTrace twiddle challenges config.foldArities
        config.firstChallengeCount config.toFri.logLength first).toArray := by
  by_cases hCount : challenges.size = config.toFri.challengeCount
  · cases hFirst : firstWord config inputs (challenges.extract 0 config.firstChallengeCount) with
    | none => simp [prove, hCount, hFirst] at hProve
    | some first =>
      refine ⟨hCount, first, rfl, Option.some.inj (hProve.symm.trans ?_)⟩
      simp [prove, hCount, hFirst]
  · simp [prove, hCount] at hProve

private theorem verify_eq_terminal_repetition_of_first_claims (config : Config)
    (twiddle : Nat → Nat → F) (inputs : Array (Array F)) (challenges : Array F)
    (queries : Array Nat) (folded : Array (Array F)) (first : Array F) (claims : Array (Nat × F))
    (hConfig : config.isValid) (hInput : inputSizesMatch config inputs)
    (hChallenges : challenges.size = config.toFri.challengeCount)
    (hQueryCount : queries.size = config.queryCount)
    (hSize : first.size = 2 ^ config.toFri.logLength)
    (hInitial : (firstClaimsM (m := Id) config
      (fun oracle index => inputs[oracle]?.bind (·[index]?))
      (challenges.extract 0 config.firstChallengeCount) queries).run = some claims)
    (hClaims : ∀ c ∈ claims, first[c.1]? = some c.2)
    (hTrace : folded = (foldTrace twiddle challenges config.foldArities
      config.firstChallengeCount config.toFri.logLength first).toArray) :
    verify config twiddle inputs challenges folded queries =
      folded.back?.bind fun terminal =>
        terminalRepetitionDecision config.toFri twiddle terminal challenges := by
  let fri := config.toFri
  have hFriConfig : fri.isValid = true := by
    have h := hConfig
    simp only [Config.isValid, Bool.and_eq_true] at h
    exact h.1.2
  have hArity : config.foldArities.sum ≤ config.logDimension := by
    have h := (Bool.and_eq_true_iff.mp hFriConfig).2
    simpa [fri, Config.toFri] using h
  have hArity' : config.foldArities.sum ≤ fri.logLength := by
    exact hArity.trans (Nat.le_add_right _ _)
  have hBudget : config.firstChallengeCount + config.foldArities.sum ≤ challenges.size := by
    rw [hChallenges, AdditiveFri.Config.challengeCount]
    exact Nat.add_le_add_left hArity _
  let words := foldTrace twiddle challenges config.foldArities config.firstChallengeCount
    fri.logLength first
  change folded = words.toArray at hTrace
  subst folded
  have hShape : config.toFri.foldedWordsMatch words.toArray = true := by
    change (words.toArray.map Array.size ==
      ((config.foldArities.scanl (· - ·) fri.logLength).map (2 ^ ·)).toArray) = true
    simp only [List.map_toArray]
    rw [foldTrace_map_size _ _ _ _ _ _ hBudget hSize]
    simp [fri]
  let readFolded : Nat → Nat → OptionT Id F := fun round index =>
    words.toArray[round]?.bind (·[index]?)
  have hRead : ∀ k word, words[k]? = some word →
      ∀ i, readFolded (0 + k) i = OptionT.mk (pure word[i]?) := by
    intro k word hk i
    simp [readFolded, hk]
    rfl
  obtain ⟨terminal, reduced, hLast, hTerminalSize, hReduced, hReducedClaims⟩ :=
    reduce_committed_queriesM_of_foldTrace (m := Id) twiddle readFolded challenges
      config.foldArities 0 config.firstChallengeCount fri.logLength first claims
      hBudget hArity' hSize hClaims hRead
  have hTerminal : words.toArray.back? = some terminal := by simpa using hLast
  let readInput : Nat → Nat → OptionT Id F := fun oracle index =>
    inputs[oracle]?.bind (·[index]?)
  have hInit : firstClaimsM (m := Id) config readInput
      (challenges.extract 0 config.firstChallengeCount) queries = pure claims := by
    exact hInitial
  have hCheck : verifyQueriesM (m := Id) config twiddle readInput readFolded (pure terminal)
      challenges queries = OptionT.mk (pure (terminalRepetitionDecision fri twiddle terminal
        challenges)) := by
    simp only [verifyQueriesM, hChallenges, hQueryCount, bne_self_eq_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte]
    rw [hInit, pure_bind, verifyFoldedQueriesM]
    change (reduceCommittedQueriesM config.foldArities twiddle readFolded challenges
      0 config.firstChallengeCount fri.logLength claims >>= fun next =>
        verifyTerminalM fri twiddle (pure terminal) challenges next) = _
    rw [hReduced, pure_bind]
    exact verify_terminalM_eq_checkRepetitionWord (m := Id) fri twiddle _ challenges
      terminal reduced rfl hTerminalSize hReducedClaims
  simp only [verify, hInput, hShape, hTerminal, Bool.not_true, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, Option.bind_some]
  change (verifyQueriesM (m := Id) config twiddle readInput readFolded (pure terminal)
    challenges queries).run = _
  rw [hCheck]
  rfl

/-- For every in-bounds query tuple of the prescribed length, the verifier on an honest
batch trace returns the result of the terminal repetition check. -/
theorem verify_eq_terminal_repetition_of_prove (config : Config)
    (twiddle : Nat → Nat → F) (inputs : Array (Array F)) (challenges : Array F)
    (queries : Array Nat) (folded : Array (Array F))
    (hQueryCount : queries.size = config.queryCount)
    (hQueries : ∀ q ∈ queries, q < 2 ^ config.toFri.logLength)
    (hProve : prove config twiddle inputs challenges = some folded) :
    verify config twiddle inputs challenges folded queries =
      folded.back?.bind fun terminal =>
        terminalRepetitionDecision config.toFri twiddle terminal challenges := by
  obtain ⟨hCount, first, hFirst, hTrace⟩ := firstWord_of_prove config twiddle inputs
    challenges folded hProve
  obtain ⟨hInputs, hConfig, _⟩ := firstWord_conditions config inputs _ first hFirst
  obtain ⟨claims, hClaims, hSize, hMatches⟩ := first_claimsM_of_firstWord config inputs
    _ queries first hFirst hQueries
  exact verify_eq_terminal_repetition_of_first_claims config twiddle inputs challenges
    queries folded first claims hConfig hInputs hCount hQueryCount hSize hClaims hMatches hTrace

end Binius.Binius64.AdditiveFri.Batch
