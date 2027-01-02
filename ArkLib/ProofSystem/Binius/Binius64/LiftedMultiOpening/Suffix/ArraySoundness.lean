/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Opening.Spec
public import ArkLib.ProofSystem.Binius.Binius64.CompressedSumcheck.Soundness
public import ArkLib.Data.Probability.Instances
import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Fri.QuerySoundness

/-!
# Compressed sumcheck steps of the Binius64 opening

The opening advances its sumcheck claim using one compressed message and one challenge
at a time. The degree-two collision bound applies to this executable update.

## Main statements

* `roundTarget_push`
* `prob_roundTarget_push_eq_residual_le`
* `verifyQueries_eq_some_iff`
* `prob_verifyQueries_le_fri`
* `verifyQueries_eq_none_of_final_check`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

section

namespace Binius.Binius64.LiftedMultiOpening.Suffix

open Binius.Binius64.Opening

open MvPolynomial Probability OracleSpec OracleComp
open RingSwitching.Packing.ProductSumcheck
open scoped ENNReal NNReal

variable {F : Type} [CommRing F]

/-- Appending a sent message and its challenge advances the executable running claim by
exactly that round's evaluation. -/
theorem roundTarget_push (target : F) (rounds : Array (CompressedSumcheck.RoundMessage F))
    (challenges : Array F) (msg : CompressedSumcheck.RoundMessage F) (challenge : F)
    (hSize : rounds.size = challenges.size) :
    roundTarget target (rounds.push msg) (challenges.push challenge) =
      (roundTarget target rounds challenges).map fun running => msg.evaluate running challenge := by
  simp only [roundTarget, Array.size_push, hSize, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, Array.toList_push]
  rw [List.zip_append (by simpa using hSize)]
  simp [CompressedSumcheck.finalClaim]

/-- A fixed prefix of the executable opening changes a false sumcheck state to a true
residual claim with probability at most `2 / |F|` when the original oracle fixes the
witness. The event uses the same `roundTarget` as the opening verifier. -/
theorem prob_roundTarget_push_eq_residual_le [BEq F] [LawfulBEq F]
    [NoZeroDivisors F] [Fintype F] [SampleableType F] {n : ℕ} (i : Fin n)
    (a : (Fin n → Fin 2) → F) (target : F) (rounds : Array (CompressedSumcheck.RoundMessage F))
    (challenges : Array F) (msg : CompressedSumcheck.RoundMessage F)
    (hRounds : rounds.size = i.val) (hChallenges : challenges.size = i.val)
    (compatible : ((Fin n → Fin 2) → F) → Prop)
    (unique : ∀ ⦃p q⦄, compatible p → compatible q → p = q) :
    let earlier : Fin i → F := fun j => challenges.getD j.val 0
    let claim := CompressedSumcheck.finalClaim target (rounds.toList.zip challenges.toList)
    Pr{let c ← $ᵗ F}[∃ p, compatible p ∧
      ¬ CompressedSumcheck.beforeChallenge i a p earlier msg claim ∧
      roundTarget target (rounds.push msg) (challenges.push c) =
        some (hypercubeSum n (MLE a * MLE p) (i + 1) (Fin.snoc earlier c))] ≤
        (((2 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) := by
  let earlier : Fin i → F := fun j => challenges.getD j.val 0
  let claim := CompressedSumcheck.finalClaim target (rounds.toList.zip challenges.toList)
  have hSize := hRounds.trans hChallenges.symm
  have hTarget : roundTarget target rounds challenges = some claim := by
    simp [roundTarget, hSize, claim]
  simp_rw [roundTarget_push target rounds challenges msg _ hSize, hTarget, Option.map_some,
    Option.some.injEq]
  exact CompressedSumcheck.prob_afterChallenge_of_not_beforeChallenge_le i a earlier msg claim
    compatible unique

end Binius.Binius64.LiftedMultiOpening.Suffix

end

/-! ### Query acceptance for the Binius64 opening

Fix the reader and the terminal word before sampling query indices. The opening runs the
FRI query test on those words and checks the returned value against the last sumcheck claim.
-/

section

namespace Binius.Binius64.LiftedMultiOpening.Suffix

open Binius.Binius64.Opening

open OracleComp OracleSpec Probability
open scoped ENNReal

variable {F : Type} [CommRing F] [DecidableEq F]

private theorem verifyQueries_eq_bind (config : AdditiveFri.Config) (twiddle : ℕ → ℕ → F)
    (target : F) (evaluateMultiplier : Array F → F) (read : ℕ → ℕ → Option F)
    (rounds : Array (CompressedSumcheck.RoundMessage F)) (terminal challenges : Array F)
    (queries : Array ℕ)
    (hReadTerminal : (AdditiveFri.readBlockM (m := Id) read (config.foldArities.length + 1) 0
      (2 ^ config.logTerminalLength)).run = some terminal) :
    verifyQueries config twiddle target evaluateMultiplier read rounds challenges queries =
      if config.isValid then (roundTarget target rounds challenges).bind fun running =>
        (AdditiveFri.verifyQueries config twiddle read terminal challenges queries).bind fun value
          =>
          checkFinal running (evaluateMultiplier challenges) value
      else none := by
  unfold verifyQueries verifyQueriesM
  by_cases hValid : config.isValid = true
  · simp only [hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show AdditiveFri.readBlockM (m := Id) read (config.foldArities.length + 1) 0
      (2 ^ config.logTerminalLength) = some terminal from hReadTerminal]
    unfold verifyWithFri
    cases roundTarget target rounds challenges
    · rfl
    · unfold AdditiveFri.verifyQueries
      cases AdditiveFri.verifyQueriesM (m :=
        Id) config twiddle read (some terminal) challenges queries <;>
        rfl
  · have hInvalid : config.isValid = false := Bool.eq_false_of_not_eq_true hValid
    simp only [hInvalid, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- Acceptance requires the FRI query test to return the same value, and the product of that
value and the multiplier evaluation to equal the last sumcheck claim. -/
theorem verifyQueries_eq_some_iff (config : AdditiveFri.Config) (twiddle : ℕ → ℕ → F)
    (target : F) (evaluateMultiplier : Array F → F) (read : ℕ → ℕ → Option F)
    (rounds : Array (CompressedSumcheck.RoundMessage F)) (terminal challenges : Array F)
    (queries : Array ℕ) (answer : F)
    (hReadTerminal : (AdditiveFri.readBlockM (m := Id) read (config.foldArities.length + 1) 0
      (2 ^ config.logTerminalLength)).run = some terminal) :
    verifyQueries config twiddle target evaluateMultiplier read rounds challenges queries =
      some answer ↔ config.isValid = true ∧ ∃ running,
        roundTarget target rounds challenges = some running ∧
        AdditiveFri.verifyQueries config twiddle read terminal challenges queries = some answer ∧
        answer * evaluateMultiplier challenges = running := by
  rw [verifyQueries_eq_bind config twiddle target evaluateMultiplier read rounds terminal
    challenges queries hReadTerminal]
  by_cases hValid : config.isValid = true
  · simp only [hValid, ↓reduceIte, true_and, Option.bind_eq_some_iff, checkFinal_eq_some_iff]
    constructor
    · rintro ⟨running, hRunning, value, hFri, hProduct, rfl⟩
      exact ⟨running, hRunning, hFri, hProduct⟩
    · rintro ⟨running, hRunning, hFri, hProduct⟩
      exact ⟨running, hRunning, answer, hFri, hProduct, rfl⟩
  · simp [hValid]

/-- With the reader and transcript fixed, the opening accepts with probability at most
that of the FRI query test on the same sampled indices. -/
theorem prob_verifyQueries_le_fri (config : AdditiveFri.Config) (twiddle : ℕ → ℕ → F)
    (target : F) (evaluateMultiplier : Array F → F) (read : ℕ → ℕ → Option F)
    (rounds : Array (CompressedSumcheck.RoundMessage F)) (terminal challenges : Array F)
    (hReadTerminal : (AdditiveFri.readBlockM (m := Id) read (config.foldArities.length + 1) 0
      (2 ^ config.logTerminalLength)).run = some terminal) :
    Pr{let qs ← $ᵗ (Fin config.queryCount → Fin (2 ^ config.logLength))}[
      (verifyQueries config twiddle target evaluateMultiplier read rounds challenges
        (Array.ofFn (fun i => (qs i).val))).isSome] ≤
    Pr{let qs ← $ᵗ (Fin config.queryCount → Fin (2 ^ config.logLength))}[
      (AdditiveFri.verifyQueries config twiddle read terminal challenges
        (Array.ofFn (fun i => (qs i).val))).isSome] := by
  apply prEvent_mono
  intro qs hAccept
  obtain ⟨answer, hAnswer⟩ := Option.isSome_iff_exists.mp hAccept
  obtain ⟨_, _, _, hFri, _⟩ := (verifyQueries_eq_some_iff config twiddle target
    evaluateMultiplier read rounds terminal challenges _ answer hReadTerminal).mp hAnswer
  exact Option.isSome_iff_exists.mpr ⟨answer, hFri⟩

/-- If the fixed terminal decision cannot yield a value satisfying the last sumcheck claim,
the opening rejects every query tuple. -/
theorem verifyQueries_eq_none_of_final_check (config : AdditiveFri.Config) (twiddle : ℕ → ℕ → F)
    (target : F) (evaluateMultiplier : Array F → F) (read : ℕ → ℕ → Option F)
    (rounds : Array (CompressedSumcheck.RoundMessage F)) (terminal challenges : Array F) (queries :
      Array ℕ)
    (hChallenges : challenges.size = config.challengeCount)
    (hQueries : queries.size = config.queryCount)
    (hTerminal : terminal.size = 2 ^ config.logTerminalLength)
    (hReadTerminal : (AdditiveFri.readBlockM (m := Id) read (config.foldArities.length + 1) 0
      (2 ^ config.logTerminalLength)).run = some terminal)
    (hReject : ∀ running value, roundTarget target rounds challenges = some running →
      AdditiveFri.terminalRepetitionDecision config twiddle terminal challenges = some value →
      value * evaluateMultiplier challenges ≠ running) :
    verifyQueries config twiddle target evaluateMultiplier read rounds challenges queries =
      none := by
  cases h : verifyQueries config twiddle target evaluateMultiplier read rounds challenges queries
  · rfl
  · rename_i answer
    obtain ⟨hConfig, running, hRunning, hFri, hProduct⟩ :=
      (verifyQueries_eq_some_iff config twiddle target evaluateMultiplier read rounds
        terminal challenges queries answer hReadTerminal).mp h
    rw [AdditiveFri.verifyQueries_eq_if_checkQueries config twiddle read terminal challenges queries
      hConfig hChallenges hQueries hTerminal] at hFri
    split at hFri
    · exact (hReject running answer hRunning hFri hProduct).elim
    · cases hFri

end Binius.Binius64.LiftedMultiOpening.Suffix

end
