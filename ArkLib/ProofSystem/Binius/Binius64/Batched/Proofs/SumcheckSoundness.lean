/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Batched.Spec
public import ArkLib.Data.MvPolynomial.Hypercube
import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.Correctness

/-!
# The terminal product check of a Binius64 batched opening

The verifier derives its starting claim from the original claim and, when present, the
mask claim and challenge. If the FRI query test returns the witness's evaluation, the
opening can accept only when the last sumcheck claim equals the product of that
evaluation and the public multiplier's evaluation.

## Main statements

* `verifyQueriesM_run_eq_some_iff`
* `verifyQueriesM_roundTarget_eq_residual_of_accept`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Batched

open AdditiveFri.Batch (Config)
open MvPolynomial
open RingSwitching.Packing.ProductSumcheck.Computable (evalTable evalTable_eq)

variable {F : Type} [CommRing F] [DecidableEq F]

private theorem verifyWithFri_run_eq_bind (config : Config)
    (claim : F) (evaluate : Array F → Array F → F) (gamma maskClaim : Option F)
    (rounds : Array (CompressedSumcheck.RoundMessage F)) (challenges : Array F)
    (verifyFri : Array F → OptionT Id F) (hProfile : hasOpeningProfile config = true)
    (hChallenges : challengesMatch config gamma challenges = true) :
    (verifyWithFri (m := Id) config claim evaluate gamma maskClaim rounds challenges
      verifyFri).run =
      (openingTarget claim gamma maskClaim).bind fun target =>
        (Opening.roundTarget target rounds challenges).bind fun running =>
          ((verifyFri (gamma.toArray ++ challenges)).run : Option F).bind fun value =>
            Opening.checkFinal running (evaluate
              (challenges.extract config.logOracleCount challenges.size)
              (challenges.extract 0 config.logOracleCount)) value := by
  have runBind {α β : Type} (x : OptionT Id α) (f : α → OptionT Id β) :
      (x >>= f).run = (x.run : Option α).bind (fun a => (f a).run) := by
    cases x <;> rfl
  simp only [verifyWithFri, Opening.verifyWithFri, hProfile, hChallenges, Bool.not_true,
    Bool.or_self, Bool.false_eq_true, ite_false, runBind, OptionT.run_mk]
  rfl

/-- The batched verifier accepts only if FRI returns the accepted evaluation and that
evaluation times the public multiplier matches the running claim. -/
theorem verifyQueriesM_run_eq_some_iff (config : Config) (twiddle : ℕ → ℕ → F)
    (claim : F) (evaluate : Array F → Array F → F)
    (readInput readFolded : ℕ → ℕ → Option F) (readTerminal : Option (Array F))
    (gamma maskClaim : Option F) (rounds : Array (CompressedSumcheck.RoundMessage F))
    (challenges : Array F) (queries : Array ℕ) (answer : F)
    (hProfile : hasOpeningProfile config = true)
    (hChallenges : challengesMatch config gamma challenges = true) :
    (verifyQueriesM (m := Id) config twiddle claim evaluate readInput readFolded readTerminal
      gamma maskClaim rounds challenges queries).run = some answer ↔
      ∃ target, openingTarget claim gamma maskClaim = some target ∧
        ∃ running, Opening.roundTarget target rounds challenges = some running ∧
          (AdditiveFri.Batch.verifyQueriesM (m :=
            Id) config twiddle readInput readFolded readTerminal
            (gamma.toArray ++ challenges) queries).run = some answer ∧
          answer * evaluate (challenges.extract config.logOracleCount challenges.size)
            (challenges.extract 0 config.logOracleCount) = running := by
  unfold verifyQueriesM
  rw [verifyWithFri_run_eq_bind config claim evaluate gamma maskClaim rounds challenges
    (fun cs => AdditiveFri.Batch.verifyQueriesM (m := Id) config twiddle readInput readFolded
      readTerminal cs queries) hProfile hChallenges]
  change (openingTarget claim gamma maskClaim).bind
    (fun target => (Opening.roundTarget target rounds challenges).bind fun running =>
      ((AdditiveFri.Batch.verifyQueriesM (m := Id) config twiddle readInput readFolded readTerminal
        (gamma.toArray ++ challenges) queries).run : Option F).bind fun value =>
        Opening.checkFinal running
          (evaluate (challenges.extract config.logOracleCount challenges.size)
            (challenges.extract 0 config.logOracleCount)) value) = some answer ↔ _
  simp only [Option.bind_eq_some_iff, Opening.checkFinal_eq_some_iff]
  constructor
  · rintro ⟨target, hTarget, running, hRunning, value, hFri, hProduct, rfl⟩
    exact ⟨target, hTarget, running, hRunning, hFri, hProduct⟩
  · rintro ⟨target, hTarget, running, hRunning, hFri, hProduct⟩
    exact ⟨target, hTarget, running, hRunning, answer, hFri, hProduct, rfl⟩

/-- If FRI returns the prepared witness's evaluation, acceptance forces the last
sumcheck claim to equal the full product residual. The effective initial claim is
the one computed using the same optional mask challenge and claim as the verifier. -/
theorem verifyQueriesM_roundTarget_eq_residual_of_accept (config : Config)
    (twiddle : ℕ → ℕ → F) (oracles : Array (RoundOracle F)) (claim : F)
    (readInput readFolded : ℕ → ℕ → Option F) (readTerminal : Option (Array F))
    (gamma maskClaim : Option F) (rounds : Array (CompressedSumcheck.RoundMessage F))
    (challenges : Array F) (queries : Array ℕ) (answer : F)
    (hProfile : hasOpeningProfile config = true) (hShape : inputsMatch config oracles = true)
    (hChallenges : challengesMatch config gamma challenges = true)
    (hFri : (AdditiveFri.Batch.verifyQueriesM (m :=
      Id) config twiddle readInput readFolded readTerminal
      (gamma.toArray ++ challenges) queries).run =
        some (evalTable (witnessTable config oracles gamma) (fun i => challenges[i.val]?.getD 0)))
    (hAccept : (verifyQueriesM (m := Id) config twiddle claim
      (evaluateMultiplier config (oracles.map (·.transparent))) readInput readFolded readTerminal
      gamma maskClaim rounds challenges queries).run = some answer) :
    let n := sumcheckChallengeCount config
    let a := multiplierTable config (oracles.map (·.transparent))
    let p := witnessTable config oracles gamma
    let r : Fin n → F := fun i => challenges[i.val]?.getD 0
    ∃ target, openingTarget claim gamma maskClaim = some target ∧
      Opening.roundTarget target rounds challenges =
        some (hypercubeSum n (MLE a * MLE p) n r) := by
  intro n a p r
  rw [verifyQueriesM_run_eq_some_iff config twiddle claim
    (evaluateMultiplier config (oracles.map (·.transparent))) readInput readFolded readTerminal
    gamma maskClaim rounds challenges queries answer hProfile hChallenges] at hAccept
  obtain ⟨target, hTarget, running, hRunning, hResult, hProduct⟩ := hAccept
  have hSize : challenges.size = sumcheckChallengeCount config :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp hChallenges).2
  have hValue : answer = evalTable p r := Option.some.inj (hResult.symm.trans hFri)
  rw [hValue, evaluateMultiplier_on_challenges_eq_evalTable config oracles challenges
    hShape hSize] at hProduct
  refine ⟨target, hTarget, hRunning.trans ?_⟩
  apply congrArg some
  rw [hypercubeSum_last, eval_mul, ← evalTable_eq, ← evalTable_eq, ← hProduct]
  exact mul_comm _ _

end Binius.Binius64.Batched
