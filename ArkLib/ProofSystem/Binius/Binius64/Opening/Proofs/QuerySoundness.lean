/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Opening.Proofs.FriTrace
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Proofs.SumcheckState
public import ArkLib.ProofSystem.Binius.Binius64.Opening.ArraySoundness

/-!
# The last query challenge of the opening

Once the committed terminal word determines the witness evaluation, a false residual
sumcheck claim cannot be accepted by any query tuple. The verifier reads the terminal
word from the transcript before comparing its value with the running claim.

## Main statements

* `SuffixPrefix.Reachable.verify_eq_none_of_bad_sumcheck`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Opening

open RingSwitching.Packing.ProductSumcheck.Computable (evalTable)

/-- If the actual terminal decision returns the witness evaluation but the final
sumcheck state is false for that witness, every query tuple rejects. -/
theorem SuffixPrefix.Reachable.verify_eq_none_of_bad_sumcheck {F : Type}
    [CommRing F] [DecidableEq F] [BEq F] [LawfulBEq F] {config : AdditiveFri.Config}
    {p : SuffixPrefix F} (hp : Reachable F config [] p) (twiddle : ℕ → ℕ → F)
    (hConfig : config.isValid = true) (input : Word F config.logInputLength)
    (stmt : Opening.Statement F config.challengeCount) (witness : SuffixWitness F config)
    {terminal : Array F} (hTerminal : p.wordArrays.back? = some terminal)
    (hEval : AdditiveFri.terminalRepetitionDecision config twiddle terminal p.challenges =
      some (evalTable witness (fun i => p.challenges.getD i.val 0)))
    (hBad : ¬ p.sumcheckState stmt witness) (qs : QueryTuple config) :
    p.verify twiddle stmt input qs = none := by
  obtain ⟨actual, hActual, hSize, hRead⟩ := hp.read_terminal hConfig input
  have hSame : actual = terminal := Option.some.inj (hActual.symm.trans hTerminal)
  subst actual
  have hCount : p.challenges.size = config.challengeCount := by simpa using hp.field_count
  have hRounds : p.rounds.size = p.challenges.size := by
    obtain ⟨pending, shape, hSize⟩ := hp.sumcheck_shape
    cases shape
    simpa using hSize
  unfold SuffixPrefix.verify
  apply Opening.verifyQueries_eq_none_of_final_check config twiddle stmt.target
    (fun cs => stmt.evaluateMultiplier fun i => cs[i.val]?.getD 0) (p.reader input)
    p.rounds terminal p.challenges _ hCount (by simp) hSize hRead
  intro running value hRunning hValue hProduct
  have hClaim : p.sumcheckClaim stmt.target = running := by
    simpa [Opening.roundTarget, hRounds, SuffixPrefix.sumcheckClaim] using hRunning
  rw [hEval] at hValue
  have hValueEq := Option.some.inj hValue
  apply hBad
  apply (hp.sumcheckState_query_iff stmt witness).2
  rw [hClaim, ← hProduct, ← hValueEq, mul_comm]
  simp only [Array.getD_eq_getD_getElem?]

end Binius.Binius64.Opening
