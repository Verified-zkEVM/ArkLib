/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Opening.Spec
public import ArkLib.ProofSystem.Binius.Binius64.CompressedSumcheck.Correctness
public import ArkLib.ProofSystem.Binius.Binius64.Encoding.Trace
public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri.DecodedTrace
public import ArkLib.ProofSystem.RingSwitching.Packing.ProductSumcheck.Table

/-!
# Completeness of the product-sumcheck check

For honest compressed messages, the running claim equals the product of the two
multilinear evaluations. The combined verifier therefore accepts whenever FRI
returns the packed witness's evaluation. The FRI guarantee is a separate premise.

## Main statements

* `verifyWithFri_honestRounds`
* `verify_honestRounds`
* `terminal_repetition_eq_eval_of_compliant`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

section

namespace Binius.Binius64.Opening

open RingSwitching.Packing.ProductSumcheck

variable {F : Type} [CommRing F] [DecidableEq F] [BEq F] [LawfulBEq F]

/-- The honest compressed sumcheck accepts any successful FRI action that returns the
multilinear witness evaluation. -/
theorem verifyWithFri_honestRounds {n : Nat} (multiplier witness : (Fin n → Fin 2) → F)
    (challenges : Array F) (hSize : challenges.size = n)
    (evaluateMultiplier : Array F → F) (verifyFri : Unit → Option F)
    (hMultiplier : evaluateMultiplier challenges =
      Computable.evalTable multiplier (fun i => challenges[i.val]?.getD 0))
    (hFri : verifyFri () =
      some (Computable.evalTable witness (fun i => challenges[i.val]?.getD 0))) :
    (verifyWithFri (m := Id) (∑ y, multiplier y * witness y) evaluateMultiplier
      (CompressedSumcheck.honestRounds multiplier witness challenges)
      challenges verifyFri).run = some (Computable.evalTable witness
        (fun i => challenges[i.val]?.getD 0)) := by
  let point : Fin n → F := fun i => challenges[i.val]?.getD 0
  have hTarget :
      roundTarget (∑ y, multiplier y * witness y)
          (CompressedSumcheck.honestRounds multiplier witness challenges)
          challenges =
        some (Computable.evalTable multiplier point * Computable.evalTable witness point) := by
    simpa [roundTarget, CompressedSumcheck.honestRounds, hSize, point] using
      congrArg some (CompressedSumcheck.finalClaim_honest_array multiplier witness challenges hSize)
  unfold verifyWithFri
  rw [hTarget, hFri]
  change checkFinal _ _ _ = some (Computable.evalTable witness point)
  rw [checkFinal_eq_some_iff, hMultiplier]
  exact ⟨mul_comm _ _, rfl⟩

/-- The output of a correct FRI evaluation passes the terminal product check on the
honest compressed sumcheck transcript. -/
theorem verify_honestRounds {n : ℕ} (config : AdditiveFri.Config) (twiddle : Nat → Nat → F)
    (multiplier witness : (Fin n → Fin 2) → F) (input challenges : Array F)
    (folds : Array (Array F)) (queries : Array Nat) (hSize : challenges.size = n)
    (evaluateMultiplier : Array F → F)
    (hMultiplier : evaluateMultiplier challenges =
      Computable.evalTable multiplier (fun i => challenges[i.val]?.getD 0))
    (hFri : AdditiveFri.verify config twiddle input challenges folds queries =
      some (Computable.evalTable witness (fun i => challenges[i.val]?.getD 0))) :
    verify config twiddle (∑ y, multiplier y * witness y) evaluateMultiplier
      input challenges
      ⟨CompressedSumcheck.honestRounds multiplier witness challenges, folds⟩
      queries = some (Computable.evalTable witness (fun i => challenges[i.val]?.getD 0)) :=
  verifyWithFri_honestRounds multiplier witness challenges hSize evaluateMultiplier
    (fun () => AdditiveFri.verify config twiddle input challenges folds queries) hMultiplier hFri

end Binius.Binius64.Opening

end

/-! ### The FRI value of a compliant opening

If the first folded oracle decodes to the lane fold of the witness encoding, a compliant
trace with an exact terminal word gives the evaluation of that witness. This does not
require the prover's intermediate words to be exact codewords.
-/

section

namespace Binius.Binius64.Opening

open CompPoly AdditiveNTT BinaryBasefold AdditiveFri
open RingSwitching.Packing.ProductSumcheck.Computable (evalTable evalTable_eq_evalMle)
open scoped Binius.Binius64

local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
local instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
local instance : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
  ⟨linearIndependent_gaoMateerBasis⟩
local instance : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩

/-- The executable terminal decision on a compliant trace returns the witness evaluation
once the first decoded oracle agrees with the lane fold of its encoding. -/
theorem terminal_repetition_eq_eval_of_compliant (config : Config) [NeZero config.logInvRate]
    {encoded challenges terminalArray : Array Ghash}
    (hDomain : config.logLength < 128) (hConfig : config.isValid = true)
    (hCount : challenges.size = config.challengeCount)
    (witness : (Fin config.challengeCount → Fin 2) → Ghash)
    (hEncode : Encoding.encodeInterleaved config.logDimension config.logInvRate
      config.logBatchSize (Array.ofFn (witness ∘ finFunctionFinEquiv.symm)) = some encoded)
    (first terminal : GaoMateerOracle hDomain) (hFirstLevel : first.level.val = 0)
    (hFirst : first.decodedArray =
      foldInterleaved config.logLength encoded (challenges.extract 0 config.logBatchSize))
    {read : ℕ → ℕ → Option Ghash}
    (path : CompliantQueryPath hDomain read challenges config.foldArities 1
      config.logBatchSize first terminal)
    (hTerminalSize : terminalArray.size = 2 ^ (config.logLength - terminal.level.val))
    (hIndexed : ∀ index, terminal.word (terminal.point index) = terminalArray.getD index.val 0)
    (hExact : terminal.word ∈ code (ZMod 2) gaoMateerBasis
      (h_ℓ_add_R_rate := hDomain) terminal.level) :
    terminalRepetitionDecision config gaoMateerTwiddle terminalArray challenges =
      some (evalTable witness (fun i => challenges[i.val]?.getD 0)) := by
  have hFinal := terminal.decodedArray_eq_of_exact terminalArray hTerminalSize hIndexed hExact
  have hTrace := path.decoded_foldTrace_last hDomain
  rw [hFirstLevel, Nat.sub_zero, hFirst, hFinal] at hTrace
  have hEval := Encoding.checkRepetitionWord_of_encoded_trace config hDomain hConfig hCount
    hEncode hTrace
  let point := fun i : Fin config.challengeCount => challenges[i.val]?.getD 0
  have hPoint : Vector.ofFn point =
      (⟨challenges, hCount⟩ : Vector Ghash config.challengeCount) := by
    apply Vector.ext
    intro i hi
    simp [point, getElem?_pos challenges i (hCount.symm ▸ hi)]
  have hTable : (Vector.ofFn fun i =>
      (Array.ofFn (witness ∘ finFunctionFinEquiv.symm)).getD i.val 0) =
      Vector.ofFn (fun i => witness (finFunctionFinEquiv.symm i)) := by
    apply Vector.ext
    intro i _
    simp [Array.getD_eq_getD_getElem?]
  rw [evalTable_eq_evalMle, hPoint]
  simpa only [terminalRepetitionDecision, hTable] using hEval

end Binius.Binius64.Opening

end
