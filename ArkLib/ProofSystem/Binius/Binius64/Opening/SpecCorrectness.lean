/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Opening.Spec
public import ArkLib.ProofSystem.Binius.Binius64.CompressedSumcheck.Correctness
public import ArkLib.ProofSystem.RingSwitching.Packing.ProductSumcheck.Table

/-!
# Completeness of the Binius64 array opening view

For honest compressed sum-check messages, the running claim equals the product of the two
multilinear evaluations. The array verifier therefore accepts whenever FRI returns the
packed witness's evaluation.

## Main statements

* `Binius.Binius64.Opening.verifyWithFri_honestRounds`: completeness of `verifyWithFri`
  given an accepting FRI check.
* `Binius.Binius64.Opening.verify_honestRounds`: completeness of `verify` given an
  accepting array FRI trace.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

section

namespace Binius.Binius64.Opening

open RingSwitching.Packing.ProductSumcheck

variable {F : Type} [CommRing F] [DecidableEq F] [BEq F] [LawfulBEq F]

/-- The honest compressed sum-check accepts any successful FRI action that returns the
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
honest compressed sum-check transcript. -/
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
