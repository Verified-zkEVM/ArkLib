/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.CompressedSumcheck

/-!
# Correctness of the compressed product sumcheck

An honest compressed round evaluates to the product sum over the Boolean completions of the
updated challenge prefix. Iterating this identity equates the last claim with the product of
the evaluations of the two multilinear factors.

## Main statements

* `honestMessage_evaluate_residual`
* `finalClaim_honest`
* `finalClaim_honest_array`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.CompressedSumcheck

open MvPolynomial RingSwitching.Packing.ProductSumcheck
open scoped BigOperators

variable {F : Type} [CommRing F] [BEq F] [LawfulBEq F] {n : ℕ}

/-- Starting from the remaining product sum, the verifier's compressed round evaluates to
the remaining sum with one more coordinate fixed. -/
theorem honestMessage_evaluate_residual (i : Fin n) (a p : (Fin n → Fin 2) → F)
    (r : Fin i → F) (c : F) :
    (honestMessage i a p r).evaluate (hypercubeSum n (MLE a * MLE p) i r) c =
      hypercubeSum n (MLE a * MLE p) (i + 1) (Fin.snoc r c) := by
  let A : F⦃≤ 1⦄[X Fin n] := ⟨MLE a, MLE_mem_restrictDegree a⟩
  let P : F⦃≤ 1⦄[X Fin n] := ⟨MLE p, MLE_mem_restrictDegree p⟩
  let H := productPoly A P
  have hH : H.val = MLE a * MLE p := by
    change MLE a * map (algebraMap F F) (MLE p) = _
    rw [show algebraMap F F = RingHom.id F from rfl, map_id]
  have hmsg : (Computable.roundMessage i a p r).val.toPoly = (roundMessage i H r).val := by
    rw [← Sumcheck.Impl.Representation.toMessage_val F 2,
      Computable.roundMessage_toMessage i a p r A P]
    · intro b
      exact (MLE_eval_zeroOne b a).symm
    · intro b
      exact (MLE_eval_zeroOne b p).symm
  rw [honestMessage, ← hH, evaluate_compress, hmsg, roundMessage_eval]
  rw [hmsg]
  exact roundMessage_sum i H r

private theorem foldl_honestRounds (a p : (Fin n → Fin 2) → F) (r : Fin n → F)
    (k : ℕ) (hk : k ≤ n) :
    finalClaim (∑ y, a y * p y) (List.ofFn fun j : Fin k =>
      let i := j.castLE hk
      (honestMessage i a p (r ∘ Fin.castLE i.isLt.le), r i)) =
      hypercubeSum n (MLE a * MLE p) k (r ∘ Fin.castLE hk) := by
  induction k with
  | zero =>
      have h0 : (r ∘ Fin.castLE hk) = Fin.elim0 := funext fun j => j.elim0
      rw [h0, hypercubeSum_zero]
      simp [finalClaim, eval_mul, MLE_eval_zeroOne]
  | succ k ih =>
      let i : Fin n := ⟨k, hk⟩
      have hstep : finalClaim (∑ y, a y * p y) (List.ofFn fun j : Fin (k + 1) =>
          let l := j.castLE hk
          (honestMessage l a p (r ∘ Fin.castLE l.isLt.le), r l)) =
          (honestMessage i a p (r ∘ Fin.castLE i.isLt.le)).evaluate
            (finalClaim (∑ y, a y * p y) (List.ofFn fun j : Fin k =>
              let l := j.castLE i.isLt.le
              (honestMessage l a p (r ∘ Fin.castLE l.isLt.le), r l))) (r i) := by
        rw [List.ofFn_succ_last]
        simp only [finalClaim, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rfl
      rw [hstep, ih]
      rw [honestMessage_evaluate_residual]
      congr 1
      funext j
      refine Fin.lastCases ?_ (fun t => ?_) j
      · rw [Fin.snoc_last]
        rfl
      · rw [Fin.snoc_castSucc]
        rfl

/-- The entire honest compressed transcript takes the initial product sum to the product of
the two multilinear evaluations at the supplied challenges. -/
theorem finalClaim_honest (a p : (Fin n → Fin 2) → F) (r : Fin n → F) :
    finalClaim (∑ y, a y * p y) (List.ofFn fun i : Fin n =>
      (honestMessage i a p (r ∘ Fin.castLE i.isLt.le), r i)) =
      Computable.evalTable a r * Computable.evalTable p r := by
  have h := foldl_honestRounds a p r n le_rfl
  change _ = hypercubeSum n _ n r at h
  rw [hypercubeSum_last, eval_mul, ← Computable.evalTable_eq, ← Computable.evalTable_eq] at h
  exact h

private theorem zip_ofFn {α β : Type} (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn fun i => (f i, g i) := by
  induction n with
  | zero => simp
  | succ k ih => simp [List.ofFn_succ, ih]

/-- The prover's array of compressed messages, zipped with the supplied challenge array,
produces the product of the factor evaluations. -/
theorem finalClaim_honest_array (a p : (Fin n → Fin 2) → F)
    (challenges : Array F) (hsize : challenges.size = n) :
    let r : Fin n → F := fun i => challenges[i.val]?.getD 0
    finalClaim (∑ y, a y * p y) ((honestRounds a p challenges).toList.zip challenges.toList) =
      Computable.evalTable a r * Computable.evalTable p r := by
  let r : Fin n → F := fun i => challenges[i.val]?.getD 0
  have hchallenges : challenges.toList = List.ofFn r := by
    rw [← Array.toList_ofFn]
    congr 1
    apply Array.ext
    · simp [hsize]
    · intro i hi _
      simp [r, Array.getElem?_eq_getElem hi]
  rw [honestRounds, Array.toList_ofFn, hchallenges, zip_ofFn]
  exact finalClaim_honest a p r

end Binius.Binius64.CompressedSumcheck
