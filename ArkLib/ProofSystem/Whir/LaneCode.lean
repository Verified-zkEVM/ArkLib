/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Weight
public import Mathlib.LinearAlgebra.Pi

/-!
# Lane codes and the interleaved word of one WHIR level

A lane code of message length `2 ^ c` over the positions `ι` is a linear code given by one
evaluable weight per position: the codeword of `m` at `x` is the inner product of the weight at
`x` with `m`. The verifier evaluates each column functional it needs through the evaluator of
the weight. The cost of that evaluator depends on the lane code.

At one level of WHIR the prover holds a message `m : Fin (2 ^ (k + c)) → F`. It splits `m` into
`2 ^ k` lanes of length `2 ^ c`, where the lane of an index is given by its lowest `k` bits:
lane `u`, entry `w` is `m (u + 2 ^ k * w)`. The committed word is the interleaved word whose
column at `x` is the vector of the `2 ^ k` lane encodings at `x`. Folding by `k` Sum-check
challenges `r` combines the lanes with the weights of the multilinear extension at `r`, which is
the same as fixing the `k` lowest variables of `m` to `r`. Each column of the committed word
then folds to the encoding of the folded message at the same position (`foldColumn_levelWord`).
Ligerito runs the same recursion without out-of-domain samples.

## Main definitions

* `Whir.LaneCode F c ι`: a lane code, given by its column weights.
* `Whir.LaneCode.enc`: the encoding map `(Fin (2 ^ c) → F) →ₗ[F] (ι → F)`.
* `Whir.lanes k m`: the `2 ^ k` lanes of `m`, with the lane bits lowest.
* `Whir.LaneCode.levelWord C k m`: the interleaved word whose column at `x` lists the encodings
  of the lanes at `x`.
* `Whir.foldLanes r m`: the lanes of `m` combined by the multilinear weights at `r`.
* `Whir.foldColumn r col`: one column folded by `r`.

## Main statements

* `Whir.LaneCode.foldColumn_levelWord`: folding a column of the level word gives the encoding of
  the folded message at that position.
* `Whir.tableEval_foldLanes`: folding the lanes by `r` fixes the `k` lowest variables to `r`.
* `Whir.foldLanes_succ`: folding by `k + 1` challenges is fixing the lowest variable to the first
  challenge and folding by the other `k`.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* [Novakovic, A. and Angeris, G., *Ligerito: A Small and Concretely Fast Polynomial Commitment
    Scheme*][Ligerito]
-/

@[expose] public section

namespace Whir

open scoped BigOperators

variable {F : Type*} [CommRing F] {c k : ℕ} {ι : Type*}

/-- A lane code of message length `2 ^ c` over the positions `ι`: a linear code whose
functional at each position is an evaluable weight. -/
structure LaneCode (F : Type*) [CommRing F] (c : ℕ) (ι : Type*) where
  /-- The weight whose inner product with the message is the codeword at a position. -/
  colWeight : ι → EvaluableWeight F c

namespace LaneCode

/-- The encoding map of a lane code: the codeword of `m` at `x` is
`(C.colWeight x).inner m`. -/
def enc (C : LaneCode F c ι) : (Fin (2 ^ c) → F) →ₗ[F] (ι → F) where
  toFun m x := (C.colWeight x).inner m
  map_add' m m' := funext fun _ => EvaluableWeight.inner_add_right _ m m'
  map_smul' a m := funext fun _ => EvaluableWeight.inner_smul_right a _ m

/-- The codeword of `m` at `x` is the inner product of the column weight at `x` with `m`. -/
@[simp]
theorem enc_apply (C : LaneCode F c ι) (m : Fin (2 ^ c) → F) (x : ι) :
    C.enc m x = (C.colWeight x).inner m := rfl

end LaneCode

/-- The index `u + 2 ^ k * w` of lane `u`, entry `w`, fits in `2 ^ (k + c)`. -/
theorem lane_index_lt (u : Fin (2 ^ k)) (w : Fin (2 ^ c)) :
    u.val + 2 ^ k * w.val < 2 ^ (k + c) := by
  rw [pow_add]
  have hw : w.val + 1 ≤ 2 ^ c := w.2
  calc u.val + 2 ^ k * w.val < 2 ^ k + 2 ^ k * w.val := by have := u.2; omega
    _ = 2 ^ k * (w.val + 1) := by ring
    _ ≤ 2 ^ k * 2 ^ c := Nat.mul_le_mul_left _ hw

/-- The `2 ^ k` lanes of `m`, with the lane bits lowest: lane `u`, entry `w` is
`m (u + 2 ^ k * w)`. -/
def lanes (k : ℕ) (m : Fin (2 ^ (k + c)) → F) : Fin (2 ^ k) → Fin (2 ^ c) → F :=
  fun u w => m ⟨u.val + 2 ^ k * w.val, lane_index_lt u w⟩

/-- The lanes of `m` combined by the multilinear weights at `r`: entry `w` is the multilinear
extension of `u ↦ lanes k m u w` at `r`. -/
def foldLanes (r : Fin k → F) (m : Fin (2 ^ (k + c)) → F) : Fin (2 ^ c) → F :=
  fun w => tableEval (fun u => lanes k m u w) r

/-- One column of `2 ^ k` lane values folded by `r`: its multilinear extension at `r`. -/
def foldColumn (r : Fin k → F) (col : Fin (2 ^ k) → F) : F :=
  tableEval col r

namespace LaneCode

/-- The interleaved word of one level: the column at `x` lists the encodings at `x` of the
`2 ^ k` lanes of `m`. -/
def levelWord (C : LaneCode F c ι) (k : ℕ) (m : Fin (2 ^ (k + c)) → F) :
    ι → Fin (2 ^ k) → F :=
  fun x u => C.enc (lanes k m u) x

/-- Folding the column at `x` of the level word by `r` gives the encoding of the folded
message at `x`. So reads of the committed word become linear claims on the folded message. -/
theorem foldColumn_levelWord (C : LaneCode F c ι) (r : Fin k → F)
    (m : Fin (2 ^ (k + c)) → F) (x : ι) :
    foldColumn r (C.levelWord k m x) = C.enc (foldLanes r m) x := by
  simp only [foldColumn, levelWord, enc_apply, EvaluableWeight.inner, foldLanes, tableEval,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end LaneCode

/-- Appending the bits of an entry to the lane bits gives its index in the original table. -/
private theorem lane_index_append (u : Fin (2 ^ k)) (w : Fin (2 ^ c)) :
    finFunctionFinEquiv (Fin.append (finFunctionFinEquiv.symm u) (finFunctionFinEquiv.symm w)) =
      ⟨u.val + 2 ^ k * w.val, lane_index_lt u w⟩ := by
  apply Fin.ext
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd, pow_add,
    mul_left_comm _ (2 ^ k), ← Finset.mul_sum]
  change (finFunctionFinEquiv (finFunctionFinEquiv.symm u)).val +
    2 ^ k * (finFunctionFinEquiv (finFunctionFinEquiv.symm w)).val = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Folding the lanes by `r` fixes the `k` lowest variables of `m` to `r`: the multilinear
extension of the folded message at `r'` is that of `m` at `Fin.append r r'`. -/
theorem tableEval_foldLanes (r : Fin k → F) (m : Fin (2 ^ (k + c)) → F) (r' : Fin c → F) :
    tableEval (foldLanes r m) r' = tableEval m (Fin.append r r') := by
  let e : Fin (2 ^ k) × Fin (2 ^ c) ≃ Fin (2 ^ (k + c)) :=
    (Equiv.prodCongr finFunctionFinEquiv.symm finFunctionFinEquiv.symm).trans
      ((Fin.appendEquiv k c).trans finFunctionFinEquiv)
  unfold foldLanes tableEval
  rw [← e.sum_comp, Fintype.sum_prod_type_right]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
  have hker : eqKernel (bitsOf (e (u, w))) (Fin.append r r') =
      eqKernel (bitsOf u) r * eqKernel (bitsOf w) r' := by
    unfold eqKernel
    rw [Fin.prod_univ_add]
    simp only [bitsOf, e, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
      Fin.appendEquiv_apply, Equiv.symm_apply_apply, Fin.append_left, Fin.append_right]
  have hi : e (u, w) = ⟨u.val + 2 ^ k * w.val, lane_index_lt u w⟩ := lane_index_append u w
  rw [hker, hi, mul_assoc, mul_left_comm]
  rfl

/-- The cast reading a table on `2 ^ ((k + 1) + c)` points as one on `2 ^ ((k + c) + 1)`
points. -/
theorem two_pow_succ_add_comm (k c : ℕ) : 2 ^ (k + c + 1) = 2 ^ (k + 1 + c) := by
  rw [Nat.add_right_comm]

/-- Folding by `k + 1` challenges is fixing the lowest variable to `r 0` with `restrictLow`, then
folding the result by the remaining `k` challenges. -/
theorem foldLanes_succ (r : Fin (k + 1) → F) (m : Fin (2 ^ (k + 1 + c)) → F) :
    foldLanes r m =
      foldLanes (Fin.tail r) (restrictLow (r 0) (m ∘ Fin.cast (two_pow_succ_add_comm k c))) := by
  funext w
  unfold foldLanes
  have h := tableEval_restrictLow (r 0) (fun u => lanes (k + 1) m u w) (Fin.tail r)
  rw [Fin.cons_self_tail] at h
  rw [← h]
  congr 1
  funext u
  simp only [restrictLow, lanes, Function.comp_apply]
  congr 3 <;> apply Fin.ext <;> simp only [Fin.val_cast, pow_succ] <;> ring

end Whir
