/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adwaiya Srivastav
-/
module

public import ArkLib.ProofSystem.Whir.EvaluableCode

/-!
# A row weight placed at one entry of every row

A level message `m : Fin (2 ^ (k + c)) → F` splits into `2 ^ k` rows of length `2 ^ c`
(`Whir.rows`). Given a weight `A` on the row bits, `A.atEntry j` is the weight on the whole
message that reads entry `j` of every row through `A`. So a claim can weigh one coordinate of
every row, for example a mask coordinate of a level of zero-knowledge WHIR [CFW26].

The [paper page](../../../docs/kb/papers/CFW26.md) records the correspondence with [CFW26] and the
gaps.

## Main definitions

* `Whir.EvaluableWeight.atEntry A j`: the weight that is `A.table u` at row `u`, entry `j`, and
  `0` at every other entry. Its evaluator is the product of `A.eval` on the row variables and
  the equality kernel of the bits of `j` on the entry variables.

## Main statements

* `Whir.EvaluableWeight.inner_atEntry`: the inner product with `A.atEntry j` is
  `∑ u, A.table u * rows k m u j`.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained Interleaved
    Codes*][CFW26]

Parts of this file were produced with Claude Code (Anthropic).
-/

@[expose] public section

namespace Whir

open scoped BigOperators

namespace EvaluableWeight

variable {F : Type*} [CommRing F] {k c : ℕ}

/-- The pairs (row, entry) are in bijection with the indices of the message. -/
private def rowEquiv (k c : ℕ) : Fin (2 ^ k) × Fin (2 ^ c) ≃ Fin (2 ^ (k + c)) :=
  (Equiv.prodCongr finFunctionFinEquiv.symm finFunctionFinEquiv.symm).trans
    ((Fin.appendEquiv k c).trans finFunctionFinEquiv)

/-- The index of row `u`, entry `w` is `u + 2 ^ k * w`. -/
private theorem rowEquiv_apply (u : Fin (2 ^ k)) (w : Fin (2 ^ c)) :
    rowEquiv k c (u, w) = ⟨u.val + 2 ^ k * w.val, row_index_lt u w⟩ :=
  row_index_append u w

/-- The kernel at the bits of `rowEquiv (u, w)` splits into the row and entry kernels. -/
private theorem eqKernel_rowEquiv (u : Fin (2 ^ k)) (w : Fin (2 ^ c)) (r : Fin k → F)
    (r' : Fin c → F) :
    eqKernel (bitsOf (rowEquiv k c (u, w))) (Fin.append r r') =
      eqKernel (bitsOf u) r * eqKernel (bitsOf w) r' := by
  unfold eqKernel
  rw [Fin.prod_univ_add]
  simp only [bitsOf, rowEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Fin.appendEquiv_apply, Equiv.symm_apply_apply, Fin.append_left, Fin.append_right]

/-- The row of an index `u + 2 ^ k * w` is `u`. -/
private theorem row_of_index (u : Fin (2 ^ k)) (w : Fin (2 ^ c)) :
    (u.val + 2 ^ k * w.val) % 2 ^ k = u.val := by
  have hu := u.2
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]

/-- The entry of an index `u + 2 ^ k * w` is `w`. -/
private theorem entry_of_index (u : Fin (2 ^ k)) (w : Fin (2 ^ c)) :
    (u.val + 2 ^ k * w.val) / 2 ^ k = w.val := by
  have hu := u.2
  rw [Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (by positivity)),
    Nat.div_eq_of_lt hu, zero_add]

/-- The weight on `Fin (2 ^ (k + c))` that is `A.table u` at row `u`, entry `j` (index
`u + 2 ^ k * j`) and `0` at every other entry. -/
def atEntry (A : EvaluableWeight F k) (j : Fin (2 ^ c)) : EvaluableWeight F (k + c) where
  table := fun i =>
    A.table ⟨i.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩ *
      (if i.val / 2 ^ k = j.val then 1 else 0)
  eval := fun r =>
    A.eval (fun i => r (Fin.castAdd c i)) * eqKernel (bitsOf j) (fun i => r (Fin.natAdd k i))
  eval_eq := by
    intro r
    have key : ∀ (r₁ : Fin k → F) (r₂ : Fin c → F),
        A.eval r₁ * eqKernel (bitsOf j) r₂ = tableEval (fun i : Fin (2 ^ (k + c)) =>
          A.table ⟨i.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩ *
            (if i.val / 2 ^ k = j.val then 1 else 0)) (Fin.append r₁ r₂) := by
      intro r₁ r₂
      rw [A.eval_eq, tableEval, tableEval, ← (rowEquiv k c).sum_comp,
        Fintype.sum_prod_type_right]
      simp only [eqKernel_rowEquiv]
      simp only [rowEquiv_apply, row_of_index, entry_of_index, Fin.eta, Fin.val_inj]
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' Finset.univ j]
      simp only [Finset.mem_univ, ite_true]
      ring
    have h := key (fun i => r (Fin.castAdd c i)) (fun i => r (Fin.natAdd k i))
    rw [Fin.append_castAdd_natAdd] at h
    exact h

/-- The inner product with `A.atEntry j` reads entry `j` of every row. -/
theorem inner_atEntry (A : EvaluableWeight F k) (j : Fin (2 ^ c))
    (m : Fin (2 ^ (k + c)) → F) :
    (A.atEntry j).inner m = ∑ u, A.table u * rows k m u j := by
  unfold inner
  rw [← (rowEquiv k c).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [atEntry, rowEquiv_apply, row_of_index, entry_of_index, Fin.eta, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Fin.val_inj]
  rw [Finset.sum_ite_eq' Finset.univ j]
  simp [rows]

end EvaluableWeight

end Whir
