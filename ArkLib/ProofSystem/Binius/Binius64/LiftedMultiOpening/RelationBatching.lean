/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Spec

/-!
# Finite sums of batched opening tables

The verifier's and prover's array table folds agree with the sums indexed by the table cells.

## Main definitions

* `RoundTable`
* `LiteralRelation`
* `RoundWitness`
* `combinedTransparents`
* `prepareRoundOracles`

## Main statements

* `foldl_add_eq_sum`
* `sum_product_eq_innerProduct`
* `prepareRoundOracles_transparents`
* `prepareRoundOracles_inputsMatch`
* `combineRelations_claim`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

section

namespace Binius.Binius64.LiftedMultiOpening

open scoped BigOperators

variable {F : Type} [CommRing F]

/-- Summing the contributions of an array by a left fold equals the finite sum over its indices. -/
theorem foldl_add_eq_sum {α : Type} (a : Array α) (f : α → F) :
    a.foldl (fun total x => total + f x) 0 = ∑ i : Fin a.size, f a[i] := by
  rw [← Array.foldl_toList, ← List.foldl_map, ← List.sum_eq_foldl]
  nth_rw 1 [← List.ofFn_getElem (xs := a.toList.map f), List.sum_ofFn]
  refine Fintype.sum_equiv (finCongr (by simp)) _ _ ?_
  intro i
  simp

/-- Express an equal-length array inner product as a finite sum. -/
theorem sum_product_eq_innerProduct (message transparent : Array F) (n : Nat)
    (hm : message.size = n) (ht : transparent.size = n) :
    (∑ i : Fin n, message.getD i.val 0 * transparent.getD i.val 0) =
      innerProduct message transparent := by
  rw [innerProduct, foldl_add_eq_sum]
  have hz : (message.zip transparent).size = n := by simp [hm, ht]
  refine Fintype.sum_equiv (finCongr hz.symm) _ _ fun i => ?_
  simp [getElem?_pos, show i.val < message.size from hm.symm ▸ i.isLt,
    show i.val < transparent.size from ht.symm ▸ i.isLt]

end Binius.Binius64.LiftedMultiOpening

end

/-! ### Binius64 batching of product-sum relations

The input lists the claims in transcript order. Each relation has one multiplier table per
round, in commitment order; a round not used by a relation has the zero table. The challenge
`μ` gives the relation at index `j` weight `μ^j`, starting with weight one.

See the [Binius64 verifier][binius64-batch-verifier] for the relation order.

[binius64-batch-verifier]: https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/iop/src/basefold/channel.rs
-/

section

namespace Binius.Binius64.LiftedMultiOpening

open AdditiveFri.Batch (Config)
open scoped BigOperators

/-- The table for one round, addressed in commitment order before binding the mask. -/
abbrev RoundTable (F : Type) (config : Config) (i : Fin config.oracles.size) :=
  Fin (2 ^ messageLogLength config config.oracles[i]) → F

/-- A product-sum claim with its multiplier table on each committed round. -/
structure LiteralRelation (F : Type) (config : Config) where
  /-- The claimed sum across all rounds. -/
  claim : F
  /-- The multiplier on each round, zero on any cells not used by the relation. -/
  transparent : (i : Fin config.oracles.size) → RoundTable F config i

/-- The committed-order message and optional mask table for each round. -/
structure RoundWitness (F : Type) (config : Config) where
  /-- The message in each round. -/
  message : (i : Fin config.oracles.size) → RoundTable F config i
  /-- The mask in each masked round. -/
  mask : (i : Fin config.oracles.size) → Option (RoundTable F config i)

variable {F : Type} {config : Config}

/-- Enumerate a relation's multiplier tables in round order. -/
def combinedTransparents (relation : LiteralRelation F config) : Array (Array F) :=
  Array.ofFn fun i => Array.ofFn (relation.transparent i)

/-- Attach the relation's multipliers to the message and optional mask of each round. -/
def prepareRoundOracles (witness : RoundWitness F config) (relation : LiteralRelation F config) :
    Array (RoundOracle F) :=
  Array.ofFn fun i => ⟨Array.ofFn (witness.message i), (witness.mask i).map Array.ofFn,
    Array.ofFn (relation.transparent i)⟩

/-- Preparing the prover's array does not change the verifier's multiplier tables. -/
theorem prepareRoundOracles_transparents (witness : RoundWitness F config)
    (relation : LiteralRelation F config) :
    (prepareRoundOracles witness relation).map (·.transparent) = combinedTransparents relation := by
  simp [prepareRoundOracles, combinedTransparents, Array.map_ofFn, Function.comp_def]

/-- Use the mask table for a masked round and the original message otherwise. -/
def RoundWitness.maskOrMessage (witness : RoundWitness F config) (i : Fin config.oracles.size) :
    RoundTable F config i :=
  (witness.mask i).getD (witness.message i)

/-- The typed tables satisfy the executable shape test when masks match the layouts. -/
theorem prepareRoundOracles_inputsMatch (witness : RoundWitness F config)
    (relation : LiteralRelation F config)
    (hMask : ∀ i : Fin config.oracles.size, config.oracles[i].logEarlyBatchSize =
      if (witness.mask i).isSome then 1 else 0) :
    inputsMatch config (prepareRoundOracles witness relation) = true := by
  simp only [inputsMatch, prepareRoundOracles, Array.size_ofFn, beq_self_eq_true, Bool.true_and]
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro slot hSlot
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hSlot
  let i : Fin config.oracles.size := ⟨j, Array.lt_size_left_of_zip hj⟩
  simp only [Array.getElem_zip, Array.getElem_ofFn, Array.size_ofFn]
  let n := 2 ^ messageLogLength config config.oracles[i]
  change ((n == n) && (n == n) && (match (witness.mask i).map Array.ofFn with
      | none => config.oracles[i].logEarlyBatchSize == 0
      | some mask => config.oracles[i].logEarlyBatchSize == 1 &&
          mask.size == n)) = true
  have hi := hMask i
  cases hm : witness.mask i <;> simpa [hm, n] using hi

variable [CommRing F]

/-- Batch the claims and individual multiplier cells by the same Horner recurrence. -/
def combineRelations (relations : List (LiteralRelation F config)) (μ : F) :
    LiteralRelation F config :=
  relations.foldr (fun relation rest =>
    ⟨relation.claim + μ * rest.claim,
      fun i x => relation.transparent i x + μ * rest.transparent i x⟩) ⟨0, fun _ _ => 0⟩

/-- Pair the supplied round tables with the relation's multiplier tables and sum over all cells. -/
def relationSum (tables : (i : Fin config.oracles.size) → RoundTable F config i)
    (relation : LiteralRelation F config) : F :=
  ∑ i, ∑ x, tables i x * relation.transparent i x

/-- The claim is the inner product of the message and multiplier tables across all rounds. -/
def LiteralRelation.holds (relation : LiteralRelation F config) (witness : RoundWitness F config) :
    Prop :=
  relation.claim = relationSum witness.message relation

/-- Horner batching weights the claim at index `j` by the `j`th power of `μ`. -/
theorem combineRelations_claim (relations : List (LiteralRelation F config)) (μ : F) :
    (combineRelations relations μ).claim =
      ∑ j : Fin relations.length, μ ^ j.val * (relations.get j).claim := by
  induction relations with
  | nil => simp [combineRelations]
  | cons relation relations ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.get_cons_zero, pow_zero, one_mul]
    change relation.claim + μ * (combineRelations relations μ).claim = _
    rw [ih, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp [Fin.val_succ, pow_succ', mul_assoc]

/-- The same power weights apply to every cell in each round's multiplier. -/
theorem combineRelations_transparent (relations : List (LiteralRelation F config)) (μ : F)
    (i : Fin config.oracles.size) (x : Fin (2 ^ messageLogLength config config.oracles[i])) :
    (combineRelations relations μ).transparent i x =
      ∑ j : Fin relations.length, μ ^ j.val * (relations.get j).transparent i x := by
  induction relations with
  | nil => simp [combineRelations]
  | cons relation relations ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.get_cons_zero, pow_zero, one_mul]
    change relation.transparent i x + μ * (combineRelations relations μ).transparent i x = _
    rw [ih, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp [Fin.val_succ, pow_succ', mul_assoc]

/-- Pairing the combined multipliers with any round tables gives the weighted product sums. -/
theorem relationSum_combineRelations
    (tables : (i : Fin config.oracles.size) → RoundTable F config i)
    (relations : List (LiteralRelation F config)) (μ : F) :
    relationSum tables (combineRelations relations μ) =
      ∑ j : Fin relations.length, μ ^ j.val * relationSum tables (relations.get j) := by
  simp only [relationSum, combineRelations_transparent, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ j : Fin relations.length, ∑ x,
        tables i x * (μ ^ j.val * (relations.get j).transparent i x) := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ j : Fin relations.length, ∑ i, ∑ x,
        tables i x * (μ ^ j.val * (relations.get j).transparent i x) := Finset.sum_comm
    _ = _ := by simp only [mul_left_comm]

/-- The combined claim's discrepancy is the power-weighted sum of the individual discrepancies. -/
theorem combineRelations_residual (witness : RoundWitness F config)
    (relations : List (LiteralRelation F config)) (μ : F) :
    (combineRelations relations μ).claim -
        relationSum witness.message (combineRelations relations μ) =
      ∑ j : Fin relations.length, μ ^ j.val *
        ((relations.get j).claim - relationSum witness.message (relations.get j)) := by
  rw [combineRelations_claim, relationSum_combineRelations]
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- If all listed claims hold for the message tables, then their batch holds for every `μ`. -/
theorem combineRelations_holds (witness : RoundWitness F config)
    (relations : List (LiteralRelation F config))
    (h : ∀ relation ∈ relations, relation.holds witness) (μ : F) :
    (combineRelations relations μ).holds witness := by
  unfold LiteralRelation.holds
  rw [combineRelations_claim, relationSum_combineRelations]
  exact Finset.sum_congr rfl fun j _ => congrArg (μ ^ j.val * ·) (h _ (List.get_mem _ _))

private theorem array_getD_ofFn {α : Type} {n : Nat} (table : Fin n → α) (i : Fin n)
    (default : α) : (Array.ofFn table).getD i.val default = table i := by
  have hi : i.val < (Array.ofFn table).size := by simp
  rw [Array.getD_eq_getD_getElem?, getElem?_pos (Array.ofFn table) i.val hi, Option.getD_some]
  exact Array.getElem_ofFn hi

private theorem sum_prepareRoundOracles (witness : RoundWitness F config)
    (relation : LiteralRelation F config) (f : RoundOracle F → F) :
    (prepareRoundOracles witness relation).foldl (fun total oracle => total + f oracle) 0 =
      ∑ i : Fin config.oracles.size,
        f ⟨Array.ofFn (witness.message i), (witness.mask i).map Array.ofFn,
          Array.ofFn (relation.transparent i)⟩ := by
  rw [foldl_add_eq_sum]
  refine Fintype.sum_equiv (finCongr Array.size_ofFn) _ _ fun i => ?_
  exact congrArg f (Array.getElem_ofFn i.isLt)

private theorem innerProduct_ofFn {n : Nat} (table multiplier : Fin n → F) :
    innerProduct (Array.ofFn table) (Array.ofFn multiplier) = ∑ x, table x * multiplier x := by
  rw [← sum_product_eq_innerProduct _ _ n Array.size_ofFn Array.size_ofFn]
  exact Finset.sum_congr rfl fun x _ => by rw [array_getD_ofFn, array_getD_ofFn]

/-- The executable honest claim is the product sum of the original message tables. -/
theorem honestClaim_prepareRoundOracles (witness : RoundWitness F config)
    (relation : LiteralRelation F config) :
    honestClaim (prepareRoundOracles witness relation) = relationSum witness.message relation := by
  rw [honestClaim, sum_prepareRoundOracles, relationSum]
  exact Finset.sum_congr rfl fun i _ =>
    innerProduct_ofFn (witness.message i) (relation.transparent i)

/-- The executable mask claim pairs the mask with the same multiplier on a masked round, and
the unchanged message with that multiplier on an unmasked round. -/
theorem honestMaskClaim_prepareRoundOracles (witness : RoundWitness F config)
    (relation : LiteralRelation F config) :
    honestMaskClaim (prepareRoundOracles witness relation) =
      relationSum witness.maskOrMessage relation := by
  rw [honestMaskClaim, sum_prepareRoundOracles, relationSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change innerProduct ((witness.mask i).map Array.ofFn |>.getD
      (Array.ofFn (witness.message i))) (Array.ofFn (relation.transparent i)) =
    ∑ x, witness.maskOrMessage i x * relation.transparent i x
  cases hm : witness.mask i <;> simp only [RoundWitness.maskOrMessage, hm] <;>
    exact innerProduct_ofFn _ _

/-- When the individual claims hold, the combined claim equals the honest prover's target
before any mask fold. -/
theorem combineRelations_claim_eq_honestClaim (witness : RoundWitness F config)
    (relations : List (LiteralRelation F config))
    (h : ∀ relation ∈ relations, relation.holds witness) (μ : F) :
    (combineRelations relations μ).claim =
      honestClaim (prepareRoundOracles witness (combineRelations relations μ)) :=
  (combineRelations_holds witness relations h μ).trans
    (honestClaim_prepareRoundOracles witness _).symm

end Binius.Binius64.LiftedMultiOpening

end
