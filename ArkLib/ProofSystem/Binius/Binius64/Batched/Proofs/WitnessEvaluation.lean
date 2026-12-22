/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Batched.Spec
public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri.Batch.Weights
public import ArkLib.ProofSystem.RingSwitching.Packing.ProductSumcheck.Table

/-!
# Evaluation after oracle-index folding

The low bits of the sumcheck table index select a round oracle. Fixing the
corresponding challenges produces a weighted sum of the lifted local tables.

## Main definitions

* `weightedLiftedMessageBuffer`

## Main statements

* `evalMle_weighted_lifted_eq_witnessTable`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Batched

open CompPoly
open AdditiveFri.Batch (Config oracleWeight)
open RingSwitching.Packing.ProductSumcheck.Computable (evalTable)
open scoped BigOperators

/-- The shared Boolean table obtained by weighting the lifted tables of the actual oracles. -/
def weightedLiftedMessageBuffer (config : Config) (weight : Fin config.oracles.size → Ghash)
    (messages : Fin config.oracles.size → Array Ghash) : Array Ghash :=
  Array.ofFn fun j : Fin (2 ^ xVariableCount config) =>
    ∑ i, weight i * liftedMessage config config.oracles[i] (messages i) j.val

private theorem evalMle_eq_eval_weighted_rows {F : Type} [CommRing F]
    (low high : Array F) (entries : Nat → Nat → F) :
    CMlPolynomialEval.evalMle
      (Vector.ofFn fun i : Fin (2 ^ (low ++ high).size) =>
        entries (i.val % 2 ^ low.size) (i.val / 2 ^ low.size))
      (Vector.ofFn fun j : Fin (low ++ high).size => (low ++ high).getD j.val 0) =
    CMlPolynomialEval.evalMle
      (Vector.ofFn fun b : Fin (2 ^ high.size) =>
        ∑ a : Fin (2 ^ low.size), oracleWeight low a.val * entries a.val b.val)
      (Vector.ofFn fun j : Fin high.size => high.getD j.val 0) := by
  rw [AdditiveFri.Batch.evalMle_eq_oracleWeight_sum, AdditiveFri.Batch.evalMle_eq_oracleWeight_sum]
  rw [AdditiveFri.Batch.weighted_sum_append low high (fun i =>
    entries (i % 2 ^ low.size) (i / 2 ^ low.size))]
  simp only [Nat.mul_add_mod_self_left, Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.mod_eq_of_lt (Fin.isLt _), Nat.div_eq_of_lt (Fin.isLt _), Nat.add_zero,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private def liftedEntry (config : Config) (oracles : Array (RoundOracle Ghash))
    (gamma : Option Ghash) (i j : ℕ) : Ghash :=
  match config.oracles[i]?, oracles[i]? with
  | some layout, some oracle => liftedMessage config layout (foldedMessage gamma oracle) j
  | _, _ => 0

private theorem weighted_rows_eq_getD (config : Config) (oracles : Array (RoundOracle Ghash))
    (gamma : Option Ghash) (zeta : Array Ghash) (hZeta : zeta.size = config.logOracleCount)
    (hOracles : oracles.size = config.oracles.size) (j : Fin (2 ^ xVariableCount config)) :
    (∑ i : Fin (2 ^ zeta.size), oracleWeight zeta i.val * liftedEntry config oracles gamma i.val
      j.val) = (weightedLiftedMessageBuffer config (fun i => oracleWeight zeta i.val)
        (fun i => foldedMessage gamma (oracles[i.val]'(hOracles.symm ▸ i.isLt)))).getD
          j.val 0 := by
  classical
  simp only [weightedLiftedMessageBuffer, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    j.isLt, ↓reduceDIte, Option.getD_some]
  let f := fun i : ℕ => oracleWeight zeta i * liftedEntry config oracles gamma i j.val
  have hSub : Finset.range config.oracles.size ⊆ Finset.range (2 ^ zeta.size) :=
    Finset.range_mono (by rw [hZeta]; exact config.oracle_count_le_pow)
  calc
    _ = ∑ i : Fin (2 ^ zeta.size), f i.val := rfl
    _ = ∑ i : Fin config.oracles.size, f i.val := by
        rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
        symm
        refine Finset.sum_subset hSub fun i _hi hOut => ?_
        have hIndex : ¬ i < config.oracles.size := by simpa only [Finset.mem_range] using hOut
        simp [f, liftedEntry, hIndex]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have hIndex : i.val < oracles.size := hOracles.symm ▸ i.isLt
      simp [f, liftedEntry, i.isLt, hIndex]

private theorem evalMle_reindex {F : Type} [CommRing F] {n m : ℕ} (h : n = m)
    (f : Fin (2 ^ n) → F) (x : Fin n → F) :
    CMlPolynomialEval.evalMle (Vector.ofFn f) (Vector.ofFn x) =
      CMlPolynomialEval.evalMle (Vector.ofFn fun i : Fin (2 ^ m) =>
        f (Fin.cast (congrArg (2 ^ ·) h.symm) i))
        (Vector.ofFn fun j : Fin m => x (Fin.cast h.symm j)) := by subst m; rfl

/-- Weighting the lifted tables by oracle index preserves the sumcheck witness evaluation. -/
theorem evalMle_weighted_lifted_eq_witnessTable (config : Config)
    (oracles : Array (RoundOracle Ghash)) (gamma : Option Ghash) (zeta rho : Array Ghash)
    (hZeta : zeta.size = config.logOracleCount) (hRho : rho.size = xVariableCount config)
    (hOracles : oracles.size = config.oracles.size) :
    (let weighted := weightedLiftedMessageBuffer config (fun i => oracleWeight zeta i.val)
      (fun i => foldedMessage gamma (oracles[i.val]'(hOracles.symm ▸ i.isLt)))
     CMlPolynomialEval.evalMle (Vector.ofFn fun i =>
       weighted.getD i.val 0) (⟨rho, hRho⟩ : Vector Ghash (xVariableCount config))) =
    evalTable (witnessTable config oracles gamma) (fun j => (zeta ++ rho).getD j.val 0) := by
  let entries := liftedEntry config oracles gamma
  have hFull : (zeta ++ rho).size = sumcheckChallengeCount config := by
    simp [hZeta, hRho, sumcheckChallengeCount]
  have hWeighted (i : Fin (2 ^ rho.size)) := weighted_rows_eq_getD config oracles gamma zeta
    hZeta hOracles (Fin.cast (congrArg (2 ^ ·) hRho) i)
  have hCube (i : Fin (2 ^ (zeta ++ rho).size)) := witnessTable_apply_index config oracles gamma
    (Fin.cast (congrArg (2 ^ ·) hFull) i)
  simp only [Fin.val_cast, ← hZeta] at hCube
  rw [RingSwitching.Packing.ProductSumcheck.Computable.evalTable_eq_evalMle]
  rw [show (⟨rho, hRho⟩ : Vector Ghash (xVariableCount config)) =
    Vector.ofFn (fun j : Fin (xVariableCount config) => rho.getD j.val 0) from by
      apply Vector.ext
      intro j hj
      have hj' : j < rho.size := hRho.symm ▸ hj
      simp [Array.getD_eq_getD_getElem?, hj'],
    evalMle_reindex hRho.symm, evalMle_reindex hFull.symm]
  simp only [Fin.val_cast] at hWeighted ⊢
  rw [show (fun i => witnessTable config oracles gamma
    (finFunctionFinEquiv.symm (Fin.cast (congrArg (2 ^ ·) hFull) i))) =
    (fun i => entries (i.val % 2 ^ zeta.size) (i.val / 2 ^ zeta.size)) from by
      funext i
      rw [hCube]
      unfold entries liftedEntry
      split <;> split <;> simp_all,
    evalMle_eq_eval_weighted_rows]
  exact congrArg (fun f => CMlPolynomialEval.evalMle (Vector.ofFn f) _) (funext hWeighted).symm

end Binius.Binius64.Batched
