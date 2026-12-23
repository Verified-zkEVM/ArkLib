/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Encoding.Folding
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Spec
public import VCVio.OracleComp.Constructions.SampleableType.Measure
import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.Correctness
import Mathlib.Tactic.LinearCombination

/-!
# Folding the mask lane of an encoding

The low bit selects one entry from each pair of coefficients. A lane challenge
interpolates those entries, which commutes with the Reed–Solomon encoding.

## Main statements

* `getElem`
* `getD_foldInterleaved_encode_pairs`
* `openingTarget_none_eq_witnessSum_iff`
* `prob_openingTarget_eq_witnessSum_le`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

section

namespace Binius.Binius64.Encoding

open scoped Binius.Binius64

/-- Split pair-flattening lookups into even and odd projections. -/
theorem getElem?_flatMap_pair {α : Type} (xs : List (α × α)) (i : Nat) :
    ((xs.flatMap fun p => [p.1, p.2])[2 * i]? = xs[i]?.map Prod.fst) ∧
    ((xs.flatMap fun p => [p.1, p.2])[2 * i + 1]? = xs[i]?.map Prod.snd) := by
  induction xs generalizing i with
  | nil => simp
  | cons p xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega]
      simpa using ih i

private theorem fold_flatMap_pair (pairs : Array (Ghash × Ghash)) (r : Ghash) (i : Nat) :
    AdditiveFri.evalBooleanPair r
        ((pairs.flatMap fun p => #[p.1, p.2]).getD (2 * i) 0)
        ((pairs.flatMap fun p => #[p.1, p.2]).getD (2 * i + 1) 0) =
      (pairs.map fun p => AdditiveFri.evalBooleanPair r p.1 p.2).getD i 0 := by
  simp only [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, Array.toList_flatMap,
    Array.toList_map, List.getElem?_map]
  rw [(getElem?_flatMap_pair pairs.toList i).1, (getElem?_flatMap_pair pairs.toList i).2]
  cases pairs.toList[i]? <;> simp [AdditiveFri.evalBooleanPair]

/-- Folding the first challenge of a two-lane word encodes the folded coefficient pairs. -/
theorem getD_foldInterleaved_encode_pairs {n logInvRate : Nat}
    (hDomain : n + logInvRate < 128) (pairs : Array (Ghash × Ghash)) (r : Ghash)
    {word folded : Array Ghash}
    (hEncode : encodeInterleaved n logInvRate 1 (pairs.flatMap fun p => #[p.1, p.2]) =
      some word)
    (hFolded : encodeInterleaved n logInvRate 0
      (pairs.map fun p => AdditiveFri.evalBooleanPair r p.1 p.2) = some folded)
    (q : Fin (2 ^ (n + logInvRate))) :
    (AdditiveFri.foldInterleaved (n + logInvRate) word #[r]).getD q.val 0 =
      folded.getD q.val 0 := by
  rw [getD_foldInterleaved_encode_pair hDomain hEncode]
  have hRead := getD_encodeInterleaved hDomain hFolded q (0 : Fin (2 ^ 0))
  simp only [pow_zero, Nat.mul_one, Fin.val_zero, Nat.add_zero] at hRead
  rw [hRead]
  congr 2
  funext i
  simp only [foldCoefficients, pairIndex, laneCoefficients, Fin.val_zero, Fin.val_one,
    Nat.add_zero, pow_zero, Nat.mul_one]
  rw [← fold_flatMap_pair]
  unfold AdditiveFri.evalBooleanPair
  ring

end Binius.Binius64.Encoding

end

/-! ### Collision bound for the Binius64 mask challenge

Fix the witness tables, the original claim, and the prover's mask claim before the mask
challenge. If the original claim is false, the interpolated claim can equal the folded
witness's product sum at at most one challenge.
-/

section

namespace Binius.Binius64.Batched

open AdditiveFri.Batch (Config)
open OracleComp OracleSpec
open scoped BigOperators ENNReal

variable {F : Type} [CommRing F]

private theorem eq_of_evalBooleanPair_collisions [NoZeroDivisors F]
    {lo hi lo' hi' x y : F} (hFalse : lo ≠ lo')
    (hx : AdditiveFri.evalBooleanPair x lo hi = AdditiveFri.evalBooleanPair x lo' hi')
    (hy : AdditiveFri.evalBooleanPair y lo hi = AdditiveFri.evalBooleanPair y lo' hi') : x = y := by
  unfold AdditiveFri.evalBooleanPair at hx hy
  have hProduct : ((hi - lo) - (hi' - lo')) * (x - y) = 0 := by
    linear_combination hx - hy
  rcases mul_eq_zero.mp hProduct with hSlope | hxy
  · exfalso
    rw [sub_eq_zero.mp hSlope] at hx
    exact hFalse (add_right_cancel hx)
  · exact sub_eq_zero.mp hxy

private theorem prob_evalBooleanPair_collision_le [NoZeroDivisors F] [Fintype F]
    [SampleableType F] {lo hi lo' hi' : F} (hFalse : lo ≠ lo') :
    Pr{let gamma ← $ᵗ F}[
      AdditiveFri.evalBooleanPair gamma lo hi = AdditiveFri.evalBooleanPair gamma lo' hi'] ≤
      1 / (Fintype.card F : ℝ≥0∞) := by
  classical
  have hCount : (Finset.univ.filter (fun gamma : F =>
      AdditiveFri.evalBooleanPair gamma lo hi =
        AdditiveFri.evalBooleanPair gamma lo' hi')).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    exact eq_of_evalBooleanPair_collisions hFalse (Finset.mem_filter.mp hx).2
      (Finset.mem_filter.mp hy).2
  simpa using (SampleableType.prEvent_uniformSample_le_div_iff
    (fun gamma : F => AdditiveFri.evalBooleanPair gamma lo hi =
      AdditiveFri.evalBooleanPair gamma lo' hi')
    (c := 1)).mpr hCount

/-- Without a mask draw, the target is the product sum exactly when the original claim holds. -/
theorem openingTarget_none_eq_witnessSum_iff (config : Config) (oracles : Array (RoundOracle F))
    (claim : F) (hProfile : hasOpeningProfile config = true)
    (hShape : inputsMatch config oracles = true) :
    openingTarget claim none none =
      some (∑ b, witnessTable config oracles none b *
        multiplierTable config (oracles.map (·.transparent)) b) ↔
      claim = honestClaim oracles := by
  rw [← sum_booleanTable_eq_openingTarget config oracles none hProfile hShape]
  simp [openingTarget]

/-- A false original claim matches the masked product sum with probability at most
`1 / |F|`. The mask claim is arbitrary but fixed before the uniform draw. -/
theorem prob_openingTarget_eq_witnessSum_le [NoZeroDivisors F] [Fintype F] [SampleableType F]
    (config : Config) (oracles : Array (RoundOracle F)) (claim maskClaim : F)
    (hProfile : hasOpeningProfile config = true) (hShape : inputsMatch config oracles = true)
    (hFalse : claim ≠ honestClaim oracles) :
    Pr{let gamma ← $ᵗ F}[openingTarget claim (some gamma) (some maskClaim) =
      some (∑ b, witnessTable config oracles (some gamma) b *
        multiplierTable config (oracles.map (·.transparent)) b)] ≤
      1 / (Fintype.card F : ℝ≥0∞) := by
  have hSum (gamma : F) :
      (∑ b, witnessTable config oracles (some gamma) b *
        multiplierTable config (oracles.map (·.transparent)) b) =
      AdditiveFri.evalBooleanPair gamma (honestClaim oracles) (honestMaskClaim oracles) := by
    have h := sum_booleanTable_eq_openingTarget config oracles (some gamma) hProfile hShape
    exact (Option.some.inj h).symm
  simp_rw [hSum, openingTarget, Option.some.injEq]
  exact prob_evalBooleanPair_collision_le (hi := maskClaim)
    (hi' := honestMaskClaim oracles) hFalse

end Binius.Binius64.Batched

end
