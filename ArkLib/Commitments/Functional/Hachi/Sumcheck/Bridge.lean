/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pablo Martín Vinuelas, Tobias Rothmann, Quang Dao
-/
module

public import ArkLib.Commitments.Functional.Hachi.ZeroCheck.Reduction

/-!
# The sum-check bridge of Hachi

Hachi [NOZ26, §4.3] runs a sum-check on the two point claims of the zero-check. This file gives the
bridge between them as a native script with no moves. It keeps the zero-check statement, installs
the empty challenge prefix, and sets the initial targets: `0` for the range sum and
`zcTargetAlpha` for the linear sum.

The claims are related by the identities `∑ F_{0,τ₀} = H₀(τ₀)` and
`∑ F_{α,τα} = H_α(τα) + zcTargetAlpha`. The pull-back `mem_relNestedZeroCheck_of_nestedRoundRel`
uses them for soundness, and the push-forward `mem_nestedRoundRel_of_relNestedZeroCheck` for
completeness.

## Main definitions

* `nestedToRoundStatement`: the bridge's statement map.
* `sumcheckBridge`: the bridge as a `Choreo.PlainScript` with no moves.

## Main statements

* `mem_relNestedZeroCheck_of_nestedRoundRel`: the initial sum claims imply the point claims.
* `mem_nestedRoundRel_of_relNestedZeroCheck`: the point claims imply the initial sum claims.
* `sumcheckBridge_perfectlyComplete`: the bridge is perfectly complete from `relNestedZeroCheck`
  to the round relation `nestedRoundRel 0`.

## Implementation notes

The statement map and both directions come from the legacy `Sumcheck/Bridge.lean`, which now
imports this file. The script replaces the legacy `nestedSumcheckBridgeReduction`, and its
completeness theorem replaces `nestedSumcheckBridgeReduction_perfectCompleteness`.

## References

* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
    Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace ArkLib.Lattices.Ajtai.InnerOuter

open CompPoly ArkLib.Lattices.CyclotomicModulus
open RingSwitching RingSwitching.Lift
open OracleComp Interactive

variable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
  (Φ : CyclotomicModulus (ZMod q)) [IsCyclotomic Φ]
variable {n μ : ℕ} {F : Type} [Field F] [BEq F] [LawfulBEq F]
variable (m₀ m₁ : ℕ) (bound bDig : ℕ)

/-- The bridge's statement map. It retains the independently sampled scalar-round
points and installs the empty sumcheck challenge prefix and initial target pair. -/
def nestedToRoundStatement {TCom : Type} (φF : ZMod q →+* F)
    (s : NestedZeroCheckStatement Φ TCom F n μ m₀ m₁) :
    NestedRoundStatement Φ TCom F n μ m₀ m₁ 0 :=
  ⟨s, fun j => j.elim0, 0, zcTargetAlpha Φ m₁ φF s.rlin s.α s.τα⟩

omit [NeZero q] in
/-- Sum-to-point pull-back: the initial hypercube-sum claims at the installed targets imply
the zero-check's direct point-evaluation claims, through the identities
`∑ F_{0,τ₀} = H₀(τ₀)` and `∑ F_{α,τ_α} = H_α(τ_α) + zcTargetAlpha`. The commitment,
shortness and bound-sanity conjuncts are shared verbatim. -/
theorem mem_relNestedZeroCheck_of_nestedRoundRel
    (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig))
    (φF : ZMod q →+* F) (b : ℕ)
    (s : NestedZeroCheckStatement Φ K.TCom F n μ m₀ m₁)
    (w : LiftedWitness Φ μ n)
    (hb : 1 < b) (hd : 0 < Φ.φ.natDegree)
    (hμn : (μ + n * rhoDigitCount q b) * Φ.φ.natDegree ≤ 2 ^ m₀)
    (h : (nestedToRoundStatement Φ m₀ m₁ φF s, w) ∈
      nestedRoundRel Φ m₀ m₁ bound bDig K φF b 0) :
    (s, w) ∈ relNestedZeroCheck Φ m₀ m₁ bound bDig K φF b := by
  rw [nestedRoundRel, Set.mem_ofPred_eq] at h
  rw [relNestedZeroCheck, Set.mem_ofPred_eq]
  rcases h with ⟨hCom, hShort, hZero, hAlpha, hBound⟩
  change K.com w = s.t at hCom
  change hypercubeSum m₀ (sumcheckPolyZero Φ m₀ φF b s.τ₀ w) 0
    (fun j => j.elim0) = 0 at hZero
  change hypercubeSum m₀ (sumcheckPolyAlpha Φ m₀ m₁ φF b s.rlin s.α s.τα w) 0
    (fun j => j.elim0) = zcTargetAlpha Φ m₁ φF s.rlin s.α s.τα at hAlpha
  change bound ≤ s.rlin.bound at hBound
  refine ⟨hCom, hShort, ?_, ?_, hBound⟩
  · rw [hZero_eval_eq]
    rw [sum_sumcheckPolyZero Φ m₀ φF b s.τ₀ w] at hZero
    exact hZero
  · rw [hAlpha_eval_eq]
    rw [sum_sumcheckPolyAlpha Φ m₀ m₁ φF b hb s.rlin s.α s.τα w hd hμn] at hAlpha
    exact add_eq_right.mp hAlpha

/-! ## The honest direction -/

omit [NeZero q] in
/-- **Point-to-sum push-forward** (converse of `mem_relNestedZeroCheck_of_nestedRoundRel`): the
zero-check's direct point claims give the initial hypercube-sum claims at the installed targets.

The same two identities, run the other way: `∑ F_{0,τ₀} = H₀(τ₀)` turns `H₀(τ₀) = 0` into the
initial target `0`, and `∑ F_{α,τ_α} = H_α(τ_α) + zcTargetAlpha` turns `H_α(τ_α) = 0` into the
initial target `zcTargetAlpha`. Commitment, shortness and bound sanity pass through verbatim, so
with the pull-back this makes `nestedRoundRel 0` at the mapped statement *equivalent* to
`relNestedZeroCheck`. -/
theorem mem_nestedRoundRel_of_relNestedZeroCheck
    (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig))
    (φF : ZMod q →+* F) (b : ℕ)
    (hb : 1 < b) (hd : 0 < Φ.φ.natDegree)
    (hμn : (μ + n * rhoDigitCount q b) * Φ.φ.natDegree ≤ 2 ^ m₀)
    (s : NestedZeroCheckStatement Φ K.TCom F n μ m₀ m₁)
    (w : LiftedWitness Φ μ n)
    (h : (s, w) ∈ relNestedZeroCheck Φ m₀ m₁ bound bDig K φF b) :
    (nestedToRoundStatement Φ m₀ m₁ φF s, w) ∈
      nestedRoundRel Φ m₀ m₁ bound bDig K φF b 0 := by
  rw [relNestedZeroCheck, Set.mem_ofPred_eq] at h
  rcases h with ⟨hCom, hShort, hZero, hAlpha, hBound⟩
  rw [hZero_eval_eq] at hZero
  rw [hAlpha_eval_eq] at hAlpha
  refine ⟨hCom, hShort, ?_, ?_, hBound⟩
  · change hypercubeSum m₀ (sumcheckPolyZero Φ m₀ φF b s.τ₀ w) 0 (fun j => j.elim0) = 0
    rw [sum_sumcheckPolyZero Φ m₀ φF b s.τ₀ w]
    exact hZero
  · change hypercubeSum m₀ (sumcheckPolyAlpha Φ m₀ m₁ φF b s.rlin s.α s.τα w) 0
      (fun j => j.elim0) = zcTargetAlpha Φ m₁ φF s.rlin s.α s.τα
    rw [sum_sumcheckPolyAlpha Φ m₀ m₁ φF b hb s.rlin s.α s.τα w hd hμn, hAlpha, zero_add]

/-! ## The bridge as a native script -/

open scoped Interactive.Choreo.ProtocolNotation in
/-- **The sum-check bridge**: a script with no moves that outputs
`nestedToRoundStatement φF s`, the round-`0` statement with the empty challenge prefix and the
initial targets. The prover keeps its witness. -/
def sumcheckBridge {TCom : Type} (φF : ZMod q →+* F) :
    Choreo.PlainScript (NestedZeroCheckStatement Φ TCom F n μ m₀ m₁)
      (NestedRoundStatement Φ TCom F n μ m₀ m₁ 0) ProtocolSpec.done (LiftedWitness Φ μ n)
      (LiftedWitness Φ μ n) :=
  protocol
    input s
    output nestedToRoundStatement Φ m₀ m₁ φF s

omit [NeZero q] in
/-- **Perfect completeness of the sum-check bridge.** Every honest run accepts, and the point
claims give the initial sum claims (`mem_nestedRoundRel_of_relNestedZeroCheck`). The hypotheses
are those of that push-forward. -/
theorem sumcheckBridge_perfectlyComplete
    (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig))
    (φF : ZMod q →+* F) (b : ℕ) (hb : 1 < b) (hd : 0 < Φ.φ.natDegree)
    (hμn : (μ + n * rhoDigitCount q b) * Φ.φ.natDegree ≤ 2 ^ m₀) :
    Choreo.PerfectlyComplete (sumcheckBridge (TCom := K.TCom) Φ m₀ m₁ φF)
      (plainRel (relNestedZeroCheck Φ m₀ m₁ bound bDig K φF b))
      (plainRel (nestedRoundRel Φ m₀ m₁ bound bDig K φF b 0)) := by
  rintro ⟨s, u⟩ w hIn obs hobs
  simp only [Choreo.jointRun, sumcheckBridge, Choreo.jointRunAux_finish,
    mem_support_pure_iff] at hobs
  subst hobs
  exact ⟨rfl, mem_nestedRoundRel_of_relNestedZeroCheck Φ m₀ m₁ bound bDig K φF b hb hd hμn s w
    hIn⟩

end ArkLib.Lattices.Ajtai.InnerOuter
