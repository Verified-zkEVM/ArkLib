/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Fri.Batched.Completeness
public import ArkLib.ProofSystem.Fri.Batched.Knowledge
public import ArkLib.ProofSystem.Fri.CloseCompleteness

/-!
# Completeness of the batching round on inputs close to the code

The batching round of batched FRI (`Fri.batchRound`) is perfectly complete on input words that are
jointly close to the initial Reed–Solomon code, at every radius `δ`. Suppose the polynomials `ps`
witness that the input words are jointly `δ`-close to the code (`batchedProximityRelation`). Then
for every seed `x`, the combined word `∑ i, G x i • w i` has relative distance at most `δ` from
the evaluations of the combined polynomial `∑ i, G x i • ps i`, of degree less than
`2 ^ (∑ j, s j) * d`. This is FRI's relation on close inputs at boundary `0`,
`closeFoldRel ω s d δ 0`, the input relation of `fri_closeCompleteness`.

The combination preserves agreement on every column: if the input words agree with the
evaluations of `ps` at a position `z` of the domain, the combined word agrees there with the
evaluation of the combined polynomial. So the combined word differs from the combined polynomial
on at most the columns at which the interleaved stacks differ
(`Code.relHammingDist_sum_smul_le_interleave`).

## Main statements

* `Fri.batchRound_closePerfectlyComplete`: the batching round takes
  `batchedProximityRelation ω s d δ` to `closeFoldRel ω s d δ 0`, at every radius `δ`.
* `Fri.batchRound_closeCompleteness`: the same statement as completeness with error `0`, for
  every stateless challenge implementation.

## Implementation notes

At `δ = 0` the input relation says that every input word is a codeword, as `batchRel` does, and
`batchRound_perfectlyComplete` is the exact case. The theorem needs no hypothesis on the generator
`G` or on the radius.

## References

* [Ben-Sasson, E., Carmon, D., Ishai, Y., Kopparty, S., and Saraf, S., *Proximity Gaps for
  Reed–Solomon Codes*][BCIKS20]
-/

@[expose] public section

namespace Fri

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp Code
open scoped NNReal

variable {F : Type} [Field F] [DecidableEq F] {m n k : ℕ} (ω : SmoothCosetFftDomain n F)
  (s : Fin (k + 1) → ℕ+) (d : ℕ+) (δ : ℝ≥0)

variable {S : Type} (G : CoreDefinitions.Generator S (Fin (m + 1)) F)

/-- **Perfect completeness of the batching round on close inputs.** Suppose the polynomials `ps`
witness that the input words are jointly `δ`-close to the initial code
(`batchedProximityRelation ω s d δ`). For every seed `x`, the combined word has relative distance
at most `δ` from the evaluations on `ω` of the combined polynomial `∑ i, G x i • ps i`, of degree
less than `foldingDegree s d 0`. This is FRI's relation on close inputs at boundary `0`
(`mem_closeFoldRel_zero`). The theorem holds at every radius `δ` and for every generator `G`. -/
theorem batchRound_closePerfectlyComplete :
    PerfectlyComplete (batchRound G) (batchedProximityRelation ω s d δ)
      (closeFoldRel ω s d δ 0) := by
  rintro ⟨⟨⟩, w⟩ ps ⟨hdeg, hdist⟩ obs hobs
  simp only [Choreo.jointRun, batchRound, withInputOracles, Choreo.jointRunAux_challenge,
    Choreo.jointRunAux_proverUpdate, Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind,
    simulateQ_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop] at hobs
  obtain ⟨x, -, rfl⟩ := hobs
  have hbatch : (∑ i, G x i • ps i).toPoly =
      Polynomial.generatorBatch (fun i => (ps i).toPoly) (G x) := by
    simp only [CPolynomial.toPoly_sum, CPolynomial.toPoly_smul, Polynomial.generatorBatch]
  have heval : (fun z => (∑ i, G x i • ps i).eval (ω z)) =
      ∑ i, G x i • batchStack ω (fun i y => (ps i).eval y) i := by
    funext z
    rw [CPolynomial.eval_toPoly, hbatch, Polynomial.generatorBatch_eval]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, batchStack, Matrix.of_apply,
      CPolynomial.eval_toPoly]
  refine ⟨rfl, (mem_closeFoldRel_zero ω s d δ _ _ _).mpr ⟨?_, ?_⟩⟩
  · have hword : (fun z => (combineWords (G x)).f w 0 (ω z)) = ∑ i, G x i • batchStack ω w i :=
      (sum_smul_batchStack ω (G x) w).symm
    change (Code.relHammingDist (fun z => (combineWords (G x)).f w 0 (ω z))
      (fun z => (∑ i, G x i • ps i).eval (ω z)) : ℝ≥0) ≤ δ
    rw [hword, heval]
    exact le_trans (by exact_mod_cast relHammingDist_sum_smul_le_interleave (G x) _ _) hdist
  · rw [CPolynomial.natDegree_toPoly, hbatch]
    refine Polynomial.natDegree_generatorBatch_lt (foldingDegree_pos s d 0) _ fun i => ?_
    rw [← CPolynomial.natDegree_toPoly]
    simpa [foldingDegree] using hdeg i

/-- **Completeness of the batching round on close inputs**, with error `0` for every stateless
challenge implementation (`batchRound_closePerfectlyComplete`). -/
theorem batchRound_closeCompleteness
    (challenges : QueryImpl (challengeSpec oracleRoles (batchProtocolSpec S)) ProbComp) :
    (Choreo.oracleReduction (batchRound G)).completenessUsing challenges
      (batchedProximityRelation ω s d δ) (closeFoldRel ω s d δ 0) 0 :=
  (batchRound_closePerfectlyComplete ω s d δ G).completeness _

end Fri
