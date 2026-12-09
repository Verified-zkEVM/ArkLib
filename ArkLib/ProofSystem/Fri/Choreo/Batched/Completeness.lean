/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Fri.Choreo.Batched.Chain
public import ArkLib.ProofSystem.Fri.Choreo.Completeness

/-!
# Completeness of batched FRI

Batched FRI (`Fri.Choreo.batchedChain`) is perfectly complete on codewords. If each of the
`m + 1` input words is the evaluation on `ω` of a polynomial of degree less than
`2 ^ (∑ j, s j) * d` (`batchRel`), then the honest provers make the verifier accept with
probability one, and the output satisfies FRI's final relation `finalRel`.

The batching round takes `batchRel` to FRI's relation at boundary `0`, `foldRel ω s d 0`, for every
seed: the combined word is the evaluation of the combined polynomial `∑ i, G x i • p i`
(`eval_sum_smul`), and a linear combination of polynomials of degree less than a bound has degree
less than that bound (`natDegree_sum_smul_lt`). The code is linear, and the combination of
codewords is a codeword. FRI's completeness (`provers_complete`) does the rest, and
`StageChain.Provers.complete_cons` composes the two. The hypotheses are those of FRI's
completeness: the schedule fits, `hs : ∑ j, s j ≤ n`, and nothing about the generator.

## Main definitions

* `Fri.Choreo.batchRel`: the input relation, each input word a codeword with its polynomial.
* `Fri.Choreo.batchedProvers`: the honest provers of `batchedChain`.

## Main results

* `Fri.Choreo.batchRound_completeness`: the batching round takes `batchRel` to `foldRel 0`.
* `Fri.Choreo.batchedProvers_complete`: the honest provers are complete with error `0`.
* `Fri.Choreo.batchedChain_completeness`: batched FRI is perfectly complete from `batchRel` to
  `finalRel`.
-/

@[expose] public section

namespace Fri.Choreo

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp

variable {F : Type} [Field F] [DecidableEq F]

/-- The evaluation of a linear combination of polynomials is the linear combination of their
evaluations. -/
theorem eval_sum_smul {m : ℕ} (a : Fin (m + 1) → F) (p : Fin (m + 1) → CPolynomial F) (y : F) :
    (∑ i, a i • p i).eval y = ∑ i, a i * (p i).eval y := by
  simp only [CPolynomial.eval_toPoly, CPolynomial.toPoly_sum, CPolynomial.toPoly_smul,
    Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]

/-- A linear combination of polynomials of degree less than `D` has degree less than `D`. -/
theorem natDegree_sum_smul_lt {m D : ℕ} (a : Fin (m + 1) → F) (p : Fin (m + 1) → CPolynomial F)
    (hp : ∀ i, (p i).natDegree < D) : (∑ i, a i • p i).natDegree < D := by
  have hD : 0 < D := (Nat.zero_le _).trans_lt (hp 0)
  simp only [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_sum, CPolynomial.toPoly_smul]
    at hp ⊢
  refine (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := D - 1) fun i _ => ?_).trans_lt
    (Nat.sub_lt hD one_pos)
  exact (Polynomial.natDegree_smul_le _ _).trans (Nat.le_sub_one_of_lt (hp i))

variable {m n k : ℕ} (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
  (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+) (l : ℕ)

/-- **The input relation of batched FRI**, between the `m + 1` input words `w` and the prover's
polynomials `ps`: each word `w i` agrees with `ps i` on the domain `ω`, and `ps i` has degree less
than `foldingDegree s d 0 = 2 ^ (∑ j, s j) * d`. Each input word is then a codeword of the initial
code, and `ps i` is its polynomial. -/
def batchRel :
    Set ((Unit × (Fin (m + 1) → F → F)) × (Fin (m + 1) → CPolynomial F)) :=
  {x | ∀ i, (∀ z, x.1.2 i (ω z) = (x.2 i).eval (ω z)) ∧
    (x.2 i).natDegree < foldingDegree s d 0}

variable {S : Type} (G : CoreDefinitions.Generator S (Fin (m + 1)) F)

/-- **Perfect completeness of the batching round**, for every stateless challenge implementation:
the round makes no checks, and for every seed `x` the combined word is the evaluation on `ω` of
the combined polynomial `∑ i, G x i • ps i`, of degree less than `foldingDegree s d 0`. This is
FRI's relation at boundary `0` (`mem_foldRel_zero`). -/
theorem batchRound_completeness
    (challenges : QueryImpl (challengeSpec oracleRoles (batchProtocol S)) ProbComp) :
    (Choreo.oracleReduction (batchRound G)).completeness (.ofStateless challenges)
      (batchRel ω s d) (foldRel ω s d 0) 0 := by
  refine Choreo.oracleReduction_completeness_of_jointRun _ _ _ ?_ _
  rintro ⟨⟨⟩, w⟩ ps hrel obs hobs
  simp only [Choreo.jointRun, batchRound, withInputOracles, Choreo.jointRunAux_challenge,
    Choreo.jointRunAux_proverUpdate, Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind,
    simulateQ_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop] at hobs
  obtain ⟨x, -, rfl⟩ := hobs
  refine ⟨rfl, (mem_foldRel_zero ω s d _ _ _).mpr ⟨fun z => ?_,
    natDegree_sum_smul_lt _ _ fun i => (hrel i).2⟩⟩
  change ∑ i, G x i * w i (ω z) = _
  rw [eval_sum_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (G x i * ·) ((hrel i).1 z)

variable [SampleableType S] [SampleableType F]

/-- **The honest provers of `batchedChain`**: the prover of the batching round, then FRI's honest
provers (`provers`). The chain prover is `(batchedProvers ω s hs d l G).prover`. -/
def batchedProvers :
    StageChain.Provers (finalRel ω s d) (batchedChain ω s hs d l G).chain
      (Fin (m + 1) → CPolynomial F) (batchRel ω s d) :=
  .cons (V := Choreo.oracleVerifier (batchRound G)) (draw := batchDraw S)
    (batchRel ω s d) (Choreo.oracleProver (batchRound G)) fun _ => provers ω s hs d l

/-- **The honest provers of `batchedChain` are complete with error `0`**: the batching round by
`batchRound_completeness`, and FRI by `provers_complete`. -/
theorem batchedProvers_complete : (batchedProvers ω s hs d l G).Complete 0 :=
  (StageChain.Provers.complete_cons _ _ _ (batchRound_completeness ω s d G) fun _ =>
    provers_complete ω s hs d l).mono (add_zero 0).le

/-- **Perfect completeness of batched FRI**, for every stateless challenge implementation: if each
input word is the evaluation on `ω` of a polynomial of degree less than `2 ^ (∑ j, s j) * d`
(`batchRel`), the honest provers make the verifier of `batchedChain` accept, and FRI's final
relation `finalRel` holds. The theorem assumes what FRI's `chain_completeness` assumes, the schedule
fit `hs`, and nothing about the generator `G`. -/
theorem batchedChain_completeness
    (challenges : QueryImpl (challengeSpec oracleRoles (batchedChain ω s hs d l G).chain.protocol)
      ProbComp) :
    ((batchedProvers ω s hs d l G).reduction (batchedChain ω s hs d l G).compatibility).completeness
      (.ofStateless challenges) (batchRel ω s d) (finalRel ω s d) 0 :=
  (batchedProvers ω s hs d l G).completeness _ (batchedProvers_complete ω s hs d l G) challenges

end Fri.Choreo
