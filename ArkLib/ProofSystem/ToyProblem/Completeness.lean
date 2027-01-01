/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.ProofSystem.ToyProblem.Protocol

/-!
# Honest completeness of the toy-problem protocols ([ABF26] Constructions 6.2 and 6.9)

This module proves that both toy-problem scripts of `Protocol.lean` are perfectly complete.

* **Construction 6.2** (`Spec.combineAndSpotCheck encode`) is perfectly complete from the
  fixed-encoding relation `Spec.inputRelationFor encode` to the trivial output relation. For every
  challenge `γ` and every set of positions `xs`, the honest message `g = M₀ + γ M₁` passes both
  checks (`Spec.accepts_of_mem_inputRelationFor`).
* **Construction 6.9** (`SimplifiedIOR.combinationRound`) is perfectly complete from the relaxed
  two-word relation `Spec.outputRelationFor encode δ` to the relaxed one-word relation
  `SimplifiedIOR.outputRelationFor encode δ`. The combined witness `M₀ + γ M₁` agrees with the
  combined word on the agreement set of the input
  (`SimplifiedIOR.derivedOutput_mem_outputRelationFor`).

Each perfect-completeness statement projects to completeness of the oracle reduction with error
`0`, for every challenge oracle (`Spec.oracleReduction_perfectCompleteness`,
`SimplifiedIOR.oracleReduction_perfectCompleteness`).

The regression guards `Spec.accepts_and_not_accepts_linearConstraint` and
`Spec.accepts_and_not_accepts_spotCheck` show that each of the two checks of Construction 6.2
rejects an input that the other accepts.

## Main statements

* `ToyProblem.Spec.accepts_of_mem_inputRelationFor`: the honest message passes both checks.
* `ToyProblem.Spec.combineAndSpotCheck_perfectlyComplete`,
  `ToyProblem.Spec.oracleReduction_perfectCompleteness`: perfect completeness of
  Construction 6.2.
* `ToyProblem.SimplifiedIOR.derivedOutput_mem_outputRelationFor`: the combined witness is a
  witness for the output of Construction 6.9.
* `ToyProblem.SimplifiedIOR.combinationRound_perfectlyComplete`,
  `ToyProblem.SimplifiedIOR.oracleReduction_perfectCompleteness`: perfect completeness of
  Construction 6.9.

## Implementation notes

The input relation of Construction 6.2 fixes the encoder. With an existentially quantified
encoder the statement is false: the honest prover's `encode g` need not match `encode' (M i)`
when `encode' ≠ encode` (see `Spec.inputRelationFor`).

## References

* [Arnon, G., Boneh, D., and Fenzi, G., *Open Problems in List Decoding and Correlated
  Agreement*][ABF26], Constructions 6.2 and 6.9.
-/

@[expose] public section

namespace ToyProblem

open Interactive Interactive.Choreo OracleComp
open scoped NNReal

namespace Spec

variable {ι F A : Type} [Field F] [AddCommGroup A] [Module F A]

/-- **The honest message passes both checks**, point form. If the words `f` are the encodings
of the messages `M` and `M` satisfies the linear constraints of the statement `(v, μ₁, μ₂)`, then
for every challenge `γ` and every set of positions `xs`, `Accepts` holds at the honest message
`g = M₀ + γ M₁`. -/
theorem accepts_of_mem_inputRelationFor {k t : ℕ}
    {encode : (Fin k → F) →ₗ[F] (ι → A)}
    (stmt : Statement (F := F) k)
    (M : Witness (F := F) k)
    (hM : ∀ i, ∑ j, M i j * stmt.1 j =
        (if i = (0 : Fin 2) then stmt.2.1 else stmt.2.2))
    (f : ∀ i, OracleStatement ι A i)
    (hf : ∀ i, f i = encode (M i))
    (γ : F) (xs : Fin t → ι) :
    Accepts (k := k) (t := t) (encode := (encode : (Fin k → F) → (ι → A)))
      stmt f γ (fun j ↦ M 0 j + γ * M 1 j) xs := by
  refine ⟨?_, ?_⟩
  · have h0 : ∑ j, M 0 j * stmt.1 j = stmt.2.1 := by
      have := hM 0; simpa using this
    have h1 : ∑ j, M 1 j * stmt.1 j = stmt.2.2 := by
      have := hM 1
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simpa [ite_eq_right hne] using this
    calc ∑ j, (M 0 j + γ * M 1 j) * stmt.1 j
        = ∑ j, (M 0 j * stmt.1 j + γ * (M 1 j * stmt.1 j)) := by
          apply Finset.sum_congr rfl; intros j _; ring
      _ = (∑ j, M 0 j * stmt.1 j) + ∑ j, γ * (M 1 j * stmt.1 j) :=
          Finset.sum_add_distrib
      _ = (∑ j, M 0 j * stmt.1 j) + γ * ∑ j, M 1 j * stmt.1 j := by
          rw [← Finset.mul_sum]
      _ = stmt.2.1 + γ * stmt.2.2 := by rw [h0, h1]
  · intro j
    have hg_eq : (fun i ↦ M 0 i + γ * M 1 i) = M 0 + γ • M 1 := by
      funext i; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hg_eq, map_add, map_smul, hf 0, hf 1]
    simp [Pi.add_apply, Pi.smul_apply]

/-- `accepts_of_mem_inputRelationFor` for a pair in `inputRelationFor encode`. -/
theorem accepts_of_mem_inputRelationFor' {k t : ℕ} {encode : (Fin k → F) →ₗ[F] (ι → A)}
    {stmt : Statement (F := F) k} {f : ∀ i, OracleStatement ι A i} {M : Witness (F := F) k}
    (h : ((stmt, f), M) ∈ inputRelationFor k (encode : (Fin k → F) → (ι → A)))
    (γ : F) (xs : Fin t → ι) :
    Accepts k t (encode : (Fin k → F) → (ι → A)) stmt f γ (fun j ↦ M 0 j + γ * M 1 j) xs := by
  obtain ⟨hf, hM⟩ := h
  exact accepts_of_mem_inputRelationFor stmt M
    (fun i ↦ by have := hM i; fin_cases i <;> simpa using this) f
    (fun i ↦ by have := hf i; simpa using this) γ xs

variable [DecidableEq F] [DecidableEq A] (k t : ℕ)

/-- **Perfect completeness of Construction 6.2.** From an input in the fixed-encoding relation
`inputRelationFor encode`, every honest run accepts. The honest message `g = M₀ + γ M₁` satisfies
`Accepts` for every challenge `γ` and every set of positions `xs`
(`accepts_of_mem_inputRelationFor`). The output relation is trivial. -/
theorem combineAndSpotCheck_perfectlyComplete (encode : (Fin k → F) →ₗ[F] (ι → A)) :
    PerfectlyComplete (combineAndSpotCheck k t (encode : (Fin k → F) → (ι → A)))
      (inputRelationFor k (encode : (Fin k → F) → (ι → A))) Set.univ := by
  rintro ⟨stmt, f⟩ M hrel obs hobs
  simp only [Choreo.jointRun, combineAndSpotCheck, Choreo.withInputOracles,
    Choreo.jointRunAux_challenge, Choreo.jointRunAux_send, Choreo.jointRunAux_proverUpdate,
    Choreo.jointRunAux_finish,
    Choreo.liftUnif_pure, pure_bind, simulateQ_bind, simulateQ_pure, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hobs
  obtain ⟨γ, -, res, ⟨_, ⟨xs, -, rfl⟩, rfl⟩, rfl⟩ := hobs
  have hd := eval_combineAndSpotCheck (encode : (Fin k → F) → (ι → A)) stmt f γ
    (fun j => M 0 j + γ * M 1 j) xs
  simp only [combineAndSpotCheck, Choreo.eval, Prod.mk.injEq] at hd
  obtain ⟨h₁, -, -⟩ := hd
  obtain ⟨ha₁, ha₂⟩ := accepts_of_mem_inputRelationFor' hrel γ xs
  refine ⟨?_, trivial⟩
  rw [h₁]
  simp [ha₁, ha₂]

/-- **Completeness of the oracle reduction of Construction 6.2**, with error `0`, for every
challenge oracle. -/
theorem oracleReduction_perfectCompleteness (encode : (Fin k → F) →ₗ[F] (ι → A))
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (toyProtocolSpec ι F k t))) :
    (oracleReduction k t (encode : (Fin k → F) → (ι → A))).completenessWithOracle oracle
      (inputRelationFor k (encode : (Fin k → F) → (ι → A))) Set.univ 0 :=
  (combineAndSpotCheck_perfectlyComplete k t encode).completeness oracle

/-! ### Regression guards: both checks reject

The output relation of Construction 6.2 is `Set.univ`, so every rejection comes from the two
checks of the verifier, whose conjunction is `Accepts`. The two lemmas below show that neither
check follows from the other: each gives two inputs that differ in one component, where `Accepts`
holds at the first and fails at the second, with the other check passing at both. -/

omit [DecidableEq F] [DecidableEq A] in
/-- **The linear-constraint check rejects.** Two statements that differ only in `μ₁` (`0` versus
`1`), at the zero encoder, zero words and zero message: the first is accepted and the second is
not. Every spot check passes in both, so the linear constraint decides. -/
theorem accepts_and_not_accepts_linearConstraint {k t : ℕ} (γ : F) (xs : Fin t → ι) :
    Accepts (ι := ι) (F := F) (A := A) k t (fun _ ↦ (0 : ι → A))
        ((0 : Fin k → F), (0 : F), (0 : F)) (fun _ _ ↦ (0 : A)) γ 0 xs ∧
      ¬ Accepts (ι := ι) (F := F) (A := A) k t (fun _ ↦ (0 : ι → A))
        ((0 : Fin k → F), (1 : F), (0 : F)) (fun _ _ ↦ (0 : A)) γ 0 xs := by
  refine ⟨⟨by simp, fun j ↦ by simp⟩, ?_⟩
  rintro ⟨hlin, -⟩
  simp at hlin

omit [DecidableEq F] [DecidableEq A] in
/-- **The spot checks reject.** Two pairs of words that differ only in the first word (`0` versus
the nonzero constant `a`), at the zero statement, zero encoder and zero message: the first is
accepted and the second is not. The linear constraint passes in both, so the spot checks
decide. -/
theorem accepts_and_not_accepts_spotCheck {k t : ℕ}
    (γ : F) (xs : Fin t → ι) (hpos : 0 < t) (a : A) (ha : a ≠ 0) :
    Accepts (ι := ι) (F := F) (A := A) k t (fun _ ↦ (0 : ι → A))
        ((0 : Fin k → F), (0 : F), (0 : F)) (fun _ _ ↦ (0 : A)) γ 0 xs ∧
      ¬ Accepts (ι := ι) (F := F) (A := A) k t (fun _ ↦ (0 : ι → A))
        ((0 : Fin k → F), (0 : F), (0 : F))
        (fun i _ ↦ if i = 0 then a else 0) γ 0 xs := by
  refine ⟨⟨by simp, fun j ↦ by simp⟩, ?_⟩
  rintro ⟨-, hspot⟩
  exact ha (by simpa using (hspot ⟨0, hpos⟩).symm)

end Spec

namespace SimplifiedIOR

open ToyProblem.Spec (Statement OracleStatement Witness)

variable {ι F A : Type} [Fintype ι] [Field F] [AddCommGroup A] [Module F A]

/-- **The combined witness is a witness for the output**, point form. A witness `M` of the
relaxed two-word relation `Spec.outputRelationFor encode δ` gives, for every challenge `γ`, the
witness `M₀ + γ M₁` of the relaxed one-word relation at `derivedOutput`. The same agreement set
works before and after the combination. -/
theorem derivedOutput_mem_outputRelationFor {k : ℕ}
    (encode : (Fin k → F) →ₗ[F] (ι → A)) (δ : ℝ≥0)
    (stmtIn : Statement (F := F) k × (∀ i, OracleStatement ι A i))
    (M : Witness (F := F) k)
    (hM : (stmtIn, M) ∈ Spec.outputRelationFor k (encode : (Fin k → F) → (ι → A)) δ)
    (γ : F) :
    (derivedOutput (ι := ι) (F := F) (A := A) k stmtIn γ, fun j ↦ M 0 j + γ * M 1 j) ∈
      outputRelationFor k (encode : (Fin k → F) → (ι → A)) δ := by
  rcases hM with ⟨hlin, S, hScard, hagree⟩
  refine ⟨?_, S, hScard, ?_⟩
  · have h0 := hlin 0
    have h1 := hlin 1
    simp only [derivedOutput]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    calc
      ∑ j, (M 0 j + γ * M 1 j) * stmtIn.1.1 j =
          (∑ j, M 0 j * stmtIn.1.1 j) + γ * ∑ j, M 1 j * stmtIn.1.1 j := by
            simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      _ = stmtIn.1.2.1 + γ * stmtIn.1.2.2 := by rw [h0, h1]
  · intro j hj
    simp only [derivedOutput]
    have h0 := hagree 0 j hj
    have h1 := hagree 1 j hj
    rw [show (fun x ↦ M 0 x + γ * M 1 x) = M 0 + γ • M 1 by
      funext x; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]]
    rw [map_add, map_smul]
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [← h0, ← h1]

variable (k : ℕ)

/-- **Perfect completeness of Construction 6.9.** From an input in the relaxed two-word relation
`Spec.outputRelationFor encode δ`, every honest run accepts, and its output `derivedOutput` with the
combined witness `M₀ + γ M₁` lies in the relaxed one-word relation `outputRelationFor encode δ`
(`derivedOutput_mem_outputRelationFor`). -/
theorem combinationRound_perfectlyComplete (encode : (Fin k → F) →ₗ[F] (ι → A)) (δ : ℝ≥0) :
    PerfectlyComplete (combinationRound (ι := ι) (F := F) (A := A) k)
      (Spec.outputRelationFor k (encode : (Fin k → F) → (ι → A)) δ)
      (outputRelationFor k (encode : (Fin k → F) → (ι → A)) δ) := by
  rintro ⟨stmt, f⟩ M hrel obs hobs
  simp only [Choreo.jointRun, combinationRound, Choreo.withInputOracles,
    Choreo.jointRunAux_challenge, Choreo.jointRunAux_proverUpdate, Choreo.jointRunAux_finish,
    Choreo.liftUnif_pure, pure_bind, simulateQ_pure, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hobs
  obtain ⟨γ, -, rfl⟩ := hobs
  exact ⟨rfl, derivedOutput_mem_outputRelationFor encode δ (stmt, f) M hrel γ⟩

/-- **Completeness of the oracle reduction of Construction 6.9**, with error `0`, for every
challenge oracle. -/
theorem oracleReduction_perfectCompleteness (encode : (Fin k → F) →ₗ[F] (ι → A)) (δ : ℝ≥0)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (combinationProtocolSpec F))) :
    (oracleReduction (ι := ι) (F := F) (A := A) k).completenessWithOracle oracle
      (Spec.outputRelationFor k (encode : (Fin k → F) → (ι → A)) δ)
      (outputRelationFor k (encode : (Fin k → F) → (ι → A)) δ) 0 :=
  (combinationRound_perfectlyComplete k encode δ).completeness oracle

end SimplifiedIOR

end ToyProblem
