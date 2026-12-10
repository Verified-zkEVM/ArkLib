/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.ComputableInterval
public import ArkLib.ProofSystem.Sumcheck.IntervalSoundness

/-! # Interaction-layer suffix soundness for computable message carriers -/

@[expose] public section

namespace Sumcheck
open Polynomial MvPolynomial PFunctor FreeM Interactive Interaction Interaction.TwoParty.Lens
  OracleComp OracleSpec
open scoped ENNReal NNReal
variable {R : Type} [CommSemiring R] [DecidableEq R] {deg n d : ℕ}

omit [DecidableEq R] in
/-- Uniform interpreted draws agree with the mathematical sampler at every node. -/
theorem indexedDraw_eq_interpreted [SampleableType R] (k : ℕ) :
    indexedDraw (R := R) (deg := deg) k =
      Interpreted.draw (evaluate := fun (q : R⦃≤ deg⦄[X]) r => q.val.eval r) ($ᵗ R) k := by
  induction k with
  | zero => ext ⟨node, _⟩ : 1; cases node
  | succ k ih =>
    ext ⟨node, h⟩ : 1
    rcases node with ⟨⟩ | ⟨⟨⟩, node⟩
    · cases h
    · rcases node with ⟨⟩ | ⟨⟨⟩, node⟩
      · rfl
      · exact QueryImpl.congr_fun ih ⟨node, h⟩

omit [CommSemiring R] [DecidableEq R] in
/-- Lifting the explicit challenge action lifts the whole fixed-shape draw family. -/
theorem interpretedDraw_lift {M : Type} {evaluate : M → R → R}
    {σ : Type} (next : ProbComp R) (k : ℕ) :
    (fun c => (liftM (Interpreted.draw (evaluate := evaluate) next k c) : StateT σ ProbComp _)) =
      Interpreted.draw (liftM next : StateT σ ProbComp R) k := by
  induction k with
  | zero => funext ⟨node, _⟩; cases node
  | succ k ih =>
    funext ⟨node, h⟩
    rcases node with ⟨⟩ | ⟨⟨⟩, node⟩
    · cases h
    · rcases node with ⟨⟩ | ⟨⟨⟩, node⟩
      · rfl
      · exact congrFun ih ⟨node, h⟩

/-- The closed mathematical executor is the actual interval experiment with transcript erased.
The prover queries only its private coins, and the executor runs it directly in `ProbComp`. -/
theorem interval_closed_execute [SampleableType R] (D : Fin d → R) {Out : Type}
    (start count : ℕ) (bound : start + count ≤ n)
    (stmt : RoundStatement R n ⟨start, by omega⟩) (data : ∀ j, PolynomialData R n deg j)
    (prover : OracleProverStrategy unifSpec (protocol R deg count) (fun _ => Out)) :
    (fun obs => (obs.2.1, obs.2.2)) <$>
      (StatefulOracle.ofStateless (indexedDraw (R := R) (deg := deg) count)).experiment
      ((intervalVerifier R deg n D start count bound).run stmt data prover) =
      Interpreted.execute ($ᵗ R) (intervalCheck D) IntervalClaim.finish count
        (intervalInitial start count bound stmt) data prover := by
  rw [← StatefulOracle.experiment_map, experiment_ofStateless, intervalVerifier_run,
    indexedDraw_eq_interpreted]
  have h := Interpreted.execute_eq_verifier
    (evaluate := fun (q : R⦃≤ deg⦄[X]) r => q.val.eval r)
      (polynomialFamily R n deg) (QueryImpl.id' unifSpec)
    ($ᵗ R) (intervalCheck D) IntervalClaim.finish count
    (intervalInitial start count bound stmt) data prover
  rw [Generic.ProverStrategy.simulate_id'] at h
  rw [simulateQ_map]
  exact h

end Sumcheck

namespace Sumcheck.Computable
open Polynomial MvPolynomial PFunctor FreeM Interactive Interaction Interaction.TwoParty.Lens
  OracleComp OracleSpec
open scoped ENNReal NNReal
variable {R : Type} [CommSemiring R] [DecidableEq R] [SampleableType R] {deg n d : ℕ}

/-- Run the interpreted-message executor with fresh uniform coins. The prover queries only its
private coins. -/
noncomputable def executeExperiment (D : Fin d → R) {Out : Type}
    (start count : ℕ) (bound : start + count ≤ n)
    (stmt : RoundStatement R n ⟨start, by omega⟩) (data : ∀ j, PolynomialData R n deg j)
    (prover : OracleProverStrategy unifSpec
      (Interpreted.protocol R (Impl.Representation.Message R deg)
      (Impl.Representation.evaluate R deg) count) (fun _ => Out)) :
    ProbComp (Out × Option (RoundStatement R n ⟨count + start, by omega⟩ ×
      (∀ j, PolynomialData R n deg j))) :=
  Interpreted.execute ($ᵗ R) (intervalCheck D) IntervalClaim.finish count
    (intervalInitial start count bound stmt) data prover

/-- Interpreting every computational message preserves the actual closed interval experiment. -/
theorem executeExperiment_eq_intervalVerifier [BEq R] [LawfulBEq R] (D : Fin d → R)
    {Out : Type} (start count : ℕ) (bound : start + count ≤ n)
    (stmt : RoundStatement R n ⟨start, by omega⟩) (data : ∀ j, PolynomialData R n deg j)
    (prover : OracleProverStrategy unifSpec
      (Interpreted.protocol R (Impl.Representation.Message R deg)
      (Impl.Representation.evaluate R deg) count) (fun _ => Out)) :
    executeExperiment D start count bound stmt data prover =
      (fun obs => (obs.2.1, obs.2.2)) <$>
      (StatefulOracle.ofStateless (indexedDraw (R := R) (deg := deg) count)).experiment
        ((intervalVerifier R deg n D start count bound).run stmt data
          (Interpreted.transportProver (Impl.Representation.toMessage R deg) count prover)) := by
  rw [interval_closed_execute]
  unfold executeExperiment
  exact (Interpreted.execute_transport
    (evaluateN := fun (q : R⦃≤ deg⦄[X]) r => q.val.eval r)
    ($ᵗ R) (intervalCheck D) IntervalClaim.finish
    (Impl.Representation.toMessage R deg)
    (fun q r => (Impl.Representation.evaluate_eq R deg q r).symm)
    count (intervalInitial start count bound stmt) data prover).symm

/-- Every suffix has interaction-layer soundness against arbitrary computational-message
provers with private coins. The original oracle data and private continuations are retained by
the bridge. -/
theorem execute_soundness [BEq R] [LawfulBEq R] [IsDomain R] [Fintype R] (D : Fin d → R)
    {Out : Type} (start count : ℕ) (finish : start + count = n)
    (stmt : RoundStatement R n ⟨start, by omega⟩) (data : ∀ j, PolynomialData R n deg j)
    (prover : OracleProverStrategy unifSpec
      (Interpreted.protocol R (Impl.Representation.Message R deg)
      (Impl.Representation.evaluate R deg) count) (fun _ => Out))
    (hfalse : ¬ indexedRelation D _ stmt (data ())) :
    Pr{let (_, decision) ← (executeExperiment D start count finish.le stmt data prover)}[
      ∃ t, decision = some t ∧ indexedRelation D _ t.1 (t.2 ())] ≤
        ((count : ℝ≥0∞) * (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  rw [executeExperiment_eq_intervalVerifier, prEvent_map]
  let : MeasurableSpace (Outcome oracleRoles (protocol R deg count) (fun _ => Out)
    (OracleVerifier.Output (RoundStatement R n ⟨count + start, by omega⟩)
      (polynomialFamily R n deg))) := ⊤
  have bound := ((intervalVerifier R deg n D start count finish.le).soundness_iff _ _ _ _).mp
    (intervalVerifier_soundness D start count finish) (fun _ => Out) (stmt, data)
    (fun hmem => by
      obtain ⟨_, hrel⟩ := (Set.mem_language_iff _ _).mp hmem
      exact hfalse hrel)
    (Interpreted.transportProver (Impl.Representation.toMessage R deg) count prover)
  rw [← prEvent_eq_evalDist_of_discrete] at bound
  simp only [Set.mem_language_iff] at bound
  refine le_trans (prEvent_mono _ _ _ ?_) bound
  rintro ⟨_, _, _⟩ ⟨t, ht, htrue⟩
  exact ⟨t, ht, (), htrue⟩

end Sumcheck.Computable
