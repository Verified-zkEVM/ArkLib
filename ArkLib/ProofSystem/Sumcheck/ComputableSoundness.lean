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

/-- The closed mathematical executor is the actual interval experiment with transcript erased. -/
theorem interval_closed_execute [SampleableType R] (D : Fin d → R)
    {ι Out : Type} (ambient : OracleSpec ι) (world : StatefulOracle unifSpec ambient)
    (start count : ℕ) (bound : start + count ≤ n)
    (stmt : RoundStatement R n ⟨start, by omega⟩) (data : ∀ j, PolynomialData R n deg j)
    (prover : OracleProverStrategy ambient (protocol R deg count) (fun _ => Out)) :
    (fun obs => (obs.2.1, obs.2.2)) <$>
      (world.prod (.ofStateless (indexedDraw (R := R) (deg := deg) count))).experiment
      ((intervalVerifier R deg n D ambient start count bound).run stmt data prover) =
      world.runGame (Interpreted.execute (liftM ($ᵗ R) : StateT world.State ProbComp R)
        (intervalCheck D) IntervalClaim.finish count (intervalInitial start count bound stmt) data
        (Generic.ProverStrategy.simulate world.impl prover)) := by
  rw [← liftComp_eq_liftM, ← StatefulOracle.experiment_map, ← liftComp_map, intervalVerifier_run]
  rw [StatefulOracle.experiment_prod_ofStateless, indexedDraw_eq_interpreted,
    StatefulOracle.runGame]
  have h := Interpreted.execute_eq_verifier
    (evaluate := fun (q : R⦃≤ deg⦄[X]) r => q.val.eval r) ambient
      (polynomialFamily R n deg) world.impl
    (liftM ($ᵗ R) : StateT world.State ProbComp R) (intervalCheck D) IntervalClaim.finish count
    (intervalInitial start count bound stmt) data prover
  simp only [simulateQ_map]
  have hh : QueryImpl.addLift (r := StateT world.State ProbComp) world.impl
      (Interpreted.draw (evaluate := fun (q : R⦃≤ deg⦄[X]) r => q.val.eval r) ($ᵗ R) count) =
      QueryImpl.addLift (r := StateT world.State ProbComp) world.impl
        (Interpreted.draw (evaluate := fun (q : R⦃≤ deg⦄[X]) r => q.val.eval r)
          (liftM ($ᵗ R) : StateT world.State ProbComp R) count) := by
    ext q : 1
    rcases q with a | c
    · rfl
    · exact congrFun (interpretedDraw_lift
        (evaluate := fun (q : R⦃≤ deg⦄[X]) r => q.val.eval r) ($ᵗ R) count) c
  rw [hh, h]
  rfl

end Sumcheck

namespace Sumcheck.Computable
open Polynomial MvPolynomial PFunctor FreeM Interactive Interaction Interaction.TwoParty.Lens
  OracleComp OracleSpec
open scoped ENNReal NNReal
variable {R : Type} [CommSemiring R] [DecidableEq R] [SampleableType R] {deg n d : ℕ}

/-- Run the interpreted-message executor with shared ambient state and fresh uniform coins. -/
noncomputable def executeExperiment (D : Fin d → R) {ι Out : Type} (ambient : OracleSpec ι)
    (world : StatefulOracle unifSpec ambient)
    (start count : ℕ) (bound : start + count ≤ n)
    (stmt : RoundStatement R n ⟨start, by omega⟩) (data : ∀ j, PolynomialData R n deg j)
    (prover : OracleProverStrategy ambient
      (Interpreted.protocol R (Impl.Representation.Message R deg)
      (Impl.Representation.evaluate R deg) count) (fun _ => Out)) :
    ProbComp (Out × Option (RoundStatement R n ⟨count + start, by omega⟩ ×
      (∀ j, PolynomialData R n deg j))) :=
  world.runGame (Interpreted.execute (liftM ($ᵗ R) : StateT world.State ProbComp R)
    (intervalCheck D) IntervalClaim.finish count (intervalInitial start count bound stmt) data
    (Generic.ProverStrategy.simulate world.impl prover))

/-- Interpreting every computational message preserves the actual closed interval experiment. -/
theorem executeExperiment_eq_intervalVerifier [BEq R] [LawfulBEq R] (D : Fin d → R)
    {ι Out : Type} (ambient : OracleSpec ι) (world : StatefulOracle unifSpec ambient)
    (start count : ℕ) (bound : start + count ≤ n)
    (stmt : RoundStatement R n ⟨start, by omega⟩) (data : ∀ j, PolynomialData R n deg j)
    (prover : OracleProverStrategy ambient
      (Interpreted.protocol R (Impl.Representation.Message R deg)
      (Impl.Representation.evaluate R deg) count) (fun _ => Out)) :
    executeExperiment D ambient world start count bound stmt data prover =
      (fun obs => (obs.2.1, obs.2.2)) <$>
      (world.prod (.ofStateless (indexedDraw (R := R) (deg := deg) count))).experiment
        ((intervalVerifier R deg n D ambient start count bound).run stmt data
          (Interpreted.transportProver (Impl.Representation.toMessage R deg) count prover)) := by
  rw [interval_closed_execute]
  unfold executeExperiment StatefulOracle.runGame
  rw [Interpreted.simulate_transportFocal]
  have h := Interpreted.execute_transport
    (evaluateN := fun (q : R⦃≤ deg⦄[X]) r => q.val.eval r)
    (liftM ($ᵗ R) : StateT world.State ProbComp R) (intervalCheck D) IntervalClaim.finish
    (Impl.Representation.toMessage R deg)
    (fun q r => (Impl.Representation.evaluate_eq R deg q r).symm)
    count (intervalInitial start count bound stmt) data
      (Generic.ProverStrategy.simulate world.impl prover)
  rw [h]

/-- Every suffix has interaction-layer soundness against arbitrary computational-message
provers. The original oracle data, all prover effects and private continuations are retained by
the bridge. -/
theorem execute_soundness [BEq R] [LawfulBEq R] [IsDomain R] [Fintype R] (D : Fin d → R)
    {ι Out : Type} (ambient : OracleSpec ι) (world : StatefulOracle unifSpec ambient)
    (start count : ℕ) (finish : start + count = n)
    (stmt : RoundStatement R n ⟨start, by omega⟩) (data : ∀ j, PolynomialData R n deg j)
    (prover : OracleProverStrategy ambient
      (Interpreted.protocol R (Impl.Representation.Message R deg)
      (Impl.Representation.evaluate R deg) count) (fun _ => Out))
    (hfalse : ¬ indexedRelation D _ stmt (data ())) :
    Pr{let (_, decision) ← (executeExperiment D ambient world start count finish.le stmt data
      prover)}[
      ∃ t, decision = some t ∧ indexedRelation D _ t.1 (t.2 ())] ≤
        ((count : ℝ≥0∞) * (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  rw [executeExperiment_eq_intervalVerifier, prEvent_map]
  have h := ((intervalVerifier R deg n D ambient start count finish.le).soundnessUsing_of_soundness
      (world.prod (.ofStateless (indexedDraw (R := R) (deg := deg) count)))
      (intervalInputRelation D ⟨start, by omega⟩).language
      (intervalOutputRelation D ⟨count + start, by omega⟩).language _)
        (intervalVerifier_soundness D ambient world start count finish)
  rw [OracleVerifier.soundnessUsing_iff_run _ _ fun f program => by
    rw [liftComp_map, StatefulOracle.experiment_map]] at h
  have bound := h (fun _ => Out) (stmt, data) (fun hmem => by
      obtain ⟨_, hrel⟩ := (Set.mem_language_iff _ _).mp hmem
      exact hfalse hrel)
    (Interpreted.transportProver (Impl.Representation.toMessage R deg) count prover)
  simp only [liftComp_eq_liftM, Set.mem_language_iff] at bound
  refine le_trans (prEvent_mono _ _ _ ?_) bound
  rintro ⟨_, _, _⟩ ⟨t, ht, htrue⟩
  exact ⟨t, ht, (), htrue⟩

end Sumcheck.Computable
