/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Security.Composition.Completeness

/-!
# Completeness of a two-stage reduction with a tagged middle witness

The input statement is a number `n` with a witness `i : Fin (n + 1)` such that `4 * i = n`. A
witness whose type varied with the statement is tagged with the statement it is for: the witness
types are sigma types, and the relations ask that the tag is the statement.

* The first stage accepts a multiple of 4 and outputs its half. Its prover hands over the
  intermediate statement `2 * i` together with the witness `i : Fin (2 * i + 1)`, tagged with
  `2 * i`.
* The second stage is the halving reduction of `DependentWitness.lean`: it accepts an even
  number `t` with a witness `j : Fin (t + 1)`, tagged with `t`, such that `2 * j = t`.

Both stages are perfectly complete. `Reduction.append_completeness_of_pure` composes the two
proofs into perfect completeness of the appended reduction, without running the composed
reduction by hand.
-/

open PFunctor PFunctor.FreeM Interactive Interaction OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Interactive.AppendCompletenessTests

open Interaction

abbrev zero : ProtocolSpec := .pure ⟨⟩

/-- The suffix protocol at every prefix path. -/
abbrev zeroSuffix : Path zero → ProtocolSpec := fun _ => zero

/-- A number at most `n`, tagged with `n`. -/
abbrev TaggedWitness := (n : ℕ) × Fin (n + 1)

/-- Multiples of 4. A witness for `n` is its quarter, tagged with `n`. -/
def quarterInput : Set (ℕ × TaggedWitness) :=
  {x | x.2.1 = x.1 ∧ 4 * x.2.2.val = x.1}

/-- Even numbers. A witness for `t` is its half, tagged with `t`. -/
def halfInput : Set (ℕ × TaggedWitness) :=
  {x | x.2.1 = x.1 ∧ 2 * x.2.2.val = x.1}

/-- Every output number is accepted, with the trivial witness. -/
def anyOutput : Set (ℕ × Unit) := Set.univ

/-- Accept a multiple of 4 and output its half. -/
def quarterVerifier : Verifier emptySpec zero ℕ ℕ where
  verify n _ := if n % 4 = 0 then pure (n / 2) else failure

/-- The first stage. The prover hands over `2 * i` with the witness `i`, tagged with `2 * i`. -/
def quarterReduction : Reduction emptySpec zero ℕ TaggedWitness ℕ TaggedWitness where
  prover _ w := (pure (2 * w.2.val, ⟨2 * w.2.val, ⟨w.2.val, by omega⟩⟩) :
    OracleComp (unifSpec + emptySpec) _)
  verifier := quarterVerifier

/-- Accept an even number and output it. -/
def evenVerifier : Verifier emptySpec zero ℕ ℕ where
  verify t _ := if t % 2 = 0 then pure t else failure

/-- The second stage. The prover doubles its witness. -/
def halfReduction : Reduction emptySpec zero ℕ TaggedWitness ℕ Unit where
  prover _ w := (pure (2 * w.2.val, ()) : OracleComp (unifSpec + emptySpec) (ℕ × Unit))
  verifier := evenVerifier

/-- The two stages, appended. -/
def composed : Reduction emptySpec (zero.append zeroSuffix) ℕ TaggedWitness ℕ Unit :=
  quarterReduction.append fun _ => halfReduction

def impl : QueryImpl emptySpec (StateT Unit ProbComp) := ⟨fun q => q.elim⟩

theorem quarterReduction_runOutcome (n : ℕ) (i : Fin (n + 1)) (h : 4 * i.val = n) :
    quarterReduction.runOutcome n ⟨n, i⟩ =
      (pure ⟨⟨⟩, (2 * i.val, ⟨2 * i.val, ⟨i.val, by omega⟩⟩), some (2 * i.val)⟩ :
        OracleComp (unifSpec + (emptySpec + challengeSpec plainRoles zero)) _) := by
  have hmod : n % 4 = 0 := by omega
  have hhalf : n / 2 = 2 * i.val := by omega
  simp only [Reduction.runOutcome, Verifier.runWithCoins, Verifier.liftWorld_self,
    TwoParty.Lens.run, Generic.ProverStrategy.simulate,
    quarterReduction, quarterVerifier, simulateQ_pure, hmod, ↓reduceIte, OptionT.run_pure,
    LawfulMonad.bind_pure_comp, LawfulApplicative.map_pure]
  rw [Interaction.TwoParty.Lens.runWith_pure]
  simp only [Interaction.TwoParty.Lens.Schedule.seq, sampler, samplerEnd,
    LawfulMonad.bind_pure_comp, LawfulMonad.pure_bind, Functor.map_map, hhalf]
  rfl

theorem halfReduction_runOutcome (t : ℕ) (j : Fin (t + 1)) (h : 2 * j.val = t) :
    halfReduction.runOutcome t ⟨t, j⟩ =
      (pure ⟨⟨⟩, (t, ()), some t⟩ :
        OracleComp (unifSpec + (emptySpec + challengeSpec plainRoles zero)) _) := by
  have heven : t % 2 = 0 := by omega
  simp only [Reduction.runOutcome, Verifier.runWithCoins, Verifier.liftWorld_self,
    TwoParty.Lens.run, Generic.ProverStrategy.simulate,
    halfReduction, evenVerifier, simulateQ_pure, heven, ↓reduceIte, OptionT.run_pure,
    LawfulMonad.bind_pure_comp, LawfulApplicative.map_pure]
  rw [Interaction.TwoParty.Lens.runWith_pure]
  simp only [Interaction.TwoParty.Lens.Schedule.seq, sampler, samplerEnd,
    LawfulMonad.bind_pure_comp, LawfulMonad.pure_bind, Functor.map_map, h]
  rfl

/-- The first stage is perfectly complete from `quarterInput` to `halfInput`, for every start
state and every challenge sampler. -/
theorem quarterReduction_completeness
    (oracle : StatefulOracle unifSpec (emptySpec + challengeSpec plainRoles zero)) :
    quarterReduction.completenessWithOracle oracle quarterInput halfInput 0 := by
  let : MeasurableSpace (Outcome plainRoles zero (fun _ => ℕ × TaggedWitness) ℕ) := ⊤
  rintro n ⟨m, i⟩ ⟨(hm : m = n), (h : 4 * i.val = n)⟩
  subst hm
  change 1 - 0 ≤ 𝒟[oracle.experiment (quarterReduction.runOutcome m ⟨m, i⟩)] _
  rw [quarterReduction_runOutcome m i h]
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro obs hobs
    have hobs := StatefulOracle.support_experiment_subset _ _ hobs
    simp only [support_pure, Set.mem_singleton_iff] at hobs
    subst hobs
    exact OutputJudgement.ofPair_honest_iff.mpr
      ⟨2 * i.val, rfl, rfl, show _ ∧ _ from ⟨rfl, rfl⟩⟩

/-- The second stage is perfectly complete from `halfInput` to `anyOutput`, for every start state
and every challenge sampler. -/
theorem halfReduction_completeness
    (oracle : StatefulOracle unifSpec (emptySpec + challengeSpec plainRoles zero)) :
    halfReduction.completenessWithOracle oracle halfInput anyOutput 0 := by
  let : MeasurableSpace (Outcome plainRoles zero (fun _ => ℕ × Unit) ℕ) := ⊤
  rintro t ⟨u, j⟩ ⟨(hu : u = t), (h : 2 * j.val = t)⟩
  subst hu
  change 1 - 0 ≤ 𝒟[oracle.experiment (halfReduction.runOutcome u ⟨u, j⟩)] _
  rw [halfReduction_runOutcome u j h]
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro obs hobs
    have hobs := StatefulOracle.support_experiment_subset _ _ hobs
    simp only [support_pure, Set.mem_singleton_iff] at hobs
    subst hobs
    exact OutputJudgement.ofPair_honest_iff.mpr ⟨u, rfl, rfl, Set.mem_univ _⟩

/-- The first stage decides without ambient queries. -/
theorem quarterVerifier_verify_pure (n : ℕ) (tr : Transcript zero) :
    ∃ r, (quarterVerifier.verify n tr).run = pure r := by
  refine ⟨if n % 4 = 0 then some (n / 2) else none, ?_⟩
  change (if n % 4 = 0 then pure (n / 2) else failure : OptionT (OracleComp emptySpec) ℕ).run = _
  split <;> rfl

/-- Perfect completeness of the appended reduction, from the completeness of its two stages. -/
theorem composed_completeness (challenges :
    QueryImpl (challengeSpec plainRoles (zero.append zeroSuffix)) ProbComp) :
    composed.completenessUsing (StatefulOracle.mk _ (pure ()) impl) challenges
      quarterInput anyOutput 0 := by
  have h := Reduction.append_completeness_of_pure (protocol₁ := zero) (protocol₂ := zeroSuffix)
    (ε₁ := 0) (ε₂ := 0) quarterReduction (fun _ => halfReduction) ⟨_, pure (), impl⟩ challenges
      quarterInput halfInput anyOutput
      (fun n => quarterVerifier_verify_pure n)
      (quarterReduction_completeness _)
      (fun _ _ => halfReduction_completeness _)
  rw [add_zero] at h
  exact h

end Interactive.AppendCompletenessTests
