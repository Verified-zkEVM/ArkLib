/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Security.Composition.Completeness

/-!
# Completeness of a two-stage reduction with a dependent middle witness

The input statement is a number `n` with a witness `i : Fin (n + 1)` such that `4 * i = n`.

* The first stage accepts a multiple of 4 and outputs its half. Its prover hands over the
  intermediate statement `2 * i` together with the witness `i : Fin (2 * i + 1)`. The type of
  that witness depends on the intermediate statement.
* The second stage is the halving reduction of `DependentWitness.lean`: it accepts an even
  number `t` with a witness `j : Fin (t + 1)` such that `2 * j = t`.

Both stages are perfectly complete. `Reduction.append_completeness_of_pure` composes the two
proofs into perfect completeness of the appended reduction, without running the composed
reduction by hand.
-/

open PFunctor PFunctor.FreeM Interactive Interaction OracleComp OracleSpec MeasureTheory
open Interactive.Oracle
open scoped ENNReal

namespace Interactive.AppendCompletenessTests

open Interaction

abbrev zero : Protocol := .pure ⟨⟩

/-- The suffix protocol at every prefix path. -/
abbrev zeroSuffix : Path zero → Protocol := fun _ => zero

/-- Multiples of 4. A witness for `n` is its quarter, a number at most `n`. -/
@[instance_reducible] def quarterInput : PromiseRelation ℕ where
  Witness n := Fin (n + 1)
  rel n i := 4 * i.val = n

/-- Even numbers. A witness for `t` is its half, a number at most `t`. -/
@[instance_reducible] def halfInput : PromiseRelation ℕ where
  Witness t := Fin (t + 1)
  rel t j := 2 * j.val = t

/-- Every output number is accepted, with the trivial witness. -/
@[instance_reducible] def anyOutput : PromiseRelation ℕ where
  Witness _ := Unit
  rel _ _ := True

/-- The prover output of the first stage: an intermediate statement `t` and a witness for it,
whose type depends on `t`. -/
abbrev Handover : Transcript plainSig zero → Type := fun _ => (t : ℕ) × Fin (t + 1)

/-- Accept a multiple of 4 and output its half. -/
def quarterVerifier : Verifier emptySpec zero ℕ (fun _ => ℕ) where
  decide n _ _ := if n % 4 = 0 then pure (n / 2) else failure

/-- The first stage. The prover hands over `2 * i` with the witness `i`. -/
def quarterReduction :
    Reduction emptySpec zero ℕ quarterInput.Witness (fun _ => ℕ) Handover where
  prover _ i := (pure ⟨2 * i.val, ⟨i.val, by omega⟩⟩ : OracleComp emptySpec _)
  verifier := quarterVerifier

/-- Accept an even number and output it. -/
def evenVerifier : Verifier emptySpec zero ℕ (fun _ => ℕ) where
  decide t _ _ := if t % 2 = 0 then pure t else failure

/-- The second stage. The prover doubles its witness. -/
def halfReduction :
    Reduction emptySpec zero ℕ halfInput.Witness (fun _ => ℕ) (fun _ => ℕ) where
  prover _ j := (pure (2 * j.val) : OracleComp emptySpec ℕ)
  verifier := evenVerifier

/-- The two stages, appended. -/
def composed :
    Reduction emptySpec (zero.append zeroSuffix) ℕ quarterInput.Witness
      (splitFamily fun _ _ => ℕ) (splitOut fun _ _ => ℕ) :=
  quarterReduction.append fun _ => halfReduction

def impl : QueryImpl emptySpec (StateT Unit ProbComp) := fun q => q.elim

/-- Read the witness handed over by the first stage, at the accepted statement. On an honest
outcome the two statements agree and the reader returns the handed-over witness. -/
def readMiddle (obs : Outcome plainSig zero Handover (fun _ => ℕ)) (t : ℕ) (_ : obs.2.2 = some t) :
    Fin (t + 1) :=
  ⟨obs.2.1.2.val % (t + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem quarterReduction_runOutcome (n : ℕ) (i : Fin (n + 1)) (h : 4 * i.val = n) :
    quarterReduction.runOutcome n i =
      (pure ⟨⟨⟩, ⟨2 * i.val, ⟨i.val, by omega⟩⟩, some (2 * i.val)⟩ :
        OracleComp (emptySpec + challengeSpec plainSig zero) _) := by
  have hmod : n % 4 = 0 := by omega
  have hhalf : n / 2 = 2 * i.val := by omega
  simp only [Reduction.runOutcome, Verifier.run, TwoParty.Lens.run, Prover.simulate,
    quarterReduction, quarterVerifier, simulateQ_pure, hmod, ↓reduceIte, OptionT.run_pure,
    liftComp_eq_liftM, _root_.liftM_pure, LawfulMonad.bind_pure_comp, LawfulApplicative.map_pure]
  erw [Interaction.TwoParty.Lens.runWith_done]
  simp only [Interaction.TwoParty.Lens.Schedule.seq, Displayed.pure_eq, sampler, samplerEnd,
    LawfulMonad.bind_pure_comp, LawfulMonad.pure_bind, Functor.map_map, hhalf]
  rfl

theorem halfReduction_runOutcome (t : ℕ) (j : Fin (t + 1)) (h : 2 * j.val = t) :
    halfReduction.runOutcome t j =
      (pure ⟨⟨⟩, t, some t⟩ : OracleComp (emptySpec + challengeSpec plainSig zero) _) := by
  have heven : t % 2 = 0 := by omega
  simp only [Reduction.runOutcome, Verifier.run, TwoParty.Lens.run, Prover.simulate,
    halfReduction, evenVerifier, simulateQ_pure, heven, ↓reduceIte, OptionT.run_pure,
    liftComp_eq_liftM, _root_.liftM_pure, LawfulMonad.bind_pure_comp, LawfulApplicative.map_pure]
  erw [Interaction.TwoParty.Lens.runWith_done]
  simp only [Interaction.TwoParty.Lens.Schedule.seq, Displayed.pure_eq, sampler, samplerEnd,
    LawfulMonad.bind_pure_comp, LawfulMonad.pure_bind, Functor.map_map, h]
  rfl

/-- The first stage is perfectly complete from `quarterInput` to `halfInput`, for every start
state and every challenge sampler. -/
theorem quarterReduction_completeness {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl emptySpec (StateT σ ProbComp))
    (challenges : QueryImpl (challengeSpec plainSig zero) ProbComp) :
    quarterReduction.completeness init impl challenges quarterInput (halfInput.const (Path zero))
      (fun _ o => o.1) readMiddle (fun _ i => i) 0 := by
  let : MeasurableSpace (Outcome plainSig zero Handover (fun _ => ℕ)) := ⊤
  refine ⟨MeasurableSpace.measurableSet_top, fun n i (h : 4 * i.val = n) => ?_⟩
  change 1 - 0 ≤ 𝒟[experiment init impl challenges (quarterReduction.runOutcome n i)] _
  rw [quarterReduction_runOutcome n i h]
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro obs hobs
    have hobs := support_experiment_subset _ _ _ _ hobs
    simp only [support_pure, Set.mem_singleton_iff] at hobs
    subst hobs
    refine ⟨2 * i.val, rfl, rfl, ?_⟩
    change 2 * ((i.val % (2 * i.val + 1))) = 2 * i.val
    rw [Nat.mod_eq_of_lt (by omega)]

/-- The second stage is perfectly complete from `halfInput` to `anyOutput`, for every start state
and every challenge sampler. -/
theorem halfReduction_completeness {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl emptySpec (StateT σ ProbComp))
    (challenges : QueryImpl (challengeSpec plainSig zero) ProbComp) :
    halfReduction.completeness init impl challenges halfInput (anyOutput.const (Path zero))
      (fun _ o => o) (fun _ _ _ => ()) (fun _ j => j) 0 := by
  let : MeasurableSpace (Outcome plainSig zero (fun _ => ℕ) (fun _ => ℕ)) := ⊤
  refine ⟨MeasurableSpace.measurableSet_top, fun t j (h : 2 * j.val = t) => ?_⟩
  change 1 - 0 ≤ 𝒟[experiment init impl challenges (halfReduction.runOutcome t j)] _
  rw [halfReduction_runOutcome t j h]
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro obs hobs
    have hobs := support_experiment_subset _ _ _ _ hobs
    simp only [support_pure, Set.mem_singleton_iff] at hobs
    subst hobs
    exact ⟨t, rfl, rfl, trivial⟩

/-- The first stage decides without ambient queries. -/
theorem quarterVerifier_decide_pure (n : ℕ) (p : Path zero) (v : PlainView zero p) :
    ∃ r, (quarterVerifier.decide n p v).run = pure r := by
  refine ⟨if n % 4 = 0 then some (n / 2) else none, ?_⟩
  change (if n % 4 = 0 then pure (n / 2) else failure : OptionT (OracleComp emptySpec) ℕ).run = _
  split <;> rfl

/-- On an honest prefix outcome, reading the middle witness returns the handed-over one. -/
theorem readMiddle_glue (tr : Transcript plainSig zero) (t : ℕ) (w : Fin (t + 1)) :
    readMiddle ⟨tr, ⟨t, w⟩, some t⟩ t rfl = w :=
  Fin.ext (Nat.mod_eq_of_lt w.isLt)

/-- Perfect completeness of the appended reduction, from the completeness of its two stages. -/
theorem composed_completeness (challenges :
    QueryImpl (challengeSpec plainSig (zero.append zeroSuffix)) ProbComp) :
    composed.completeness (pure ()) impl challenges quarterInput
      (splitRelation fun _ => anyOutput.const (Path zero))
      (splitReadStatement fun _ _ o => o) (splitReadWitness _ fun _ _ _ _ => ())
      (fun _ i => i) 0 := by
  have h := Reduction.append_completeness_of_pure (s₁ := zero) (s₂ := zeroSuffix)
    (W := quarterInput.Witness) (T := fun _ => ℕ) (W₂ := fun _ t => Fin (t + 1))
    (U := fun _ _ => ℕ) (Out := fun _ _ => ℕ) (ε₁ := 0) (ε₂ := 0) quarterReduction
      (fun _ => halfReduction) (pure ()) impl challenges quarterInput
      (halfInput.const (Path zero)) (fun _ => anyOutput.const (Path zero)) readMiddle
      (fun _ _ o => o) (fun _ _ _ _ => ()) (fun _ i => i) (fun _ _ j => j)
      (fun n => quarterVerifier_decide_pure n)
      (fun tr t w _ => readMiddle_glue tr t w)
      (quarterReduction_completeness _ _ _)
      (fun _ _ => halfReduction_completeness _ _ _)
  rw [add_zero] at h
  exact h

end Interactive.AppendCompletenessTests
