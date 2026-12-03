/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.LiftContext

/-!
# A reduction whose witness type depends on the statement

The statement is a natural number `n` and the witness is a number `i : Fin (n + 1)` with
`2 * i = n`. The witness type changes with the statement. The reduction takes the relation's
witness family `halfInput.Witness` as its own, so completeness uses the identity converter.
A context lens adds a Boolean tag to the statement. It projects the outer witness to the inner
one, at the projected statement, without a cast.
-/

open PFunctor PFunctor.FreeM Interactive Interaction OracleComp OracleSpec MeasureTheory
open Interactive.Oracle
open scoped ENNReal

namespace Interactive.DependentWitnessTests

open Interaction

abbrev zero : Protocol := .pure ⟨⟩

/-- Even numbers. A witness for `n` is its half, a number at most `n`. -/
@[instance_reducible] def halfInput : PromiseRelation ℕ where
  Witness n := Fin (n + 1)
  rel n i := 2 * i.val = n

/-- Tagged even numbers. A witness for `(n, b)` is the half of `n`. -/
@[instance_reducible] def taggedInput : PromiseRelation (ℕ × Bool) where
  Witness x := Fin (x.1 + 1)
  rel x i := 2 * i.val = x.1

/-- The output relation: every output number is accepted, with the trivial witness. -/
@[instance_reducible] def anyOutput : PromiseRelation ℕ where
  Witness _ := Unit
  rel _ _ := True

/-- The tagged output relation, with the trivial witness. -/
@[instance_reducible] def anyTaggedOutput : PromiseRelation (ℕ × Bool) where
  Witness _ := Unit
  rel _ _ := True

/-- Accept an even number and return it. -/
def evenVerifier : Verifier emptySpec zero ℕ (fun _ => ℕ) where
  decide n _ _ := if n % 2 = 0 then pure n else failure

/-- The honest prover doubles its witness. Its input witness type is the relation's. -/
def halfReduction : Reduction emptySpec zero ℕ halfInput.Witness (fun _ => ℕ) (fun _ => ℕ) where
  prover _ i := (pure (2 * i.val) : OracleComp (unifSpec + emptySpec) ℕ)
  verifier := evenVerifier

/-- Keep the tag beside the number. The witness projection is the identity on
`Fin (x.1 + 1)`, which is the inner witness type at the projected statement `x.1`. -/
def tagLens : ContextLens plainRoles zero (ℕ × Bool) ℕ taggedInput.Witness halfInput.Witness
    (fun _ => ℕ × Bool) (fun _ => ℕ) (fun _ => ℕ × Bool) (fun _ => ℕ) where
  stmt := { proj := Prod.fst, lift x _ t := (t, x.2) }
  wit := { proj _ i := i, lift x _ _ o := (o, x.2) }

def taggedReduction : Reduction emptySpec zero (ℕ × Bool) taggedInput.Witness
    (fun _ => ℕ × Bool) (fun _ => ℕ × Bool) :=
  halfReduction.liftContext tagLens

def init : ProbComp Unit := pure ()

def impl : QueryImpl emptySpec (StateT Unit ProbComp) := ⟨fun q => q.elim⟩

def challenges : QueryImpl (challengeSpec plainRoles zero) ProbComp := ⟨fun c => c.val.elim⟩

/-- The empty ambient and challenge interfaces of the zero-round protocol. -/
def zeroOracle : StatefulOracle unifSpec (emptySpec + challengeSpec plainRoles zero) :=
  (StatefulOracle.mk _ init impl).prod (.ofStateless challenges)

theorem halfReduction_runOutcome (n : ℕ) (i : Fin (n + 1)) (h : 2 * i.val = n) :
    halfReduction.runOutcome n i =
      (pure ⟨⟨⟩, n, some n⟩ :
        OracleComp (unifSpec + (emptySpec + challengeSpec plainRoles zero)) _) := by
  have heven : n % 2 = 0 := by omega
  simp only [Reduction.runOutcome, Verifier.runWithCoins, Verifier.liftWorld_self,
    TwoParty.Lens.run, Prover.simulate,
    halfReduction, evenVerifier, simulateQ_pure, heven, ↓reduceIte, OptionT.run_pure,
    LawfulMonad.bind_pure_comp, LawfulApplicative.map_pure]
  rw [Interaction.TwoParty.Lens.runWith_pure]
  simp only [Interaction.TwoParty.Lens.Schedule.seq, sampler, samplerEnd,
    LawfulMonad.bind_pure_comp, LawfulMonad.pure_bind, Functor.map_map, h]
  rfl

/-- Perfect completeness with the identity converter: the prover's witness is the relation's. -/
theorem halfReduction_completeness :
    halfReduction.completeness zeroOracle halfInput (anyOutput.const (Path zero))
      (fun _ o => some o) (fun _ _ _ => some ()) (fun _ i => i) 0 := by
  let : MeasurableSpace (Outcome plainRoles zero (fun _ => ℕ) (fun _ => ℕ)) := ⊤
  refine ⟨MeasurableSpace.measurableSet_top, fun n i (h : 2 * i.val = n) => ?_⟩
  change 1 - 0 ≤ 𝒟[zeroOracle.experiment (halfReduction.runOutcome n i)] _
  rw [halfReduction_runOutcome n i h]
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro obs hobs
    have hobs := StatefulOracle.support_experiment_subset _ _ hobs
    simp only [support_pure, Set.mem_singleton_iff] at hobs
    subst hobs
    exact ⟨n, rfl, rfl, (), rfl, trivial⟩

/-- The tag lens is complete. The projected witness is the same `Fin` value. -/
theorem tagLens_isComplete :
    tagLens.IsComplete taggedInput halfInput (fun _ i => i) (fun _ i => i)
      (OutputJudgement.ofOutcome (anyTaggedOutput.const (Path zero)) (fun _ o => some o)
        (fun _ _ _ => some ())).honest
      (OutputJudgement.ofOutcome (anyOutput.const (Path zero)) (fun _ o => some o)
        (fun _ _ _ => some ())).honest
      halfReduction.verifier.Compatible where
  proj_complete _ i h := ⟨i, h, rfl⟩
  lift_complete x _ _ _ o t _ := by
    rintro ⟨t', ht', ho, -⟩
    cases ht'
    exact ⟨(t, x.2), rfl, congrArg (Option.map (·, x.2)) ho, (), rfl, trivial⟩

/-- Perfect completeness of the lifted reduction, from the inner one, with dependent witnesses on
both sides. -/
theorem taggedReduction_completeness :
    taggedReduction.completeness zeroOracle taggedInput
      (anyTaggedOutput.const (Path zero)) (fun _ o => some o)
      (fun _ _ _ => some ()) (fun _ i => i) 0 :=
  Reduction.liftContext_completeness tagLens halfReduction zeroOracle
    tagLens_isComplete halfReduction_completeness

end Interactive.DependentWitnessTests
