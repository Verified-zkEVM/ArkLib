/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.LiftContext

/-!
# Context lifting on a concrete reduction

The inner reduction checks that a natural number is even and passes it on. The outer reduction
carries a Boolean tag beside the number, which the lens passes through unchanged. Perfect
completeness and soundness with error `0` of the outer reduction come from the transfers.
-/

open PFunctor PFunctor.FreeM Interactive Interaction OracleComp OracleSpec MeasureTheory
open Interactive.Oracle
open scoped ENNReal

namespace Interactive.LiftContextTests

open Interaction

abbrev zero : Protocol := .pure ⟨⟩

/-- Even numbers, with the trivial witness. -/
@[instance_reducible] def evenInput : Relation ℕ where
  Witness _ := Unit
  rel n _ := n % 2 = 0

/-- Tagged numbers whose number is even, with the trivial witness. -/
@[instance_reducible] def taggedInput : Relation (ℕ × Bool) where
  Witness _ := Unit
  rel x _ := x.1 % 2 = 0

abbrev evenOutput : Relation.Family (Path zero) (fun _ => ℕ) := evenInput.const (Path zero)

abbrev taggedOutput : Relation.Family (Path zero) (fun _ => ℕ × Bool) :=
  taggedInput.const (Path zero)

/-- Accept an even number and return it. -/
def evenVerifier : Verifier emptySpec zero ℕ (fun _ => ℕ) where
  decide n _ _ := if n % 2 = 0 then pure n else failure

/-- The honest prover returns its statement. -/
def evenReduction : Reduction emptySpec zero ℕ (fun _ => Unit) (fun _ => ℕ) (fun _ => ℕ) where
  prover n _ := (pure n : OracleComp (unifSpec + emptySpec) ℕ)
  verifier := evenVerifier

/-- Keep the tag beside the number. -/
def tagLens : ContextLens plainRoles zero (ℕ × Bool) ℕ (fun _ => Unit) (fun _ => Unit)
    (fun _ => ℕ × Bool) (fun _ => ℕ)
    (fun _ => ℕ × Bool) (fun _ => ℕ) where
  stmt := { proj := Prod.fst, lift x _ t := (t, x.2) }
  wit := { proj _ w := w, lift x _ _ o := (o, x.2) }

def taggedReduction : Reduction emptySpec zero (ℕ × Bool) (fun _ => Unit) (fun _ => ℕ × Bool)
    (fun _ => ℕ × Bool) :=
  evenReduction.liftContext tagLens

def init : ProbComp Unit := pure ()

def impl : QueryImpl emptySpec (StateT Unit ProbComp) where
  toFun q := q.elim

def challenges : QueryImpl (challengeSpec plainRoles zero) ProbComp where
  toFun c := c.val.elim

/-- The empty ambient and challenge interfaces of the zero-round protocol. -/
def zeroOracle : StatefulOracle unifSpec (emptySpec + challengeSpec plainRoles zero) :=
  (StatefulOracle.mk _ init impl).prod (.ofStateless challenges)

/-! ### The inner reduction -/

theorem evenReduction_runOutcome (n : ℕ) (w : Unit) (h : n % 2 = 0) :
    evenReduction.runOutcome n w =
      (pure ⟨⟨⟩, n, some n⟩ :
        OracleComp (unifSpec + (emptySpec + challengeSpec plainRoles zero)) _) := by
  simp only [Reduction.runOutcome, Verifier.runWithCoins, Verifier.liftWorld_self,
    TwoParty.Lens.run, Generic.ProverStrategy.simulate, evenReduction,
    evenVerifier, simulateQ_pure, h, ↓reduceIte, OptionT.run_pure, LawfulMonad.bind_pure_comp,
    LawfulApplicative.map_pure]
  rw [Interaction.TwoParty.Lens.runWith_pure]
  simp only [Interaction.TwoParty.Lens.Schedule.seq, sampler, samplerEnd,
    LawfulMonad.bind_pure_comp, LawfulMonad.pure_bind, Functor.map_map]
  rfl

theorem evenReduction_completeness :
    evenReduction.completeness zeroOracle evenInput evenOutput (fun _ o => some o)
      (fun _ _ _ => some ()) (fun _ w => w) 0 := by
  let : MeasurableSpace (Outcome plainRoles zero (fun _ => ℕ) (fun _ => ℕ)) := ⊤
  intro n w (h : n % 2 = 0)
  change 1 - 0 ≤ 𝒟[zeroOracle.experiment (evenReduction.runOutcome n w)] _
  rw [evenReduction_runOutcome n w h]
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro obs hobs
    have hobs := StatefulOracle.support_experiment_subset _ _ hobs
    simp only [support_pure, Set.mem_singleton_iff] at hobs
    subst hobs
    exact ⟨n, rfl, rfl, (), rfl, h⟩

theorem evenVerifier_soundness :
    evenVerifier.soundness zeroOracle evenInput.language evenOutput.language 0 := by
  rw [Verifier.soundness_iff_soundnessUsing]
  intro ProverOut n hlang p
  refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun obs hobs => ?_)
  rintro ⟨t, ht, -⟩
  let verifier := evenVerifier.liftWorld (ambient := unifSpec + ([]ₒ : OracleSpec PEmpty))
  have hstage := StatefulOracle.support_experiment_subset zeroOracle
    (simulateQ QueryImpl.reassocRight (verifier.run n p)) hobs
  have hrun := support_simulateQ_subset QueryImpl.reassocRight (verifier.run n p) hstage
  obtain ⟨v, hv⟩ := (verifier.compatible_of_mem_support_run n p hrun ht).of_liftWorld_coins
  have hodd : ¬ n % 2 = 0 := fun h => hlang ⟨(), h⟩
  simp [evenVerifier, hodd] at hv

/-! ### The lifted reduction, through the transfers -/

theorem tagLens_isSound :
    tagLens.stmt.IsSound taggedInput.language evenInput.language taggedOutput.language
      evenOutput.language evenVerifier.Compatible where
  proj_sound _ hlang := fun ⟨w, hw⟩ => hlang ⟨w, hw⟩
  lift_sound _ _ _ _ _ := fun ⟨w, hw⟩ => ⟨w, hw⟩

theorem tagLens_isComplete :
    tagLens.IsComplete taggedInput evenInput (fun _ w => w) (fun _ w => w)
      (OutputJudgement.ofOutcome taggedOutput (fun _ o => some o) (fun _ _ _ => some ())).honest
      (OutputJudgement.ofOutcome evenOutput (fun _ o => some o) (fun _ _ _ => some ())).honest
      evenReduction.verifier.Compatible where
  proj_complete _ w h := ⟨w, h, rfl⟩
  lift_complete x _ _ _ o t _ := by
    rintro ⟨t', ht', ho, _, _, hrel⟩
    cases ht'
    exact ⟨(t, x.2), rfl, congrArg (Option.map (·, x.2)) ho, (), rfl, hrel⟩

/-- Perfect completeness of the lifted reduction, from the inner one. -/
theorem taggedReduction_completeness :
    taggedReduction.completeness zeroOracle taggedInput taggedOutput (fun _ o => some o)
      (fun _ _ _ => some ()) (fun _ w => w) 0 :=
  Reduction.liftContext_completeness tagLens evenReduction zeroOracle
    tagLens_isComplete evenReduction_completeness

/-- Soundness with error `0` of the lifted verifier, from the inner one. -/
theorem taggedVerifier_soundness :
    taggedReduction.verifier.soundness zeroOracle taggedInput.language taggedOutput.language 0 :=
  Verifier.liftContext_soundness tagLens.stmt evenVerifier zeroOracle tagLens_isSound
    evenVerifier_soundness

/-- The lifted run is the inner run with the tag attached. -/
example (n : ℕ) (b : Bool) (h : n % 2 = 0) :
    taggedReduction.runOutcome (n, b) () =
      (pure ⟨⟨⟩, (n, b), some (n, b)⟩ :
        OracleComp (unifSpec + (emptySpec + challengeSpec plainRoles zero)) _) := by
  rw [taggedReduction, Reduction.liftContext_runOutcome]
  change _ <$> evenReduction.runOutcome n () = _
  rw [evenReduction_runOutcome n () h]
  rfl

end Interactive.LiftContextTests
