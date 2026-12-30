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
open scoped ENNReal

namespace Interactive.LiftContextTests

open Interaction

abbrev zero : ProtocolSpec := .pure ⟨⟩

/-- Even numbers, with the trivial witness. -/
def evenInput : Set (ℕ × Unit) := {x | x.1 % 2 = 0}

/-- Tagged numbers whose number is even, with the trivial witness. -/
def taggedInput : Set ((ℕ × Bool) × Unit) := {x | x.1.1 % 2 = 0}

abbrev evenOutput : Set (ℕ × Unit) := evenInput

abbrev taggedOutput : Set ((ℕ × Bool) × Unit) := taggedInput

/-- The even numbers. -/
def evenLanguage : Set ℕ := {n | n % 2 = 0}

/-- The tagged numbers whose number is even. -/
def taggedLanguage : Set (ℕ × Bool) := {x | x.1 % 2 = 0}

/-- Accept an even number and return it. -/
def evenVerifier : Verifier emptySpec zero ℕ ℕ where
  verify n _ := if n % 2 = 0 then pure n else failure

/-- The honest prover returns its statement with the trivial witness. -/
def evenReduction : Reduction emptySpec zero ℕ Unit ℕ Unit where
  prover n _ := (pure (n, ()) : OracleComp (unifSpec + emptySpec) (ℕ × Unit))
  verifier := evenVerifier

/-- Keep the tag beside the number. -/
def tagLens : ContextLens plainRoles zero (ℕ × Bool) ℕ Unit Unit (ℕ × Bool) ℕ Unit Unit where
  stmt := { proj := Prod.fst, lift x _ t := (t, x.2) }
  wit := { proj _ w := w, lift x _ _ o := ((o.1, x.2), o.2) }

def taggedReduction : Reduction emptySpec zero (ℕ × Bool) Unit (ℕ × Bool) Unit :=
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
      (pure ⟨⟨⟩, (n, ()), some n⟩ :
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
    evenReduction.completenessWithOracle zeroOracle evenInput evenOutput 0 := by
  let : MeasurableSpace (Outcome plainRoles zero (fun _ => ℕ × Unit) ℕ) := ⊤
  intro n w (h : n % 2 = 0)
  change 1 - 0 ≤ 𝒟[zeroOracle.experiment (evenReduction.runOutcome n w)] _
  rw [evenReduction_runOutcome n w h]
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro obs hobs
    have hobs := StatefulOracle.support_experiment_subset _ _ hobs
    simp only [support_pure, Set.mem_singleton_iff] at hobs
    subst hobs
    exact OutputJudgement.ofPair_honest_iff.mpr ⟨n, rfl, rfl, h⟩

theorem evenVerifier_nonAdaptiveSoundness :
    evenVerifier.nonAdaptiveSoundnessWithOracle zeroOracle evenLanguage evenLanguage 0 := by
  rw [Verifier.nonAdaptiveSoundness_iff_nonAdaptiveSoundnessWithRun]
  intro ProverOut n hlang p
  refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun obs hobs => ?_)
  rintro ⟨t, ht, -⟩
  let verifier := evenVerifier.liftWorld (ambient := unifSpec + ([]ₒ : OracleSpec PEmpty))
  have hstage := StatefulOracle.support_experiment_subset zeroOracle
    (simulateQ QueryImpl.reassocRight (verifier.run n p)) hobs
  have hrun := support_simulateQ_subset QueryImpl.reassocRight (verifier.run n p) hstage
  obtain ⟨v, hv⟩ := (verifier.compatible_of_mem_support_run n p hrun ht).of_liftWorld_coins
  have hodd : ¬ n % 2 = 0 := hlang
  simp [evenVerifier, hodd] at hv

/-! ### The lifted reduction, through the transfers -/

theorem tagLens_isSound :
    tagLens.stmt.IsSound taggedLanguage evenLanguage taggedLanguage evenLanguage
      evenVerifier.Compatible where
  proj_sound _ hlang := hlang
  lift_sound _ _ _ _ _ h := h

theorem tagLens_isComplete :
    tagLens.IsComplete taggedInput evenInput
      ((OutputJudgement.ofPair (roles := plainRoles) (protocol := zero)).honest taggedOutput)
      ((OutputJudgement.ofPair (roles := plainRoles) (protocol := zero)).honest evenOutput)
      evenReduction.verifier.Compatible where
  proj_complete _ _ h := h
  lift_complete x _ _ _ o t _ hhonest := by
    obtain ⟨t', ht', ho, hrel⟩ := OutputJudgement.ofPair_honest_iff.mp hhonest
    cases Option.some.inj ht'
    exact OutputJudgement.ofPair_honest_iff.mpr
      ⟨(t, x.2), rfl, congrArg (·, x.2) ho, hrel⟩

/-- Perfect completeness of the lifted reduction, from the inner one. -/
theorem taggedReduction_completeness :
    taggedReduction.completenessWithOracle zeroOracle taggedInput taggedOutput 0 :=
  Reduction.liftContext_completeness tagLens evenReduction zeroOracle
    tagLens_isComplete evenReduction_completeness

/-- Soundness with error `0` of the lifted verifier, from the inner one. -/
theorem taggedVerifier_nonAdaptiveSoundness :
    taggedReduction.verifier.nonAdaptiveSoundnessWithOracle zeroOracle
      taggedLanguage taggedLanguage 0 :=
  Verifier.liftContext_nonAdaptiveSoundness tagLens.stmt evenVerifier zeroOracle tagLens_isSound
    evenVerifier_nonAdaptiveSoundness

/-- The lifted run is the inner run with the tag attached. -/
example (n : ℕ) (b : Bool) (h : n % 2 = 0) :
    taggedReduction.runOutcome (n, b) () =
      (pure ⟨⟨⟩, ((n, b), ()), some (n, b)⟩ :
        OracleComp (unifSpec + (emptySpec + challengeSpec plainRoles zero)) _) := by
  rw [taggedReduction, Reduction.liftContext_runOutcome]
  change _ <$> evenReduction.runOutcome n () = _
  rw [evenReduction_runOutcome n () h]
  rfl

end Interactive.LiftContextTests
