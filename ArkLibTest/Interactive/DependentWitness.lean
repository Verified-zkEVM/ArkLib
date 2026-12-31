/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.LiftContext

/-!
# A reduction whose witness is tagged with its statement

The statement is a natural number `n`. A witness that varied with the statement, a number
`i : Fin (n + 1)` with `2 * i = n`, is now tagged with the statement it is for: the witness type
is the sigma type `HalfWitness`, and the relation asks that the tag is the statement. The
reduction takes this plain witness type, and completeness needs no witness converter.
A context lens adds a Boolean tag to the statement. It projects the outer witness to the inner
one unchanged, without a cast.
-/

open PFunctor PFunctor.FreeM Interactive Interaction OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Interactive.DependentWitnessTests

open Interaction

abbrev zero : ProtocolSpec := .pure ⟨⟩

/-- A number at most `n`, tagged with `n`. -/
abbrev HalfWitness := (n : ℕ) × Fin (n + 1)

/-- Even numbers. A witness for `n` is its half, tagged with `n`. -/
def halfInput : Set (ℕ × HalfWitness) :=
  {x | x.2.1 = x.1 ∧ 2 * x.2.2.val = x.1}

/-- Tagged even numbers. A witness for `(n, b)` is the half of `n`, tagged with `n`. -/
def taggedInput : Set ((ℕ × Bool) × HalfWitness) :=
  {x | x.2.1 = x.1.1 ∧ 2 * x.2.2.val = x.1.1}

/-- The output relation: every output number is accepted, with the trivial witness. -/
def anyOutput : Set (ℕ × Unit) := Set.univ

/-- The tagged output relation, with the trivial witness. -/
def anyTaggedOutput : Set ((ℕ × Bool) × Unit) := Set.univ

/-- Accept an even number and return it. -/
def evenVerifier : Verifier emptySpec zero ℕ ℕ where
  verify n _ := if n % 2 = 0 then pure n else failure

/-- The honest prover doubles its witness and outputs it with the trivial witness. -/
def halfReduction : Reduction emptySpec zero ℕ HalfWitness ℕ Unit where
  prover _ w := (pure (2 * w.2.val, ()) : OracleComp (unifSpec + emptySpec) (ℕ × Unit))
  verifier := evenVerifier

/-- Keep the tag beside the number. The witness projection is the identity. -/
def tagLens : ContextLens plainRoles zero (ℕ × Bool) ℕ HalfWitness HalfWitness
    (ℕ × Bool) ℕ Unit Unit where
  stmt := { proj := Prod.fst, lift x _ t := (t, x.2) }
  wit := { proj _ w := w, lift x _ _ o := ((o.1, x.2), ()) }

def taggedReduction : Reduction emptySpec zero (ℕ × Bool) HalfWitness (ℕ × Bool) Unit :=
  halfReduction.liftContext tagLens

def init : ProbComp Unit := pure ()

def impl : QueryImpl emptySpec (StateT Unit ProbComp) := ⟨fun q => q.elim⟩

def challenges : QueryImpl (challengeSpec plainRoles zero) ProbComp := ⟨fun c => c.val.elim⟩

/-- The empty ambient and challenge interfaces of the zero-round protocol. -/
def zeroOracle : StatefulOracle unifSpec (emptySpec + challengeSpec plainRoles zero) :=
  (StatefulOracle.mk _ init impl).prod (.ofStateless challenges)

theorem halfReduction_runOutcome (n : ℕ) (i : Fin (n + 1)) (h : 2 * i.val = n) :
    halfReduction.runOutcome n ⟨n, i⟩ =
      (pure ⟨⟨⟩, (n, ()), some n⟩ :
        OracleComp (unifSpec + (emptySpec + challengeSpec plainRoles zero)) _) := by
  have heven : n % 2 = 0 := by omega
  simp only [Reduction.runOutcome, Verifier.runWithCoins, Verifier.liftWorld_self,
    TwoParty.Lens.run, Generic.ProverStrategy.simulate,
    halfReduction, evenVerifier, simulateQ_pure, heven, ↓reduceIte, OptionT.run_pure,
    LawfulMonad.bind_pure_comp, LawfulApplicative.map_pure]
  rw [Interaction.TwoParty.Lens.runWith_pure]
  simp only [Interaction.TwoParty.Lens.Schedule.seq, sampler, samplerEnd,
    LawfulMonad.bind_pure_comp, LawfulMonad.pure_bind, Functor.map_map, h]
  rfl

/-- Perfect completeness without a witness converter: the prover's witness is the relation's. -/
theorem halfReduction_completeness :
    halfReduction.completenessWithOracle zeroOracle halfInput anyOutput 0 := by
  let : MeasurableSpace (Outcome plainRoles zero (fun _ => ℕ × Unit) ℕ) := ⊤
  rintro n ⟨m, i⟩ ⟨(hm : m = n), (h : 2 * i.val = n)⟩
  subst hm
  change 1 - 0 ≤ 𝒟[zeroOracle.experiment (halfReduction.runOutcome m ⟨m, i⟩)] _
  rw [halfReduction_runOutcome m i h]
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro obs hobs
    have hobs := StatefulOracle.support_experiment_subset _ _ hobs
    simp only [support_pure, Set.mem_singleton_iff] at hobs
    subst hobs
    exact OutputJudgement.ofPair_honest_iff.mpr ⟨m, rfl, rfl, Set.mem_univ _⟩

/-- The tag lens is complete. The projected witness is the same tagged value. -/
theorem tagLens_isComplete :
    tagLens.IsComplete taggedInput halfInput
      ((OutputJudgement.ofPair (roles := plainRoles) (protocol := zero)).honest anyTaggedOutput)
      ((OutputJudgement.ofPair (roles := plainRoles) (protocol := zero)).honest anyOutput)
      halfReduction.verifier.Compatible where
  proj_complete _ _ h := h
  lift_complete x _ _ _ o t _ hhonest := by
    obtain ⟨t', ht', ho, -⟩ := OutputJudgement.ofPair_honest_iff.mp hhonest
    cases Option.some.inj ht'
    exact OutputJudgement.ofPair_honest_iff.mpr
      ⟨(t, x.2), rfl, congrArg (·, x.2) ho, Set.mem_univ _⟩

/-- Perfect completeness of the lifted reduction, from the inner one, with tagged witnesses on
both sides. -/
theorem taggedReduction_completeness :
    taggedReduction.completenessWithOracle zeroOracle taggedInput anyTaggedOutput 0 :=
  Reduction.liftContext_completeness tagLens halfReduction zeroOracle
    tagLens_isComplete halfReduction_completeness

end Interactive.DependentWitnessTests
