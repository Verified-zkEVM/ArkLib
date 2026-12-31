/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
import ArkLib.Interactive.Security.MeasuredKnowledgeSoundness
import PolyFun.PFunctor.Free.Cost.Count

/-!
# What a budget of the straight-line measured form bounds

The cost type of `Verifier.nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle` is a parameter.
These tests fix what a budget says at different cost types.

1. **Prices can cancel.** With prices `1` and `-1` in `ℤ`, one named extractor meets the whole
   contract at error and budget `0`, for a program with exactly `2 * n` operations and every `n`.
   The same game exercises `mono` and `mapCost` for a plain verifier.
2. **Nonzero prices at a counting cost type count operations.** With finitely many kinds and no
   price `0`, the budget bounds the length of every completed path.
3. **The budget covers every path.** The contract rejects the budget `1` for a program whose own run
   costs one, because another permitted answer leads to a path that costs two. The extractor and
   its error are the ones of item 1. The contract also rejects a program that does not compute the
   extractor, at every budget.
4. **A program with no operations can fail a budget.** It fails the budget `0` at a cost type where
   `0 ≤ 0` is false, and the budget `-1` at `ℤ`.
5. **No total with unit weights on all count vectors over `ℕ`.** No monotone additive map from
   `ℕ → ℕ` to `ℕ` gives weight one to every kind.

Parts of this file were produced with Claude Code (Anthropic).
-/

open Interactive Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
  MeasureTheory
open scoped ENNReal

namespace Interactive.MeasuredKnowledgeSoundnessTests

/-! ## Prices that cancel -/

section Signed

local instance (node : ChallengeNode plainRoles ProtocolSpec.done) :
    SampleableType (challengeSpec plainRoles ProtocolSpec.done node) :=
  node.val.elim

/-- No ambient oracle, and no challenges to draw. -/
def oracle : StatefulOracle unifSpec
    (([]ₒ : OracleSpec PEmpty) + challengeSpec plainRoles ProtocolSpec.done) :=
  (StatefulOracle.ofStateless ⟨fun query => query.elim⟩).prod
    (.fresh (challengeSpec plainRoles ProtocolSpec.done))

/-- The verifier that always accepts. -/
def acceptAll : Verifier ([]ₒ : OracleSpec PEmpty) ProtocolSpec.done Unit Unit where
  verify _ _ := pure ()

abbrev unitDecoder : Extractor.OutputDecoder (roles := plainRoles) (protocol := ProtocolSpec.done)
    (ProverOut := fun _ => Unit) Unit Unit :=
  Extractor.OutputDecoder.unit

def unitExtractor : Extractor.StraightLine ([]ₒ : OracleSpec PEmpty) ProtocolSpec.done Unit Unit
    Unit := fun _ _ _ _ _ => OptionT.mk (pure (some ()))

/-- `n` pairs of operations. -/
def pairs : ℕ → FreeM ⟨Bool, fun _ => Unit⟩ (Option Unit)
  | 0 => pure (some ())
  | n + 1 => .liftBind true fun _ => .liftBind false fun _ => pairs n

/-- The program `pairs n`, with prices `1` and `-1`. No operation has price `0`. -/
def signedProgram (n : ℕ) : MeasuredProgram Unit (Option Unit) ℤ where
  View := Unit
  view := id
  Op := Bool
  spec _ _ := Unit
  program _ := pairs n
  answer _ _ := ()
  cost op := if op then 1 else -1

theorem signedProgram_cost_ne_zero (n : ℕ) (op : Bool) : (signedProgram n).cost op ≠ 0 := by
  cases op <;> simp [signedProgram]

theorem run_signedProgram (n : ℕ) : (signedProgram n).run () = some () := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- Every completed path has exactly `2 * n` operations. -/
theorem length_pairs (n : ℕ) (p : Path (pairs n)) : Path.length (pairs n) p = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Path.length (pairs n) p.2.2 + 1 + 1 = _
    rw [ih]
    omega

theorem signedProgram_costAtMost_zero (n : ℕ) : (signedProgram n).CostAtMost 0 := by
  intro v p
  suffices ∀ (m : ℕ) (q : Path (pairs m)),
      Path.charge (signedProgram n).cost (pairs m) q = 0 from le_of_eq (this n p)
  intro m q
  induction m with
  | zero => rfl
  | succ m ih =>
    change 1 + (-1 + Path.charge (signedProgram n).cost (pairs m) q.2.2) = 0
    rw [ih]
    norm_num

/-- The whole contract at error `0` and budget `0`, for a program with `2 * n` operations. -/
theorem signedProgram_knowledgeSoundness (n : ℕ) :
    acceptAll.nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle oracle Set.univ Set.univ
      unitDecoder unitExtractor 0 (fun _ _ => signedProgram n) (fun _ _ => (0 : ℤ)) := by
  let : MeasurableSpace (Outcome plainRoles ProtocolSpec.done (fun _ => Unit) Unit ×
    Option Unit) := ⊤
  refine ⟨AdversaryModel.knowledgeSoundnessWithExtractor_ofFamily_iff.mpr fun stmt prover =>
    ⟨nonAdaptiveStraightLine_marginal Unit acceptAll oracle unitDecoder.witness unitExtractor stmt
      prover (SubSpec.identity _), le_rfl, ?_⟩, ?_, fun _ _ => signedProgram_costAtMost_zero n⟩
  · refine (evalDist.apply_eq_zero_of_disjoint_support _ MeasurableSpace.measurableSet_top
      ?_).trans_le bot_le
    rintro ⟨obs, extracted⟩ hz ⟨⟨stmtOut, haccept, wit, hwit, -⟩, hbad⟩
    simp only [StatefulOracle.experiment, StatefulOracle.runGame, mem_support_bind_iff] at hz
    obtain ⟨state, -, hz⟩ := hz
    obtain ⟨-, -, hextract⟩ := mem_support_extractionGame acceptAll unitDecoder.witness
      unitExtractor stmt prover (SubSpec.identity _) (support_simulateQ_run'_subset _ _ state hz)
    obtain ⟨_, _, hE⟩ := (hextract stmtOut haccept).2 wit hwit
    simp only [unitExtractor, OptionT.run_mk, support_pure, Set.mem_singleton_iff] at hE
    exact hbad () (by rw [hE]; simp) trivial
  · rintro _ _ ⟨⟩ _ _
    rw [run_signedProgram]
    rfl

/-- `mapCost` and `mono` for a plain verifier, with a larger error and a larger budget. -/
example (n : ℕ) :
    acceptAll.nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle oracle Set.univ Set.univ
      unitDecoder unitExtractor 1 (fun _ _ => (signedProgram n).mapCost (AddMonoidHom.mulLeft 3))
      (fun _ _ => (8 : ℤ)) :=
  Verifier.nonAdaptiveKnowledgeSoundnessWithResources.mono
    (Verifier.nonAdaptiveKnowledgeSoundnessWithResources.mapCost
      (signedProgram_knowledgeSoundness n) (AddMonoidHom.mulLeft (3 : ℤ))
      fun _ _ h => mul_le_mul_of_nonneg_left h (by decide)) zero_le_one fun _ _ => by simp

/-! ## Paths that the run does not take -/

/-- A program that stops after one operation on its own answer, and makes a second operation on the
other answer. -/
def branching : MeasuredProgram Unit (Option Unit) ℕ where
  View := Unit
  view := id
  Op := Unit
  spec _ _ := Bool
  program _ := .liftBind () fun again =>
    if again then .liftBind () fun _ => pure (some ()) else pure (some ())
  answer _ _ := false
  cost _ := 1

/-- The program's own run costs one. -/
example : Path.charge branching.cost (branching.program ())
    (Path.ofHandler (branching.answer ()) _) = 1 := rfl

/-- The program realizes `unitExtractor`, so only the budget can fail below. -/
theorem unitExtractor_realizedBy_branching :
    unitExtractor.RealizedBy (fun _ _ => branching) := by
  rintro _ _ ⟨⟩ _ _
  rfl

/-- **Rejected case.** The contract fails at budget `1`, although the program computes the extractor
and its own run costs one. -/
theorem not_branching_knowledgeSoundness :
    ¬ acceptAll.nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle oracle Set.univ Set.univ
      unitDecoder unitExtractor 0 (fun _ _ => branching) (fun _ _ => 1) := fun h =>
  (show ¬ (2 : ℕ) ≤ 1 by decide) (h.2.2 () ⟨⟩ () ⟨true, ⟨true, ⟨⟩⟩⟩)

/-- The contract holds for the same program at budget `2`. -/
example :
    acceptAll.nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle oracle Set.univ Set.univ
      unitDecoder unitExtractor 0 (fun _ _ => branching) (fun _ _ => 2) :=
  ⟨(signedProgram_knowledgeSoundness 0).1, unitExtractor_realizedBy_branching, by
    rintro _ _ _ ⟨_ | _, p⟩
    · exact (by decide : (1 : ℕ) ≤ 2)
    · exact le_refl (2 : ℕ)⟩

/-- **Rejected case.** The contract fails for a program that does not compute the extractor, at
every budget. -/
theorem not_knowledgeSoundness_of_not_realizedBy (budget : ℕ) :
    ¬ acceptAll.nonAdaptiveKnowledgeSoundnessWithResourcesWithOracle oracle Set.univ Set.univ
      unitDecoder unitExtractor 0 (fun _ _ => MeasuredProgram.ofFun fun _ => none)
      (fun _ _ => budget) := by
  intro h
  have hrun := congrArg support (h.2.1 () ⟨⟩ () [] [])
  simp [unitExtractor, MeasuredProgram.run, MeasuredProgram.ofFun] at hrun

end Signed

/-! ## Prices that count operations -/

/-- With finitely many kinds and no price `0`, the total of the budget bounds the number of
operations on every completed path of every view. -/
example {Kind Input Result : Type} [Fintype Kind] (M : MeasuredProgram Input Result (Kind → ℕ))
    (hprice : ∀ op, M.cost op ≠ 0) {budget : Kind → ℕ} (h : M.CostAtMost budget) (v : M.View)
    (p : Path (M.program v)) : Path.length (M.program v) p ≤ ∑ kind, budget kind := by
  simpa using Path.length_le_total hprice (h v p)

/-! ## The budget zero and the order of the cost type -/

/-- A cost type with one element and an empty comparison. -/
inductive Unordered
  | zero

instance : Zero Unordered := ⟨.zero⟩
instance : Add Unordered := ⟨fun _ _ => .zero⟩
instance : LE Unordered := ⟨fun _ _ => False⟩

example : ¬ (MeasuredProgram.ofFun (ω := Unordered) (id : Unit → Unit)).CostAtMost 0 :=
  fun h => h () ⟨⟩

example : ¬ (MeasuredProgram.ofFun (ω := ℤ) (id : Unit → Unit)).CostAtMost (-1) := fun h =>
  (by decide : ¬ (0 : ℤ) ≤ -1) (h () ⟨⟩)

/-! ## Totals over infinitely many kinds -/

/-- No monotone additive map from counts over `ℕ` to `ℕ` gives weight one to every kind: the
constant count `1` would have a total above every natural number. -/
theorem not_exists_total (φ : (ℕ → ℕ) →+ ℕ) (hφ : Monotone φ)
    (hunit : ∀ kind, φ (Pi.single kind 1) = 1) : False := by
  have hsum (n : ℕ) : φ (∑ kind ∈ Finset.range n, Pi.single kind 1) = n := by
    simp [map_sum, hunit]
  have hle : ∑ kind ∈ Finset.range (φ 1 + 1), Pi.single kind 1 ≤ (1 : ℕ → ℕ) := by
    intro i
    simp only [Finset.sum_apply, Finset.sum_pi_single, Pi.one_apply]
    split <;> omega
  exact Nat.not_succ_le_self _ ((hsum _).symm.trans_le (hφ hle))

/--
info: 'Interactive.MeasuredKnowledgeSoundnessTests.signedProgram_knowledgeSoundness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signedProgram_knowledgeSoundness

end Interactive.MeasuredKnowledgeSoundnessTests
