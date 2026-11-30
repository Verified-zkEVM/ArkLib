/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.Extractor

/-!
# Knowledge soundness

Knowledge soundness is a property of a verifier together with an extractor. One extractor must
work for every adversary and every admissible input: it preserves the model's outcome marginal,
meets its access budget, and fails to find a valid input witness on a valid acceptance with
probability at most `ε`. An explicit failed extraction remains in the bad event; rejection and
missing mass remain distinct. For general measurable spaces, the error is an upper bound on the
outer measure of the bad event.

The extraction interfaces, including the classical straight-line one, are in `Extractor.lean`.
-/

@[expose] public section

universe w

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle OracleSpec MeasureTheory
open scoped ENNReal

/-- A named extractor preserves the run, meets its access budget and rarely misses a witness. -/
def knowledgeSoundnessWith {S Obs Ctx : Type} {T : ClaimFamily Ctx} [MeasurableSpace Obs]
    (M : AdversaryModel S Obs) (input : StatementProblem S) (output : Problem T)
    [∀ stmt, MeasurableSpace (input.Witness () stmt)]
    (J : OutputJudgement Obs output)
    (I : ExtractionInterface M (input.Witness ())) (E : I.Ext) (ε : ℝ≥0∞)
    (budget : ℝ≥0∞ := 0) : Prop :=
  ∀ stmt, input.admissible () stmt → ∀ adv : M.Adv stmt,
    (I.experiment E stmt adv).map Prod.fst = M.outcome stmt adv ∧
    I.cost E stmt adv ≤ budget ∧
    I.experiment E stmt adv {z | J.valid z.1 ∧
      ∀ wit ∈ z.2, ¬ input.rel () stmt wit} ≤ ε

/-- One extractor must work for every adversary and admissible input. -/
def knowledgeSoundness {S Obs Ctx : Type} {T : ClaimFamily Ctx} [MeasurableSpace Obs]
    (M : AdversaryModel S Obs) (input : StatementProblem S) (output : Problem T)
    [∀ stmt, MeasurableSpace (input.Witness () stmt)]
    (J : OutputJudgement Obs output)
    (I : ExtractionInterface M (input.Witness ())) (ε : ℝ≥0∞)
    (budget : ℝ≥0∞ := 0) : Prop :=
  ∃ E : I.Ext, knowledgeSoundnessWith M input output J I E ε budget

end Interactive
