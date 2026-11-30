/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.Extractor

/-!
# Knowledge soundness

Knowledge soundness is a property of the verifier together with an extractor: whenever a prover
makes the verifier accept, the extractor can find a witness for the input. In the papers, `V` is
knowledge sound for relations `R_in`, `R_out` with error `ε` if there is an extractor `E` such
that for every input `x` and every prover `P*`,
```text
Pr[ V accepts with x', P* outputs w' with (x', w') ∈ R_out,
    and E outputs no w with (x, w) ∈ R_in ]  ≤  ε.
```
The legacy layer states the same thing as `Verifier.knowledgeSoundness` in
`ArkLib/OracleReduction/Security/Basic.lean`.

## From the paper to the Lean definition

* **The extractor.** `E : I.Ext` for an `ExtractionInterface` `I` (`Security/Extractor.lean`).
  The interface fixes what an extractor may see, such as the transcript and the query logs, and
  gives the joint distribution `I.experiment E stmt adv` of the run's outcome and the
  extractor's result, an `Option` witness.
* **Inputs.** Every admissible input `stmt`, true or false. Admissibility is the input promise
  of `Security/Soundness.lean`.
* **Same run.** `(I.experiment E stmt adv).map Prod.fst = M.outcome stmt adv`. The run inside
  the extraction experiment has the same distribution as the run alone. Without this an
  extractor could lose the accepting runs it cannot explain.
* **Cost.** `I.cost E stmt adv ≤ budget`. A straight-line extractor never reruns the prover and
  has cost `0`, the default budget.
* **The event.** `J.valid z.1 ∧ ∀ wit ∈ z.2, ¬ input.rel () stmt wit`. The verifier accepts with
  a valid output (`OutputJudgement.valid`) and the extractor returns `none` or a wrong witness.
  A rejected run is never in the event.
* **The bound.** The event has probability at most `ε`, as an outer measure for a general model.

The quantifier order matches the paper: `knowledgeSoundness` asks for one extractor, and
`knowledgeSoundnessWith` states the conditions for every admissible input and adversary.
-/
@[expose] public section

universe w

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle OracleSpec MeasureTheory
open scoped ENNReal

/-- The extractor `E` works for every admissible input `stmt` and adversary `adv`. Three
conditions hold: the extraction experiment keeps the run's distribution, `E` stays within
`budget`, and the bad event has probability at most `ε`. In the bad event the verifier accepts
a valid output and `E` finds no valid input witness. -/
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

/-- Knowledge soundness: some extractor of the interface `I` satisfies
`knowledgeSoundnessWith`. The extractor is chosen before the input and the adversary. -/
def knowledgeSoundness {S Obs Ctx : Type} {T : ClaimFamily Ctx} [MeasurableSpace Obs]
    (M : AdversaryModel S Obs) (input : StatementProblem S) (output : Problem T)
    [∀ stmt, MeasurableSpace (input.Witness () stmt)]
    (J : OutputJudgement Obs output)
    (I : ExtractionInterface M (input.Witness ())) (ε : ℝ≥0∞)
    (budget : ℝ≥0∞ := 0) : Prop :=
  ∃ E : I.Ext, knowledgeSoundnessWith M input output J I E ε budget

end Interactive
