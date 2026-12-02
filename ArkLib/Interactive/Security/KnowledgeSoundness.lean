/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.Extractor

/-!
# Knowledge soundness

Knowledge soundness is a property of the verifier: some extractor can find a witness for the
input whenever a prover makes the verifier accept. [ChiesaYogev2024] states it for proofs of a
relation `R`: Definition 23.1.6 (straight-line, for IOPs) and Definition 13.1.5 (rewinding, for
IPs). An IOP has straight-line knowledge soundness error `κ` with extraction time `et` if there
is an extractor `E` such that for every deterministic prover `P*` and instance `x`,
```text
Pr[ b = 1 and (x, w) ∉ R  :  (τ, b) ← ⟨P*, V(x)⟩,  w ← E(x, τ) ]  ≤  κ(x),
```
and `E` runs in time `et(x)`. The Lean definition generalizes the event from proofs to
reductions with relations `R_in` and `R_out`. An accepting run counts only when the prover's
output witness is valid for the verifier's output statement:
```text
Pr[ V accepts with x', P* outputs w' with (x', w') ∈ R_out,
    and E outputs no w with (x, w) ∈ R_in ]  ≤  ε.
```
For a proof, every output is valid and the event is the book's. The legacy layer states the
reduction form as `Verifier.knowledgeSoundness` in `ArkLib/OracleReduction/Security/Basic.lean`.

## From the paper to the Lean definition

* **The extractor.** `E : I.Ext` for an `ExtractionInterface` `I` (`Security/Extractor.lean`).
  The interface fixes what an extractor may see, such as the transcript and the query logs, and
  gives the joint distribution `I.experiment E stmt adv` of the run's outcome and the
  extractor's result, an `Option` witness. The classical interface initializes the joint oracle
  once and carries its state through the run and extraction.
* **Inputs.** Every admissible input `stmt`, true or false. Admissibility is the input promise
  of `Security/Soundness.lean`.
* **Same run.** `(I.experiment E stmt adv).map Prod.fst = M.outcome stmt adv`. The run inside
  the extraction experiment has the same distribution as the run alone. Without this an
  extractor could lose the accepting runs it cannot explain.
* **Cost.** `I.cost E stmt adv ≤ budget`. The cost counts the extractor's calls back into the
  prover, not its running time. A straight-line extractor never reruns the prover and has cost
  `0`, the default budget.
* **The event.** `J.valid z.1 ∧ ∀ wit ∈ z.2, ¬ input.rel stmt wit`. The verifier accepts with
  a valid output (`OutputJudgement.valid`) and the extractor returns `none` or a wrong witness.
  A rejected run is never in the event.
* **The bound.** The event has probability at most `ε`, as an outer measure for a general model.
  The book's error `κ(x)` may depend on the input; here one `ε` bounds every admissible input.

The quantifier order matches the book. `AdversaryModel.knowledgeSoundness` asks for one
extractor. `AdversaryModel.knowledgeSoundnessWith` states the conditions for every admissible
input and adversary.

## What the classical interfaces do not bound

The book's definitions also bound the extractor's running time `et`. The classical interfaces
here do not. `Extractor.StraightLine` is any function, possibly noncomputable, and
`classicalStraightLine` gives every extractor cost `0`. Such an extractor can ignore the
transcript and return a valid input witness whenever one exists. On a false input it then
always fails, and the event becomes the soundness event. With these interfaces, knowledge
soundness is therefore a soundness bound with a fixed extractor, not a claim of efficient
extraction. The legacy layer has the same collapse, which `Verifier.knowledgeSoundness`
documents. Efficient extraction needs a separate resource bound on the same extractor.
`RoundByRound/MeasuredExtraction.lean` attaches stage programs and budgets to round-by-round
extraction, with the limits its module doc lists.

The straight-line extractor here also receives the prover's output witness and the query logs,
which the book's `E(x, τ)` does not.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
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
def AdversaryModel.knowledgeSoundnessWith {S Obs Ctx : Type} {T : Ctx → Type} [MeasurableSpace Obs]
    (M : AdversaryModel S Obs) (input : PromiseRelation S) (output : PromiseRelation.Family Ctx T)
    [∀ stmt, MeasurableSpace (input.Witness stmt)]
    (J : OutputJudgement Obs output)
    (I : ExtractionInterface M (input.Witness)) (E : I.Ext) (ε : ℝ≥0∞)
    (budget : ℝ≥0∞ := 0) : Prop :=
  ∀ stmt, input.admissible stmt → ∀ adv : M.Adv stmt,
    (I.experiment E stmt adv).map Prod.fst = M.outcome stmt adv ∧
    I.cost E stmt adv ≤ budget ∧
    I.experiment E stmt adv {z | J.valid z.1 ∧
      ∀ wit ∈ z.2, ¬ input.rel stmt wit} ≤ ε

/-- Knowledge soundness: some extractor of the interface `I` satisfies
`AdversaryModel.knowledgeSoundnessWith`. The extractor is chosen before the input and the
adversary. -/
def AdversaryModel.knowledgeSoundness {S Obs Ctx : Type} {T : Ctx → Type} [MeasurableSpace Obs]
    (M : AdversaryModel S Obs) (input : PromiseRelation S) (output : PromiseRelation.Family Ctx T)
    [∀ stmt, MeasurableSpace (input.Witness stmt)]
    (J : OutputJudgement Obs output)
    (I : ExtractionInterface M (input.Witness)) (ε : ℝ≥0∞)
    (budget : ℝ≥0∞ := 0) : Prop :=
  ∃ E : I.Ext, M.knowledgeSoundnessWith input output J I E ε budget

end Interactive
