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

* **The extractor.** An `ExtractionInterface` `I` specifies what the extractor may see, such as the
  transcript and query logs. For `E : I.Ext`, `I.experiment E adv` gives the joint distribution of
  the statement chosen by the adversary, the run's outcome, and the optional extracted witness. The
  classical interface initializes the joint oracle once and carries its state through both the run
  and extraction.
* **Same run.** The extraction experiment's marginal on the statement and outcome equals
  `M.outcome adv`. This condition prevents an extractor from dropping accepting runs when it
  cannot find a valid witness.
* **Cost.** The extractor's cost, as its interface counts it, is at most `budget`.
  Straight-line interfaces have cost `0`, which is also the default budget.
* **The bad event.** The adversary chooses a statement, the verifier accepts with
  a valid output (`OutputJudgement.valid`), and the extractor returns `none` or a wrong witness.
  The probability of this event is at most `ε`.

`AdversaryModel.knowledgeSoundness` chooses one extractor before the adversary.
`AdversaryModel.knowledgeSoundnessWith` requires all three conditions for every adversary.
`AdversaryModel.ofFamily` and `ExtractionInterface.ofFamily` give the fixed-statement case.
`AdversaryModel.knowledgeSoundnessWith_ofFamily_iff` recovers the per-statement bound from these
constructors.

Knowledge soundness requires discrete measurable spaces on statements, outcomes and witnesses. For
each statement, the bad event is then a product of a set of outcomes and a set of extraction
results, so the bad event is measurable and its measure is its probability. The marginal equality
holds on the product measurable space of statements and outcomes, so it compares the two
distributions on every product of a set of statements and a set of outcomes. A coarser space breaks
these guarantees. With the indiscrete space on two statements, the adversary could always choose one
statement and the extractor could always record the other with the same marginal distribution. With
the indiscrete space on two witnesses, an extractor that always returns the valid witness would
still be charged for the invalid one, since the only measurable set that contains the bad event is
the whole space.

## Running time of classical extractors

The book's definitions also bound the extractor's running time `et`.
`Extractor.StraightLine` allows arbitrary functions, including noncomputable ones, and
`classicalStraightLine` gives every extractor cost `0`. An extractor can ignore the
transcript and return a valid input witness whenever one exists. For that extractor the bad
event consists of valid outputs on false statements. Efficient extraction needs a
separate resource bound on the same extractor.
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

/-- For each adversary, the extraction experiment with `E` preserves the joint distribution of the
statement and outcome, and `E` stays within `budget`. The probability that the experiment yields
a statement `stmt`, an outcome `obs` with a valid output, and no witness for `stmt` from the
extractor is at most `ε`. The statement, outcome and witness spaces are discrete. The bad event
is then measurable, and the marginal condition compares the two distributions on every product
of a set of statements and a set of outcomes. -/
def AdversaryModel.knowledgeSoundnessWith {StmtIn Outcome Context : Type} {StmtOut : Context → Type}
    [MeasurableSpace StmtIn] [DiscreteMeasurableSpace StmtIn]
    [MeasurableSpace Outcome] [DiscreteMeasurableSpace Outcome]
    (M : AdversaryModel StmtIn Outcome) (inputRelation : Relation StmtIn) (outputRelation :
      Relation.Family Context StmtOut)
    [∀ stmt, MeasurableSpace (inputRelation.Witness stmt)]
    [∀ stmt, DiscreteMeasurableSpace (inputRelation.Witness stmt)]
    (J : StmtIn → OutputJudgement Outcome outputRelation)
    (I : ExtractionInterface M (inputRelation.Witness)) (E : I.Ext) (ε : ℝ≥0∞)
    (budget : ℝ≥0∞ := 0) : Prop :=
  ∀ adv : M.Adv,
    (I.experiment E adv).map ExtractionInterface.observation = M.outcome adv ∧
    I.cost E adv ≤ budget ∧
    I.experiment E adv
      {⟨stmt, obs, extracted⟩ : Σ stmt, Outcome × Option (inputRelation.Witness stmt) |
        (J stmt).valid obs ∧ ∀ wit ∈ extracted, ¬ inputRelation.rel stmt wit} ≤ ε

/-- One extractor from `I` must satisfy `AdversaryModel.knowledgeSoundnessWith` for every
adversary, including the statements each adversary chooses. -/
def AdversaryModel.knowledgeSoundness {StmtIn Outcome Context : Type} {StmtOut : Context → Type}
    [MeasurableSpace StmtIn] [DiscreteMeasurableSpace StmtIn]
    [MeasurableSpace Outcome] [DiscreteMeasurableSpace Outcome]
    (M : AdversaryModel StmtIn Outcome) (inputRelation : Relation StmtIn) (outputRelation :
      Relation.Family Context StmtOut)
    [∀ stmt, MeasurableSpace (inputRelation.Witness stmt)]
    [∀ stmt, DiscreteMeasurableSpace (inputRelation.Witness stmt)]
    (J : StmtIn → OutputJudgement Outcome outputRelation)
    (I : ExtractionInterface M (inputRelation.Witness)) (ε : ℝ≥0∞)
    (budget : ℝ≥0∞ := 0) : Prop :=
  ∃ E : I.Ext, M.knowledgeSoundnessWith inputRelation outputRelation J I E ε budget

/-- In a tagged model, each extraction experiment must preserve its fixed-statement outcome
distribution and satisfy the cost bound. The bad-event bound applies to each statement.
-/
theorem AdversaryModel.knowledgeSoundnessWith_ofFamily_iff {StmtIn Outcome Context : Type}
    {StmtOut : Context → Type}
    [MeasurableSpace StmtIn] [DiscreteMeasurableSpace StmtIn]
    [MeasurableSpace Outcome] [DiscreteMeasurableSpace Outcome]
    {Adv : StmtIn → Type w} {outcome : (stmt : StmtIn) → Adv stmt → Measure Outcome}
    {mass_le_one : ∀ stmt adv, outcome stmt adv Set.univ ≤ 1}
    {inputRelation : Relation StmtIn} {outputRelation : Relation.Family Context
      StmtOut}
    [∀ stmt, MeasurableSpace (inputRelation.Witness stmt)]
    [∀ stmt, DiscreteMeasurableSpace (inputRelation.Witness stmt)]
    {J : StmtIn → OutputJudgement Outcome outputRelation}
    {Ext : Type w}
    {experiment : Ext → (stmt : StmtIn) → Adv stmt → Measure (Outcome × Option
      (inputRelation.Witness stmt))}
    {cost : Ext → (stmt : StmtIn) → Adv stmt → ℝ≥0∞}
    {E : Ext} {ε budget : ℝ≥0∞} :
    (AdversaryModel.ofFamily Adv outcome mass_le_one).knowledgeSoundnessWith inputRelation
      outputRelation J
      (ExtractionInterface.ofFamily Ext experiment cost) E ε budget ↔
    ∀ stmt (adv : Adv stmt), (experiment E stmt adv).map Prod.fst = outcome stmt adv ∧
      cost E stmt adv ≤ budget ∧
      experiment E stmt adv
        {(obs, extracted) : Outcome × Option (inputRelation.Witness stmt) |
          (J stmt).valid obs ∧ ∀ wit ∈ extracted, ¬ inputRelation.rel stmt wit} ≤ ε := by
  have hevent (stmt : StmtIn) (adv : Adv stmt) :
      (experiment E stmt adv).map (Sigma.mk (β := fun s => Outcome × Option (inputRelation.Witness
        s)) stmt)
        {⟨stmt, obs, extracted⟩ : Σ stmt, Outcome × Option (inputRelation.Witness stmt) |
          (J stmt).valid obs ∧ ∀ wit ∈ extracted, ¬ inputRelation.rel stmt wit} ≤ ε ↔
      experiment E stmt adv
        {(obs, extracted) : Outcome × Option (inputRelation.Witness stmt) |
          (J stmt).valid obs ∧ ∀ wit ∈ extracted, ¬ inputRelation.rel stmt wit} ≤ ε := by
    rw [(ExtractionInterface.measurableEmbedding_sigmaMk stmt).map_apply]
    rfl
  constructor
  · intro h stmt adv
    have H := h ⟨stmt, adv⟩
    exact ⟨(ExtractionInterface.ofFamily_marginal_iff E stmt adv).mp H.1, H.2.1,
      (hevent stmt adv).mp H.2.2⟩
  · rintro h ⟨stmt, adv⟩
    obtain ⟨hmarginal, hcost, hbad⟩ := h stmt adv
    exact ⟨(ExtractionInterface.ofFamily_marginal_iff E stmt adv).mpr hmarginal, hcost,
      (hevent stmt adv).mpr hbad⟩

section ClassicalPlain

variable {ι κ : Type} {ambient : OracleSpec ι} {verifierSpec : OracleSpec κ}
  {protocol : Protocol} {StmtIn : Type} {StmtOut : Path protocol → Type} {ProverOut WitOut :
    Generic.Transcript plainRoles protocol → Type}
  [MeasurableSpace StmtIn] [DiscreteMeasurableSpace StmtIn]
  [MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut)]
  [DiscreteMeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut)]

/-- Classical knowledge soundness for a given straight-line extractor. Validity and extraction
use the same witness decoder. -/
abbrev Verifier.classicalKnowledgeSoundnessWith
    (V : Verifier verifierSpec protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputRelation : Relation StmtIn) (outputRelation : Relation.Family
      (Path protocol) StmtOut)
    [∀ stmt, MeasurableSpace (inputRelation.Witness stmt)]
    [∀ stmt, DiscreteMeasurableSpace (inputRelation.Witness stmt)]
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      outputRelation)
    (E : Extractor.StraightLine ambient protocol inputRelation.Witness WitOut) (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    Prop :=
  AdversaryModel.knowledgeSoundnessWith _ inputRelation outputRelation (fun _ => D.judgement)
    (classicalStraightLine inputRelation.Witness V oracle D embedding lawful injective) E ε

/-- Classical knowledge soundness with one straight-line extractor for every tagged prover.
Validity and extraction use the same witness decoder. -/
abbrev Verifier.classicalKnowledgeSoundness
    (V : Verifier verifierSpec protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputRelation : Relation StmtIn) (outputRelation : Relation.Family
      (Path protocol) StmtOut)
    [∀ stmt, MeasurableSpace (inputRelation.Witness stmt)]
    [∀ stmt, DiscreteMeasurableSpace (inputRelation.Witness stmt)]
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      outputRelation)
    (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    Prop :=
  AdversaryModel.knowledgeSoundness _ inputRelation outputRelation (fun _ => D.judgement)
    (classicalStraightLine inputRelation.Witness V oracle D embedding lawful injective) ε

end ClassicalPlain

namespace OracleVerifier

variable {ι κ : Type} {ambient : OracleSpec ι} {verifierSpec : OracleSpec κ}
  {protocol : OracleProtocol} {StmtIn : Type} {StmtOut : Path protocol → Type} {inputOracles :
    OracleBundle}
  {outputOracles : Path protocol → OracleBundle} {ProverOut WitOut : Generic.Transcript oracleRoles
    protocol → Type}
  [MeasurableSpace (StmtIn × inputOracles.Data)] [DiscreteMeasurableSpace
    (StmtIn × inputOracles.Data)]
  [MeasurableSpace (Outcome oracleRoles protocol ProverOut (Output StmtOut outputOracles))]
  [DiscreteMeasurableSpace (Outcome oracleRoles protocol ProverOut (Output StmtOut outputOracles))]

/-- Classical knowledge soundness for a given straight-line oracle extractor. Validity and
extraction use the same witness decoder. -/
abbrev classicalKnowledgeSoundnessWith
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (inputRelation : Relation (StmtIn × inputOracles.Data))
    (outputRelation : Relation.Family (Path protocol) (Output StmtOut outputOracles))
    [∀ stmt, MeasurableSpace (inputRelation.Witness stmt)]
    [∀ stmt, DiscreteMeasurableSpace (inputRelation.Witness stmt)]
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      outputRelation)
    (E : Extractor.OracleStraightLine ambient protocol inputRelation.Witness WitOut) (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    Prop :=
  AdversaryModel.knowledgeSoundnessWith _ inputRelation outputRelation (fun _ => D.judgement)
    (V.classicalStraightLine inputRelation.Witness oracle D embedding lawful injective) E ε

/-- Classical knowledge soundness with one straight-line oracle extractor for every tagged
prover. Validity and extraction use the same witness decoder. -/
abbrev classicalKnowledgeSoundness
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (inputRelation : Relation (StmtIn × inputOracles.Data))
    (outputRelation : Relation.Family (Path protocol) (Output StmtOut outputOracles))
    [∀ stmt, MeasurableSpace (inputRelation.Witness stmt)]
    [∀ stmt, DiscreteMeasurableSpace (inputRelation.Witness stmt)]
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      outputRelation)
    (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    Prop :=
  AdversaryModel.knowledgeSoundness _ inputRelation outputRelation (fun _ => D.judgement)
    (V.classicalStraightLine inputRelation.Witness oracle D embedding lawful injective) ε

end OracleVerifier

end Interactive
