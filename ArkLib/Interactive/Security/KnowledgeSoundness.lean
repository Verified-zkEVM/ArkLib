/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.ExtractorToPlain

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

The model's outcome distribution and the extraction experiment are measures for the discrete
measurable space `⊤` on the whole types `StmtIn × Outcome` and
`StmtIn × Outcome × Option WitIn`. Every set is then an event, whatever the statement, outcome
and witness types. The bad event is measurable, and the marginal equality compares the two
distributions on every set of statement–outcome pairs. A coarser space breaks these guarantees.
With the indiscrete space on two statements, the adversary could always choose one statement and
the extractor could always record the other with the same marginal distribution. With the
indiscrete space on two witnesses, an extractor that always returns the valid witness would still
be charged for the invalid one, since the only measurable set that contains the bad event is the
whole space.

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

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec MeasureTheory
open scoped ENNReal

/-- For each adversary, the extraction experiment with `E` preserves the joint distribution of the
statement and outcome, and `E` stays within `budget`. The probability that the experiment yields
a statement `stmt`, an outcome `obs` with a valid output, and no witness for `stmt` from the
extractor is at most `ε`. Both distributions are measures for the discrete measurable space `⊤`,
so the bad event is measurable and the marginal condition compares every set of statement–outcome
pairs. -/
def AdversaryModel.knowledgeSoundnessWith {StmtIn WitIn Outcome StmtOut WitOut : Type}
    (M : AdversaryModel StmtIn Outcome) (inputRelation : Set (StmtIn × WitIn))
    (outputRelation : Set (StmtOut × WitOut))
    (J : StmtIn → OutputJudgement Outcome StmtOut WitOut)
    (I : ExtractionInterface M WitIn) (E : I.Ext) (ε : ℝ≥0∞)
    (budget : ℝ≥0∞ := 0) : Prop :=
  ∀ adv : M.Adv,
    @Measure.map _ _ ⊤ ⊤ ExtractionInterface.observation (I.experiment E adv) =
      M.outcome adv ∧
    I.cost E adv ≤ budget ∧
    I.experiment E adv
      {⟨stmt, obs, extracted⟩ : StmtIn × Outcome × Option WitIn |
        (J stmt).valid outputRelation obs ∧ ∀ wit ∈ extracted, (stmt, wit) ∉ inputRelation} ≤ ε

/-- One extractor from `I` must satisfy `AdversaryModel.knowledgeSoundnessWith` for every
adversary, including the statements each adversary chooses. -/
def AdversaryModel.knowledgeSoundness {StmtIn WitIn Outcome StmtOut WitOut : Type}
    (M : AdversaryModel StmtIn Outcome) (inputRelation : Set (StmtIn × WitIn))
    (outputRelation : Set (StmtOut × WitOut))
    (J : StmtIn → OutputJudgement Outcome StmtOut WitOut)
    (I : ExtractionInterface M WitIn) (ε : ℝ≥0∞)
    (budget : ℝ≥0∞ := 0) : Prop :=
  ∃ E : I.Ext, M.knowledgeSoundnessWith inputRelation outputRelation J I E ε budget

/-- In a tagged model, each extraction experiment must preserve its fixed-statement outcome
distribution and satisfy the cost bound. The bad-event bound applies to each statement.
-/
theorem AdversaryModel.knowledgeSoundnessWith_ofFamily_iff
    {StmtIn WitIn Outcome StmtOut WitOut : Type}
    {Adv : StmtIn → Type w} {outcome : (stmt : StmtIn) → Adv stmt → Measure[⊤] Outcome}
    {mass_le_one : ∀ stmt adv, outcome stmt adv Set.univ ≤ 1}
    {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × WitOut)}
    {J : StmtIn → OutputJudgement Outcome StmtOut WitOut}
    {Ext : Type w}
    {experiment : Ext → (stmt : StmtIn) → Adv stmt → Measure[⊤] (Outcome × Option WitIn)}
    {cost : Ext → (stmt : StmtIn) → Adv stmt → ℝ≥0∞}
    {E : Ext} {ε budget : ℝ≥0∞} :
    (AdversaryModel.ofFamily Adv outcome mass_le_one).knowledgeSoundnessWith inputRelation
      outputRelation J
      (ExtractionInterface.ofFamily Ext experiment cost) E ε budget ↔
    ∀ stmt (adv : Adv stmt),
      @Measure.map _ _ ⊤ ⊤ Prod.fst (experiment E stmt adv) = outcome stmt adv ∧
      cost E stmt adv ≤ budget ∧
      experiment E stmt adv
        {(obs, extracted) : Outcome × Option WitIn |
          (J stmt).valid outputRelation obs ∧ ∀ wit ∈ extracted, (stmt, wit) ∉ inputRelation} ≤
        ε := by
  have hevent (stmt : StmtIn) (adv : Adv stmt) :
      (ExtractionInterface.ofFamily (mass_le_one := mass_le_one) Ext experiment cost).experiment E
          ⟨stmt, adv⟩
        {⟨stmt, obs, extracted⟩ : StmtIn × Outcome × Option WitIn |
          (J stmt).valid outputRelation obs ∧ ∀ wit ∈ extracted, (stmt, wit) ∉ inputRelation} ≤
        ε ↔
      experiment E stmt adv
        {(obs, extracted) : Outcome × Option WitIn |
          (J stmt).valid outputRelation obs ∧ ∀ wit ∈ extracted, (stmt, wit) ∉ inputRelation} ≤
        ε := by
    rw [ExtractionInterface.ofFamily_experiment_apply]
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
  {protocol : Protocol} {StmtIn WitIn : Type} {StmtOut DecodedWit : Type} {ProverOut WitOut :
    Transcript protocol → Type}

/-- Classical knowledge soundness for a given straight-line extractor. Validity and extraction
use the same witness decoder. -/
abbrev Verifier.classicalKnowledgeSoundnessWith
    (V : Verifier verifierSpec protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      StmtOut DecodedWit)
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn WitOut) (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    Prop :=
  AdversaryModel.knowledgeSoundnessWith _ inputRelation outputRelation (fun _ => D.judgement)
    (classicalStraightLine WitIn V oracle D embedding lawful injective) E ε

/-- Classical knowledge soundness with one straight-line extractor for every tagged prover.
Validity and extraction use the same witness decoder. -/
abbrev Verifier.classicalKnowledgeSoundness
    (V : Verifier verifierSpec protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      StmtOut DecodedWit)
    (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    Prop :=
  AdversaryModel.knowledgeSoundness _ inputRelation outputRelation (fun _ => D.judgement)
    (classicalStraightLine WitIn V oracle D embedding lawful injective) ε

end ClassicalPlain

/-! ### Oracle verifiers

Classical knowledge soundness of an oracle verifier `V` is the plain notion of its plain verifier
`V.toPlain` (`Oracle/ToPlain.lean`). The input is a pair `(stmt, data)` of a statement and the
data of the input oracles, so `inputRelation` relates such pairs to witnesses. The output claim
is the verifier's output statement together with the data of its output oracles. A run of
`V.toPlain` queries the challenge at a plain node, and `OracleProtocol.routeChallenges` sends
that query to the challenge query of `V` at the erased node. The output decoder and the extractor
read each plain transcript as an oracle transcript (`Extractor.OutputDecoder.toPlain`,
`Extractor.OracleStraightLine.toPlain`).

The lemmas `classicalKnowledgeSoundnessWith_iff` and `classicalKnowledgeSoundness_iff` state the
classical notions for the extraction games of `V` itself (`OracleVerifier.classicalStraightLine`).
-/

namespace OracleVerifier

variable {ι κ : Type} {ambient : OracleSpec ι} {verifierSpec : OracleSpec κ}
  {protocol : OracleProtocol} {StmtIn WitIn : Type} {StmtOut DecodedWit : Type} {inputOracles :
    OracleBundle}
  {outputOracles : OracleBundle} {ProverOut WitOut : OracleTranscript
    protocol → Type}

/-- Classical knowledge soundness for a given straight-line oracle extractor:
`Verifier.classicalKnowledgeSoundnessWith` for `V.toPlain`, with the challenge at each plain node
drawn by `oracle` at the erased node, and with the decoder and the extractor read on plain
transcripts. Validity and extraction use the same witness decoder.
`classicalKnowledgeSoundnessWith_iff` states it for the extraction games of `V`. -/
abbrev classicalKnowledgeSoundnessWith
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (Output StmtOut outputOracles × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      (Output StmtOut outputOracles) DecodedWit)
    (E : Extractor.OracleStraightLine ambient protocol (StmtIn × inputOracles.Data) WitIn
      WitOut) (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    Prop :=
  V.toPlain.classicalKnowledgeSoundnessWith
    (oracle.route (OracleProtocol.routeChallenges ambient protocol)) inputRelation outputRelation
    D.toPlain E.toPlain ε embedding lawful injective

/-- Classical knowledge soundness with one straight-line extractor for every tagged prover:
`Verifier.classicalKnowledgeSoundness` for `V.toPlain`, with the challenge at each plain node
drawn by `oracle` at the erased node, and with the decoder read on plain transcripts. Validity
and extraction use the same witness decoder. `classicalKnowledgeSoundness_iff` states it with one
straight-line oracle extractor for the extraction games of `V`. -/
abbrev classicalKnowledgeSoundness
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (Output StmtOut outputOracles × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      (Output StmtOut outputOracles) DecodedWit)
    (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    Prop :=
  V.toPlain.classicalKnowledgeSoundness
    (oracle.route (OracleProtocol.routeChallenges ambient protocol)) inputRelation outputRelation
    D.toPlain ε embedding lawful injective

/-- Classical knowledge soundness of an oracle verifier for a given extractor is
`AdversaryModel.knowledgeSoundnessWith` for the classical straight-line interface of `V`, whose
extraction games run the oracle provers against `V`. -/
theorem classicalKnowledgeSoundnessWith_iff
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (Output StmtOut outputOracles × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      (Output StmtOut outputOracles) DecodedWit)
    (E : Extractor.OracleStraightLine ambient protocol (StmtIn × inputOracles.Data) WitIn
      WitOut) (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    V.classicalKnowledgeSoundnessWith oracle inputRelation outputRelation D E ε embedding lawful
        injective ↔
      AdversaryModel.knowledgeSoundnessWith _ inputRelation outputRelation (fun _ => D.judgement)
        (V.classicalStraightLine WitIn oracle D embedding lawful injective) E ε := by
  simp only [classicalKnowledgeSoundnessWith, Verifier.classicalKnowledgeSoundnessWith,
    Interactive.classicalStraightLine, Verifier.classicalModel,
    OracleVerifier.classicalStraightLine, OracleVerifier.classicalModel,
    AdversaryModel.knowledgeSoundnessWith_ofFamily_iff]
  constructor
  · intro h stmt prover
    refine ⟨classicalStraightLine_marginal WitIn V oracle D.reader E stmt prover embedding,
      le_rfl, ?_⟩
    exact (evalDist_extractionGame_focalToPlain V oracle D.reader E stmt prover embedding
      _).symm.trans_le (h stmt (protocol.focalToPlain prover)).2.2
  · intro h stmt prover
    obtain ⟨oracleProver, hgame⟩ :=
      exists_evalDist_extractionGame_toPlain V oracle D.reader E stmt prover embedding
    refine ⟨Interactive.classicalStraightLine_marginal WitIn V.toPlain
      (oracle.route (OracleProtocol.routeChallenges ambient protocol)) D.toPlain.reader E.toPlain
      stmt prover embedding, le_rfl, ?_⟩
    exact (hgame _).trans_le (h stmt oracleProver).2.2

/-- Classical knowledge soundness of an oracle verifier is `AdversaryModel.knowledgeSoundness` for
the classical straight-line interface of `V`: one straight-line oracle extractor serves every
oracle prover. -/
theorem classicalKnowledgeSoundness_iff
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (Output StmtOut outputOracles × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      (Output StmtOut outputOracles) DecodedWit)
    (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    V.classicalKnowledgeSoundness oracle inputRelation outputRelation D ε embedding lawful
        injective ↔
      AdversaryModel.knowledgeSoundness _ inputRelation outputRelation (fun _ => D.judgement)
        (V.classicalStraightLine WitIn oracle D embedding lawful injective) ε := by
  constructor
  · rintro ⟨E, hE⟩
    obtain ⟨E', rfl⟩ := Extractor.OracleStraightLine.toPlain_surjective (ambient := ambient)
      (protocol := protocol) (StmtIn := StmtIn × inputOracles.Data) (WitIn := WitIn)
      (WitOut := WitOut) E
    exact ⟨E', (classicalKnowledgeSoundnessWith_iff V oracle inputRelation outputRelation D E' ε
      embedding lawful injective).mp hE⟩
  · rintro ⟨E, hE⟩
    exact ⟨E.toPlain, (classicalKnowledgeSoundnessWith_iff V oracle inputRelation outputRelation D
      E ε embedding lawful injective).mpr hE⟩

end OracleVerifier

end Interactive
