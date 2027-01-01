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

The book fixes the instance `x` before the prover runs. This file therefore names the plain and
oracle notions `Verifier.nonAdaptiveKnowledgeSoundness` and
`OracleVerifier.nonAdaptiveKnowledgeSoundness`. The unqualified `Verifier.knowledgeSoundness`
(`Security/Adaptive.lean`) is the adaptive notion, in which the prover chooses the statement.
`Verifier.nonAdaptiveKnowledgeSoundness_of_knowledgeSoundness` shows that the adaptive notion,
stated for every adaptive prover with a decoder that does not depend on the statement, implies
the non-adaptive one with the same error and fresh uniform challenges. ArkLib has no adaptive
model for oracle verifiers.

For a plain verifier, pass the ambient oracle `world` after `V`. The default draw is uniform.
Append `Using` to supply a draw after `world`, or `WithOracle` to pass one joint oracle for
ambient and challenge queries. For a verifier over a smaller specification, use
`V.liftWorld embedding` before applying the notion.

## From the paper to the Lean definition

* **The extractor.** An `ExtractionInterface` `I` specifies what the extractor may see, such as the
  transcript and query logs. For `E : I.Ext`, `I.experiment E adv` gives the joint distribution of
  the statement chosen by the adversary, the run's outcome, and the optional extracted witness. The
  non-adaptive interface initializes the joint oracle once and carries its state through both the
  run and extraction.
* **Same run.** The extraction experiment's marginal on the statement and outcome equals
  `M.outcome adv`. This condition prevents an extractor from dropping accepting runs when it
  cannot find a valid witness.
* **Cost.** The extractor's cost, as its interface counts it, is at most `budget`.
  Straight-line interfaces have cost `0`, which is also the default budget.
* **The bad event.** The adversary chooses a statement, the verifier accepts with
  a valid output (`OutputJudgement.valid`), and the extractor returns `none` or a wrong witness.
  The probability of this event is at most `ε`.

`AdversaryModel.knowledgeSoundness` chooses one extractor before the adversary.
`AdversaryModel.knowledgeSoundnessWithExtractor` requires all three conditions for every adversary.
`AdversaryModel.knowledgeSoundnessWithExtractor_mono` and `AdversaryModel.knowledgeSoundness_mono`
keep both for every larger error.
`AdversaryModel.ofFamily` and `ExtractionInterface.ofFamily` give the fixed-statement case.
`AdversaryModel.knowledgeSoundnessWithExtractor_ofFamily_iff` recovers the per-statement bound from
these constructors.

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

## Running time of extractors

The book's definitions also bound the extractor's running time `et`.
`Extractor.StraightLine` allows arbitrary functions, including noncomputable ones, and
`nonAdaptiveStraightLine` gives every extractor cost `0`. An extractor can ignore the
transcript and return a valid input witness whenever one exists. For that extractor the bad
event consists of valid outputs on false statements. Efficient extraction needs a
separate resource bound on the same extractor.
`Security/MeasuredKnowledgeSoundness.lean` states that bound next to the knowledge game.
`Verifier.nonAdaptiveKnowledgeSoundnessWithResources` requires the extractor to return the run of a
named measured program. The budget bounds the sum of declared prices on every completed path.
See D23 §5 for the conditions under which the budget also bounds the number of operations.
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
def AdversaryModel.knowledgeSoundnessWithExtractor {StmtIn WitIn Outcome StmtOut WitOut : Type}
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

/-- One extractor from `I` must satisfy `AdversaryModel.knowledgeSoundnessWithExtractor` for every
adversary, including the statements each adversary chooses. -/
def AdversaryModel.knowledgeSoundness {StmtIn WitIn Outcome StmtOut WitOut : Type}
    (M : AdversaryModel StmtIn Outcome) (inputRelation : Set (StmtIn × WitIn))
    (outputRelation : Set (StmtOut × WitOut))
    (J : StmtIn → OutputJudgement Outcome StmtOut WitOut)
    (I : ExtractionInterface M WitIn) (ε : ℝ≥0∞)
    (budget : ℝ≥0∞ := 0) : Prop :=
  ∃ E : I.Ext, M.knowledgeSoundnessWithExtractor inputRelation outputRelation J I E ε budget

section Mono

variable {StmtIn WitIn Outcome StmtOut WitOut : Type} {M : AdversaryModel StmtIn Outcome}
  {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × WitOut)}
  {J : StmtIn → OutputJudgement Outcome StmtOut WitOut} {I : ExtractionInterface M WitIn}
  {ε ε' budget : ℝ≥0∞}

/-- Knowledge soundness for one extractor with error `ε` holds with every larger error. -/
theorem AdversaryModel.knowledgeSoundnessWithExtractor_mono {E : I.Ext}
    (h : M.knowledgeSoundnessWithExtractor inputRelation outputRelation J I E ε budget)
    (hε : ε ≤ ε') :
    M.knowledgeSoundnessWithExtractor inputRelation outputRelation J I E ε' budget :=
  fun adv => ⟨(h adv).1, (h adv).2.1, (h adv).2.2.trans hε⟩

/-- Knowledge soundness with error `ε` holds with every larger error. -/
theorem AdversaryModel.knowledgeSoundness_mono
    (h : M.knowledgeSoundness inputRelation outputRelation J I ε budget) (hε : ε ≤ ε') :
    M.knowledgeSoundness inputRelation outputRelation J I ε' budget :=
  let ⟨E, hE⟩ := h
  ⟨E, knowledgeSoundnessWithExtractor_mono hE hε⟩

end Mono

/-- In a tagged model, each extraction experiment must preserve its fixed-statement outcome
distribution and satisfy the cost bound. The bad-event bound applies to each statement.
-/
theorem AdversaryModel.knowledgeSoundnessWithExtractor_ofFamily_iff
    {StmtIn WitIn Outcome StmtOut WitOut : Type}
    {Adv : StmtIn → Type w} {outcome : (stmt : StmtIn) → Adv stmt → Measure[⊤] Outcome}
    {mass_le_one : ∀ stmt adv, outcome stmt adv Set.univ ≤ 1}
    {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × WitOut)}
    {J : StmtIn → OutputJudgement Outcome StmtOut WitOut}
    {Ext : Type w}
    {experiment : Ext → (stmt : StmtIn) → Adv stmt → Measure[⊤] (Outcome × Option WitIn)}
    {cost : Ext → (stmt : StmtIn) → Adv stmt → ℝ≥0∞}
    {E : Ext} {ε budget : ℝ≥0∞} :
    (AdversaryModel.ofFamily Adv outcome mass_le_one).knowledgeSoundnessWithExtractor inputRelation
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

section NonAdaptivePlain

variable {ι : Type} {ambient : OracleSpec ι}
  {protocol : ProtocolSpec} {StmtIn WitIn : Type} {StmtOut DecodedWit : Type} {ProverOut :
    Transcript protocol → Type}

/-- Non-adaptive knowledge soundness for a given straight-line extractor. Validity and extraction
use the same witness decoder. -/
abbrev Verifier.nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle
    (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit)
      (ε : ℝ≥0∞) : Prop :=
  AdversaryModel.knowledgeSoundnessWithExtractor _ inputRelation outputRelation
    (fun _ => D.judgement) (nonAdaptiveStraightLine WitIn V oracle D) E ε

/-- Knowledge soundness for extractor `E` with challenge draw `draw`. -/
abbrev Verifier.nonAdaptiveKnowledgeSoundnessWithExtractorUsing
    (V : Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp)
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit)
      (ε : ℝ≥0∞) : Prop :=
  V.nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle (world.prod (.ofStateless draw))
    inputRelation outputRelation D E ε

/-- Knowledge soundness for extractor `E` with fresh uniform challenges. -/
abbrev Verifier.nonAdaptiveKnowledgeSoundnessWithExtractor
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    (V : Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit)
      (ε : ℝ≥0∞) : Prop :=
  V.nonAdaptiveKnowledgeSoundnessWithExtractorUsing world (challengeQueryImpl plainRoles protocol)
    inputRelation outputRelation D E ε

/-- Non-adaptive knowledge soundness with one straight-line extractor for every tagged prover.
Validity and extraction use the same witness decoder. -/
abbrev Verifier.nonAdaptiveKnowledgeSoundnessWithOracle
    (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (ε : ℝ≥0∞) : Prop :=
  AdversaryModel.knowledgeSoundness _ inputRelation outputRelation (fun _ => D.judgement)
    (nonAdaptiveStraightLine WitIn V oracle D) ε

/-- Non-adaptive knowledge soundness with challenge draw `draw`. -/
abbrev Verifier.nonAdaptiveKnowledgeSoundnessUsing
    (V : Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp)
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (ε : ℝ≥0∞) : Prop :=
  V.nonAdaptiveKnowledgeSoundnessWithOracle (world.prod (.ofStateless draw))
    inputRelation outputRelation D ε

/-- Non-adaptive knowledge soundness with fresh uniform challenges. -/
abbrev Verifier.nonAdaptiveKnowledgeSoundness
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    (V : Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (ε : ℝ≥0∞) : Prop :=
  V.nonAdaptiveKnowledgeSoundnessUsing world (challengeQueryImpl plainRoles protocol)
    inputRelation outputRelation D ε

/-- A fixed straight-line extractor gives non-adaptive knowledge soundness exactly when, for
each statement and prover, the probability of a valid decoded output with no valid extracted
input witness is at most `ε`. The extraction game preserves the outcome distribution and the
straight-line interface assigns zero cost. -/
theorem Verifier.nonAdaptiveKnowledgeSoundnessWithExtractor_iff
    (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit) (ε : ℝ≥0∞) :
    V.nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle oracle
      inputRelation outputRelation D E ε ↔
      ∀ stmt (prover : ProverStrategy (unifSpec + ambient) protocol ProverOut),
        letI : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut × Option WitIn) := ⊤
        𝒟[oracle.experiment (extractionGame V D.witness E stmt prover)]
          {(obs, extracted) | D.judgement.valid outputRelation obs ∧
            ∀ wit ∈ extracted, (stmt, wit) ∉ inputRelation} ≤ ε := by
  simp only [Verifier.nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle,
    nonAdaptiveStraightLine, Verifier.nonAdaptiveModel,
    AdversaryModel.knowledgeSoundnessWithExtractor_ofFamily_iff]
  constructor
  · exact fun h stmt prover => (h stmt prover).2.2
  · intro h stmt prover
    have hm := nonAdaptiveStraightLine_marginal WitIn V oracle D.witness E stmt prover
      (OracleSpec.SubSpec.identity ambient)
    exact ⟨hm, le_rfl, h stmt prover⟩

/-- Lifting a verifier preserves knowledge soundness for each fixed extractor. The runs and
extraction experiments agree for every statement and prover, including their marginals. -/
theorem Verifier.nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle_liftWorld_iff
    {κ : Type} {verifierSpec : OracleSpec κ}
    (V : Verifier verifierSpec protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (embedding : verifierSpec ⊂ₒ ambient)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding)
    (injective : Function.Injective embedding.onQuery)
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit) (ε : ℝ≥0∞) :
    (V.liftWorld embedding).nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle oracle
        inputRelation outputRelation D E ε ↔
      AdversaryModel.knowledgeSoundnessWithExtractor _ inputRelation outputRelation
        (fun _ => D.judgement) (nonAdaptiveStraightLine WitIn V oracle D embedding lawful injective)
        E ε := by
  unfold Verifier.nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle
  simp only [nonAdaptiveStraightLine, Verifier.nonAdaptiveModel,
    AdversaryModel.knowledgeSoundnessWithExtractor_ofFamily_iff,
    Verifier.runWithCoins_liftWorld, extractionGame_liftWorld]

end NonAdaptivePlain

/-! ### Oracle verifiers

Non-adaptive knowledge soundness of an oracle verifier `V` is the plain notion of its plain verifier
`V.toPlain` (`Oracle/ToPlain.lean`), which lives over the empty spec `[]ₒ`. The input is a pair
`(stmt, data)` of a statement and the data of the input oracles, so `inputRelation` relates such
pairs to witnesses. The output claim is the verifier's output statement together with the data of
its output oracles. A run of `V.toPlain` queries the challenge at a plain node, and
`OracleProtocolSpec.routeChallenges` sends that query to the challenge query of `V` at the erased
node. The output decoder and the extractor read each plain transcript as an oracle transcript
(`Extractor.OutputDecoder.toPlain`, `Extractor.OracleStraightLine.toPlain`).

Both oracle notions draw fresh uniform challenges. Append `Using` to supply a draw or
`WithOracle` to supply a stateful challenge oracle. In both cases the argument follows `V`.

The lemmas `nonAdaptiveKnowledgeSoundnessWithExtractor_iff` and `nonAdaptiveKnowledgeSoundness_iff`
state the non-adaptive notions for the extraction games of `V` itself
(`OracleVerifier.nonAdaptiveStraightLine`).
-/

namespace OracleVerifier

variable {protocol : OracleProtocolSpec} {StmtIn WitIn : Type} {StmtOut DecodedWit : Type}
  {inputOracles outputOracles : OracleBundle} {ProverOut : OracleTranscript protocol → Type}

/-- Non-adaptive knowledge soundness for a given straight-line oracle extractor:
`Verifier.nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle` for `V.toPlain`, with each
plain challenge drawn by `oracle` at the erased node. The decoder and extractor read
plain transcripts. Validity and extraction use the same witness decoder.
`nonAdaptiveKnowledgeSoundnessWithExtractor_iff` states it for the extraction games of `V`. -/
abbrev nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (Output StmtOut outputOracles × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (Output StmtOut outputOracles) DecodedWit)
    (E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn DecodedWit)
    (ε : ℝ≥0∞) : Prop :=
  V.toPlain.nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle
    (oracle.route (OracleProtocolSpec.routeChallenges protocol)) inputRelation outputRelation
    D.toPlain E.toPlain ε

/-- Non-adaptive knowledge soundness for extractor `E` with the supplied challenge draw `draw`. -/
abbrev nonAdaptiveKnowledgeSoundnessWithExtractorUsing
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (Output StmtOut outputOracles × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (Output StmtOut outputOracles) DecodedWit)
    (E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn DecodedWit)
    (ε : ℝ≥0∞) : Prop :=
  V.nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle (.ofStateless draw)
    inputRelation outputRelation D E ε

/-- Non-adaptive knowledge soundness for extractor `E` with fresh uniform challenges. -/
abbrev nonAdaptiveKnowledgeSoundnessWithExtractor
    [∀ c, SampleableType (challengeSpec oracleRoles protocol c)]
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (Output StmtOut outputOracles × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (Output StmtOut outputOracles) DecodedWit)
    (E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn DecodedWit)
    (ε : ℝ≥0∞) : Prop :=
  V.nonAdaptiveKnowledgeSoundnessWithExtractorUsing (challengeQueryImpl oracleRoles protocol)
    inputRelation outputRelation D E ε

/-- Non-adaptive knowledge soundness with one straight-line extractor for every tagged prover:
`Verifier.nonAdaptiveKnowledgeSoundnessWithOracle` for `V.toPlain`, with each plain challenge
drawn by `oracle` at the erased node, and with the decoder read on plain transcripts. Validity
and extraction use the same witness decoder. `nonAdaptiveKnowledgeSoundness_iff` states it with one
straight-line oracle extractor for the extraction games of `V`. -/
abbrev nonAdaptiveKnowledgeSoundnessWithOracle
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (Output StmtOut outputOracles × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (Output StmtOut outputOracles) DecodedWit)
    (ε : ℝ≥0∞) : Prop :=
  V.toPlain.nonAdaptiveKnowledgeSoundnessWithOracle
    (oracle.route (OracleProtocolSpec.routeChallenges protocol)) inputRelation outputRelation
    D.toPlain ε

/-- One extractor works for all provers when `draw` supplies the challenges. -/
abbrev nonAdaptiveKnowledgeSoundnessUsing
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (Output StmtOut outputOracles × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (Output StmtOut outputOracles) DecodedWit)
    (ε : ℝ≥0∞) : Prop :=
  V.nonAdaptiveKnowledgeSoundnessWithOracle (.ofStateless draw) inputRelation outputRelation D ε

/-- One extractor works for all provers under fresh uniform challenges. -/
abbrev nonAdaptiveKnowledgeSoundness
    [∀ c, SampleableType (challengeSpec oracleRoles protocol c)]
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (Output StmtOut outputOracles × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (Output StmtOut outputOracles) DecodedWit)
    (ε : ℝ≥0∞) : Prop :=
  V.nonAdaptiveKnowledgeSoundnessUsing (challengeQueryImpl oracleRoles protocol)
    inputRelation outputRelation D ε

/-- Non-adaptive knowledge soundness of an oracle verifier for a given extractor is
`AdversaryModel.knowledgeSoundnessWithExtractor` for the non-adaptive straight-line interface of
`V`, whose extraction games run the oracle provers against `V`. -/
theorem nonAdaptiveKnowledgeSoundnessWithExtractor_iff
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (Output StmtOut outputOracles × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (Output StmtOut outputOracles) DecodedWit)
    (E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn DecodedWit)
    (ε : ℝ≥0∞) :
    V.nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle oracle
      inputRelation outputRelation D E ε ↔
      AdversaryModel.knowledgeSoundnessWithExtractor _ inputRelation outputRelation
        (fun _ => D.judgement) (V.nonAdaptiveStraightLine WitIn oracle D) E ε := by
  simp only [nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle,
    Verifier.nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle,
    Interactive.nonAdaptiveStraightLine, Verifier.nonAdaptiveModel,
    OracleVerifier.nonAdaptiveStraightLine, OracleVerifier.nonAdaptiveModel,
    AdversaryModel.knowledgeSoundnessWithExtractor_ofFamily_iff]
  constructor
  · intro h stmt prover
    refine ⟨nonAdaptiveStraightLine_marginal WitIn V oracle D.witness E stmt prover, le_rfl, ?_⟩
    exact (evalDist_extractionGame_classicalProverToPlain V oracle D.witness E stmt prover
      _).symm.trans_le (h stmt (protocol.classicalProverToPlain prover)).2.2
  · intro h stmt prover
    obtain ⟨oracleProver, hgame⟩ :=
      exists_evalDist_extractionGame_toPlain V oracle D.witness E stmt prover
    refine ⟨Interactive.nonAdaptiveStraightLine_marginal WitIn V.toPlain
      (oracle.route (OracleProtocolSpec.routeChallenges protocol)) D.toPlain.witness E.toPlain
      stmt prover, le_rfl, ?_⟩
    exact (hgame _).trans_le (h stmt oracleProver).2.2

/-- Non-adaptive knowledge soundness of an oracle verifier is `AdversaryModel.knowledgeSoundness`
for the non-adaptive straight-line interface of `V`: one straight-line oracle extractor serves every
oracle prover. -/
theorem nonAdaptiveKnowledgeSoundness_iff
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (Output StmtOut outputOracles × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (Output StmtOut outputOracles) DecodedWit)
    (ε : ℝ≥0∞) :
    V.nonAdaptiveKnowledgeSoundnessWithOracle oracle inputRelation outputRelation D ε ↔
      AdversaryModel.knowledgeSoundness _ inputRelation outputRelation (fun _ => D.judgement)
        (V.nonAdaptiveStraightLine WitIn oracle D) ε := by
  constructor
  · rintro ⟨E, hE⟩
    obtain ⟨E', rfl⟩ := Extractor.OracleStraightLine.toPlain_surjective
      (protocol := protocol) (StmtIn := StmtIn × inputOracles.Data) (WitIn := WitIn)
      (DecodedWit := DecodedWit) E
    exact ⟨E', (nonAdaptiveKnowledgeSoundnessWithExtractor_iff V oracle inputRelation outputRelation
      D E' ε).mp hE⟩
  · rintro ⟨E, hE⟩
    exact ⟨E.toPlain, (nonAdaptiveKnowledgeSoundnessWithExtractor_iff V oracle inputRelation
      outputRelation D E ε).mpr hE⟩

end OracleVerifier

end Interactive
