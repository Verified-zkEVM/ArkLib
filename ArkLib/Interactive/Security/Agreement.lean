/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.Soundness
public import ArkLib.Interactive.Security.RoundByRound.KnowledgeSoundness
public import ArkLib.Interactive.Security.KnowledgeSoundness
public import ArkLib.Interactive.Security.Completeness

/-!
# Agreeing oracle verifiers

Two oracle verifiers may be written differently but decide the same way. This file shows that
such verifiers satisfy the same security notions, so a proof can replace a verifier by a simpler
one that agrees with it.

Classical runs put the prover's coins before the challenges. An oracle verifier queries only its
input and message oracles, so its decision on a completed run is a value.

* `OracleVerifier.DecisionAgrees V V'`: on every completed run, `V.decisionOn` and `V'.decisionOn`
  return the same outcome. Equivalently, their decisions return the same value everywhere, and
  their output oracle data agree on every accepting transcript (without constraining `outputMap` on
  rejecting transcripts).
* `OracleVerifier.Agrees V V'`: on every completed run, the two decisions return the same value
  and the output oracle data agree everywhere. `Agrees` implies `DecisionAgrees`.
* Decision-agreeing verifiers have equal runs against every prover, equal extraction games and the
  same `validAcceptance`. Every security notion of the classical and round-by-round models therefore
  holds for one exactly when it holds for the other.
* Two verifiers agree when their decisions are equal programs and their output oracle data
  agree (`Agrees.of_verify_eq`).

The second part transports oracle verifiers, challenge oracles, errors and witness families along
an equality of oracle protocols, and shows that the transport keeps the run and the security
notions.

Agreement compares results, not query traces: two agreeing decisions may make different queries to
the input and message oracles. Equal decision programs with agreeing output oracle data, as in
`Agrees.of_verify_eq`, also give equal logged runs (`runWithLog_eq_of_verify_eq`).
-/

@[expose] public section

universe vDraw

namespace Interactive.OracleVerifier
open scoped ENNReal
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

/-! ## Agreement -/

section Agree
variable {StmtIn : Type} {protocol : OracleProtocol}
  {StmtOut : Type} {inputOracles : OracleBundle}
  {outputOracles : OracleBundle}

/-- Decision-only agreement of two oracle verifiers on the same protocol tree: their `decisionOn`
results coincide on every input statement, input oracle data, and full transcript. Equivalently,
their `verifyWith` decisions agree everywhere, and their `outputMap.f` data agree on every
accepting transcript (without constraining `outputMap` on rejecting transcripts). -/
def DecisionAgrees (V V' : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles) :
    Prop :=
  ∀ (stmt : StmtIn) (data : inputOracles.Data) (tr : OracleTranscript protocol),
    V.decisionOn (stmt, data) tr = V'.decisionOn (stmt, data) tr

/-- Two oracle verifiers on the same tree agree on every completed run: their decisions, with the
input and path oracles answered from the actual data, return the same value, and their output data
agree. -/
def Agrees (V V' : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles) :
    Prop :=
  ∀ (stmt : StmtIn) (data : inputOracles.Data) (tr : OracleTranscript protocol),
    V.verifyWith stmt (toView protocol tr) (data, viewMessages protocol tr) =
        V'.verifyWith stmt (toView protocol tr) (data, viewMessages protocol tr) ∧
    (V.outputMap stmt (toView protocol tr)).f (data, viewMessages protocol tr) =
      (V'.outputMap stmt (toView protocol tr)).f (data, viewMessages protocol tr)

variable {V V' : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles}

/-- Construct `DecisionAgrees` from agreement of `verifyWith` and conditional agreement of
`outputMap.f` on accepting transcripts. -/
theorem DecisionAgrees.of_verifyWith
    (hverify : ∀ (stmt : StmtIn) (data : inputOracles.Data) (tr : OracleTranscript protocol),
      V.verifyWith stmt (toView protocol tr) (data, viewMessages protocol tr) =
        V'.verifyWith stmt (toView protocol tr) (data, viewMessages protocol tr))
    (hout : ∀ (stmt : StmtIn) (data : inputOracles.Data) (tr : OracleTranscript protocol)
      (out : StmtOut),
      V.verifyWith stmt (toView protocol tr) (data, viewMessages protocol tr) = some out →
      (V.outputMap stmt (toView protocol tr)).f (data, viewMessages protocol tr) =
        (V'.outputMap stmt (toView protocol tr)).f (data, viewMessages protocol tr)) :
    DecisionAgrees V V' := by
  intro stmt data tr
  unfold OracleVerifier.decisionOn
  have hv := hverify stmt data tr
  cases h1 : V.verifyWith stmt (toView protocol tr) (data, viewMessages protocol tr) with
  | none =>
      rw [h1] at hv
      rw [← hv]
      rfl
  | some out =>
      have ho := hout stmt data tr out h1
      rw [h1] at hv
      rw [← hv, ho]

/-- Full `OracleVerifier.Agrees` implies `DecisionAgrees`. -/
theorem Agrees.toDecisionAgrees (h : Agrees V V') : DecisionAgrees V V' :=
  DecisionAgrees.of_verifyWith
    (fun stmt data tr => (h stmt data tr).1)
    (fun stmt data tr _ _ => (h stmt data tr).2)

/-- `DecisionAgrees` preserves `decisionOn`. -/
theorem DecisionAgrees.decisionOn_eq (h : DecisionAgrees V V')
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol) :
    V.decisionOn stmt tr = V'.decisionOn stmt tr :=
  h stmt.1 stmt.2 tr

/-- `DecisionAgrees` implies equality of the compiled plain verifiers `V.toPlain = V'.toPlain`. -/
theorem DecisionAgrees.toPlain_eq (h : DecisionAgrees V V') : V.toPlain = V'.toPlain := by
  have hv : V.toPlain.verify = V'.toPlain.verify := by
    funext stmt tr
    change OptionT.mk (pure (V.decisionOn stmt (protocol.ofPlainTranscript tr))) =
      OptionT.mk (pure (V'.decisionOn stmt (protocol.ofPlainTranscript tr)))
    rw [h.decisionOn_eq]
  calc
    V.toPlain = ⟨V.toPlain.verify⟩ := rfl
    _ = ⟨V'.toPlain.verify⟩ := congrArg Verifier.mk hv
    _ = V'.toPlain := rfl

/-- Verifiers whose decisions on every completed run are the same program, and whose output data
agree, agree. -/
theorem Agrees.of_verify_eq
    (hd : ∀ (stmt : StmtIn) (tr : OracleTranscript protocol),
      V.verify stmt (toView protocol tr) = V'.verify stmt (toView protocol tr))
    (ho : ∀ (stmt : StmtIn) (data : inputOracles.Data) (tr : OracleTranscript protocol),
      (V.outputMap stmt (toView protocol tr)).f (data, viewMessages protocol tr) =
        (V'.outputMap stmt (toView protocol tr)).f (data, viewMessages protocol tr)) :
    Agrees V V' := fun stmt data tr =>
  ⟨by unfold OracleVerifier.verifyWith; rw [hd], ho stmt data tr⟩

end Agree

section Run
variable {StmtIn : Type} {protocol : OracleProtocol}
  {StmtOut : Type} {inputOracles : OracleBundle}
  {outputOracles : OracleBundle}
  {V V' : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles}

/-- Decision-agreeing verifiers have equal runs against every prover, whatever oracles `spec` its
steps query. -/
theorem DecisionAgrees.run_eq (h : DecisionAgrees V V') (stmt : StmtIn) (data : inputOracles.Data)
    {ι : Type} {spec : OracleSpec ι}
    {ProverOut : OracleTranscript protocol → Type} (p : OracleProverStrategy spec protocol
      ProverOut) :
    V.run stmt data p = V'.run stmt data p := by
  simp only [OracleVerifier.run_eq]
  refine bind_congr fun r => ?_
  have hd :
      (V.verifyWith stmt (toView protocol r.1) (data, viewMessages protocol r.1)).map
          (fun t => (t, (V.outputMap stmt (toView protocol r.1)).f
            (data, viewMessages protocol r.1))) =
        (V'.verifyWith stmt (toView protocol r.1) (data, viewMessages protocol r.1)).map
          (fun t => (t, (V'.outputMap stmt (toView protocol r.1)).f
            (data, viewMessages protocol r.1))) :=
    h stmt data r.1
  rw [hd]

/-- Agreeing verifiers have equal runs against every prover, whatever oracles `spec` its steps
query. -/
theorem Agrees.run_eq (h : Agrees V V') (stmt : StmtIn) (data : inputOracles.Data)
    {ι : Type} {spec : OracleSpec ι}
    {ProverOut : OracleTranscript protocol → Type} (p : OracleProverStrategy spec protocol
      ProverOut) :
    V.run stmt data p = V'.run stmt data p :=
  h.toDecisionAgrees.run_eq stmt data p

end Run

section Classical
variable {StmtIn : Type} {protocol : OracleProtocol}
  {StmtOut : Type} {inputOracles : OracleBundle}
  {outputOracles : OracleBundle}
  {V V' : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles}

/-- Verifiers whose decisions on every completed run are the same program, and whose output data
agree, have equal logged runs against the same prover with private coins. They return the same
outcome and the same decision log. -/
theorem runWithLog_eq_of_verify_eq {protocol : OracleProtocol}
    {StmtOut : Type} {outputOracles : OracleBundle}
    {inputOracles : OracleBundle}
    {V V' : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles}
    (hd : ∀ (stmt : StmtIn) (tr : OracleTranscript protocol),
      V.verify stmt (toView protocol tr) = V'.verify stmt (toView protocol tr))
    (ho : ∀ (stmt : StmtIn) (data : inputOracles.Data) (tr : OracleTranscript protocol),
      (V.outputMap stmt (toView protocol tr)).f (data, viewMessages protocol tr) =
        (V'.outputMap stmt (toView protocol tr)).f (data, viewMessages protocol tr))
    (stmt : StmtIn) (data : inputOracles.Data) {ProverOut : OracleTranscript protocol → Type}
    (p : OracleProverStrategy unifSpec protocol ProverOut) :
    V.runWithLog stmt data p = V'.runWithLog stmt data p := by
  simp only [runWithLog_eq]
  refine bind_congr fun r => ?_
  rw [hd, ho]

/-- Decision-agreeing verifiers accept validly at the same statements and transcripts. -/
theorem DecisionAgrees.validAcceptance_iff (h : DecisionAgrees V V')
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) :
    V.validAcceptance stmt tr outputLanguage
      ↔ V'.validAcceptance stmt tr outputLanguage := by
  simp only [OracleVerifier.validAcceptance, h.decisionOn_eq]

/-- Agreeing verifiers accept validly at the same statements and transcripts. -/
theorem Agrees.validAcceptance_iff (h : Agrees V V')
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) :
    V.validAcceptance stmt tr outputLanguage
      ↔ V'.validAcceptance stmt tr outputLanguage :=
  h.toDecisionAgrees.validAcceptance_iff stmt tr outputLanguage

/-- Decision-agreeing verifiers have equal extraction games, for every extractor, prover and family
of output witnesses. -/
theorem DecisionAgrees.extractionGame_eq (h : DecisionAgrees V V') {ProverOut WitOut :
    OracleTranscript protocol → Type} {WitIn : Type}
    (readOut : Extractor.OutputReader (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut)
      (StmtOut := OracleVerifier.Output StmtOut outputOracles))
    (E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn WitOut)
    (stmt : StmtIn × inputOracles.Data) (p : OracleProverStrategy unifSpec protocol ProverOut) :
    V.extractionGame readOut E stmt p = V'.extractionGame readOut E stmt p := by
  simp only [OracleVerifier.extractionGame, h.run_eq]

/-- Agreeing verifiers have equal extraction games, for every extractor, prover and family of
output witnesses. -/
theorem Agrees.extractionGame_eq (h : Agrees V V') {ProverOut WitOut : OracleTranscript
    protocol → Type}
    {WitIn : Type}
    (readOut : Extractor.OutputReader (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut)
      (StmtOut := OracleVerifier.Output StmtOut outputOracles))
    (E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn WitOut)
    (stmt : StmtIn × inputOracles.Data) (p : OracleProverStrategy unifSpec protocol ProverOut) :
    V.extractionGame readOut E stmt p = V'.extractionGame readOut E stmt p :=
  h.toDecisionAgrees.extractionGame_eq readOut E stmt p

/-- Decision-agreeing verifiers have the same classical model. -/
theorem DecisionAgrees.classicalModel_eq (h : DecisionAgrees V V') {ProverOut : OracleTranscript
    protocol → Type}
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol)) :
    V.classicalModel (ProverOut := ProverOut) oracle = V'.classicalModel oracle := by
  simp only [OracleVerifier.classicalModel, h.run_eq]

/-- Agreeing verifiers have the same classical model. -/
theorem Agrees.classicalModel_eq (h : Agrees V V') {ProverOut : OracleTranscript protocol →
    Type}
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol)) :
    V.classicalModel (ProverOut := ProverOut) oracle = V'.classicalModel oracle :=
  h.toDecisionAgrees.classicalModel_eq oracle

/-- Decision-agreeing verifiers are knowledge sound together in the classical straight-line
interface, for every family of output witnesses. -/
theorem DecisionAgrees.knowledgeSoundness_iff (h : DecisionAgrees V V') {ProverOut WitOut :
    OracleTranscript protocol → Type} {WitIn DecodedWit : Type}
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (OracleVerifier.Output StmtOut outputOracles × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      (OracleVerifier.Output StmtOut outputOracles) DecodedWit)
    (ε : ℝ≥0∞) :
    V.classicalKnowledgeSoundness oracle inputRelation outputRelation D ε ↔
      V'.classicalKnowledgeSoundness oracle inputRelation outputRelation D ε := by
  have hV := OracleVerifier.classicalKnowledgeSoundness_iff V oracle inputRelation outputRelation
    D ε
  have hV' := OracleVerifier.classicalKnowledgeSoundness_iff V' oracle inputRelation
    outputRelation D ε
  rw [hV, hV']
  unfold AdversaryModel.knowledgeSoundness
  apply exists_congr
  intro E
  change Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn WitOut at E
  simp only [OracleVerifier.classicalStraightLine, OracleVerifier.classicalModel,
    AdversaryModel.knowledgeSoundnessWith_ofFamily_iff, h.run_eq, h.extractionGame_eq]

/-- Agreeing verifiers are knowledge sound together in the classical straight-line interface, for
every family of output witnesses. -/
theorem Agrees.knowledgeSoundness_iff (h : Agrees V V') {ProverOut WitOut : OracleTranscript
    protocol → Type} {WitIn DecodedWit : Type}
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (OracleVerifier.Output StmtOut outputOracles × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      (OracleVerifier.Output StmtOut outputOracles) DecodedWit)
    (ε : ℝ≥0∞) :
    V.classicalKnowledgeSoundness oracle inputRelation outputRelation D ε ↔
      V'.classicalKnowledgeSoundness oracle inputRelation outputRelation D ε :=
  h.toDecisionAgrees.knowledgeSoundness_iff oracle inputRelation outputRelation D ε

/-- Decision-agreeing verifiers satisfy `OracleVerifier.soundness` together via `toPlain_eq`. -/
theorem DecisionAgrees.oracleVerifier_soundness_iff (h : DecisionAgrees V V')
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) (ε : ℝ≥0∞) :
    V.soundness oracle inputLanguage outputLanguage ε ↔
      V'.soundness oracle inputLanguage outputLanguage ε := by
  rw [OracleVerifier.soundness, OracleVerifier.soundness, h.toPlain_eq]

/-- Decision-agreeing verifiers are sound together in their classical models. -/
theorem DecisionAgrees.soundness_iff (h : DecisionAgrees V V') {ProverOut : OracleTranscript
    protocol → Type}
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (verdict : (obs : Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
      outputOracles)) →
      Option (OracleVerifier.Output StmtOut outputOracles))
    (ε : ℝ≥0∞) :
    (V.classicalModel oracle).soundness inputLanguage outputLanguage
        verdict ε ↔
      (V'.classicalModel oracle).soundness inputLanguage outputLanguage
        verdict ε := by
  rw [h.classicalModel_eq]

/-- Agreeing verifiers are sound together. -/
theorem Agrees.soundness_iff (h : Agrees V V') {ProverOut : OracleTranscript protocol → Type}
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (verdict : (obs : Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
      outputOracles)) →
      Option (OracleVerifier.Output StmtOut outputOracles))
    (ε : ℝ≥0∞) :
    (V.classicalModel oracle).soundness inputLanguage outputLanguage
        verdict ε ↔
      (V'.classicalModel oracle).soundness inputLanguage outputLanguage
        verdict ε :=
  h.toDecisionAgrees.soundness_iff oracle inputLanguage outputLanguage verdict ε

/-- Decision-agreeing verifiers are complete together, for the same honest prover family
`honestProver`. -/
theorem DecisionAgrees.completeness_iff (h : DecisionAgrees V V') {ProverOut : OracleTranscript
    protocol → Type} {WitIn WitOut : Type}
    [mObs : MeasurableSpace (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
      outputOracles))]
    [DiscreteMeasurableSpace (Outcome oracleRoles protocol ProverOut
      (OracleVerifier.Output StmtOut outputOracles))]
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (OracleVerifier.Output StmtOut outputOracles × WitOut))
    (J : OutputJudgement (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
      outputOracles)) (OracleVerifier.Output StmtOut outputOracles) WitOut)
    (honestProver : StmtIn × inputOracles.Data → WitIn → OracleProverStrategy unifSpec
      protocol ProverOut)
    (ε : ℝ≥0∞) :
    completeness inputRelation outputRelation J
      (fun stmt w => 𝒟[oracle.experiment
        (V.run stmt.1 stmt.2 (honestProver stmt w))]) ε ↔
    completeness inputRelation outputRelation J
      (fun stmt w => 𝒟[oracle.experiment
        (V'.run stmt.1 stmt.2 (honestProver stmt w))]) ε := by
  simp only [h.run_eq]

/-- Decision-agreeing verifiers have the same `OracleReduction.completeness` for a shared honest
prover. -/
theorem DecisionAgrees.oracleReduction_completeness_iff (h : DecisionAgrees V V')
    {WitIn WitOut : Type}
    (prover : OracleProver protocol StmtIn inputOracles WitIn StmtOut outputOracles WitOut)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (OracleVerifier.Output StmtOut outputOracles × WitOut))
    (ε : ℝ≥0∞) :
    (OracleReduction.mk prover V).completeness oracle inputRelation outputRelation ε ↔
      (OracleReduction.mk prover V').completeness oracle inputRelation outputRelation ε := by
  simp only [OracleReduction.completeness, OracleReduction.runOutcome, h.run_eq]

/-- Agreeing verifiers are complete together, for the same honest prover family `honestProver`. -/
theorem Agrees.completeness_iff (h : Agrees V V') {ProverOut : OracleTranscript protocol →
    Type} {WitIn WitOut : Type}
    [mObs : MeasurableSpace (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
      outputOracles))]
    [DiscreteMeasurableSpace (Outcome oracleRoles protocol ProverOut
      (OracleVerifier.Output StmtOut outputOracles))]
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (OracleVerifier.Output StmtOut outputOracles × WitOut))
    (J : OutputJudgement (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
      outputOracles)) (OracleVerifier.Output StmtOut outputOracles) WitOut)
    (honestProver : StmtIn × inputOracles.Data → WitIn → OracleProverStrategy unifSpec
      protocol ProverOut)
    (ε : ℝ≥0∞) :
    completeness inputRelation outputRelation J
      (fun stmt w => 𝒟[oracle.experiment
        (V.run stmt.1 stmt.2 (honestProver stmt w))]) ε ↔
    completeness inputRelation outputRelation J
      (fun stmt w => 𝒟[oracle.experiment
        (V'.run stmt.1 stmt.2 (honestProver stmt w))]) ε :=
  h.toDecisionAgrees.completeness_iff oracle inputRelation outputRelation J honestProver ε

/-- Decision-agreeing verifiers have the same valid-acceptance predicate. -/
theorem DecisionAgrees.validAcceptance_eq (h : DecisionAgrees V V')
    (outputLanguage : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
      Set (OracleVerifier.Output StmtOut outputOracles)) :
    (fun stmt tr => V.validAcceptance stmt tr (outputLanguage stmt tr)) =
      (fun stmt tr => V'.validAcceptance stmt tr (outputLanguage stmt tr)) := by
  funext stmt tr
  exact propext (h.validAcceptance_iff stmt tr _)

/-- Agreeing verifiers have the same valid-acceptance predicate. -/
theorem Agrees.validAcceptance_eq (h : Agrees V V')
    (outputLanguage : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
      Set (OracleVerifier.Output StmtOut outputOracles)) :
    (fun stmt tr => V.validAcceptance stmt tr (outputLanguage stmt tr)) =
      (fun stmt tr => V'.validAcceptance stmt tr (outputLanguage stmt tr)) :=
  h.toDecisionAgrees.validAcceptance_eq outputLanguage

/-- Decision-agreeing verifiers are round-by-round sound together. -/
theorem DecisionAgrees.rbrSoundness_iff (h : DecisionAgrees V V')
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞) :
    V.rbrSoundness inputLanguage outputLanguage draw ε ↔ V'.rbrSoundness inputLanguage
      outputLanguage draw ε := by
  have eq : (fun stmt tr => V.validAcceptance stmt tr outputLanguage) =
      (fun stmt tr => V'.validAcceptance stmt tr outputLanguage) :=
    funext fun stmt => funext fun tr => propext (h.validAcceptance_iff stmt tr _)
  rw [OracleVerifier.rbrSoundness_iff, OracleVerifier.rbrSoundness_iff, eq]

/-- Agreeing verifiers are round-by-round sound together. -/
theorem Agrees.rbrSoundness_iff (h : Agrees V V')
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞) :
    V.rbrSoundness inputLanguage outputLanguage draw ε ↔ V'.rbrSoundness inputLanguage
      outputLanguage draw ε :=
  h.toDecisionAgrees.rbrSoundness_iff inputLanguage outputLanguage draw ε

/-- Decision-agreeing verifiers are round-by-round knowledge sound together, for every family of
output witnesses and every statement-and-transcript-indexed output relation. -/
theorem DecisionAgrees.rbrKnowledgeSoundness_iff (h : DecisionAgrees V V')
    {WitIn : (StmtIn × inputOracles.Data) → Type}
    {W : (StmtIn × inputOracles.Data) → OracleTranscript protocol → Type}
    (relIn : (stmt : StmtIn × inputOracles.Data) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop)
    (draw : PrefixDraw viewRoles ProbComp protocol) (ε : PrefixError oracleRoles protocol) :
    V.rbrKnowledgeSoundness relIn relOut draw ε ↔
      V'.rbrKnowledgeSoundness relIn relOut draw ε := by
  have eq : (fun stmt tr wit => V.validAcceptance stmt tr {t | relOut stmt tr t wit}) =
      (fun stmt tr wit => V'.validAcceptance stmt tr {t | relOut stmt tr t wit}) := by
    funext stmt tr _
    exact propext (h.validAcceptance_iff stmt tr _)
  rw [OracleVerifier.rbrKnowledgeSoundness_iff, OracleVerifier.rbrKnowledgeSoundness_iff, eq]

/-- Agreeing verifiers are round-by-round knowledge sound together, for every family of output
witnesses and every statement-and-transcript-indexed output relation. -/
theorem Agrees.rbrKnowledgeSoundness_iff (h : Agrees V V')
    {WitIn : (StmtIn × inputOracles.Data) → Type}
    {W : (StmtIn × inputOracles.Data) → OracleTranscript protocol → Type}
    (relIn : (stmt : StmtIn × inputOracles.Data) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop)
    (draw : PrefixDraw viewRoles ProbComp protocol) (ε : PrefixError oracleRoles protocol) :
    V.rbrKnowledgeSoundness relIn relOut draw ε ↔
      V'.rbrKnowledgeSoundness relIn relOut draw ε :=
  h.toDecisionAgrees.rbrKnowledgeSoundness_iff relIn relOut draw ε

end Classical

/-! ## Transport along a tree equality -/

section Cast
variable {StmtIn : Type}
  {protocol protocol' : OracleProtocol} {StmtOut : Type}
  {inputOracles : OracleBundle}
  {outputOracles : OracleBundle}

/-- Transport a verifier to an equal tree, reindexing its oracle indices, carriers and interfaces
along the same path equality. -/
def cast (e : protocol' = protocol)
    (V : OracleVerifier protocol' StmtIn StmtOut inputOracles
      outputOracles) :
    OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles :=
  _root_.cast (by subst e; rfl) V

/-- Transporting a verifier along a tree equality is equality substitution, since its output
statement type and output bundle do not depend on the tree. -/
theorem cast_eq_eqRec {StmtOut : Type} {outputOracles : OracleBundle} (e : protocol' = protocol)
    (V : OracleVerifier protocol' StmtIn StmtOut inputOracles
      outputOracles) :
    V.cast (StmtOut := StmtOut) (outputOracles := outputOracles) e = e ▸ V := by
  subst e; rfl

/-- Transporting a verifier along a tree equality does not change its decision on corresponding
transcripts. -/
theorem verify_cast (e : protocol' = protocol)
    (V : OracleVerifier protocol' StmtIn StmtOut inputOracles
      outputOracles)
    (stmt : StmtIn)
    (tr : OracleTranscript protocol) (tr' : OracleTranscript protocol') (htr : HEq tr
      tr') :
    HEq ((V.cast e).verify stmt (toView protocol tr))
      (V.verify stmt (toView protocol' tr')) := by
  subst e; cases eq_of_heq htr; rfl

/-- Transporting a verifier along a tree equality does not change the value of its decision on
corresponding transcripts. -/
theorem verifyWith_cast (e : protocol' = protocol)
    (V : OracleVerifier protocol' StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn) (data : inputOracles.Data) (tr : OracleTranscript protocol)
    (tr' : OracleTranscript protocol') (htr : HEq tr tr') :
    (V.cast e).verifyWith stmt (toView protocol tr) (data, viewMessages protocol tr) =
      V.verifyWith stmt (toView protocol' tr') (data, viewMessages protocol' tr') := by
  subst e; cases eq_of_heq htr; rfl

/-- Transporting a verifier along a tree equality preserves its output data. -/
theorem outputMap_cast (e : protocol' = protocol)
    (V : OracleVerifier protocol' StmtIn StmtOut inputOracles
      outputOracles)
    (stmt : StmtIn)
    (data : inputOracles.Data) (tr : OracleTranscript protocol) (tr' : OracleTranscript
      protocol')
    (htr : HEq tr tr') :
    ((V.cast e).outputMap stmt (toView protocol tr)).f (data, viewMessages protocol tr) =
      (V.outputMap stmt (toView protocol' tr')).f (data, viewMessages protocol' tr') := by
  subst e; cases eq_of_heq htr; rfl

/-- A constant error is unchanged by transport along a tree equality. -/
theorem eqRec_const (e : protocol' = protocol) (x : ℝ≥0∞) :
    (e ▸ fun _ : ChallengeNode oracleRoles protocol' => x) = fun _ : ChallengeNode oracleRoles
      protocol => x := by
  subst e; rfl

/-- Lifting a node-indexed draw to full prefixes commutes with tree transport. -/
theorem prefixDraw_ofNodes_cast {m : Type → Type vDraw} [Functor m] (e : protocol' = protocol)
    (draw : QueryImpl (challengeSpec oracleRoles protocol') m) :
    @Eq (PrefixDraw oracleRoles m protocol)
      (fun {a next} => e ▸ (@PrefixDraw.ofNodes _ oracleRoles m _ protocol' draw a next))
      (@PrefixDraw.ofNodes _ oracleRoles m _ protocol (e ▸ draw)) := by
  subst e; rfl

/-- Reading a node-indexed draw through the verifier's view commutes with tree transport. -/
theorem prefixDraw_ofNodesView_cast {m : Type → Type vDraw} [Functor m] (e : protocol' = protocol)
    (draw : QueryImpl (challengeSpec oracleRoles protocol') m) :
    @Eq (PrefixDraw viewRoles m protocol)
      (fun {a next} => e ▸ (PrefixDraw.ofNodesView (protocol := protocol') draw (a := a)
        (next := next)))
      (PrefixDraw.ofNodesView (protocol := protocol)
        (e ▸ draw : QueryImpl (challengeSpec oracleRoles protocol) m)) := by
  subst e; rfl

/-- Lifting a node-indexed error to full prefixes commutes with tree transport. -/
theorem prefixError_ofNodes_cast (e : protocol' = protocol) (ε : ChallengeNode oracleRoles
    protocol' → ℝ≥0∞) :
    @Eq (PrefixError oracleRoles protocol)
      (fun {a next} => e ▸ (@PrefixError.ofNodes _ oracleRoles protocol' ε a next))
      (@PrefixError.ofNodes _ oracleRoles protocol (e ▸ ε)) := by
  subst e; rfl

end Cast

section RunCast
variable {StmtIn : Type}
  {protocol protocol' : OracleProtocol} {StmtOut : Type}
  {inputOracles : OracleBundle}
  {outputOracles : OracleBundle}

/-- Transporting a verifier and a challenge reindexing along a tree equality, and the prover back,
gives the same finalized program when the two finalizations agree on corresponding outcomes.
The prover's output family may also depend on its transcript. -/
theorem run_cast {ι κ X : Type} {proverSpec : OracleSpec ι} {spec : OracleSpec κ}
    (e : protocol' = protocol)
    (V : OracleVerifier protocol' StmtIn StmtOut inputOracles
      outputOracles)
    (impl : QueryImpl (proverSpec + challengeSpec oracleRoles protocol') (OracleComp spec))
    {ProverOut : OracleTranscript protocol → Type}
    (f : Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut outputOracles) → X)
    (g : Outcome oracleRoles protocol' (fun tr => ProverOut (e ▸ tr))
      (OracleVerifier.Output StmtOut outputOracles) → X)
    (hfg : ∀ tr out verdict, f ⟨e ▸ tr, out, verdict⟩ = g ⟨tr, out, verdict⟩)
    (stmt : StmtIn) (data : inputOracles.Data)
    (p : OracleProverStrategy proverSpec protocol ProverOut) :
    simulateQ (e ▸ impl) (f <$> (V.cast e).run stmt data p) =
      simulateQ impl (g <$> V.run stmt data (_root_.cast (by subst e; rfl) p)) := by
  subst e
  have : f = g := funext fun ⟨tr, out, verdict⟩ => hfg tr out verdict
  subst this; rfl

end RunCast

section ClassicalCast
variable {StmtIn : Type}
  {protocol protocol' : OracleProtocol} {StmtOut : Type}
  {inputOracles : OracleBundle}
  {outputOracles : OracleBundle}

/-- Challenge oracles on equal trees are equal when they agree on corresponding nodes. -/
theorem queryImpl_eq_cast (e : protocol' = protocol) (f : QueryImpl (challengeSpec oracleRoles
    protocol) ProbComp)
    (g : QueryImpl (challengeSpec oracleRoles protocol') ProbComp)
    (h : ∀ c c', HEq c c' → HEq (f c) (g c')) : f = e ▸ g := by
  subst e; exact QueryImpl.ext fun c => eq_of_heq (h c c HEq.rfl)

/-- Transporting a verifier and its challenge oracle along a tree equality preserves soundness,
for every prover output family. -/
theorem soundness_cast (e : protocol' = protocol)
    (V : OracleVerifier protocol' StmtIn StmtOut inputOracles
      outputOracles)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol'))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (ε : ℝ≥0∞) :
    (∀ ProverOut : OracleTranscript protocol → Type,
      ((V.cast e).classicalModel (ProverOut := ProverOut) (e ▸ oracle)).soundness
        inputLanguage outputLanguage (fun obs => obs.2.2) ε) ↔
    (∀ ProverOut : OracleTranscript protocol' → Type,
      (V.classicalModel (ProverOut := ProverOut) oracle).soundness inputLanguage outputLanguage
        (fun obs => obs.2.2) ε) := by
  subst e; exact Iff.rfl

/-- Transporting a verifier, its challenge oracle and its error along a tree equality preserves
round-by-round soundness. -/
theorem rbrSoundness_cast (e : protocol' = protocol)
    (V : OracleVerifier protocol' StmtIn StmtOut inputOracles
      outputOracles)
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (draw : QueryImpl (challengeSpec oracleRoles protocol') ProbComp)
    (ε : ChallengeNode oracleRoles protocol' → ℝ≥0∞) :
    (V.cast e).rbrSoundness inputLanguage outputLanguage (e ▸ draw) (e ▸ ε) ↔
      V.rbrSoundness inputLanguage outputLanguage draw ε := by
  subst e; exact Iff.rfl

/-- Transporting a verifier, its prefix-dependent challenge sampler and its error along a tree
equality preserves round-by-round knowledge soundness. Input witnesses depend on statements;
output witnesses and their relations depend on statements and completed transcripts. -/
theorem rbrKnowledgeSoundness_cast (e : protocol' = protocol)
    (V : OracleVerifier protocol' StmtIn StmtOut inputOracles
      outputOracles)
    {WitIn : (StmtIn × inputOracles.Data) → Type}
    {W : (StmtIn × inputOracles.Data) → OracleTranscript protocol → Type}
    (relIn : (stmt : StmtIn × inputOracles.Data) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop)
    (draw : PrefixDraw viewRoles ProbComp protocol') (ε : PrefixError oracleRoles protocol') :
    (V.cast e).rbrKnowledgeSoundness
        relIn relOut (e ▸ draw) (e ▸ ε) ↔
      V.rbrKnowledgeSoundness
        relIn (W := fun stmt tr => W stmt (e ▸ tr))
        (fun stmt tr out wit => relOut stmt (e ▸ tr) out wit) draw ε := by
  subst e; rfl

end ClassicalCast

end Interactive.OracleVerifier
