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
one that agrees with it. It also transports oracle verifiers and their security notions along an
equality of oracle protocols.

Classical runs put the prover's coins before the challenges. An oracle verifier queries only its
input and message oracles, so its decision on a completed run is a value: `V.decisionOn`, the
output statement and output oracle data if `V` accepts, and `none` otherwise. Two verifiers
*agree* when these values are equal on every completed run. Every security notion of
`OracleVerifier` is stated through the plain verifier `OracleVerifier.toPlain`, and two verifiers
agree exactly when their plain verifiers are equal, so agreement transfers every security notion.

## Main definitions

* `OracleVerifier.Agrees V V'`: on every input statement, input oracle data and full transcript,
  `V.decisionOn` and `V'.decisionOn` return the same value. Nothing constrains the output oracle
  data on a rejecting transcript.
* `OracleVerifier.cast`: transport an oracle verifier to an equal oracle protocol.

## Main statements

* `Agrees.of_verifyWith`: two verifiers agree when their decisions return the same value on every
  transcript and their output oracle data agree on every accepting transcript.
* `Agrees.of_verify_eq`: two verifiers agree when their decisions are equal programs and their
  output oracle data agree.
* `Agrees.iff_toPlain_eq`: two verifiers agree exactly when their plain verifiers are equal.
* `Agrees.run_eq`, `Agrees.extractionGame_eq`, `Agrees.nonAdaptiveModel_eq`,
  `Agrees.validAcceptance_iff`, `Agrees.validAcceptance_eq`: agreeing verifiers have equal runs
  against every prover, equal extraction games and non-adaptive-model experiments, and the same
  valid acceptance.
* `Agrees.nonAdaptiveSoundness_iff`, `Agrees.oracleVerifier_nonAdaptiveSoundness_iff`,
  `Agrees.nonAdaptiveKnowledgeSoundness_iff`, `Agrees.completeness_iff`,
  `Agrees.oracleReduction_completeness_iff`, `Agrees.rbrSoundnessUsing_iff`,
  `Agrees.rbrKnowledgeSoundnessPrefixDraw_iff`: every security notion of the non-adaptive and
  round-by-round models holds for one of two agreeing verifiers exactly when it holds for the other,
  with the same languages or relations, challenge oracle and error.
* `runWithLog_eq_of_verify_eq`: verifiers whose decisions are equal programs and whose output
  oracle data agree have equal logged runs.
* `run_cast`, `nonAdaptiveSoundness_cast`, `rbrSoundnessUsing_cast`,
  `rbrKnowledgeSoundnessPrefixDraw_cast`: transport along an equality of oracle protocols keeps the
  run and the security notions.

## Implementation notes

* Agreement compares results, not query traces: two agreeing decisions may make different queries
  to the input and message oracles. For example, two verifiers that always reject agree even if
  one queries an oracle before rejecting and the other does not, and their decision logs differ.
  So `runWithLog_eq_of_verify_eq` assumes equal decision programs and agreeing output oracle data,
  not `Agrees`.
* `Agrees` does not constrain the output oracle data on a rejecting transcript, because
  `decisionOn` returns output data only on acceptance. Sequential composition needs this freedom.
  `OracleVerifier.OutputCompatibility.agrees` constrains the raw output map of
  `OracleVerifier.append` only where the prefix accepts. The raw `Choreo.Public.outputMap` of a
  bound script ignores the guards and computes the values of verifier steps with
  `VerifierComp.value`. On a transcript where the prefix rejects, the two raw output maps can
  therefore differ. The rejecting-tag test in `ArkLibTest/Interactive/Choreo/Composition.lean`
  is an example: both decisions are `none`, but the bound script's raw output oracle evaluates to
  16 and that of the appended verifier to 1.
-/
@[expose] public section

universe vDraw

namespace Interactive.OracleVerifier
open scoped ENNReal
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

/-! ## Agreement -/

section Agree
variable {StmtIn : Type} {protocol : OracleProtocolSpec}
  {StmtOut : Type} {inputOracles : OracleBundle}
  {outputOracles : OracleBundle}

/-- **Agreement of oracle verifiers.** Two oracle verifiers on the same protocol agree when, on
every input statement, input oracle data and full transcript, their decisions `decisionOn` are
equal: both reject, or both accept with the same output statement and output oracle data.
`Agrees.iff_toPlain_eq` characterizes agreement as equality of the plain verifiers. -/
def Agrees (V V' : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles) : Prop :=
  ∀ (stmt : StmtIn) (data : inputOracles.Data) (tr : OracleTranscript protocol),
    V.decisionOn (stmt, data) tr = V'.decisionOn (stmt, data) tr

variable {V V' : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles}

/-- Two verifiers agree when their decisions `verifyWith` return the same value on every full
transcript, and their output oracle data agree on every transcript that `V` accepts. -/
theorem Agrees.of_verifyWith
    (hverify : ∀ (stmt : StmtIn) (data : inputOracles.Data) (tr : OracleTranscript protocol),
      V.verifyWith stmt (toView protocol tr) (data, viewMessages protocol tr) =
        V'.verifyWith stmt (toView protocol tr) (data, viewMessages protocol tr))
    (hout : ∀ (stmt : StmtIn) (data : inputOracles.Data) (tr : OracleTranscript protocol)
      (out : StmtOut),
      V.verifyWith stmt (toView protocol tr) (data, viewMessages protocol tr) = some out →
      (V.outputMap stmt (toView protocol tr)).f (data, viewMessages protocol tr) =
        (V'.outputMap stmt (toView protocol tr)).f (data, viewMessages protocol tr)) :
    Agrees V V' := by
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

/-- Agreeing verifiers have the same decision on every input and full transcript. -/
theorem Agrees.decisionOn_eq (h : Agrees V V')
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol) :
    V.decisionOn stmt tr = V'.decisionOn stmt tr :=
  h stmt.1 stmt.2 tr

/-- Agreeing verifiers have equal plain verifiers. -/
theorem Agrees.toPlain_eq (h : Agrees V V') : V.toPlain = V'.toPlain := by
  have hv : V.toPlain.verify = V'.toPlain.verify := by
    funext stmt tr
    change OptionT.mk (pure (V.decisionOn stmt (protocol.ofPlainTranscript tr))) =
      OptionT.mk (pure (V'.decisionOn stmt (protocol.ofPlainTranscript tr)))
    rw [h.decisionOn_eq]
  calc
    V.toPlain = ⟨V.toPlain.verify⟩ := rfl
    _ = ⟨V'.toPlain.verify⟩ := congrArg Verifier.mk hv
    _ = V'.toPlain := rfl

/-- **Agreement is equality of the plain verifiers.** Two oracle verifiers agree exactly when
their plain verifiers `OracleVerifier.toPlain` are equal. -/
theorem Agrees.iff_toPlain_eq : Agrees V V' ↔ V.toPlain = V'.toPlain := by
  refine ⟨Agrees.toPlain_eq, fun h stmt data tr => ?_⟩
  have hv := congrArg (fun W => (W.verify (stmt, data) (protocol.toPlainTranscript tr)).run) h
  simp only [toPlain_verify, OracleComp.pure_inj,
    OracleProtocolSpec.ofPlainTranscript_toPlainTranscript] at hv
  exact hv

/-- Verifiers whose decisions on every completed run are the same program, and whose output data
agree, agree. -/
theorem Agrees.of_verify_eq
    (hd : ∀ (stmt : StmtIn) (tr : OracleTranscript protocol),
      V.verify stmt (toView protocol tr) = V'.verify stmt (toView protocol tr))
    (ho : ∀ (stmt : StmtIn) (data : inputOracles.Data) (tr : OracleTranscript protocol),
      (V.outputMap stmt (toView protocol tr)).f (data, viewMessages protocol tr) =
        (V'.outputMap stmt (toView protocol tr)).f (data, viewMessages protocol tr)) :
    Agrees V V' :=
  Agrees.of_verifyWith (fun stmt data tr => by unfold OracleVerifier.verifyWith; rw [hd])
    (fun stmt data tr _ _ => ho stmt data tr)

end Agree

section Run
variable {StmtIn : Type} {protocol : OracleProtocolSpec}
  {StmtOut : Type} {inputOracles : OracleBundle}
  {outputOracles : OracleBundle}
  {V V' : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles}

/-- Agreeing verifiers have equal runs against every prover, whatever oracles `spec` its
steps query. -/
theorem Agrees.run_eq (h : Agrees V V') (stmt : StmtIn) (data : inputOracles.Data)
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

end Run

section Classical
variable {StmtIn : Type} {protocol : OracleProtocolSpec}
  {StmtOut : Type} {inputOracles : OracleBundle}
  {outputOracles : OracleBundle}
  {V V' : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles}

/-- Verifiers whose decisions on every completed run are the same program, and whose output data
agree, have equal logged runs against the same prover with private coins. They return the same
outcome and the same decision log. -/
theorem runWithLog_eq_of_verify_eq {protocol : OracleProtocolSpec}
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
  simp only [runWithLog_eq, verifyWithLog]
  refine bind_congr fun r => ?_
  rw [hd, ho]

/-- Agreeing verifiers accept validly at the same statements and transcripts. -/
theorem Agrees.validAcceptance_iff (h : Agrees V V')
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) :
    V.validAcceptance stmt tr outputLanguage
      ↔ V'.validAcceptance stmt tr outputLanguage := by
  simp only [OracleVerifier.validAcceptance, h.decisionOn_eq]

/-- Agreeing verifiers have equal extraction games, for every extractor, prover and family
of output witnesses. -/
theorem Agrees.extractionGame_eq (h : Agrees V V') {ProverOut WitOut :
    OracleTranscript protocol → Type} {WitIn : Type}
    (readOut : Extractor.OutputReader (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut)
      (StmtOut := OracleVerifier.Output StmtOut outputOracles))
    (E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn WitOut)
    (stmt : StmtIn × inputOracles.Data) (p : OracleProverStrategy unifSpec protocol ProverOut) :
    V.extractionGame readOut E stmt p = V'.extractionGame readOut E stmt p := by
  simp only [OracleVerifier.extractionGame, h.run_eq]

/-- Agreeing verifiers have the same non-adaptive model. -/
theorem Agrees.nonAdaptiveModel_eq (h : Agrees V V') {ProverOut : OracleTranscript
    protocol → Type}
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol)) :
    V.nonAdaptiveModel (ProverOut := ProverOut) oracle = V'.nonAdaptiveModel oracle := by
  simp only [OracleVerifier.nonAdaptiveModel, h.run_eq]

/-- Agreeing verifiers are knowledge sound together in the non-adaptive straight-line
interface, for every family of output witnesses. -/
theorem Agrees.nonAdaptiveKnowledgeSoundness_iff (h : Agrees V V') {ProverOut WitOut :
    OracleTranscript protocol → Type} {WitIn DecodedWit : Type}
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (OracleVerifier.Output StmtOut outputOracles × DecodedWit))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      (OracleVerifier.Output StmtOut outputOracles) DecodedWit)
    (ε : ℝ≥0∞) :
    V.nonAdaptiveKnowledgeSoundness oracle inputRelation outputRelation D ε ↔
      V'.nonAdaptiveKnowledgeSoundness oracle inputRelation outputRelation D ε := by
  have hV := OracleVerifier.nonAdaptiveKnowledgeSoundness_iff V oracle inputRelation outputRelation
    D ε
  have hV' := OracleVerifier.nonAdaptiveKnowledgeSoundness_iff V' oracle inputRelation
    outputRelation D ε
  rw [hV, hV']
  unfold AdversaryModel.knowledgeSoundness
  apply exists_congr
  intro E
  change Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn WitOut at E
  simp only [OracleVerifier.nonAdaptiveStraightLine, OracleVerifier.nonAdaptiveModel,
    AdversaryModel.knowledgeSoundnessWith_ofFamily_iff, h.run_eq, h.extractionGame_eq]

/-- Agreeing verifiers satisfy `OracleVerifier.nonAdaptiveSoundness` together via `toPlain_eq`. -/
theorem Agrees.oracleVerifier_nonAdaptiveSoundness_iff (h : Agrees V V')
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) (ε : ℝ≥0∞) :
    V.nonAdaptiveSoundness oracle inputLanguage outputLanguage ε ↔
      V'.nonAdaptiveSoundness oracle inputLanguage outputLanguage ε := by
  rw [OracleVerifier.nonAdaptiveSoundness, OracleVerifier.nonAdaptiveSoundness, h.toPlain_eq]

/-- Agreeing verifiers are sound together in their non-adaptive models. -/
theorem Agrees.nonAdaptiveSoundness_iff (h : Agrees V V') {ProverOut : OracleTranscript
    protocol → Type}
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (verdict : (obs : Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
      outputOracles)) →
      Option (OracleVerifier.Output StmtOut outputOracles))
    (ε : ℝ≥0∞) :
    (V.nonAdaptiveModel oracle).soundness inputLanguage outputLanguage
        verdict ε ↔
      (V'.nonAdaptiveModel oracle).soundness inputLanguage outputLanguage
        verdict ε := by
  rw [h.nonAdaptiveModel_eq]

/-- Agreeing verifiers are complete together, for the same honest prover family
`honestProver`. -/
theorem Agrees.completeness_iff (h : Agrees V V') {ProverOut : OracleTranscript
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

/-- Agreeing verifiers have the same `OracleReduction.completeness` for a shared honest
prover. -/
theorem Agrees.oracleReduction_completeness_iff (h : Agrees V V')
    {WitIn WitOut : Type}
    (prover : OracleProver protocol StmtIn inputOracles WitIn StmtOut outputOracles WitOut)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (OracleVerifier.Output StmtOut outputOracles × WitOut))
    (ε : ℝ≥0∞) :
    (OracleReduction.mk prover V).completeness oracle inputRelation outputRelation ε ↔
      (OracleReduction.mk prover V').completeness oracle inputRelation outputRelation ε := by
  simp only [OracleReduction.completeness, OracleReduction.runOutcome, h.run_eq]

/-- Agreeing verifiers have the same valid-acceptance predicate. -/
theorem Agrees.validAcceptance_eq (h : Agrees V V')
    (outputLanguage : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
      Set (OracleVerifier.Output StmtOut outputOracles)) :
    (fun stmt tr => V.validAcceptance stmt tr (outputLanguage stmt tr)) =
      (fun stmt tr => V'.validAcceptance stmt tr (outputLanguage stmt tr)) := by
  funext stmt tr
  exact propext (h.validAcceptance_iff stmt tr _)

/-- Agreeing verifiers are round-by-round sound together. -/
theorem Agrees.rbrSoundnessUsing_iff (h : Agrees V V')
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞) :
    V.rbrSoundnessUsing inputLanguage outputLanguage draw ε ↔ V'.rbrSoundnessUsing inputLanguage
      outputLanguage draw ε := by
  have eq : (fun stmt tr => V.validAcceptance stmt tr outputLanguage) =
      (fun stmt tr => V'.validAcceptance stmt tr outputLanguage) :=
    funext fun stmt => funext fun tr => propext (h.validAcceptance_iff stmt tr _)
  rw [OracleVerifier.rbrSoundnessUsing_iff, OracleVerifier.rbrSoundnessUsing_iff, eq]

/-- Agreeing verifiers are round-by-round knowledge sound together, for every family of
output witnesses and every statement-and-transcript-indexed output relation. -/
theorem Agrees.rbrKnowledgeSoundnessPrefixDraw_iff (h : Agrees V V')
    {WitIn : (StmtIn × inputOracles.Data) → Type}
    {W : (StmtIn × inputOracles.Data) → OracleTranscript protocol → Type}
    (relIn : (stmt : StmtIn × inputOracles.Data) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop)
    (draw : PrefixDraw viewRoles ProbComp protocol) (ε : PrefixError oracleRoles protocol) :
    V.rbrKnowledgeSoundnessPrefixDraw relIn relOut draw ε ↔
      V'.rbrKnowledgeSoundnessPrefixDraw relIn relOut draw ε := by
  have eq : (fun stmt tr wit => V.validAcceptance stmt tr {t | relOut stmt tr t wit}) =
      (fun stmt tr wit => V'.validAcceptance stmt tr {t | relOut stmt tr t wit}) := by
    funext stmt tr _
    exact propext (h.validAcceptance_iff stmt tr _)
  rw [OracleVerifier.rbrKnowledgeSoundnessPrefixDraw_iff,
    OracleVerifier.rbrKnowledgeSoundnessPrefixDraw_iff, eq]

end Classical

/-! ## Transport along a tree equality -/

section Cast
variable {StmtIn : Type}
  {protocol protocol' : OracleProtocolSpec} {StmtOut : Type}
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
  {protocol protocol' : OracleProtocolSpec} {StmtOut : Type}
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
  {protocol protocol' : OracleProtocolSpec} {StmtOut : Type}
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
theorem nonAdaptiveSoundness_cast (e : protocol' = protocol)
    (V : OracleVerifier protocol' StmtIn StmtOut inputOracles
      outputOracles)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol'))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (ε : ℝ≥0∞) :
    (∀ ProverOut : OracleTranscript protocol → Type,
      ((V.cast e).nonAdaptiveModel (ProverOut := ProverOut) (e ▸ oracle)).soundness
        inputLanguage outputLanguage (fun obs => obs.2.2) ε) ↔
    (∀ ProverOut : OracleTranscript protocol' → Type,
      (V.nonAdaptiveModel (ProverOut := ProverOut) oracle).soundness inputLanguage outputLanguage
        (fun obs => obs.2.2) ε) := by
  subst e; exact Iff.rfl

/-- Transporting a verifier, its challenge oracle and its error along a tree equality preserves
round-by-round soundness. -/
theorem rbrSoundnessUsing_cast (e : protocol' = protocol)
    (V : OracleVerifier protocol' StmtIn StmtOut inputOracles
      outputOracles)
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (draw : QueryImpl (challengeSpec oracleRoles protocol') ProbComp)
    (ε : ChallengeNode oracleRoles protocol' → ℝ≥0∞) :
    (V.cast e).rbrSoundnessUsing inputLanguage outputLanguage (e ▸ draw) (e ▸ ε) ↔
      V.rbrSoundnessUsing inputLanguage outputLanguage draw ε := by
  subst e; exact Iff.rfl

/-- Transporting a verifier, its prefix-dependent challenge sampler and its error along a tree
equality preserves round-by-round knowledge soundness. Input witnesses depend on statements;
output witnesses and their relations depend on statements and completed transcripts. -/
theorem rbrKnowledgeSoundnessPrefixDraw_cast (e : protocol' = protocol)
    (V : OracleVerifier protocol' StmtIn StmtOut inputOracles
      outputOracles)
    {WitIn : (StmtIn × inputOracles.Data) → Type}
    {W : (StmtIn × inputOracles.Data) → OracleTranscript protocol → Type}
    (relIn : (stmt : StmtIn × inputOracles.Data) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop)
    (draw : PrefixDraw viewRoles ProbComp protocol') (ε : PrefixError oracleRoles protocol') :
    (V.cast e).rbrKnowledgeSoundnessPrefixDraw
        relIn relOut (e ▸ draw) (e ▸ ε) ↔
      V.rbrKnowledgeSoundnessPrefixDraw
        relIn (W := fun stmt tr => W stmt (e ▸ tr))
        (fun stmt tr out wit => relOut stmt (e ▸ tr) out wit) draw ε := by
  subst e; rfl

end ClassicalCast

end Interactive.OracleVerifier
