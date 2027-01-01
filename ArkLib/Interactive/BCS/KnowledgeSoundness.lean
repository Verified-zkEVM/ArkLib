/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.Soundness
public import ArkLib.ToVCVio.ExperimentPrivate
public import VCVio.EvalDist.Monad.Disagreement.Measure
public import ArkLib.Interactive.Security.Implications.KnowledgeSoundness

/-!
# Straight-line knowledge soundness of interactive BCS

The proof of adaptive knowledge soundness extends the adaptive reduction in
Lemma 24.3.2 of [ChiesaYogev2024] to knowledge extraction.
The source decoder uses the compiled prover's saved transcript. Extraction drift accounts
for the change from commitment-time prefixes to the final log.

## Main definitions

* `sourceDecoder` decodes an output using the retained argument transcript.
* `bcsExtractor` rebuilds the oracle transcript from the final log and runs the source
  extractor with private coins.

## Main statements

* `bcs_boundedKnowledgeSoundness` adds the sum of the extraction errors to the source
  knowledge error.
* `bcs_boundedKnowledgeSoundness_clear` preserves the source error with clear commitments.
* `bcs_boundedKnowledgeSoundness_of_rbr` supplies one extractor for every prover budget.

## Implementation notes

The compiled and source experiments both separate verification from the extractor's coin
draws. On an accepting trace without an extraction failure, the two reconstructed
transcripts agree. Hence the private draws have identical laws even for a randomized
source extractor.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Theorem 24.3.1 and Lemma 24.3.2.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive.BCS

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {p : OracleProtocolSpec}
  {X S T W U : Type} {I : OracleInterface X} {B : OracleBundle}

/-- Adapt the argument decoder to the input and record that the IOP prover saves at a leaf.
On acceptance the source and compiled statements differ only by empty oracle data.
The source knowledge bound covers arbitrary records chosen by the source prover. The
recorded input selects `D`, even if it differs from the actual input used by the relation
and extractor. The reduction saves the actual input, compiled transcript and prover output. -/
def sourceDecoder (p : OracleProtocolSpec) {q : ProtocolSpec} {O : Transcript q → Type}
    (D : X → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := O) T U) :
    Extractor.OutputDecoder (roles := oracleRoles) (protocol := p)
      (ProverOut := fun _ => Record X q O) (OracleVerifier.Output T .empty) U where
  claim _ record := ((D record.1).claim record.2.1 record.2.2).map fun y => (y, ())
  witness obs y _ :=
    let record := obs.2.1
    (D record.1).witness ⟨record.2.1, record.2.2, some y.1⟩ y.1 rfl

/-- Extract each oracle message from the final flat prover log and run the IOP extractor
with its own private coins. Verification queries never enter the extraction log. -/
def bcsExtractor (s : Schemes ambient p) (e : Extractors s)
    (E : Extractor.OracleStraightLine p X W U) :
    Extractor.StraightLine ambient (protocol s) X W U :=
  fun input tr w log _ => OptionT.mk
    (liftCompLeft (E input (extractTranscript s e tr (fun _ => log)) w).run)

variable (world : StatefulOracle unifSpec ambient) (V : OracleVerifier p S T B .empty)
  (R : Set ((S × B.Data) × W)) (K : Set (T × U)) (ε : ℝ≥0∞) (t : ℕ)
  (E : Extractor.OracleStraightLine p (S × B.Data) W U)
  [∀ c, SampleableType (challengeSpec oracleRoles p c)]

/-- Once verification has finished, the extractor uses only its own private coins. -/
private def afterVerdict {A Y : Type} (x : X) (obs : A) (J : OutputJudgement A Y U)
    (extract : U → ProbComp (Option W)) : ProbComp (X × A × Option W) :=
  (fun w => (x, obs, w)) <$> (match h : J.verdict obs with
    | none => pure none
    | some y => (J.witness obs y h).elim (pure none) extract)

section Experiments

variable (s : Schemes ambient p) (d : Budgets s)
  {O : Transcript (protocol s) → Type}
  (D : S × B.Data → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := O) T U)
  (adv : AdaptiveProver ambient (S × B.Data) (protocol s) O)

/-- Run the source extractor on the messages recovered from the final flat log. -/
private def finalExtraction (z : Trace ambient (protocol s) O (S × B.Data) T) :=
  afterVerdict z.input z.obs (D z.input).judgement (fun u =>
    (E z.input (extractTranscript s d.extractors z.obs.1
      (fun _ => z.initial ++ z.segments.concat)) u).run)

omit [∀ c, SampleableType (challengeSpec oracleRoles p c)] in
/-- The compiled extraction experiment samples a trace and then uses the final log. -/
private theorem compiled_experiment
    [∀ c, SampleableType (challengeSpec plainRoles (protocol s) c)] :
    (world.prod (.fresh _)).experiment ((verifier s V).adaptiveExtractionGame
      (fun x => (D x).witness) (bcsExtractor s d.extractors E) adv) =
    (traceRun s world V adv >>= finalExtraction E s d D) := by
  unfold traceRun
  rw [← StatefulOracle.experiment_bind_private,
    Verifier.adaptiveExtractionGame_eq_segments _ _ _ _ (SubSpec.identity ambient),
    Verifier.liftWorld_self]
  congr 1
  rw [bind_assoc]
  refine bind_congr fun ⟨⟨input, state⟩, log⟩ => ?_
  dsimp only
  rw [_root_.map_bind, bind_assoc]
  refine bind_congr fun ⟨⟨tr, out, verdict⟩, seg, vLog⟩ => ?_
  cases verdict with
  | none =>
    simp only [finalExtraction, afterVerdict, Extractor.OutputDecoder.judgement,
      OutputJudgement.ofOutcome, LawfulMonad.pure_bind, LawfulApplicative.map_pure, liftComp_pure]
  | some y =>
    simp only [finalExtraction, afterVerdict, Extractor.OutputDecoder.judgement,
      OutputJudgement.ofOutcome, LawfulMonad.pure_bind, bcsExtractor, OptionT.run_mk,
      Functor.map_map, liftComp_map]
    cases (D input).witness ⟨tr, out, some y⟩ y rfl with
    | none => simp
    | some u =>
      simp only [Option.elim_some, liftCompLeft]
      rw [liftComp_liftComp (spec₁ := unifSpec) (spec₂ := unifSpec + ambient)
        (spec₃ := unifSpec + (ambient + challengeSpec plainRoles (protocol s))) (fun _ => rfl)]

/-- Source extraction uses the record retained by the online prover. -/
private def sourceExtraction (x : S × B.Data) (tr : OracleTranscript p)
    (record : Record (S × B.Data) (protocol s) O) (verdict : Option (T × Unit)) :=
  afterVerdict x ⟨tr, record, verdict⟩ (sourceDecoder p D).judgement
    (fun u => (E x tr u).run)

variable [∀ c, SampleableType (challengeSpec plainRoles (protocol s) c)]

/-- Move the source extractor's private coins outside the challenge experiment. -/
private theorem source_experiment :
    (StatefulOracle.fresh _).experiment (OracleVerifier.withRandomInput (choose s world adv)
      (reductionProver s world d.extractors adv)
      (V.extractionGame (sourceDecoder p D).witness E)) =
    ((StatefulOracle.fresh _).experiment (OracleVerifier.withRandomInput (choose s world adv)
      (reductionProver s world d.extractors adv) (fun x => V.run x.1 x.2)) >>= fun z =>
        sourceExtraction E s D z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  rw [← StatefulOracle.experiment_bind_private]
  congr 1
  unfold OracleVerifier.withRandomInput
  rw [bind_assoc]
  refine bind_congr fun ⟨x, state⟩ => ?_
  dsimp only [OracleVerifier.extractionGame]
  rw [_root_.map_bind, bind_map_left]
  refine bind_congr fun ⟨tr, record, verdict⟩ => ?_
  cases verdict with
  | none =>
    simp only [sourceExtraction, afterVerdict, Extractor.OutputDecoder.judgement,
      OutputJudgement.ofOutcome, LawfulApplicative.map_pure, liftComp_pure]
  | some y =>
    simp only [sourceExtraction, afterVerdict, Extractor.OutputDecoder.judgement,
      OutputJudgement.ofOutcome, Functor.map_map, liftComp_map]
    cases (sourceDecoder p D).witness ⟨tr, record, some y⟩ y rfl <;> simp

/-- Apply the source verifier to the transcript reconstructed online, then extract. -/
private def onlineExtraction (x : S × B.Data) (tr : OracleTranscript p)
    (record : Record (S × B.Data) (protocol s) O) :=
  sourceExtraction E s D x tr record
    ((V.verifyWith x.1 (toView p tr) (x.2, viewMessages p tr)).map (fun y => (y, ())))

/-- Feed the online transcript to the source verifier and the saved outcome to its decoder. -/
private def reducedExtraction (z : Trace ambient (protocol s) O (S × B.Data) T) :=
  onlineExtraction V E s D z.input (extractTranscript s d.extractors z.obs.1 z.cut)
    (z.input, ⟨z.obs.1, z.obs.2.1⟩)

/-- The source extraction experiment and the online reconstruction have identical laws. -/
private theorem reduced_experiment :
    (traceRun s world V adv >>= reducedExtraction V E s d D) =ᵈ
      (StatefulOracle.fresh _).experiment (OracleVerifier.withRandomInput (choose s world adv)
        (reductionProver s world d.extractors adv)
        (V.extractionGame (sourceDecoder p D).witness E)) := by
  rw [source_experiment]
  refine (coupling_bind s d world V adv (onlineExtraction V E s D)).trans ?_
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  rw [source_verdict_eq s d world V adv hz]
  exact .refl _

omit [∀ c, SampleableType (challengeSpec oracleRoles p c)] in
/-- Dropping the extracted witness leaves the entire observation distribution unchanged. -/
private theorem extraction_observation :
    (ExtractionInterface.observation <$>
      (world.prod (.fresh _)).experiment ((verifier s V).adaptiveExtractionGame
        (fun x => (D x).witness) (bcsExtractor s d.extractors E) adv)) =ᵈ
    (world.prod (.fresh _)).experiment ((verifier s V).adaptiveRun adv) := by
  rw [compiled_experiment, ← traceRun_marginal, _root_.map_bind]
  conv_rhs => rw [map_eq_pure_bind]
  refine EvalDistEq.bind_right _ fun z => ?_
  rw [finalExtraction, afterVerdict, Functor.map_map]
  dsimp only [ExtractionInterface.observation]
  exact EvalDistEq.map_const (spec := unifSpec) (α := Option W) _ (z.input, z.obs)

/-- Failure of the compiled knowledge experiment. -/
private def compiledFailure (z : (S × B.Data) × Outcome plainRoles (protocol s) O T × Option W) :
    Prop :=
  (D z.1).judgement.valid K z.2.1 ∧ ∀ w ∈ z.2.2, (z.1, w) ∉ R

/-- Failure of the source knowledge experiment, with the empty output data restored. -/
private def sourceKnowledgeFailure (z : (S × B.Data) × Outcome oracleRoles p
    (fun _ => Record (S × B.Data) (protocol s) O) (T × Unit) × Option W) : Prop :=
  (sourceDecoder p D).judgement.valid {y | (y.1.1, y.2) ∈ K} z.2.1 ∧
    ∀ w ∈ z.2.2, (z.1, w) ∉ R

/-- Apply fixed-input knowledge soundness after sampling the input and the private state. -/
private theorem reduced_failure_le
    (source : V.nonAdaptiveKnowledgeSoundnessWithExtractor R {z | (z.1.1, z.2) ∈ K}
      (sourceDecoder p D) E ε) :
    Pr{let z ← traceRun s world V adv >>= reducedExtraction V E s d D}[
      sourceKnowledgeFailure R K s D z] ≤ ε := by
  rw [(reduced_experiment world V E s d D adv).prEvent_eq]
  exact V.knowledgeSoundness_of_randomInput (challengeQueryImpl oracleRoles p)
    (choose s world adv) (reductionProver s world d.extractors adv) (sourceDecoder p D) E source

omit [∀ c, SampleableType (challengeSpec oracleRoles p c)] in
/-- On a good trace, both decoders see the same accepted outcome and both source
extractor calls receive the same oracle transcript. -/
private theorem failure_le_of_no_extractionFailure
    (z : Trace ambient (protocol s) O (S × B.Data) T) (hz : z ∈ support (traceRun s world V adv))
    (good : ¬ AcceptedExtractionFailure s d (fun _ => True) z) :
    Pr{let r ← finalExtraction E s d D z}[compiledFailure R K s D r] ≤
    Pr{let r ← reducedExtraction V E s d D z}[sourceKnowledgeFailure R K s D r] := by
  by_cases valid : (D z.input).judgement.valid K z.obs
  · obtain ⟨y, hy, u, hu, hk⟩ := valid
    change z.obs.2.2 = some y at hy
    obtain ⟨agree, accept⟩ := source_accepts_of_compiled_accepts s d world V adv z y hz hy good
    unfold finalExtraction reducedExtraction onlineExtraction sourceExtraction
    rw [accept, ← agree]
    obtain ⟨input, initial, ⟨tr, out, verdict⟩, seg⟩ := z
    dsimp only at hy
    subst verdict
    rw [afterVerdict, afterVerdict, prEvent_map, prEvent_map]
    refine prEvent_mono _ _ _ fun w hw => ?_
    exact ⟨⟨(y, ()), rfl, u, hu, hk⟩, hw.2⟩
  · rw [finalExtraction, afterVerdict, prEvent_map]
    exact (prEvent_eq_zero_of_forall_not _ _ fun _ h => valid h.1).le.trans zero_le

/-- The only additional loss is the joint probability of acceptance and extraction failure. -/
private theorem compiled_failure_le (δ : ℝ≥0∞)
    (source : V.nonAdaptiveKnowledgeSoundnessWithExtractor R {z | (z.1.1, z.2) ∈ K}
      (sourceDecoder p D) E ε)
    (failures :
      Pr{let z ← traceRun s world V adv}[AcceptedExtractionFailure s d (fun _ => True) z] ≤ δ) :
    Pr{let z ← (world.prod (.fresh _)).experiment ((verifier s V).adaptiveExtractionGame
      (fun x => (D x).witness) (bcsExtractor s d.extractors E) adv)}[
        compiledFailure R K s D z] ≤ ε + δ := by
  rw [compiled_experiment]
  have h := prEvent_bind_le_add_of_disagree (ε₂ := 0) (q := fun b : Prop => b)
    (my := fun z => compiledFailure R K s D <$> finalExtraction E s d D z)
    (oc := fun z => sourceKnowledgeFailure R K s D <$> reducedExtraction V E s d D z)
    failures (by
      intro z hz good
      rw [add_zero, prEvent_map, prEvent_map]
      exact failure_le_of_no_extractionFailure world V R K E s d D adv z hz good)
  rw [← _root_.map_bind, ← _root_.map_bind, prEvent_map, prEvent_map, add_zero] at h
  exact h.trans (add_le_add (reduced_failure_le world V R K ε E s d D adv source) le_rfl)

/-- Transfer the source knowledge bound to an arbitrary bounded prover. -/
private theorem knowledgeSoundness_of_failure_bound (δ : ℝ≥0∞)
    (source : V.nonAdaptiveKnowledgeSoundnessWithExtractor R {z | (z.1.1, z.2) ∈ K}
      (sourceDecoder p D) E ε)
    (failures : ∀ adv : AdaptiveProver ambient (S × B.Data) (protocol s) O,
      IsQueryBoundP adv.program (AdaptiveProver.worldSelector (fun _ => True)) t →
      Pr{let z ← traceRun s world V adv}[AcceptedExtractionFailure s d (fun _ => True) z] ≤ δ) :
    (verifier s V).boundedKnowledgeSoundnessWithExtractor world (fun _ => True) R K t D
      (bcsExtractor s d.extractors E) (ε + δ) := by
  intro (a : BoundedAdaptiveProver ambient (S × B.Data) (protocol s) O (fun _ => True) t)
  let : MeasurableSpace ((S × B.Data) × Outcome plainRoles (protocol s) O T × Option W) := ⊤
  refine ⟨?_, le_rfl, ?_⟩
  · let : MeasurableSpace ((S × B.Data) × Outcome plainRoles (protocol s) O T) := ⊤
    have obs := (extraction_observation world V E s d D a.val).evalDist_eq
    rw [evalDist_map _ measurable_from_top] at obs
    exact obs
  · have h := compiled_failure_le world V R K ε E s d D a.val δ source (failures a.val a.property)
    rw [prEvent_eq_evalDist_of_discrete] at h
    exact h

end Experiments

/-- For clear commitments, extracting the published messages preserves the source
knowledge error bound for every adaptive prover budget. -/
theorem bcs_boundedKnowledgeSoundness_clear (eqs : Comparisons p)
    [∀ c, SampleableType (challengeSpec plainRoles (protocol (clearSchemes ambient eqs)) c)]
    {O : Transcript (protocol (clearSchemes ambient eqs)) → Type}
    (D : S × B.Data → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := O) T U)
    (source : V.nonAdaptiveKnowledgeSoundnessWithExtractor R {z | (z.1.1, z.2) ∈ K}
      (sourceDecoder p D) E ε) :
    (verifier (clearSchemes ambient eqs) V).boundedKnowledgeSoundnessWithExtractor world
      (fun _ => True) R K t D (bcsExtractor _ (clearExtractors ambient eqs) E) ε := by
  rw [← add_zero ε]
  refine knowledgeSoundness_of_failure_bound world V R K ε t E _
    (clearBudgets ambient eqs) D 0 source ?_
  intro adv _
  exact le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun _ hz =>
    clear_noExtractionFailure world V eqs adv hz)

variable (s : Schemes ambient p) (d : Budgets s) (C : ExtractionGames s d)
  [∀ c, SampleableType (challengeSpec plainRoles (protocol s) c)]
  {O : Transcript (protocol s) → Type}
  (D : S × B.Data → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := O) T U)

/-- Suppose the source extractor has knowledge error at most `ε` for the adapted decoder
and every supported decision log respects the read bound at each oracle node. Each oracle
scheme must satisfy stability, its verification cost bound and online batch extractability.
For any adaptive prover making at most `t` world queries, the probability of a valid decoded
output in `K` without an extracted witness in `R` is at most `ε + C.error t`. The same
extractor works at every prover budget. -/
theorem bcs_boundedKnowledgeSoundness
    (source : V.nonAdaptiveKnowledgeSoundnessWithExtractor R {z | (z.1.1, z.2) ∈ K}
      (sourceDecoder p D) E ε)
    (reads : ReadBound s d V) (extractable : OnlineExtractable s d world C) :
    (verifier s V).boundedKnowledgeSoundnessWithExtractor world (fun _ => True) R K t D
      (bcsExtractor s d.extractors E) (ε + C.error t) := by
  exact knowledgeSoundness_of_failure_bound world V R K ε t E s d D (C.error t) source
    fun adv h => extractionFailure_le_error s d world V adv C t h reads extractable

/-- A round-by-round knowledge bound supplies one source extractor for all prover budgets.
The source contribution is bounded by the largest path sum of node errors. -/
theorem bcs_boundedKnowledgeSoundness_of_rbr (err : ChallengeNode oracleRoles p → ℝ≥0∞)
    (source : V.rbrKnowledgeSoundness R {z | (z.1.1, z.2) ∈ K} err)
    (paths : ∀ r, ∑ c ∈ challengeNodesOn oracleRoles p r, err c ≤ ε)
    (reads : ReadBound s d V) :
    ∃ E : Extractor.OracleStraightLine p (S × B.Data) W U,
      ∀ t, OnlineExtractable s d world C →
        (verifier s V).boundedKnowledgeSoundnessWithExtractor world (fun _ => True) R K t D
          (bcsExtractor s d.extractors E) (ε + C.error t) := by
  have h := OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness_le
    source (sourceDecoder p D) paths
  obtain ⟨E, hE⟩ := (V.nonAdaptiveKnowledgeSoundness_iff (.fresh _) _ _ _ _).mp h
  refine ⟨E, fun t extractable => bcs_boundedKnowledgeSoundness world V R K ε t E s d C D
    ?_ reads extractable⟩
  exact (V.nonAdaptiveKnowledgeSoundnessWithExtractor_iff (.fresh _) _ _ _ _ _).mpr hE

end Interactive.BCS
