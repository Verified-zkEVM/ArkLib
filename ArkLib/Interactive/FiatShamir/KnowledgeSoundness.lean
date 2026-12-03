/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.FiatShamir.Extractor
public import ArkLib.Interactive.FiatShamir.Soundness
public import ArkLib.Interactive.NonInteractive.Logged

/-!
# Fiat–Shamir extraction games

The verifier's completion queries determine its view. Removing those queries from its log
leaves exactly the decision log of the source verifier.

On acceptance, the translated SR decoder uses the one-message decoder on the statement, path,
payload and verdict. The Fiat–Shamir extractor can reconstruct the completed view from the
verifier log, as in the straight-line fragment of [ChiesaYogev2024, v1.2, Theorem 14.4.1].
The equivalence concerns the probability of valid acceptance with failed extraction.
The extractors in [CO25, Theorem 3.19]
read the statement, the prover's trace and the proof or final messages
([CO25, Definitions 3.6 and 3.14]) in the straight-line case. The rewinding case also gives
the extractor the verifier's challenges and black-box access to the prover.
-/

@[expose] public section

namespace Interactive

open PFunctor FreeM OracleSpec OracleComp Oracle MeasureTheory
open scoped ENNReal

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {protocol : Protocol} {StmtOut : Path protocol
    → Type}

local notation "World" => ambient + keyedChallengeSpec StmtIn protocol
local notation "compiled" => Protocol.narg (Path protocol)

private theorem log_right {ι κ A : Type} {a : OracleSpec ι} {b : OracleSpec κ}
    (p : OracleComp b A) :
    (simulateQ (QueryImpl.id' (a + b)).restrictRight p).withQueryLog =
      (fun z => (z.1, QueryLog.inr z.2)) <$>
        simulateQ (QueryImpl.id' (a + b)).restrictRight p.withQueryLog := by
  apply withQueryLog_simulateQ_of_query
  intro q
  simp only [simulateQ_spec_query, withQueryLog_query, simulateQ_bind, simulateQ_pure,
    map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
  exact withQueryLog_query (spec := a + b) (.inr q)

private theorem log_left {ι κ A : Type} {a : OracleSpec ι} {b : OracleSpec κ}
    (p : OracleComp a A) :
    (simulateQ (QueryImpl.id' (a + b)).restrictLeft p).withQueryLog =
      (fun z => (z.1, QueryLog.inl z.2)) <$>
        simulateQ (QueryImpl.id' (a + b)).restrictLeft p.withQueryLog := by
  apply withQueryLog_simulateQ_of_query
  intro q
  simp only [simulateQ_spec_query, withQueryLog_query, simulateQ_bind, simulateQ_pure,
    map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
  exact withQueryLog_query (spec := a + b) (.inl q)

/-- The compiled decision logs the keyed answers from completion and then the source decision. -/
theorem FiatShamir.liftComp_logged_decide (V : Verifier ambient protocol StmtIn StmtOut)
    (stmt : StmtIn)
    (path' : Path compiled) (tr : PlainView compiled path') :
    liftComp (V.fiatShamir.decide stmt path' tr).run.withQueryLog (unifSpec + World) =
      (do
        let path := Protocol.narg.pathEquiv path'
        let view ← simulateQ QueryImpl.challengeWithCoins (complete stmt path)
        let z ← simulateQ QueryImpl.verifierWithCoins (V.decide stmt path view).run.withQueryLog
        pure (z.1, verifierLog stmt view z.2)) := by
  let route := QueryImpl.ofLift World (OracleComp (unifSpec + World))
  have left {A : Type} (x : OracleComp ambient A) :
      simulateQ route (simulateQ (QueryImpl.id' World).restrictLeft x) =
        simulateQ QueryImpl.verifierWithCoins x := by
    apply QueryImpl.simulateQ_simulateQ_eq_of_apply
    exact fun q => simulateQ_spec_query route (.inl q)
  have right {A : Type} (x : OracleComp (keyedChallengeSpec StmtIn protocol) A) :
      simulateQ route (simulateQ (QueryImpl.id' World).restrictRight x) =
        simulateQ QueryImpl.challengeWithCoins x := by
    apply QueryImpl.simulateQ_simulateQ_eq_of_apply
    exact fun q => simulateQ_spec_query route (.inr q)
  change simulateQ route (withQueryLog (_ >>= _)) = _
  simp only [withQueryLog_bind, log_right, log_left, withQueryLog_complete,
    simulateQ_bind, left, right, map_eq_pure_bind, simulateQ_pure, bind_assoc,
    LawfulMonad.pure_bind]
  rfl

variable {ProverOut WitOut : Transcript plainRoles (Protocol.narg (Path protocol)) → Type} {WitIn :
    StmtIn → Type}
  {outputRelation : PromiseRelation.Family (Path protocol) StmtOut}

local notation "outputAt" => fun path => outputRelation (Protocol.narg.pathEquiv path)
local notation "Decoder" => StmtIn → Extractor.OutputDecoder (protocol := compiled)
    (roles := plainRoles)
  (ProverOut := ProverOut) (WitOut := WitOut) outputAt
local notation "Payload" => fun (_ : StmtIn) (path : Path protocol) => ProverOut (Sigma.mk path ())
local notation "RunOutcome" => SROutcome ambient StmtIn protocol Payload StmtOut

/-- Decode an SR payload using the one-message decoder at its accepted verdict. -/
def FiatShamir.srWitness (D : Decoder) (stmt : StmtIn) (path' : Path protocol) (_view : PlainView
    protocol path')
    (t : StmtOut path') (out : ProverOut ⟨path', ()⟩) :
    Option ((outputRelation path').Witness t) :=
  (D stmt).witness ⟨⟨path', ()⟩, out, some t⟩ t rfl

/-- Convert a witness for the accepted SR output statement into the compiled extractor's
output-witness type for the same path. -/
def FiatShamir.srReadOut (D : Decoder) (stmt : StmtIn) (path : Path protocol) (t : StmtOut path)
    (w : (outputRelation path).Witness t) :=
  (D stmt).convert ⟨path, ()⟩ t w

private theorem extraction_eq (V : Verifier ambient protocol StmtIn StmtOut) (D : Decoder)
    (E : Extractor.StraightLine World compiled WitIn WitOut)
    (adv : AdaptiveProver World StmtIn compiled ProverOut) :
    NARG.extractionProgram V.fiatShamir (fun x => (D x).reader) E adv =
      (fun z => ⟨z.1, SROutcome.nargOutcome z.2.1, z.2.2⟩) <$>
        srExtractionGame V (FiatShamir.srWitness D) (FiatShamir.srReadOut D) E.toSR adv.toSR := by
  unfold NARG.extractionProgram srExtractionGame srGame AdaptiveProver.toSR
  simp only [withQueryLog_map, _root_.map_bind, bind_map_left, bind_assoc,
    Verifier.liftWorld_self, FiatShamir.liftComp_logged_decide, Functor.map_map,
    LawfulMonad.pure_bind]
  apply bind_congr
  rintro ⟨⟨stmt, path, out⟩, log⟩
  dsimp only
  apply bind_congr
  intro view
  apply bind_congr
  rintro ⟨v, decision⟩
  cases v with
  | none => rfl
  | some t =>
    unfold SROutcome.extractWith Extractor.OutputDecoder.reader FiatShamir.srWitness
    dsimp only
    cases (D stmt).witness ⟨⟨path, ()⟩, out, some t⟩ t rfl with
    | none => rfl
    | some w =>
      simp only [Option.map_some, Option.elim_some, map_eq_pure_bind]
      rfl

variable [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ q, SampleableType (challengeSpec plainRoles protocol q)] (world : StatefulOracle unifSpec
    ambient)
  (V : Verifier ambient protocol StmtIn StmtOut)

/-- The joint Fiat–Shamir experiment projects the SR outcome to the proof, payload and verdict.
The projection preserves the chosen statement and the extracted witness. -/
theorem Verifier.experiment_fiatShamir_extraction (D : Decoder)
    (E : Extractor.StraightLine World compiled WitIn WitOut)
    (adv : AdaptiveProver World StmtIn compiled ProverOut) :
    ((world.prod (.cached _)).prod (.fresh _)).experiment
        (V.fiatShamir.adaptiveExtractionGame (fun x => (D x).reader) E adv) =
      (fun z => ⟨z.1, SROutcome.nargOutcome z.2.1, z.2.2⟩) <$>
        (world.prod (.cached _)).experiment
          (srExtractionGame V (FiatShamir.srWitness D) (FiatShamir.srReadOut D)
            E.toSR adv.toSR) := by
  rw [NARG.adaptiveExtractionGame_eq, Protocol.narg.experiment_prod _ (.fresh _) PUnit.unit rfl,
    extraction_eq, StatefulOracle.experiment_map]

local notation "NObs" => Outcome plainRoles compiled ProverOut (fun path => StmtOut
    (Protocol.narg.pathEquiv path))

private def bad {O : Type} (inputRelation : PromiseRelation StmtIn) (valid : StmtIn → O → Prop)
    (z : (stmt : StmtIn) × O × Option (inputRelation.Witness stmt)) :=
  inputRelation.admissible z.1 ∧ valid z.1 z.2.1 ∧ ∀ w ∈ z.2.2, ¬ inputRelation.rel z.1 w

omit [DecidableEq StmtIn] in
private theorem measurable_bad {O : Type} [MeasurableSpace O] [DiscreteMeasurableSpace O]
    (inputRelation : PromiseRelation StmtIn) [∀ stmt, MeasurableSpace (inputRelation.Witness stmt)]
    [∀ stmt, DiscreteMeasurableSpace (inputRelation.Witness stmt)] (valid : StmtIn → O → Prop) :
    MeasurableSet {z | bad inputRelation valid z} := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro stmt
  change MeasurableSet {z : O × Option (inputRelation.Witness stmt) |
      inputRelation.admissible stmt ∧ valid stmt z.1 ∧ ∀ w ∈ z.2, ¬ inputRelation.rel stmt w}
  by_cases ha : inputRelation.admissible stmt
  · simp only [ha, true_and]
    exact (measurable_fst (MeasurableSet.of_discrete (s := {o | valid stmt o}))).inter
      (measurable_snd (MeasurableSet.of_discrete (s := {o | ∀ w ∈ o, ¬ inputRelation.rel stmt w})))
  · simp [ha]

/-- Read the compiled prover's output claim at the SR prover's chosen statement. -/
def FiatShamir.srClaim (D : Decoder) (o : RunOutcome) :=
  (D o.stmt).claim ⟨o.path, ()⟩ o.proverOut

omit [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
    [∀ q, SampleableType (challengeSpec plainRoles protocol q)] in
private theorem valid_eq (D : Decoder) (o : RunOutcome) :
    (D o.stmt).judgement.valid o.nargOutcome ↔
      (SROutcome.outputJudgement outputRelation (FiatShamir.srClaim D)
        (FiatShamir.srWitness D)).valid o := by
  rcases o with ⟨stmt, path, view, out, v, log, decision⟩
  cases v with
  | none => simp [OutputJudgement.valid, Extractor.OutputDecoder.judgement,
      OutputJudgement.ofOutcome, SROutcome.outputJudgement, SROutcome.nargOutcome]
  | some t =>
    constructor <;> rintro ⟨v, h, w, hw, hr⟩ <;>
      obtain rfl := Option.some.inj h <;> exact ⟨t, rfl, w, hw, hr⟩

private theorem bad_mass (inputRelation : PromiseRelation StmtIn) (D : Decoder)
    (E : Extractor.StraightLine World compiled inputRelation.Witness WitOut)
    (adv : AdaptiveProver World StmtIn compiled ProverOut) :
    letI : MeasurableSpace RunOutcome := ⊤
    letI : MeasurableSpace NObs := ⊤
    letI : ∀ stmt, MeasurableSpace (inputRelation.Witness stmt) := fun _ => ⊤
    𝒟[((world.prod (.cached _)).prod (.fresh _)).experiment
      (V.fiatShamir.adaptiveExtractionGame (fun x => (D x).reader) E adv)]
        {z | bad inputRelation (fun x => (D x).judgement.valid) z} =
    𝒟[(world.prod (.cached _)).experiment
      (srExtractionGame V (FiatShamir.srWitness D) (FiatShamir.srReadOut D) E.toSR adv.toSR)]
        {z | bad inputRelation (fun _ =>
          (SROutcome.outputJudgement outputRelation (FiatShamir.srClaim D)
            (FiatShamir.srWitness D)).valid) z} := by
  let : MeasurableSpace RunOutcome := ⊤
  let : MeasurableSpace NObs := ⊤
  let : ∀ stmt, MeasurableSpace (inputRelation.Witness stmt) := fun _ => ⊤
  rw [← prEvent_eq_evalDist _ _ (measurableSet_setOfPred.mp (measurable_bad inputRelation _)),
    ← prEvent_eq_evalDist _ _ (measurableSet_setOfPred.mp (measurable_bad inputRelation _)),
    V.experiment_fiatShamir_extraction world D E adv, prEvent_map]
  apply prEvent_congr_of_support
  intro z hz
  have hz' := StatefulOracle.support_experiment_subset _ _ hz
  rw [srExtractionGame, mem_support_bind_iff] at hz'
  obtain ⟨o, _, hz'⟩ := hz'
  rw [_root_.support_map] at hz'
  obtain ⟨w, _, rfl⟩ := hz'
  exact and_congr_right fun _ => and_congr_left fun _ => valid_eq D o

variable (counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop) [DecidablePred
    counts]
  (Q : ℕ)

private theorem marginal (inputRelation : PromiseRelation StmtIn) (D : Decoder)
    (E : Extractor.StraightLine World compiled inputRelation.Witness WitOut)
    (adv : NARG.BoundedProver World StmtIn (Path protocol) ProverOut counts Q) :
    letI : MeasurableSpace StmtIn := ⊤
    letI : MeasurableSpace NObs := ⊤
    letI : ∀ stmt, MeasurableSpace (inputRelation.Witness stmt) := fun _ => ⊤
    𝒟[((world.prod (.cached _)).prod (.fresh _)).experiment
      (V.fiatShamir.adaptiveExtractionGame (fun x => (D x).reader) E adv.val)].map
      ExtractionInterface.observation =
      𝒟[((world.prod (.cached _)).prod (.fresh _)).experiment
        (V.fiatShamir.adaptiveRun adv.val)] := by
  let : MeasurableSpace StmtIn := ⊤
  let : MeasurableSpace RunOutcome := ⊤
  let : MeasurableSpace NObs := ⊤
  let : ∀ stmt, MeasurableSpace (inputRelation.Witness stmt) := fun _ => ⊤
  let a := adv.val.toSR
  have h := V.srExtractionInterface_marginal world counts Q (FiatShamir.srWitness D)
    (FiatShamir.srReadOut D) E.toSR ⟨a, (adv.val.isQueryBoundP_toSR_iff ..).mpr adv.property⟩
  dsimp only [Verifier.srExtractionInterface, Verifier.srModel] at h
  rw [← evalDist_map _ ExtractionInterface.measurable_observation,
    StatefulOracle.experiment_map] at h
  let project (z : StmtIn × RunOutcome) := (z.1, z.2.nargOutcome)
  have hp : Measurable project :=
    measurable_fst.prodMk
      ((Measurable.of_discrete (f := fun o : RunOutcome => o.nargOutcome)).comp measurable_snd)
  have hm := congrArg (fun m : Measure (StmtIn × RunOutcome) => m.map project) h
  rw [← evalDist_map _ hp, ← evalDist_map _ hp, Functor.map_map, Functor.map_map] at hm
  rw [← evalDist_map _ ExtractionInterface.measurable_observation,
    V.experiment_fiatShamir_extraction world D E adv.val, Functor.map_map,
    V.experiment_fiatShamir_outcome world adv.val]
  exact hm

/-- At budget `Q` and error `ε`, adaptive Fiat–Shamir knowledge soundness for extractor `E` is
equivalent to adaptive SR knowledge soundness for its translation. The two judgements use the same
decoded witness on acceptance. -/
theorem Verifier.fiatShamir_knowledgeSoundness_iff_sr (inputRelation : PromiseRelation StmtIn)
    (D : Decoder)
    (E : Extractor.StraightLine World compiled inputRelation.Witness WitOut) (ε : ℝ≥0∞) :
    NARG.Verifier.knowledgeSoundnessWith V.fiatShamir (world.prod (.cached _))
        counts inputRelation outputRelation Q D E ε ↔
      V.srKnowledgeSoundnessWith world counts inputRelation outputRelation (FiatShamir.srClaim D)
        (FiatShamir.srWitness D) (FiatShamir.srReadOut D) E.toSR Q ε := by
  let : MeasurableSpace StmtIn := ⊤
  let : MeasurableSpace RunOutcome := ⊤
  let : MeasurableSpace NObs := ⊤
  let : ∀ stmt, MeasurableSpace (inputRelation.Witness stmt) := fun _ => ⊤
  constructor
  · intro h adv
    let n := adv.val.toNARG (ProverOut := ProverOut) (fun _ _ => id)
    have hn : IsQueryBoundP n.nargProgram counts Q :=
      (SRProver.isQueryBoundP_toNARG_iff ..).mpr adv.property
    obtain ⟨_, _, bound⟩ := h ⟨n, hn⟩
    refine ⟨V.srExtractionInterface_marginal world counts Q _ _ E.toSR adv, le_rfl, ?_⟩
    have heq := bad_mass world V inputRelation D E n
    have roundTrip : n.toSR = adv.val := by
      rw [AdaptiveProver.toSR, show n.nargProgram = _ from SRProver.nargProgram_toNARG ..,
        Functor.map_map]
      exact LawfulFunctor.id_map _
    rw [roundTrip] at heq
    exact heq.ge.trans bound
  · intro h adv
    obtain ⟨_, _, bound⟩ := h
      ⟨adv.val.toSR, (adv.val.isQueryBoundP_toSR_iff counts Q).mpr adv.property⟩
    exact ⟨marginal world V counts Q inputRelation D E adv, le_rfl,
      (bad_mass world V inputRelation D E adv.val).le.trans bound⟩

/-- The compiled verifier has one extractor that meets the error bound at every budget exactly
when the SR verifier has one extractor that meets the same bounds using the translated decoder. -/
theorem Verifier.fiatShamir_knowledgeSoundness_iff_sr_uniform (inputRelation : PromiseRelation
    StmtIn)
    (D : Decoder) (error : ℕ → ℝ≥0∞) :
    NARG.Verifier.knowledgeSoundness V.fiatShamir (world.prod (.cached _))
        counts inputRelation outputRelation D error ↔
      ∃ E, ∀ q, V.srKnowledgeSoundnessWith world counts inputRelation outputRelation
        (FiatShamir.srClaim D)
        (FiatShamir.srWitness D) (FiatShamir.srReadOut D) E q (error q) := by
  constructor
  · rintro ⟨E, h⟩
    exact ⟨E.toSR, fun q => (V.fiatShamir_knowledgeSoundness_iff_sr world counts q inputRelation D E
      (error q)).mp (h q)⟩
  · rintro ⟨E, h⟩
    refine ⟨E.toNARG, fun q => ?_⟩
    apply (V.fiatShamir_knowledgeSoundness_iff_sr world counts q inputRelation D E.toNARG
      (error q)).mpr
    rw [SRExtractor.toSR_toNARG]
    exact h q

/-- Round-by-round knowledge soundness gives one Fiat–Shamir extractor with error
`(Q + k) * e` at every budget `Q` when all keyed challenge queries count, each round has error
at most `e`, and every path has at most `k` challenges. On admissible inputs with valid acceptance,
every valid compiled output witness must decode to a valid source output witness
([ChiesaYogev2024, v1.2, Theorem 31.3.1]). -/
theorem Verifier.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness
    {inputRelation : PromiseRelation StmtIn} (D : Decoder) {W : StmtIn → Transcript plainRoles
      protocol → Type}
    {relOut : (stmt : StmtIn) → (tr : Transcript plainRoles protocol) → StmtOut tr.path → W stmt tr
      → Prop}
    {ε : ChallengeNode plainRoles protocol → ℝ≥0∞} {k : ℕ} {e : ℝ≥0∞}
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl inputRelation.admissible inputRelation.rel relOut
      (challengeQueryImpl plainRoles protocol) ε)
    (decode : ∀ stmt (tr : Transcript plainRoles protocol), WitOut ⟨tr.path, ()⟩ → Option
      (W stmt tr))
    (hrel : ∀ stmt tr t w, inputRelation.admissible stmt →
      V.validAcceptance world.impl stmt tr (· = t) → (outputRelation tr.path).rel t w →
      ∃ d, decode stmt tr (FiatShamir.srReadOut D stmt tr.path t w) = some d ∧
        relOut stmt tr t d)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles protocol path).card ≤ k) :
    NARG.Verifier.knowledgeSoundness V.fiatShamir (world.prod (.cached _)) counts inputRelation
      outputRelation D
      (fun q => (q + k : ℕ) * e) := by
  obtain ⟨F, bounded⟩ := h
  let E : SRExtractor ambient StmtIn protocol inputRelation.Witness (fun _ path => WitOut ⟨path,
    ()⟩) := F.srExtractor decode
  refine ⟨E.toNARG, fun q => ?_⟩
  apply (V.fiatShamir_knowledgeSoundness_iff_sr world counts q inputRelation D E.toNARG _).mpr
  rw [SRExtractor.toSR_toNARG]
  have hs := Verifier.srKnowledgeSoundnessWith_of_rbrKnowledgeSoundness (V := V)
    (world := world) (inputRelation := inputRelation) (outputRelation := outputRelation)
      (statement := FiatShamir.srClaim D)
    (witness := FiatShamir.srWitness D) (readWitness := FiatShamir.srReadOut D)
    (WitOut := fun _ path => WitOut ⟨path, ()⟩) F bounded decode hrel hcounts q
  exact V.srKnowledgeSoundnessWith_mono world counts hs le_rfl (srError_le_uniform hε hcount)

end Interactive
