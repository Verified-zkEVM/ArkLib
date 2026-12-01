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

On acceptance, the one-message witness decoder receives the path, payload and accepted verdict
at the chosen statement. These are the arguments of the SR witness decoder. The extractor
receives the completed challenges from the verifier log, as in the straight-line fragment of
[ChiesaYogev2024, v1.2, Theorem 14.4.1]. This theorem abstracts from extraction time.
[CO25, Theorem 3.19] uses the extractors of [CO25, Definitions 3.6 and 3.14], which read only
the prover's trace alongside the statement and proof or final messages.
-/

@[expose] public section

namespace Interactive

open PFunctor FreeM OracleSpec OracleComp Oracle MeasureTheory
open scoped ENNReal

variable {ι S : Type} {ambient : OracleSpec ι} {s : Protocol} {T : Path s → Type}

local notation "World" => ambient + keyedChallengeSpec S s
local notation "compiled" => Protocol.narg (Path s)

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
theorem FiatShamir.liftComp_logged_decide (V : Verifier ambient s S T) (stmt : S)
    (p : Path compiled) (tr : PlainView compiled p) :
    liftComp (V.fiatShamir.decide stmt p tr).run.withQueryLog (unifSpec + World) =
      (do
        let path := Protocol.narg.pathEquiv p
        let view ← simulateQ QueryImpl.challengeWithCoins (complete stmt path)
        let z ← simulateQ QueryImpl.verifierWithCoins (V.decide stmt path view).run.withQueryLog
        pure (z.1, verifierLog stmt view z.2)) := by
  let route := QueryImpl.ofLift World (OracleComp (unifSpec + World))
  have left {A : Type} (x : OracleComp ambient A) :
      simulateQ route (simulateQ (QueryImpl.id' World).restrictLeft x) =
        simulateQ QueryImpl.verifierWithCoins x := by
    apply QueryImpl.simulateQ_simulateQ_eq_of_apply
    exact fun q => simulateQ_spec_query route (.inl q)
  have right {A : Type} (x : OracleComp (keyedChallengeSpec S s) A) :
      simulateQ route (simulateQ (QueryImpl.id' World).restrictRight x) =
        simulateQ QueryImpl.challengeWithCoins x := by
    apply QueryImpl.simulateQ_simulateQ_eq_of_apply
    exact fun q => simulateQ_spec_query route (.inr q)
  change simulateQ route (withQueryLog (_ >>= _)) = _
  simp only [withQueryLog_bind, log_right, log_left, withQueryLog_complete,
    simulateQ_bind, left, right, map_eq_pure_bind, simulateQ_pure, bind_assoc,
    LawfulMonad.pure_bind]
  rfl

variable {Out Wout : Transcript plainSig (Protocol.narg (Path s)) → Type} {Win : S → Type}
  {output : PromiseRelation.Family (Path s) T}

local notation "outputAt" => fun p => output (Protocol.narg.pathEquiv p)
local notation "Decoder" => S → Extractor.OutputDecoder (s := compiled) (l := plainSig)
  (Out := Out) (Wout := Wout) outputAt
local notation "Payload" => fun (_ : S) (p : Path s) => Out (Sigma.mk p ())
local notation "Obs" => SROutcome ambient S s Payload T

/-- Decode an SR payload using the one-message decoder at its accepted verdict. -/
def FiatShamir.srWitness (D : Decoder) (stmt : S) (p : Path s) (t : T p) (out : Out ⟨p, ()⟩) :
    Option ((output p).Witness t) :=
  (D stmt).witness ⟨⟨p, ()⟩, out, some t⟩ t rfl

/-- Convert the decoded witness for the SR extractor using the compiled decoder. -/
def FiatShamir.srReadOut (D : Decoder) (stmt : S) (p : Path s) (t : T p)
    (w : (output p).Witness t) :=
  (D stmt).convert ⟨p, ()⟩ t w

private theorem extraction_eq (V : Verifier ambient s S T) (D : Decoder)
    (E : Extractor.StraightLine World compiled Win Wout)
    (adv : AdaptiveProver World S compiled Out) :
    NARG.extractionProgram V.fiatShamir (fun x => (D x).reader) E adv =
      (fun z => ⟨z.1, SROutcome.nargOutcome z.2.1, z.2.2⟩) <$>
        srExtractionGame V (FiatShamir.srWitness D) (FiatShamir.srReadOut D) E.toSR adv.toSR := by
  unfold NARG.extractionProgram srExtractionGame srGame AdaptiveProver.toSR
  simp only [withQueryLog_map, _root_.map_bind, bind_map_left, bind_assoc,
    Verifier.liftWorld_self, FiatShamir.liftComp_logged_decide, Functor.map_map,
    LawfulMonad.pure_bind]
  apply bind_congr
  rintro ⟨⟨stmt, p, out⟩, log⟩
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
    cases (D stmt).witness ⟨⟨p, ()⟩, out, some t⟩ t rfl with
    | none => rfl
    | some w =>
      simp only [Option.map_some, Option.elim_some, map_eq_pure_bind]
      rfl

variable [DecidableEq S] [DecidableEq (ChallengeNode plainSig s)]
  [∀ q, SampleableType (challengeSpec plainSig s q)] (world : StatefulOracle ambient)
  (V : Verifier ambient s S T)

/-- The joint Fiat–Shamir experiment projects the SR outcome to the proof, payload and verdict.
The projection preserves the chosen statement and the extracted witness. -/
theorem Verifier.experiment_fiatShamir_extraction (D : Decoder)
    (E : Extractor.StraightLine World compiled Win Wout)
    (adv : AdaptiveProver World S compiled Out) :
    experiment ((world.prod (.cached _)).prod (.fresh _))
        (V.fiatShamir.adaptiveExtractionGame (fun x => (D x).reader) E adv) =
      (fun z => ⟨z.1, SROutcome.nargOutcome z.2.1, z.2.2⟩) <$>
        experiment (world.prod (.cached _))
          (srExtractionGame V (FiatShamir.srWitness D) (FiatShamir.srReadOut D)
            E.toSR adv.toSR) := by
  rw [NARG.adaptiveExtractionGame_eq, Protocol.narg.experiment_prod _ (.fresh _) PUnit.unit rfl,
    extraction_eq, experiment_map]

local notation "NObs" => Outcome plainSig compiled Out (fun p => T (Protocol.narg.pathEquiv p))

private def bad {O : Type} (input : PromiseRelation S) (valid : S → O → Prop)
    (z : (stmt : S) × O × Option (input.Witness stmt)) :=
  input.admissible z.1 ∧ valid z.1 z.2.1 ∧ ∀ w ∈ z.2.2, ¬ input.rel z.1 w

omit [DecidableEq S] in
private theorem measurable_bad {O : Type} [MeasurableSpace O] [DiscreteMeasurableSpace O]
    (input : PromiseRelation S) [∀ stmt, MeasurableSpace (input.Witness stmt)]
    [∀ stmt, DiscreteMeasurableSpace (input.Witness stmt)] (valid : S → O → Prop) :
    MeasurableSet {z | bad input valid z} := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro stmt
  change MeasurableSet {z : O × Option (input.Witness stmt) |
      input.admissible stmt ∧ valid stmt z.1 ∧ ∀ w ∈ z.2, ¬ input.rel stmt w}
  by_cases ha : input.admissible stmt
  · simp only [ha, true_and]
    exact (measurable_fst (MeasurableSet.of_discrete (s := {o | valid stmt o}))).inter
      (measurable_snd (MeasurableSet.of_discrete (s := {o | ∀ w ∈ o, ¬ input.rel stmt w})))
  · simp [ha]

/-- Read the compiled prover's output claim at the SR prover's chosen statement. -/
def FiatShamir.srClaim (D : Decoder) (o : Obs) :=
  (D o.stmt).claim ⟨o.path, ()⟩ o.proverOut

omit [DecidableEq S] [DecidableEq (ChallengeNode plainSig s)]
    [∀ q, SampleableType (challengeSpec plainSig s q)] in
private theorem valid_eq (D : Decoder) (o : Obs) :
    (D o.stmt).judgement.valid o.nargOutcome ↔
      (SROutcome.outputJudgement output (FiatShamir.srClaim D)
        (FiatShamir.srWitness D)).valid o := by
  rcases o with ⟨stmt, p, view, out, v, log, decision⟩
  cases v with
  | none => simp [OutputJudgement.valid, Extractor.OutputDecoder.judgement,
      OutputJudgement.ofOutcome, SROutcome.outputJudgement, SROutcome.nargOutcome]
  | some t =>
    constructor <;> rintro ⟨v, h, w, hw, hr⟩ <;>
      obtain rfl := Option.some.inj h <;> exact ⟨t, rfl, w, hw, hr⟩

private theorem bad_mass (input : PromiseRelation S) (D : Decoder)
    (E : Extractor.StraightLine World compiled input.Witness Wout)
    (adv : AdaptiveProver World S compiled Out) :
    letI : MeasurableSpace Obs := ⊤
    letI : MeasurableSpace NObs := ⊤
    letI : ∀ stmt, MeasurableSpace (input.Witness stmt) := fun _ => ⊤
    𝒟[experiment ((world.prod (.cached _)).prod (.fresh _))
      (V.fiatShamir.adaptiveExtractionGame (fun x => (D x).reader) E adv)]
        {z | bad input (fun x => (D x).judgement.valid) z} =
    𝒟[experiment (world.prod (.cached _))
      (srExtractionGame V (FiatShamir.srWitness D) (FiatShamir.srReadOut D) E.toSR adv.toSR)]
        {z | bad input (fun _ =>
          (SROutcome.outputJudgement output (FiatShamir.srClaim D)
            (FiatShamir.srWitness D)).valid) z} := by
  let : MeasurableSpace Obs := ⊤
  let : MeasurableSpace NObs := ⊤
  let : ∀ stmt, MeasurableSpace (input.Witness stmt) := fun _ => ⊤
  rw [← prEvent_eq_evalDist _ _ (measurableSet_setOfPred.mp (measurable_bad input _)),
    ← prEvent_eq_evalDist _ _ (measurableSet_setOfPred.mp (measurable_bad input _)),
    V.experiment_fiatShamir_extraction world D E adv, prEvent_map]
  apply prEvent_congr_of_support
  intro z hz
  have hz' := support_experiment_subset _ _ hz
  rw [srExtractionGame, mem_support_bind_iff] at hz'
  obtain ⟨o, _, hz'⟩ := hz'
  rw [_root_.support_map] at hz'
  obtain ⟨w, _, rfl⟩ := hz'
  exact and_congr_right fun _ => and_congr_left fun _ => valid_eq D o

variable (counts : ℕ ⊕ (ι ⊕ (S × ChallengeNode plainSig s)) → Prop) [DecidablePred counts]
  (Q : ℕ)

private theorem marginal (input : PromiseRelation S) (D : Decoder)
    (E : Extractor.StraightLine World compiled input.Witness Wout)
    (adv : NARG.BoundedProver World S (Path s) Out counts Q) :
    letI : MeasurableSpace S := ⊤
    letI : MeasurableSpace NObs := ⊤
    letI : ∀ stmt, MeasurableSpace (input.Witness stmt) := fun _ => ⊤
    𝒟[experiment ((world.prod (.cached _)).prod (.fresh _))
      (V.fiatShamir.adaptiveExtractionGame (fun x => (D x).reader) E adv.val)].map
      ExtractionInterface.observation =
      𝒟[experiment ((world.prod (.cached _)).prod (.fresh _))
        (V.fiatShamir.adaptiveRun adv.val)] := by
  let : MeasurableSpace S := ⊤
  let : MeasurableSpace Obs := ⊤
  let : MeasurableSpace NObs := ⊤
  let : ∀ stmt, MeasurableSpace (input.Witness stmt) := fun _ => ⊤
  let a := adv.val.toSR
  have h := V.srExtractionInterface_marginal world counts Q (FiatShamir.srWitness D)
    (FiatShamir.srReadOut D) E.toSR ⟨a, (adv.val.isQueryBoundP_toSR_iff ..).mpr adv.property⟩
  dsimp only [Verifier.srExtractionInterface, Verifier.srModel] at h
  rw [← evalDist_map _ ExtractionInterface.measurable_observation, experiment_map] at h
  let project (z : S × Obs) := (z.1, z.2.nargOutcome)
  have hp : Measurable project :=
    measurable_fst.prodMk
      ((Measurable.of_discrete (f := fun o : Obs => o.nargOutcome)).comp measurable_snd)
  have hm := congrArg (fun m : Measure (S × Obs) => m.map project) h
  rw [← evalDist_map _ hp, ← evalDist_map _ hp, Functor.map_map, Functor.map_map] at hm
  rw [← evalDist_map _ ExtractionInterface.measurable_observation,
    V.experiment_fiatShamir_extraction world D E adv.val, Functor.map_map,
    V.experiment_fiatShamir_outcome world adv.val]
  exact hm

private def sendPayload (a : SRProver ambient S s Payload) :
    AdaptiveProver World S compiled Out where
  State := (p : Path s) × Out ⟨p, ()⟩
  choose := (fun z => (z.1, z.2)) <$> a
  prover _ z := pure ⟨z.1, pure z.2⟩

omit [DecidableEq S] [DecidableEq (ChallengeNode plainSig s)]
    [∀ q, SampleableType (challengeSpec plainSig s q)] in
private theorem toSR_sendPayload (a : SRProver ambient S s Payload) : (sendPayload a).toSR = a := by
  unfold AdaptiveProver.toSR AdaptiveProver.nargProgram sendPayload
  rw [bind_map_left, _root_.map_bind]
  conv_rhs => rw [← LawfulFunctor.id_map a, map_eq_pure_bind]
  apply bind_congr
  rintro ⟨stmt, p, out⟩
  rfl

/-- Adaptive Fiat–Shamir knowledge soundness with a fixed extractor is equivalent to SR knowledge
soundness with its translation. The two judgements use the same decoded witness on acceptance.
For a trace-only function `f`, take `E` to be `FiatShamir.deterministicExtractor f`.
Then `FiatShamir.toSR_deterministicExtractor` identifies its translation with
`SRExtractor.ofDeterministic f`, giving trace-only extraction in both games. -/
theorem Verifier.fiatShamir_knowledgeSoundness_iff_sr (input : PromiseRelation S) (D : Decoder)
    (E : Extractor.StraightLine World compiled input.Witness Wout) (ε : ℝ≥0∞) :
    NARG.Verifier.knowledgeSoundnessWith V.fiatShamir (world.prod (.cached _))
        counts input output Q D E ε ↔
      V.srKnowledgeSoundnessWith world counts input output (FiatShamir.srClaim D)
        (FiatShamir.srWitness D) (FiatShamir.srReadOut D) E.toSR Q ε := by
  let : MeasurableSpace S := ⊤
  let : MeasurableSpace Obs := ⊤
  let : MeasurableSpace NObs := ⊤
  let : ∀ stmt, MeasurableSpace (input.Witness stmt) := fun _ => ⊤
  constructor
  · intro h adv
    let n := sendPayload (Out := Out) adv.val
    have hn : IsQueryBoundP n.nargProgram counts Q :=
      (n.isQueryBoundP_toSR_iff counts Q).mp ((toSR_sendPayload adv.val).symm ▸ adv.property)
    obtain ⟨_, _, bound⟩ := h ⟨n, hn⟩
    refine ⟨V.srExtractionInterface_marginal world counts Q _ _ E.toSR adv, le_rfl, ?_⟩
    have heq := bad_mass world V input D E n
    dsimp only [n] at heq
    rw [toSR_sendPayload] at heq
    exact heq.ge.trans bound
  · intro h adv
    obtain ⟨_, _, bound⟩ := h
      ⟨adv.val.toSR, (adv.val.isQueryBoundP_toSR_iff counts Q).mpr adv.property⟩
    exact ⟨marginal world V counts Q input D E adv, le_rfl,
      (bad_mass world V input D E adv.val).le.trans bound⟩

/-- One NARG extractor works for every budget exactly when one SR extractor works for every
budget with the same witness decoder and error function. -/
theorem Verifier.fiatShamir_knowledgeSoundness_iff_sr_uniform (input : PromiseRelation S)
    (D : Decoder) (error : ℕ → ℝ≥0∞) :
    NARG.Verifier.knowledgeSoundness V.fiatShamir (world.prod (.cached _))
        counts input output D error ↔
      ∃ E, ∀ q, V.srKnowledgeSoundnessWith world counts input output (FiatShamir.srClaim D)
        (FiatShamir.srWitness D) (FiatShamir.srReadOut D) E q (error q) := by
  constructor
  · rintro ⟨E, h⟩
    exact ⟨E.toSR, fun q => (V.fiatShamir_knowledgeSoundness_iff_sr world counts q input D E
      (error q)).mp (h q)⟩
  · rintro ⟨E, h⟩
    refine ⟨E.toNARG, fun q => ?_⟩
    apply (V.fiatShamir_knowledgeSoundness_iff_sr world counts q input D E.toNARG (error q)).mpr
    rw [SRExtractor.toSR_toNARG]
    exact h q

/-- One translated extractor works at every query budget with error `(Q + k) * e`.
The completed-view extractor comes from the round-by-round knowledge state function
([ChiesaYogev2024, v1.2, Theorem 31.3.1]). -/
theorem Verifier.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness
    {input : PromiseRelation S} (D : Decoder) {W : S → Transcript plainSig s → Type}
    {relOut : (stmt : S) → (tr : Transcript plainSig s) → T tr.path → W stmt tr → Prop}
    {ε : ChallengeNode plainSig s → ℝ≥0∞} {k : ℕ} {e : ℝ≥0∞}
    (h : V.rbrKnowledgeSoundnessOfNodes world.impl input.admissible input.rel relOut
      (challengeQueryImpl plainSig s) ε)
    (decode : ∀ stmt (tr : Transcript plainSig s), Wout ⟨tr.path, ()⟩ → W stmt tr)
    (hrel : ∀ stmt tr t w, input.admissible stmt →
      V.validAcceptance world.impl stmt tr (· = t) → (output tr.path).rel t w →
      relOut stmt tr t (decode stmt tr (FiatShamir.srReadOut D stmt tr.path t w)))
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainSig s path).card ≤ k) :
    NARG.Verifier.knowledgeSoundness V.fiatShamir (world.prod (.cached _)) counts input output D
      (fun q => (q + k : ℕ) * e) := by
  obtain ⟨F, bounded⟩ := h
  let E : SRExtractor ambient S s input.Witness (fun _ p => Wout ⟨p, ()⟩) := F.srExtractor decode
  refine ⟨E.toNARG, fun q => ?_⟩
  apply (V.fiatShamir_knowledgeSoundness_iff_sr world counts q input D E.toNARG _).mpr
  rw [SRExtractor.toSR_toNARG]
  have hs := Verifier.srKnowledgeSoundnessWith_of_rbrKnowledgeSoundness (V := V)
    (world := world) (input := input) (output := output) (statement := FiatShamir.srClaim D)
    (witness := FiatShamir.srWitness D) (readOut := FiatShamir.srReadOut D)
    (WitOut := fun _ p => Wout ⟨p, ()⟩) F bounded decode hrel hcounts q
  exact V.srKnowledgeSoundnessWith_mono world counts hs le_rfl (srError_le_uniform hε hcount)

end Interactive
