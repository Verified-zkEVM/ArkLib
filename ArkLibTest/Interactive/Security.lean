/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Security.RoundByRound.Soundness
import ArkLib.Interactive.Security.RoundByRound.KnowledgeSoundness
import ArkLib.Interactive.Security.Completeness
import ArkLib.Interactive.Security.KnowledgeSoundness
import ArkLib.Interactive.Security.Implications.RoundByRound
import ArkLib.Interactive.Security.RoundByRound.Extraction
import ArkLib.Interactive.Security.RoundByRound.ChallengeBounds
import ArkLibTest.Interactive.Oracle
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! Nonvacuous model examples and fixed-prefix bounds on a protocol with a challenge. -/

open PFunctor PFunctor.FreeM Interactive Interaction OracleComp MeasureTheory
open scoped ENNReal

namespace Interactive.SecurityTests

def trueBit : Set (Bool × Unit) := {x | x.1 = true}

example (b : Bool) : b ∈ trueBit.language ↔ b = true := by
  simp [trueBit]

/-- A Boolean output is both the verdict and the prover's statement, with the unit witness. -/
def judgement : OutputJudgement Bool Bool Unit where
  verdict b := some b
  proverStatement b := some b
  witness _ _ _ := some ()

/-- Each adversary chooses a Boolean statement and returns it as the outcome. -/
noncomputable def model : AdversaryModel Bool Bool where
  Adv := Bool
  outcome b := @Measure.dirac _ ⊤ (b, b)
  mass_le_one _ := by simp

private theorem deterministicCompleteness :
    Interactive.completeness trueBit trueBit judgement
      (fun b _ => Measure.dirac b) 0 := by
  intro b w h
  change b = true at h
  subst b
  simp [OutputJudgement.honest, judgement, trueBit]

/-- An example of `completeness_failure_le`: zero completeness error bounds the mass of rejecting
outcomes by zero. The `#check_failure` below is the regression test. The old definition accepted
`dirac true + dirac false`, which has one unit of rejecting mass, at error zero. -/
theorem completeness_bounds_failure_mass :
    Measure.dirac true {obs | ¬ judgement.honest trueBit obs} ≤ (0 : ℝ≥0∞) :=
  Interactive.completeness_failure_le deterministicCompleteness
    (stmt := true) (wit := ()) rfl

#check_failure Interactive.completeness trueBit trueBit judgement
  (fun _ _ => Measure.dirac true + Measure.dirac false) 0

private abbrev noMoves : ProtocolSpec := .pure ()

private abbrev emptyInputRel (_ : Unit) (_ : Empty) : Prop := False

private def noMovesDraw : QueryImpl (challengeSpec plainRoles noMoves) ProbComp :=
  ⟨fun c => nomatch c.val⟩

private def rejectingVerifier : Verifier OracleSpec.emptySpec noMoves Unit Unit where
  verify _ _ := failure

/-- The rejecting verifier achieves error zero even with an empty input witness type. -/
theorem rejecting_rbrKnowledgeSoundnessUsing_emptyWitness :
    rejectingVerifier.rbrKnowledgeSoundnessUsing
      (StatefulOracle.mk Unit (pure ()) QueryImpl.empty) noMovesDraw
      (∅ : Set (Unit × Empty)) (Set.univ : Set (Unit × Unit)) (fun _ => 0) := by
  refine ⟨{
    Witness := fun _ {_} _ _ => Unit
    toFun := fun _ {_} _ _ _ => False
    extractRoot := fun _ _ => none
    extractStep := fun _ {_ _} _ _ _ _ => ()
    extractLeaf := fun _ _ _ _ => ()
    emptyTranscript := fun _ _ h => h.elim
    proverMove := fun {_ _} _ _ _ _ _ _ h => h
    fullTranscript := ?_ }, ?_⟩
  · intro spine history stmt _ h
    rw [Verifier.validAcceptance, Verifier.validAcceptance_iff_support] at h
    obtain ⟨state, accepted, final, hmem, _⟩ := h
    simp [rejectingVerifier] at hmem
  · intro _ _ _ spine
    cases spine

private abbrev acceptsOutput (_ : Unit) (_ : Transcript noMoves) (_ : Unit) : Prop :=
  True

private abbrev rejectsOutput (_ : Unit) (_ : Transcript noMoves) (_ : Unit) : Prop :=
  False

private def liftEmptyWitness (_ : Unit) (_ : Transcript noMoves) (_ : Unit)
    (wit : Empty) : Empty := wit

/-- With empty input witness types, the inner protocol can reject every output at zero error.
The outer protocol cannot accept any output at that error even if every inner witness lifts. -/
theorem contextLift_needs_nonempty_innerWitness :
    (∀ stmt tr out wit, emptyInputRel stmt wit →
      emptyInputRel stmt (liftEmptyWitness stmt tr out wit)) ∧
    (∀ stmt tr out, acceptsOutput stmt tr out → rejectsOutput stmt tr out ∨
      ∀ wit, emptyInputRel stmt (liftEmptyWitness stmt tr out wit)) ∧
    Interactive.rbrKnowledgeSoundnessUsing plainRoles noMoves emptyInputRel rejectsOutput
      noMovesDraw (fun _ => 0) ∧
    ¬ Interactive.rbrKnowledgeSoundnessUsing plainRoles noMoves emptyInputRel acceptsOutput
      noMovesDraw (fun _ => 0) := by
  refine ⟨fun _ _ _ _ h => h, fun _ _ _ _ => Or.inr fun wit => wit.elim, ?_, ?_⟩
  · refine ⟨{
      Witness := fun _ {_} _ _ => Unit
      toFun := fun _ {_} _ _ _ => False
      extractRoot := fun _ _ => none
      extractStep := fun _ {_ _} _ _ _ _ => ()
      extractLeaf := fun _ _ _ _ => ()
      emptyTranscript := fun _ _ h => h.elim
      proverMove := fun {_ _} _ _ _ _ _ _ h => h
      fullTranscript := fun _ _ _ _ h => h }, ?_⟩
    intro _ _ _ spine
    cases spine
  · rintro ⟨state, _⟩
    have good := state.fullTranscript (.root noMoves) ⟨⟩ () () trivial
    obtain ⟨wit, _, _⟩ := state.emptyTranscript () _ good
    exact wit.elim

/-- Doubling a point mass gives a measure with total mass greater than one. -/
example : ¬ ∀ b : Bool, Unit → ((2 : ℝ≥0∞) • Measure.dirac b) Set.univ ≤ 1 := by
  intro h
  have hmass := h true ()
  norm_num [smul_apply] at hmass

example : model.soundness trueBit.language trueBit.language some 0 := by
  intro b
  cases b <;> simp [model, trueBit, Measure.dirac_apply' _ MeasurableSpace.measurableSet_top]

/-- The extractor returns the unit witness with the adversary's statement and outcome. -/
noncomputable def extraction : ExtractionInterface model Unit where
  Ext := Unit
  experiment _ b := @Measure.dirac _ ⊤ (b, b, some ())
  cost _ _ := 0

example : model.knowledgeSoundnessWithExtractor trueBit trueBit (fun _ => judgement)
    extraction () 0 := by
  intro b
  constructor
  · let : MeasurableSpace (Bool × Bool) := ⊤
    let : MeasurableSpace (Bool × Bool × Option Unit) := ⊤
    exact Measure.map_dirac' measurable_from_top _
  constructor
  · exact le_refl 0
  · cases b <;> simp [extraction, OutputJudgement.valid, judgement, trueBit,
      Measure.dirac_apply' _ MeasurableSpace.measurableSet_top]

/-- An extractor that returns no witness fails on the valid accepted input. -/
noncomputable def failedExtraction : ExtractionInterface model Unit where
  Ext := Unit
  experiment _ b := @Measure.dirac _ ⊤ (b, b, none)
  cost _ _ := 0

example :
    ¬ model.knowledgeSoundnessWithExtractor trueBit trueBit (fun _ => judgement)
      failedExtraction () 0 := by
  intro h
  have bad := (h true).2.2
  simp [failedExtraction, OutputJudgement.valid, judgement, trueBit,
    Measure.dirac_apply' _ MeasurableSpace.measurableSet_top] at bad

/-- Deleting the experiment's entire mass cannot satisfy outcome preservation. -/
noncomputable def deletedExtraction : ExtractionInterface model Unit where
  Ext := Unit
  experiment _ _ := 0
  cost _ _ := 0

example :
    ¬ model.knowledgeSoundnessWithExtractor trueBit trueBit (fun _ => judgement)
      deletedExtraction () 0 := by
  intro h
  have bad := congrArg (fun μ : Measure[⊤] (Bool × Bool) => μ Set.univ) (h true).1
  simp [deletedExtraction, model] at bad

/-- Changing the recorded statement violates the marginal requirement even with the same
outcome. -/
example :
    let I : ExtractionInterface model Unit :=
      { Ext := Unit
        experiment := fun _ b => @Measure.dirac _ ⊤ (!b, b, some ())
        cost := fun _ _ => 0 }
    ¬ model.knowledgeSoundnessWithExtractor trueBit trueBit (fun _ => judgement) I () 0 := by
  dsimp only
  intro h
  have bad := congrArg (fun μ : Measure[⊤] (Bool × Bool) => μ {z | z.1 = true}) (h true).1
  simp [model, ExtractionInterface.observation, Measure.map_dirac' measurable_from_top,
    Measure.dirac_apply' _ MeasurableSpace.measurableSet_top] at bad

/-- With the indiscrete statement σ-algebra, the joint marginal can agree even when the
extraction experiment changes the statement from `false` to `true`. -/
example :
    letI : MeasurableSpace Bool := ⊥
    (Measure.dirac ((true, (), some ()) : Bool × Unit × Option Unit)).map
      ExtractionInterface.observation = Measure.dirac (false, ()) := by
  let : MeasurableSpace Bool := ⊥
  rw [Measure.map_dirac' ExtractionInterface.measurable_observation]
  ext s hs
  have hf : Measurable (fun b : Bool => (b, ())) := measurable_prodMk_right
  have hmem : (true, ()) ∈ s ↔ (false, ()) ∈ s := by
    change true ∈ (fun b : Bool => (b, ())) ⁻¹' s ↔ false ∈ (fun b : Bool => (b, ())) ⁻¹' s
    rcases MeasurableSpace.measurableSet_bot_iff.mp (hf hs) with h | h <;> simp [h]
  simp only [ExtractionInterface.observation, Measure.dirac_apply' _ hs]
  by_cases ht : (true, ()) ∈ s
  · simp only [Set.indicator_of_mem ht, Set.indicator_of_mem (hmem.mp ht), Pi.one_apply]
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (ht ∘ hmem.mpr)]

abbrev zero : ProtocolSpec := .pure ⟨⟩
abbrev service : OracleSpec Nat := Nat →ₒ Nat

def loggedProver : ProverStrategy (unifSpec + service) zero (fun _ => Nat) := do
  let _ ← liftM (service.query 5)
  pure 7

/-- A verifier that queries the service at `6` and accepts the answer. -/
def loggedVerifier : Verifier service zero Unit Nat where
  verify _ _ := do
    let n ← liftM (service.query 6)
    pure n

def loggedExtractor : Extractor.StraightLine service zero Unit Nat Nat :=
  fun _ _ out proverLog verifierLog => do
    let n ← liftM (service.query 9)
    pure (out + proverLog.length + verifierLog.length + n)

def logHandler :
    QueryImpl (unifSpec + (service + challengeSpec plainRoles zero)) (StateM (List Nat)) where
  toFun
  | .inl n => pure (0 : Fin (n + 1))
  | .inr (.inl n) => do
    modify (· ++ [n])
    pure n
  | .inr (.inr c) => c.val.elim

run_cmd do
  let ((obs, extracted), trace) := (simulateQ logHandler
    (extractionGame loggedVerifier (fun obs _ _ => some obs.2.1)
      loggedExtractor () loggedProver)).run []
  unless trace == [5, 6, 9] do throwError "logged extraction reordered stateful effects"
  unless obs.2.2 == some 6 && extracted == some 18 do
    throwError "logged extraction lost the output witness or participant logs"
  let ((obs, extracted), trace) := (simulateQ logHandler
    (extractionGame loggedVerifier (fun _ _ _ => none)
      loggedExtractor () loggedProver)).run []
  unless obs.2.2 == some 6 && extracted.isNone && trace == [5, 6] do
    throwError "the extraction game ran the extractor without a decoded witness"

/-- A terminal state changed by the prover must still be covered by the full-transcript condition.
-/
def readState : Verifier service zero Unit Bool where
  verify _ _ := do
    let n ← liftM (service.query 0)
    pure (n == 1)

def stateImpl : QueryImpl service (StateT Nat ProbComp) where
  toFun _ := get

example : readState.validAcceptance ⟨Nat, pure 0, stateImpl⟩ () ⟨⟩ {b | b = true} := by
  refine ⟨1, ?_⟩
  let : MeasurableSpace (Option Bool) := ⊤
  change 0 < 𝒟[(pure (some true) : ProbComp (Option Bool))] {v | ∃ t, v = some t ∧ t = true}
  simp

open Interactive.OracleTests

def oracleProver : OracleProverStrategy unifSpec tree (fun _ => Nat) :=
  pure ⟨fun n => n + 5, pure 7⟩

def oracleExtractor : Extractor.OracleStraightLine tree
    (Unit × emptyFamily.Data) Nat Nat :=
  fun _ _ out => pure out

def oracleHandler :
    QueryImpl (unifSpec + challengeSpec oracleRoles tree) Id where
  toFun
  | .inl n => pure (0 : Fin (n + 1))
  | .inr ⟨.inl _, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, i⟩, _⟩ => i.elim

run_cmd do
  let (obs, extracted) := simulateQ oracleHandler
    (queryDecision.extractionGame (fun obs _ _ => some obs.2.1) oracleExtractor
      ((), fun i => i.elim) oracleProver)
  unless extracted == some 7 do throwError "oracle extraction failed"
  match obs.2.2 with
  | none => throwError "oracle decision rejected"
  | some (n, data) =>
    unless n == 8 && data ⟨⟩ 3 == 8 do
      throwError "oracle decision disagrees with the materialized input"

-- The decision log records the message query.
run_cmd do
  let z := simulateQ oracleHandler
    (queryDecision.runWithLog () (fun i => i.elim) oracleProver)
  unless z.2.length == 1 do
    throwError "the decision log lost the message query"

abbrev coin : ProtocolSpec := .liftBind (.challenge Bool) (fun _ => .pure ⟨⟩)

def draw : QueryImpl (challengeSpec plainRoles coin) ProbComp where
  toFun
  | ⟨.inl _, _⟩ => (show ProbComp Bool from $ᵗ Bool)
  | ⟨.inr ⟨_, i⟩, _⟩ => i.elim

def state : StateFunction plainRoles coin Bool {b | b = true}
    (fun stmt _ => stmt = true) where
  toFun _ _ stmt := stmt = true
  emptyTranscript _ h := h
  proverMove _ _ _ _ h _ := h
  fullTranscript _ _ _ h := h

example : rbrSoundnessUsing plainRoles coin {b | b = true}
    (fun stmt _ => stmt = true) draw (fun _ => 0) := by
  refine ⟨state, ?_⟩
  intro stmt _ a next pathPrefix h history
  simp [state]

/-- Knowledge of a true Boolean statement is preserved at every prefix. -/
def knowledgeState : KnowledgeStateFunction plainRoles coin Bool (fun _ _ => Unit) (fun _ => Unit)
    (fun stmt _ => stmt = true) (fun stmt _ _ => stmt = true) where
  Witness _ {_} _ _ := Unit
  toFun stmt {_} _ _ _ := stmt = true
  extractRoot _ _ := some ()
  extractStep _ {_ _} _ _ _ _ := ()
  extractLeaf _ _ _ _ := ()
  emptyTranscript _ _ h := ⟨_, rfl, h⟩
  proverMove _ _ _ _ _ _ h := h
  fullTranscript _ _ _ _ h := h

example : rbrKnowledgeSoundnessUsing plainRoles coin
    (fun stmt (_ : Unit) => stmt = true) (fun stmt _ (_ : Unit) => stmt = true)
    draw (fun _ => 0) := by
  refine ⟨knowledgeState, ?_⟩
  intro stmt a next pathPrefix h history
  simp [knowledgeState]

/-! ### A classical one-challenge protocol

The verifier reads a shared counter and accepts a true statement or a true challenge. The prover
reads the counter before and after the challenge, so the verifier's reading records both.
-/

abbrev counter : OracleSpec Unit := Unit →ₒ Nat

/-- A shared counter: each query returns the current value and increments it. -/
def tick : QueryImpl counter (StateT Nat ProbComp) where
  toFun _ := do
    let n ← get
    set (n + 1)
    pure n

/-- The shared counter as a world oracle that starts at zero. -/
abbrev counterWorld : StatefulOracle unifSpec counter := StatefulOracle.mk _ (pure 0) tick

/-- The counter starts at zero and the challenge handler draws an independent coin. -/
def coinOracle : StatefulOracle unifSpec (counter + challengeSpec plainRoles coin) :=
  counterWorld.prod (.ofStateless draw)

/-- Both interfaces increment one counter. A query to the second interface returns the
number of queries that preceded it. -/
private def sharedCounter : StatefulOracle unifSpec (counter + counter) :=
  ⟨Nat, pure 0, tick + tick⟩

-- The second stage sees the update made by the first stage and the intervening game step.
example : sharedCounter.runGame (do
    let _ ← simulateQ sharedCounter.impl (liftM ((counter + counter).query (.inl ())))
    modify (fun (n : Nat) => n + 2)
    simulateQ sharedCounter.impl (liftM ((counter + counter).query (.inr ())))) =
      pure (3 : Nat) := rfl

/-- Reads the counter, then accepts a true statement or a true challenge with that reading. -/
def coinVerifier : Verifier counter coin Bool Nat where
  verify stmt v := OptionT.mk do
    let n ← liftM (counter.query ())
    pure (if (stmt || v.1) = true then some n else none)

theorem verify_run' (stmt : Bool) (tr) (st : Nat) :
    (simulateQ tick (coinVerifier.verify stmt tr).run).run' st =
      pure (if (stmt || tr.1) = true then some st else none) := by
  rfl

def boolRelation : Set (Bool × Unit) := {x | x.1 = true}

def anyOutput : Set (Nat × Nat) := Set.univ

theorem mem_anyOutput (out : Nat) : out ∈ anyOutput.language :=
  (Set.mem_language_iff _ _).mpr ⟨(0 : Nat), Set.mem_univ _⟩

theorem validAcceptance_iff {outputLanguage : Set Nat} (hl : ∀ t, t ∈ outputLanguage) (stmt : Bool)
    (tr : Transcript coin) :
    coinVerifier.validAcceptanceWithImpl tick stmt tr outputLanguage ↔
      (stmt || (tr.1 : Bool)) = true := by
  rcases tr with ⟨x, ⟨⟩⟩
  have key : ∀ st, (simulateQ tick (coinVerifier.verify stmt
      ⟨x, ⟨⟩⟩).run).run' st =
        pure (if (stmt || (x : Bool)) = true then some st else none) :=
    fun st => verify_run' stmt _ st
  simp only [Verifier.validAcceptanceWithImpl, key, evalDist_pure]
  cases stmt <;> cases x <;> simp [hl]

/-- The state is true at the root of a true statement and at a leaf with a true challenge. -/
def coinState : StateFunction plainRoles coin Bool
    (boolRelation.language) (fun stmt tr => coinVerifier.validAcceptanceWithImpl tick stmt tr
      anyOutput.language) where
  toFun {_} pathPrefix history stmt := match pathPrefix, history with
    | .root _, _ => stmt = true
    | .down _ _, history => (stmt || (history.1.val : Bool)) = true
  emptyTranscript _ h := (Set.mem_language_iff _ _).mpr ⟨(), h⟩
  proverMove pathPrefix _ _ h := by
    cases pathPrefix with
    | root => exact nomatch h
    | down _ tail => cases tail
  fullTranscript pathPrefix history stmt h := by
    cases pathPrefix with
    | down _ tail =>
      cases tail
      rcases history with ⟨⟨x, _⟩, ⟨⟩⟩
      rw [validAcceptance_iff mem_anyOutput]
      exact h

/-- The only challenge node of the protocol. -/
def onlyChallenge : ChallengeNode plainRoles coin := ⟨.inl ⟨⟩, rfl⟩

theorem sampleAt_root (h) : sampleAt plainRoles draw (.root coin) h = ($ᵗ Bool : ProbComp Bool) :=
  LawfulFunctor.id_map _

theorem uniform_singleton (b : Bool) : 𝒟[($ᵗ Bool : ProbComp Bool)] {b} = 1 / 2 := by
  rw [SampleableType.evalDist_uniformSample_singleton, one_div]
  simp

theorem uniform_true : 𝒟[($ᵗ Bool : ProbComp Bool)] {true} = 1 / 2 := uniform_singleton true

/-- A single adversary samples a uniform Boolean statement and always returns `true`. -/
noncomputable def randomStatementModel : AdversaryModel Bool Bool where
  Adv := Unit
  outcome _ := @Measure.map _ _ _ ⊤ (fun b => (b, true)) 𝒟[($ᵗ Bool : ProbComp Bool)]
  mass_le_one _ := by
    let : MeasurableSpace (Bool × Bool) := ⊤
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ]
    exact evalDist_apply_univ_le_one _

/-- The verifier accepts a false statement on half of the runs. -/
example (ε : ℝ≥0∞) :
    randomStatementModel.soundness trueBit.language trueBit.language
      some ε ↔
      1 / 2 ≤ ε := by
  simp only [AdversaryModel.soundness, randomStatementModel, forall_const]
  let : MeasurableSpace (Bool × Bool) := ⊤
  rw [Measure.map_apply Measurable.of_discrete MeasurableSpace.measurableSet_top,
    ← uniform_singleton false]
  refine Iff.of_eq (congrArg (fun event : Set Bool => 𝒟[($ᵗ Bool : ProbComp Bool)] event ≤ ε) ?_)
  ext b
  cases b <;> simp [trueBit]

/-- The extraction experiment keeps the sampled statement and returns the unit witness. -/
noncomputable def randomStatementExtraction :
    ExtractionInterface randomStatementModel Unit where
  Ext := Unit
  experiment _ _ :=
    @Measure.map _ _ _ ⊤ (fun b => (b, true, some ())) 𝒟[($ᵗ Bool : ProbComp Bool)]
  cost _ _ := 0

/-- The extractor fails precisely on the half of the runs with a false statement. -/
example (ε : ℝ≥0∞) :
    randomStatementModel.knowledgeSoundnessWithExtractor trueBit trueBit (fun _ => judgement)
      randomStatementExtraction () ε ↔ 1 / 2 ≤ ε := by
  simp only [AdversaryModel.knowledgeSoundnessWithExtractor, randomStatementModel,
    randomStatementExtraction, forall_const, zero_le, true_and]
  let : MeasurableSpace (Bool × Bool) := ⊤
  let : MeasurableSpace (Bool × Bool × Option Unit) := ⊤
  rw [Measure.map_map measurable_from_top Measurable.of_discrete]
  simp only [Function.comp_def, ExtractionInterface.observation, eq_self, true_and]
  rw [Measure.map_apply Measurable.of_discrete MeasurableSpace.measurableSet_top,
    ← uniform_singleton false]
  refine Iff.of_eq (congrArg (fun event : Set Bool => 𝒟[($ᵗ Bool : ProbComp Bool)] event ≤ ε) ?_)
  ext b
  cases b <;> simp [trueBit, OutputJudgement.valid, judgement]

/-- A false statement becomes true exactly when the challenge is true. -/
theorem coin_rbrSoundnessUsing :
    coinVerifier.rbrSoundnessUsing counterWorld draw boolRelation.language anyOutput.language
      (fun _ => 1 / 2) := by
  refine ⟨coinState, ?_⟩
  intro stmt _ a next pathPrefix h history
  cases pathPrefix with
  | down _ tail => cases tail
  | root =>
    rw [sampleAt_root]
    refine le_trans (prEvent_mono _ _ (fun x => x = true) fun x hx => ?_) ?_
    · obtain ⟨hstmt, hx⟩ := hx
      change ¬ stmt = true at hstmt
      change (stmt || (x : Bool)) = true at hx
      cases stmt
      · simpa using hx
      · exact absurd rfl hstmt
    · rw [SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_bool, Nat.cast_ofNat,
        one_div]

/-- No state function achieves an error below one half. -/
theorem coin_not_rbrSoundnessUsing (ε : ChallengeNode plainRoles coin → ℝ≥0∞)
    (hε : ε onlyChallenge < 1 / 2) :
    ¬ coinVerifier.rbrSoundnessUsing counterWorld draw boolRelation.language
      anyOutput.language ε := by
  rintro ⟨F, hF⟩
  have hroot : ¬ F.toFun (.root coin) ⟨⟩ false := fun h => by
    obtain ⟨_, h⟩ := (Set.mem_language_iff _ _).mp (F.emptyTranscript false h)
    exact Bool.false_ne_true h
  have hleaf : F.toFun (.down ⟨⟩ (.root _)) ⟨⟨true, rfl⟩, ⟨⟩⟩ false := by
    by_contra hc
    exact F.fullTranscript _ _ false hc ((validAcceptance_iff mem_anyOutput
      _ _).2 rfl)
  have bound := hF false (fun hmem => by
    obtain ⟨_, h⟩ := (Set.mem_language_iff _ _).mp hmem
    exact Bool.false_ne_true h) _ _ (.root coin) rfl ⟨⟩
  erw [sampleAt_root] at bound
  refine absurd (lt_of_le_of_lt ?_ hε) (lt_irrefl _)
  refine le_trans ?_ bound
  calc
    (1 / 2 : ℝ≥0∞) = Pr{let x ← ($ᵗ Bool : ProbComp Bool)}[x = true] := by
      rw [SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_bool, Nat.cast_ofNat,
        one_div]
    _ ≤ _ := prEvent_mono _ _ _ fun x hx => by
      rcases hx with rfl
      exact ⟨hroot, hleaf⟩

/-- The knowledge state tracks the soundness state; its leaf witness records the challenge read
from the transcript. -/
def coinKnowledge : KnowledgeStateFunction plainRoles coin Bool (fun _ _ => Nat) (fun _ => Unit)
    (fun b _ => b = true) (fun stmt tr (_ : Nat) =>
      coinVerifier.validAcceptanceWithImpl tick stmt tr Set.univ) where
  Witness _ {_} pathPrefix history := match pathPrefix, history with
    | .root _, _ => Unit
    | .down _ _, history => {b : Bool // b = history.1.val}
  toFun stmt {_} pathPrefix history _ := match pathPrefix, history with
    | .root _, _ => stmt = true
    | .down _ _, history => (stmt || (history.1.val : Bool)) = true
  extractRoot _ _ := some ()
  extractStep _ {_ _} pathPrefix _ _ _ := by
    cases pathPrefix with
    | root => exact ()
    | down _ tail => cases tail
  extractLeaf _ pathPrefix history _ := by
    cases pathPrefix with
    | down _ tail =>
      cases tail
      exact ⟨history.1.val, rfl⟩
  emptyTranscript _ _ h := ⟨_, rfl, h⟩
  proverMove pathPrefix _ _ h := by
    cases pathPrefix with
    | root => exact nomatch h
    | down _ tail => cases tail
  fullTranscript pathPrefix history stmt _ h := by
    cases pathPrefix with
    | down _ tail =>
      cases tail
      rcases history with ⟨⟨x, _⟩, ⟨⟩⟩
      exact (validAcceptance_iff (fun _ => Set.mem_univ _) _ _).1 h

/-- The knowledge state function `coinKnowledge` fails across the challenge with probability at
most `1 / 2`: backwards extraction fails exactly when a false statement meets a true challenge. -/
theorem coinKnowledge_locallyBounded :
    coinKnowledge.LocallyBounded draw (fun _ => 1 / 2) := by
  intro stmt a next pathPrefix h history
  cases pathPrefix with
  | down _ tail => cases tail
  | root =>
    rw [sampleAt_root]
    refine le_trans (prEvent_mono _ _ (fun x => x = true) fun x hx => ?_) ?_
    · obtain ⟨_, hstmt, hx⟩ := hx
      change ¬ stmt = true at hstmt
      change (stmt || (x : Bool)) = true at hx
      cases stmt
      · simpa using hx
      · exact absurd rfl hstmt
    · rw [SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_bool, Nat.cast_ofNat,
        one_div]

/-- Backwards extraction fails exactly when a false statement meets a true challenge. -/
theorem coin_rbrKnowledgeSoundnessUsing :
    Verifier.rbrKnowledgeSoundnessUsing coinVerifier counterWorld draw boolRelation anyOutput
      (fun _ => 1 / 2) :=
  ⟨coinKnowledge, coinKnowledge_locallyBounded⟩

/-- No knowledge state function achieves an error below one half. -/
theorem coin_not_rbrKnowledgeSoundnessUsing (ε : ChallengeNode plainRoles coin → ℝ≥0∞)
    (hε : ε onlyChallenge < 1 / 2) :
    ¬ Verifier.rbrKnowledgeSoundnessUsing coinVerifier counterWorld draw
      boolRelation anyOutput ε := by
  rintro ⟨F, hF⟩
  have hroot : ∀ w, ¬ F.toFun false (.root coin) ⟨⟩ w := by
    intro w h
    obtain ⟨_, _, hrel⟩ := F.emptyTranscript false w h
    exact Bool.false_ne_true hrel
  have hleaf := F.fullTranscript (.down ⟨⟩ (.root _)) ⟨⟨true, rfl⟩, ⟨⟩⟩ false 0
    ((validAcceptance_iff (fun _ => Set.mem_univ _) _ _).2 rfl)
  have bound : Pr{let challenge ← sampleAt plainRoles draw (.root coin) rfl}[∃ wit,
      ¬ F.toFun false (.root coin) ⟨⟩ (F.extractStep false (.root coin) ⟨⟩ challenge wit) ∧
      F.toFun false ((Cursor.Spine.root coin).comp (.down (plainRoles.toFunB _ challenge)
        (.root _))) (PartialTranscriptAt.snoc plainRoles (.root coin) ⟨⟩ challenge) wit] ≤
      ε onlyChallenge :=
    hF false _ _ (.root coin) rfl ⟨⟩
  erw [sampleAt_root] at bound
  refine absurd (lt_of_le_of_lt ?_ hε) (lt_irrefl _)
  refine le_trans ?_ bound
  calc
    (1 / 2 : ℝ≥0∞) = Pr{let x ← ($ᵗ Bool : ProbComp Bool)}[x = true] := by
      rw [SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_bool, Nat.cast_ofNat,
        one_div]
    _ ≤ _ := prEvent_mono _ _ _ fun x hx => by
      rcases hx with rfl
      exact ⟨_, hroot _, hleaf⟩

/-! ### Uniform challenges for the coin protocol

The Fiat–Shamir theorems draw challenges with the uniform sampler of `SampleableType` instances
(`challengeQueryImpl`). The sampler `draw` is that sampler, and the coin protocol has at most one
challenge on every path. The tests of salting and grinding apply the Fiat–Shamir theorems to
`coinVerifier` through these facts.
-/

/-- The challenge at the challenge node of the coin protocol is a uniform Boolean. -/
instance coinSampleable (c : ChallengeNode plainRoles coin) :
    SampleableType (challengeSpec plainRoles coin c) := by
  obtain ⟨(_ | ⟨_, impossible⟩), _⟩ := c
  · exact (inferInstance : SampleableType Bool)
  · nomatch impossible

/-- The sampler `draw` is the uniform challenge sampler of the coin protocol. -/
theorem draw_eq_challengeQueryImpl : draw = challengeQueryImpl plainRoles coin := by
  ext ⟨(_ | ⟨_, impossible⟩), _⟩
  · rfl
  · nomatch impossible

/-- `coin_rbrSoundnessUsing` with the uniform challenge sampler. -/
theorem coin_rbrSoundness_uniform :
    coinVerifier.rbrSoundness counterWorld boolRelation.language anyOutput.language
      (fun _ => 1 / 2) := by
  rw [Verifier.rbrSoundness_iff_using, ← draw_eq_challengeQueryImpl]
  exact coin_rbrSoundnessUsing

/-- `coinKnowledge_locallyBounded` with the uniform challenge sampler. -/
theorem coinKnowledge_locallyBounded_uniform :
    coinKnowledge.LocallyBounded (challengeQueryImpl plainRoles coin) (fun _ => 1 / 2) :=
  draw_eq_challengeQueryImpl ▸ coinKnowledge_locallyBounded

/-- `coin_rbrKnowledgeSoundnessUsing` with the uniform challenge sampler. -/
theorem coin_rbrKnowledgeSoundness_uniform :
    Verifier.rbrKnowledgeSoundness coinVerifier counterWorld boolRelation anyOutput
      (fun _ => 1 / 2) :=
  ⟨coinKnowledge, coinKnowledge_locallyBounded_uniform⟩

/-- Every path of the coin protocol has at most one challenge node. -/
theorem card_challengeNodesOn_coin_le (path : Path coin) :
    (challengeNodesOn plainRoles coin path).card ≤ 1 :=
  Finset.card_le_one.mpr fun a _ b _ => by
    rcases a with ⟨_ | ⟨_, ⟨⟩⟩, _⟩
    rcases b with ⟨_ | ⟨_, ⟨⟩⟩, _⟩
    rfl

/-! ### A transcript-dependent output witness

The prover sends `payload : Nat` and the verifier accepts when it equals the statement. The
output witness is an index `Fin (payload + 1)`, whose type depends on the message. The leaf
extractor keeps that carrier as the intermediate witness; its bound together with the acceptance
equality gives `w ≤ stmt`. Unrestricted `Nat` cannot support the same identity/value extraction
contract.
-/

/-- One prover message carrying a natural number. -/
abbrev payloadMsg : ProtocolSpec := .liftBind (.message Nat) (fun _ => .pure ⟨⟩)

/-- The payload of a completed transcript. -/
def payloadOf (tr : Transcript payloadMsg) : Nat := tr.1

/-- The output witness carrier: an index bounded by the payload. -/
abbrev BoundedIndex (tr : Transcript payloadMsg) : Type := Fin (payloadOf tr + 1)

/-- Accepts when the payload equals the statement, and outputs the payload. -/
def payloadVerifier : Verifier counter payloadMsg Nat Nat where
  verify stmt v := OptionT.mk
    (pure (if payloadOf v = stmt then some (payloadOf v) else none))

theorem payload_validAcceptance_iff {outputLanguage : Set Nat} (stmt : Nat)
    (tr : Transcript payloadMsg) :
    payloadVerifier.validAcceptanceWithImpl tick stmt tr outputLanguage
      ↔ payloadOf tr = stmt ∧ stmt ∈ outputLanguage := by
  rcases tr with ⟨x, ⟨⟩⟩
  have key : ∀ st, (simulateQ tick (payloadVerifier.verify stmt
      ⟨x, ⟨⟩⟩).run).run' st =
        pure (if payloadOf ⟨x, ⟨⟩⟩ = stmt then some (payloadOf ⟨x, ⟨⟩⟩) else none) :=
    fun _ => rfl
  simp only [Verifier.validAcceptanceWithImpl, key, evalDist_pure]
  by_cases hx : payloadOf ⟨x, ⟨⟩⟩ = stmt <;> by_cases hl : stmt ∈ outputLanguage <;> simp [hx, hl]

/-- The root witness is the input witness; at the leaf it is the output witness `Fin (payload + 1)`
itself, so leaf extraction is the identity. -/
def payloadKnowledge : KnowledgeStateFunction plainRoles payloadMsg Nat (fun _ => BoundedIndex)
    (fun _
    => Nat) (fun stmt w => w ≤ stmt) (fun stmt tr (_ : BoundedIndex tr) =>
      payloadVerifier.validAcceptanceWithImpl tick stmt tr Set.univ) where
  Witness _ {_} pathPrefix history := match pathPrefix, history with
    | .root _, _ => Nat
    | .down _ _, history => Fin ((show Nat from history.1.val) + 1)
  toFun stmt {_} pathPrefix history w := match pathPrefix, history, w with
    | .root _, _, w => w ≤ stmt
    | .down _ _, history, _ => (show Nat from history.1.val) = stmt
  extractRoot _ w := some w
  extractStep _ {_ _} pathPrefix _ _ w := by
    cases pathPrefix with
    | root => exact Fin.val w
    | down _ tail => cases tail
  extractLeaf _ pathPrefix history w := by
    cases pathPrefix with
    | down _ tail =>
      cases tail
      exact w
  emptyTranscript _ _ h := ⟨_, rfl, h⟩
  proverMove pathPrefix _ _ _ x w h := by
    cases pathPrefix with
    | root =>
      change (show Nat from x) = _ at h
      subst h
      exact Nat.le_of_lt_succ w.isLt
    | down _ tail => cases tail
  fullTranscript pathPrefix history stmt _ h := by
    cases pathPrefix with
    | down _ tail =>
      cases tail
      rcases history with ⟨⟨x, _⟩, ⟨⟩⟩
      exact ((payload_validAcceptance_iff _ _).1 h).1

/-- The move sending payload `n`. -/
def sendPayload (n : Nat) : Interaction.TwoParty.Lens.Move plainRoles (.message Nat) := n

/-- The complete cursor of the run sending payload `n`. -/
def payloadLeaf (n : Nat) : Cursor.Spine payloadMsg (.pure ⟨⟩) := .down (sendPayload n) (.root _)

/-- The full prefix of the run sending payload `n`. -/
def payloadHistory (n : Nat) : PartialTranscriptAt plainRoles (payloadLeaf n) :=
  ⟨⟨sendPayload n, rfl⟩, ⟨⟩⟩

/-- Backwards extraction from the output witness `5 : Fin 8` at payload `7` returns `5`. -/
example : payloadKnowledge.extractRoot 7
    (payloadKnowledge.extractStep 7 (.root payloadMsg) ⟨⟩ (sendPayload 7)
      (payloadKnowledge.extractLeaf 7 (payloadLeaf 7) (payloadHistory 7) (5 : Fin 8))) = some 5 :=
  rfl

/-- The leaf extractor passes the dependent output witness through unchanged. -/
example (w : Fin 8) :
    (payloadKnowledge.extractLeaf 7 (payloadLeaf 7) (payloadHistory 7) w : Fin 8) = w :=
  rfl

/-- The payload protocol has no challenge, so its knowledge state function has error zero under
every challenge implementation. -/
theorem payload_rbrKnowledgeSoundnessUsing
    (draw : QueryImpl (challengeSpec plainRoles payloadMsg) ProbComp) :
    Interactive.rbrKnowledgeSoundnessUsing plainRoles payloadMsg (StmtIn := Nat)
      (fun stmt (w : Nat) => w ≤ stmt)
      (fun stmt tr (_ : BoundedIndex tr) =>
        payloadVerifier.validAcceptanceWithImpl tick stmt tr Set.univ)
      draw (fun _ => 0) := by
  refine ⟨payloadKnowledge, ?_⟩
  intro _ a next pathPrefix h _
  cases pathPrefix with
  | root => exact nomatch h
  | down _ tail => cases tail

/-- For every payload `n` and output witness `w : Fin (n + 1)`, backwards extraction returns
`some w.val`. -/
theorem payloadKnowledge_extract (n : Nat) (w : Fin (n + 1)) :
    payloadKnowledge.extractRoot n
      (payloadKnowledge.extractStep n (.root payloadMsg) ⟨⟩ (sendPayload n)
        (payloadKnowledge.extractLeaf n (payloadLeaf n) (payloadHistory n) w)) = some w.val :=
  rfl

/-! ### A transcript-dependent output witness in straight-line extraction

The prover sends `n` and outputs an index `w : Fin (n + 1)`. The reader pairs the payload with
the index so the extractor receives both in a fixed type.
-/

/-- Sends `n` and outputs the index `w`, whose type depends on the message. -/
def payloadProver (n : Nat) (w : Fin (n + 1)) :
    ProverStrategy (unifSpec + counter) payloadMsg BoundedIndex :=
  pure ⟨sendPayload n, pure w⟩

/-- The extractor returns the value of the index paired with the payload. -/
def payloadExtractor :
    Extractor.StraightLine counter payloadMsg Nat Nat ((n : Nat) × Fin (n + 1)) :=
  fun _ _ w _ _ => pure w.2.val

/-- Answers every ambient query with zero; the payload protocol has no challenge. -/
def payloadHandler : QueryImpl (unifSpec + (counter + challengeSpec plainRoles payloadMsg)) Id where
  toFun
  | .inl n => pure (0 : Fin (n + 1))
  | .inr (.inl _) => (0 : Nat)
  | .inr (.inr ⟨.inl _, h⟩) => nomatch h
  | .inr (.inr ⟨.inr ⟨_, i⟩, _⟩) => i.elim

/-- On the accepting run with payload `7`, the extractor receives the payload paired with
each prover output `w : Fin 8` and returns its value. -/
theorem payload_extractionGame (w : Fin 8) :
    simulateQ payloadHandler (extractionGame payloadVerifier
      (fun obs _ _ => some ⟨payloadOf obs.1, obs.2.1⟩)
      payloadExtractor 7 (payloadProver 7 w)) = ((⟨⟨sendPayload 7, ⟨⟩⟩, w, some 7⟩, some w.val) :
        Outcome plainRoles payloadMsg BoundedIndex Nat × Option Nat) :=
  rfl

run_cmd do
  let (obs, extracted) := simulateQ payloadHandler
    (extractionGame payloadVerifier
      (fun obs _ _ => some ⟨payloadOf obs.1, obs.2.1⟩)
      payloadExtractor 7 (payloadProver 7 5))
  unless obs.2.2 == some 7 && extracted == some 5 do
    throwError "the accepting payload run lost the dependent output witness"

/-- Reads the counter before the challenge and again after it, and outputs the second reading. -/
def countingProver : ProverStrategy counter coin (fun _ => Nat) := do
  let _ ← liftM (counter.query ())
  pure fun _ => liftM (counter.query ())

private def countingProverWithCoins : ProverStrategy (unifSpec + counter) coin (fun _ => Nat) :=
  countingProver.simulate (QueryImpl.ofLift counter (OracleComp (unifSpec + counter)))

/-- The outcome of a run with challenge `b`. -/
def coinObs (stmt b : Bool) : Outcome plainRoles coin (fun _ => Nat) Nat :=
  ⟨⟨b, ⟨⟩⟩, 1, if (stmt || b) = true then some 2 else none⟩

theorem experiment_counting (stmt : Bool) :
    coinOracle.experiment (liftComp (coinVerifier.run stmt countingProver) _) =
      (($ᵗ Bool : ProbComp Bool) >>= fun b => pure (coinObs stmt b)) := by
  rfl

/-- Every set of outcomes of the coin protocol is measurable. -/
instance : MeasurableSpace (Outcome plainRoles coin (fun _ => Nat) Nat) := ⊤

/-- The outcomes of the coin protocol form a discrete measurable space. -/
instance : DiscreteMeasurableSpace (Outcome plainRoles coin (fun _ => Nat) Nat) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

instance : Countable (Transcript coin) :=
  Function.Injective.countable (β := Bool) (f := fun tr => tr.1) fun
    | ⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, rfl => rfl

/-- The non-adaptive model of the coin verifier, with fresh challenges and a shared counter. -/
noncomputable abbrev coinModel :=
  coinVerifier.nonAdaptiveModel (ProverOut := fun _ => Nat) coinOracle

/-- The non-adaptive model pairs the counting prover's statement with the outcome from `coinObs`
on a uniform challenge. -/
theorem outcome_counting (stmt : Bool)
    (S : Set (Bool × Outcome plainRoles coin (fun _ => Nat) Nat)) :
    coinModel.outcome ⟨stmt, countingProverWithCoins⟩ S =
      𝒟[($ᵗ Bool : ProbComp Bool)] ((fun b => (stmt, coinObs stmt b)) ⁻¹' S) := by
  unfold coinModel Verifier.nonAdaptiveModel
  rw [AdversaryModel.ofFamily_outcome_apply, countingProverWithCoins,
    Verifier.runWithCoins_liftProver, experiment_counting,
    LawfulMonad.bind_pure_comp, evalDist_map _ Measurable.of_discrete,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  rfl

/-- On a false statement, half of the mass is a returned rejection. -/
example : coinModel.outcome ⟨false, countingProverWithCoins⟩
    {z | z.2.2.2 = none} = 1 / 2 := by
  rw [outcome_counting, ← uniform_singleton false]
  congr 1
  ext b
  cases b
  · exact iff_of_true rfl rfl
  · exact iff_of_false (fun h => Option.some_ne_none _ h) Bool.noConfusion

/-- The other half accepts, after the prover's two readings and the verifier's third. -/
example : coinModel.outcome ⟨false, countingProverWithCoins⟩
    {z | z.2.2.2 = some 2} = 1 / 2 := by
  rw [outcome_counting, ← uniform_true]
  congr 1
  ext b
  cases b
  · refine iff_of_false (fun h => ?_) Bool.noConfusion
    change (none : Option Nat) = some 2 at h
    cases h
  · exact iff_of_true rfl rfl

/-- No mass is missing: rejection is an outcome of the run. -/
example : coinModel.outcome ⟨false, countingProverWithCoins⟩
    Set.univ = 1 := by
  rw [outcome_counting, Set.preimage_univ]
  simp

/-- A true statement or a true challenge bit witnesses the input. -/
def coinInput : Set (Bool × (Bool × Nat)) := {x | (x.1 || x.2.1) = true}

/-- The payload is the claimed output and its witness. The extractor reads the same number. -/
def coinDecoder : Extractor.OutputDecoder (roles := plainRoles) (protocol := coin)
    (ProverOut := fun _ => Nat) Nat Nat where
  claim _ n := some n
  witness obs _ _ := some obs.2.1

/-- The prover's numeric payload is the witness at any accepted statement. -/
def coinReadWitness : Extractor.OutputReader (roles := plainRoles) (protocol := coin)
    (ProverOut := fun _ => Nat) (DecodedWit := Nat) (StmtOut := Nat) :=
  coinDecoder.witness

/-- Judge a coin outcome against `anyOutput`: the prover's output is its claimed statement,
and serves as its witness. -/
def coinJudgement :
    OutputJudgement (Outcome plainRoles coin (fun _ => Nat) Nat) Nat Nat :=
  coinDecoder.judgement

/-- Reads the challenge from the transcript and the sizes of both participant logs. -/
def coinLoggedExtractor :
    Extractor.StraightLine counter coin Bool (Bool × Nat) Nat :=
  fun _ tr _ proveLog verifyLog => pure (tr.1, proveLog.length + verifyLog.length)

/-- Returns the transcript's challenge bit and the decoded output witness. -/
def coinTranscriptExtractor :
    Extractor.TranscriptOnly counter coin Bool (Bool × Nat) Nat :=
  fun _ tr out => pure (tr.1, out)

theorem accepted_of_mem_support (stmt : Bool)
    (adv : ProverStrategy (unifSpec + counter) coin (fun _ => Nat))
    {obs : Outcome plainRoles coin (fun _ => Nat) Nat}
    (h : obs ∈ support (coinVerifier.runWithCoins (ambient := counter) stmt adv))
    {t : Nat} (ht : obs.2.2 = some t) : (stmt || (obs.1.1 : Bool)) = true := by
  rw [coinVerifier.runWithCoins_eq_reassocRight stmt adv (OracleSpec.SubSpec.identity counter),
    Verifier.liftWorld_self] at h
  have hv := Verifier.verdict_mem_support_run _ stmt adv (support_simulateQ_subset _ _ h)
  have hv := mem_support_of_mem_support_liftComp (unifSpec + counter)
    (coinVerifier.verify stmt _).run _ hv
  rw [ht] at hv
  change some t ∈ support ((liftM (counter.query ()) : OracleComp counter Nat) >>= fun n =>
    pure (if (stmt || (obs.1.1 : Bool)) = true then some n else none)) at hv
  by_contra hc
  simp [hc] at hv

/-- An extractor that returns the transcript's challenge bit never misses a witness in the
fixed-statement extraction game. -/
theorem bad_eq_zero (E : Extractor.StraightLine counter coin Bool (Bool × Nat) Nat)
    (hE : ∀ stmt tr out proveLog verifyLog, ∀ w ∈ support (E stmt tr out proveLog verifyLog).run,
      ∃ n, w = some ((tr.1 : Bool), n))
    (stmt : Bool) (adv : ProverStrategy (unifSpec + counter) coin (fun _ => Nat)) :
    letI : MeasurableSpace
      (Outcome plainRoles coin (fun _ => Nat) Nat × Option (Bool × Nat)) := ⊤
    𝒟[coinOracle.experiment (extractionGame
      (ambient := counter) (ProverOut := fun _ => Nat) coinVerifier
      coinReadWitness E stmt adv (OracleSpec.SubSpec.identity counter))]
      {z | coinJudgement.valid anyOutput z.1 ∧ ∀ wit ∈ z.2, (stmt, wit) ∉ coinInput} = 0 := by
  let : MeasurableSpace (Outcome plainRoles coin (fun _ => Nat) Nat × Option (Bool × Nat)) := ⊤
  refine evalDist.apply_eq_zero_of_disjoint_support _ MeasurableSpace.measurableSet_top ?_
  rintro z hz ⟨⟨t, ht, out, hout, -⟩, hbad⟩
  change z.1.2.2 = some t at ht
  have hprogram := StatefulOracle.support_experiment_subset coinOracle (extractionGame
    (ambient := counter) (ProverOut := fun _ => Nat) coinVerifier
    coinReadWitness E stmt adv (OracleSpec.SubSpec.identity counter)) hz
  obtain ⟨hrun, -, hext⟩ := mem_support_extractionGame
    (ambient := counter) (ProverOut := fun _ => Nat) coinVerifier
    coinReadWitness E stmt adv
    (OracleSpec.SubSpec.identity counter) hprogram
  have hacc := accepted_of_mem_support stmt adv hrun ht
  obtain ⟨proveLog, verifyLog, hw⟩ := (hext t ht).2 out hout
  obtain ⟨n, hn⟩ := hE _ _ _ _ _ _ hw
  exact hbad _ hn hacc

/-- The logged extractor certifies non-adaptive knowledge soundness with zero error. -/
example : coinVerifier.nonAdaptiveKnowledgeSoundnessWithExtractorUsing counterWorld draw
    coinInput anyOutput coinDecoder coinLoggedExtractor 0 := by
  unfold Verifier.nonAdaptiveKnowledgeSoundnessWithExtractorUsing
    Verifier.nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle Verifier.nonAdaptiveModel
    nonAdaptiveStraightLine
  rw [AdversaryModel.knowledgeSoundnessWithExtractor_ofFamily_iff]
  intro stmt adv
  exact ⟨nonAdaptiveStraightLine_marginal (Bool × Nat) coinVerifier coinOracle
    coinReadWitness coinLoggedExtractor stmt adv (OracleSpec.SubSpec.identity counter),
    le_refl _,
    (bad_eq_zero coinLoggedExtractor
      (fun _ _ _ _ _ _ hw => ⟨_, OracleComp.eq_of_mem_support_pure _ hw⟩) stmt adv).le⟩

/-- The transcript-only extractor certifies the same bound without either log. -/
example : coinModel.knowledgeSoundnessWithExtractor coinInput anyOutput (fun _ => coinJudgement)
    (nonAdaptiveTranscriptOnly (ambient := counter) (ProverOut := fun _ => Nat) (Bool × Nat)
      coinVerifier coinOracle
      coinDecoder (OracleSpec.SubSpec.identity counter)
      (OracleSpec.SubSpec.identity_lawful counter) Function.injective_id)
    coinTranscriptExtractor 0 := by
  unfold coinModel Verifier.nonAdaptiveModel nonAdaptiveTranscriptOnly
  rw [AdversaryModel.knowledgeSoundnessWithExtractor_ofFamily_iff]
  intro stmt adv
  exact ⟨nonAdaptiveTranscriptOnly_marginal (Bool × Nat) coinVerifier coinOracle
    coinReadWitness coinTranscriptExtractor stmt adv (OracleSpec.SubSpec.identity counter),
    le_refl _,
    (bad_eq_zero coinTranscriptExtractor.withLogs
      (fun _ _ _ _ _ _ hw => ⟨_, OracleComp.eq_of_mem_support_pure _ hw⟩) stmt adv).le⟩

/-- Records ambient queries and challenges in order, answering every challenge with `b`. -/
def traceHandler (b : Bool) :
    QueryImpl (unifSpec + (counter + challengeSpec plainRoles coin))
      (StateM (List String × Nat)) where
  toFun
  | .inl n => pure (0 : Fin (n + 1))
  | .inr (.inl _) => do
    let (trace, n) ← get
    set (trace ++ ["ambient"], n + 1)
    pure n
  | .inr (.inr ⟨.inl _, _⟩) => (show StateM _ Bool from do
    modify fun (trace, n) => (trace ++ ["challenge"], n)
    pure b)
  | .inr (.inr ⟨.inr ⟨_, i⟩, _⟩) => i.elim

run_cmd do
  let ((obs, extracted), trace, _) := (simulateQ (traceHandler true)
    (extractionGame coinVerifier coinReadWitness coinLoggedExtractor false
      countingProverWithCoins)).run
      ([], 0)
  unless trace == ["ambient", "challenge", "ambient", "ambient"] do
    throwError "the challenge was not drawn between the prover's two ambient queries"
  unless obs.2.1 == 1 && obs.2.2 == some 2 &&
      extracted.map (fun (w : Bool × Nat) => w) == some (true, 3) do
    throwError "the accepting branch lost the shared state or a participant log"
  let ((obs, extracted), _) := (simulateQ (traceHandler false)
    (extractionGame coinVerifier coinReadWitness coinLoggedExtractor false
      countingProverWithCoins)).run
      ([], 0)
  unless obs.2.2 == none && extracted.isNone do
    throwError "the rejecting branch accepted or extracted"

end Interactive.SecurityTests

run_cmd do
  for decl in [``Interactive.completeness, ``Interactive.AdversaryModel.soundness,
      ``Interactive.AdversaryModel.knowledgeSoundnessWithExtractor,
      ``Interactive.nonAdaptiveStraightLine,
      ``Interactive.nonAdaptiveTranscriptOnly, ``Interactive.Verifier.runWithLog_fst,
      ``Interactive.OracleVerifier.nonAdaptiveStraightLine, ``Interactive.rbrSoundnessUsing,
      ``Interactive.rbrKnowledgeSoundnessUsing, ``Interactive.Verifier.verdict_mem_support_run,
      ``Interactive.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded,
      ``Interactive.KnowledgeStateFunction.BoundedAt.child,
      ``Interactive.KnowledgeStateFunction.BoundedAt.mono,
      ``Interactive.KnowledgeStateFunction.BoundedAt.prEvent_escape_le,
      ``Interactive.KnowledgeStateFunction.BoundedAt.one_le_of_escape,
      ``Interactive.not_rbrKnowledgeSoundnessUsing_of_noChallenge,
      ``Interactive.OracleProtocolSpec.rbrKnowledgeSoundnessUsing_toPlain_iff,
      ``Interactive.SecurityTests.rejecting_rbrKnowledgeSoundnessUsing_emptyWitness,
      ``Interactive.mem_support_extractionGame,
      ``Interactive.map_run_withLogging_addLift_fst,
      ``Interactive.OracleVerifier.map_fst_runWithLog,
      ``Interactive.nonAdaptiveStraightLine_marginal,
      ``Interactive.nonAdaptiveTranscriptOnly_marginal,
      ``Interactive.SecurityTests.coin_rbrSoundnessUsing,
      ``Interactive.SecurityTests.coin_not_rbrSoundnessUsing,
      ``Interactive.SecurityTests.coin_rbrKnowledgeSoundnessUsing,
      ``Interactive.SecurityTests.coin_not_rbrKnowledgeSoundnessUsing,
      ``Interactive.SecurityTests.payload_rbrKnowledgeSoundnessUsing,
      ``Interactive.SecurityTests.payloadKnowledge_extract,
      ``Interactive.SecurityTests.payload_extractionGame,
      ``Interactive.SecurityTests.bad_eq_zero] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
