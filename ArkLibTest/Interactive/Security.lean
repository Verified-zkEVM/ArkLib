/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Security.RoundByRound.Soundness
import ArkLib.Interactive.Security.RoundByRound.KnowledgeSoundness
import ArkLib.Interactive.Security.Completeness
import ArkLib.Interactive.Security.KnowledgeSoundness
import ArkLibTest.Interactive.Oracle
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! Nonvacuous model examples and fixed-prefix bounds on a protocol with a challenge. -/

open PFunctor PFunctor.FreeM Interactive Interaction Interactive.Oracle OracleComp MeasureTheory
open scoped ENNReal

namespace Interactive.SecurityTests

@[instance_reducible] def trueBit : Relation Bool where
  Witness _ := Unit
  rel b _ := b = true

example (b : Bool) : b ∈ trueBit.language ↔ b = true := by
  simp [Relation.language, trueBit]

instance : ∀ b, MeasurableSpace (trueBit.Witness b) := fun _ => ⊤

instance : ∀ b, DiscreteMeasurableSpace (trueBit.Witness b) :=
  fun _ => ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- A Boolean output is both the verdict and the prover's statement, with the unit witness. -/
def judgement : OutputJudgement Bool (trueBit.const Unit) where
  context _ := ()
  verdict b := some b
  proverStatement b := some b
  witness _ _ _ := some ()

/-- Each adversary chooses a Boolean statement and returns it as the outcome. -/
noncomputable def model : AdversaryModel Bool Bool where
  Adv := Bool
  outcome b := Measure.dirac (b, b)
  mass_le_one _ := by simp

private theorem deterministicCompleteness :
    Interactive.completeness trueBit (trueBit.const Unit) judgement
      (fun b _ => Measure.dirac b) 0 := by
  intro b w h
  change b = true at h
  subst b
  simp [OutputJudgement.honest, judgement, trueBit]

/-- An example of `completeness_failure_le`: zero completeness error bounds the mass of rejecting
outcomes by zero. The `#check_failure` below is the regression test. The old definition accepted
`dirac true + dirac false`, which has one unit of rejecting mass, at error zero. -/
theorem completeness_bounds_failure_mass :
    Measure.dirac true {obs | ¬ judgement.honest obs} ≤ (0 : ℝ≥0∞) :=
  Interactive.completeness_failure_le deterministicCompleteness
    (stmt := true) (wit := ()) rfl

#check_failure Interactive.completeness trueBit (trueBit.const Unit) judgement
  (fun _ _ => Measure.dirac true + Measure.dirac false) 0

private abbrev noMoves : Protocol := .pure ()

private abbrev emptyInputRel (_ : Unit) (_ : Empty) : Prop := False

private def noMovesDraw : PrefixDraw plainRoles ProbComp noMoves := fun spine _ _ => nomatch spine

private def rejectingVerifier : Verifier OracleSpec.emptySpec noMoves Unit (fun _ => Unit) where
  decide _ _ _ := failure

/-- A rejecting verifier can certify error zero even with an empty input witness type.
The old definition required a total root map from its unit intermediate witness. -/
theorem rejecting_rbrKnowledgeSoundness_emptyWitness :
    rejectingVerifier.rbrKnowledgeSoundness
      (⟨fun query => nomatch query⟩ :
        QueryImpl OracleSpec.emptySpec (StateT Unit ProbComp))
      emptyInputRel (fun _ _ (_ _ : Unit) => True) noMovesDraw (fun _ _ _ => 0) := by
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
    rw [Verifier.validAcceptance_iff_support] at h
    obtain ⟨state, accepted, final, hmem, _⟩ := h
    simp [rejectingVerifier] at hmem
  · intro _ _ _ spine
    cases spine

private abbrev acceptsOutput (_ : Unit) (_ : Generic.Transcript plainRoles noMoves) (_ : Unit) :
    Prop :=
  True

private abbrev rejectsOutput (_ : Unit) (_ : Generic.Transcript plainRoles noMoves) (_ : Unit) :
    Prop :=
  False

private def liftEmptyWitness (_ : Unit) (_ : Generic.Transcript plainRoles noMoves) (_ : Unit)
    (wit : Empty) : Empty := wit

/-- The old context-lifting criterion let a vacuous witness-lifting condition justify a valid
outer output. With empty input witness types, the inner protocol can reject every output at zero
error, but the outer protocol cannot accept any output at that error. -/
theorem contextLift_needs_nonempty_innerWitness :
    (∀ stmt tr out wit, emptyInputRel stmt wit →
      emptyInputRel stmt (liftEmptyWitness stmt tr out wit)) ∧
    (∀ stmt tr out, acceptsOutput stmt tr out → rejectsOutput stmt tr out ∨
      ∀ wit, emptyInputRel stmt (liftEmptyWitness stmt tr out wit)) ∧
    Interactive.rbrKnowledgeSoundness plainRoles noMoves emptyInputRel rejectsOutput
      noMovesDraw (fun _ _ _ => 0) ∧
    ¬ Interactive.rbrKnowledgeSoundness plainRoles noMoves emptyInputRel acceptsOutput
      noMovesDraw (fun _ _ _ => 0) := by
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
example : ¬ ∀ b, trueBit.Witness b → ((2 : ℝ≥0∞) • Measure.dirac b) Set.univ ≤ 1 := by
  intro h
  have hmass := h true ()
  norm_num [smul_apply] at hmass

example : model.soundness trueBit.language (trueBit.const Unit).language (fun _ => ()) some 0 := by
  intro b
  cases b <;> simp [model, Relation.language, trueBit]

/-- Every set of extraction results for the Boolean relation is measurable. -/
local instance : DiscreteMeasurableSpace (Σ b, Bool × Option (trueBit.Witness b)) :=
  ⟨fun s => by
    rw [Sigma.instMeasurableSpace, MeasurableSpace.measurableSet_iInf]
    intro b
    let : Countable (trueBit.Witness b) := inferInstanceAs (Countable Unit)
    let : MeasurableSingletonClass (trueBit.Witness b) :=
      ⟨fun _ => MeasurableSpace.measurableSet_top⟩
    exact MeasurableSet.of_discrete (s := Sigma.mk b ⁻¹' s)⟩

/-- The extractor returns the unit witness with the adversary's statement and outcome. -/
noncomputable def extraction : ExtractionInterface model (trueBit.Witness) where
  Ext := Unit
  experiment _ b := Measure.dirac ⟨b, b, some ()⟩
  cost _ _ := 0

example : model.knowledgeSoundnessWith trueBit (trueBit.const Unit) (fun _ => judgement)
    extraction () 0 := by
  intro b
  constructor
  · simp [extraction, model, ExtractionInterface.observation]
  constructor
  · exact le_refl 0
  · cases b <;> simp [extraction, OutputJudgement.valid, judgement, trueBit]

/-- An extractor that returns no witness fails on the valid accepted input. -/
noncomputable def failedExtraction : ExtractionInterface model (trueBit.Witness) where
  Ext := Unit
  experiment _ b := Measure.dirac ⟨b, b, none⟩
  cost _ _ := 0

example :
    ¬ model.knowledgeSoundnessWith trueBit (trueBit.const Unit) (fun _ => judgement)
      failedExtraction () 0 := by
  intro h
  have bad := (h true).2.2
  simp [failedExtraction, OutputJudgement.valid, judgement, trueBit] at bad

/-- Deleting the experiment's entire mass cannot satisfy outcome preservation. -/
noncomputable def deletedExtraction : ExtractionInterface model (trueBit.Witness) where
  Ext := Unit
  experiment _ _ := 0
  cost _ _ := 0

example :
    ¬ model.knowledgeSoundnessWith trueBit (trueBit.const Unit) (fun _ => judgement)
      deletedExtraction () 0 := by
  intro h
  have bad := congrArg (fun μ : Measure (Bool × Bool) => μ Set.univ) (h true).1
  simp [deletedExtraction, model] at bad

/-- Changing the recorded statement violates the marginal requirement even with the same
outcome. -/
example :
    let I : ExtractionInterface model trueBit.Witness :=
      { Ext := Unit
        experiment := fun _ b => Measure.dirac ⟨!b, b, some ()⟩
        cost := fun _ _ => 0 }
    ¬ model.knowledgeSoundnessWith trueBit (trueBit.const Unit) (fun _ => judgement) I () 0 := by
  dsimp only
  intro h
  have bad := congrArg (fun μ : Measure (Bool × Bool) => μ {z | z.1 = true}) (h true).1
  simp [model, ExtractionInterface.observation] at bad

/-- With the indiscrete statement σ-algebra, the joint marginal can agree even when the
extraction experiment changes the statement from `false` to `true`. -/
example :
    letI : MeasurableSpace Bool := ⊥
    (Measure.dirac (⟨true, (), some ()⟩ : Σ b, Unit × Option (trueBit.Witness b))).map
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

abbrev zero : Protocol := .pure ⟨⟩
abbrev service : OracleSpec Nat := Nat →ₒ Nat

def loggedProver : Generic.Prover plainRoles (unifSpec + service) zero (fun _ => Nat) := do
  let _ ← liftM (service.query 5)
  pure 7

/-- A verifier that queries the service at `6` and accepts the answer. -/
def loggedVerifier : Verifier service zero Unit (fun _ => Nat) where
  decide _ _ _ := do
    let n ← liftM (service.query 6)
    pure n

def loggedExtractor : Extractor.StraightLine service zero (fun _ : Unit => Nat) (fun _ => Nat) :=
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
def readState : Verifier service zero Unit (fun _ => Bool) where
  decide _ _ _ := do
    let n ← liftM (service.query 0)
    pure (n == 1)

def stateImpl : QueryImpl service (StateT Nat ProbComp) where
  toFun _ := get

example : readState.validAcceptance stateImpl () ⟨⟩ {b | b = true} := by
  refine ⟨1, ?_⟩
  let : MeasurableSpace (Option Bool) := ⊤
  change 0 < 𝒟[(pure (some true) : ProbComp (Option Bool))] {v | ∃ t, v = some t ∧ t = true}
  simp

open Interactive.OracleTests

def oracleProver : Generic.Prover oracleRoles (unifSpec + OracleSpec.emptySpec) tree (fun _ => Nat)
    :=
  pure ⟨fun n => n + 5, pure 7⟩

def oracleExtractor : Extractor.OracleStraightLine OracleSpec.emptySpec tree
    (fun _ : Unit × emptyFamily.Data => Nat) (fun _ => Nat) :=
  fun _ _ out proveLog verifyLog => pure (out + proveLog.length + verifyLog.length)

def oracleHandler :
    QueryImpl (unifSpec + (OracleSpec.emptySpec + challengeSpec oracleRoles tree)) Id where
  toFun
  | .inl n => pure (0 : Fin (n + 1))
  | .inr (.inl i) => i.elim
  | .inr (.inr ⟨.inl _, h⟩) => nomatch h
  | .inr (.inr ⟨.inr ⟨_, i⟩, _⟩) => i.elim

run_cmd do
  let (obs, extracted) := simulateQ oracleHandler
    (queryDecision.extractionGame (fun obs _ _ => some obs.2.1) oracleExtractor
      ((), fun i => i.elim) oracleProver)
  unless extracted == some 7 do throwError "oracle bundle queries polluted ambient logs"
  match obs.2.2 with
  | none => throwError "logged oracle decision rejected"
  | some (n, data) =>
    unless n == 8 && data ⟨⟩ 3 == 8 do
      throwError "logged oracle decision disagrees with the materialized input"

-- The decision log records the message query before routing; its ambient part stays empty.
run_cmd do
  let z := simulateQ oracleHandler
    (queryDecision.runWithLog () (fun i => i.elim) oracleProver)
  unless z.2.2.length == 1 && z.2.2.fst.isEmpty do
    throwError "the decision log lost the message query or mixed it into the ambient log"

abbrev coin : Protocol := .liftBind (.challenge Bool) (fun _ => .pure ⟨⟩)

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

example : rbrSoundness plainRoles coin {b | b = true}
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

example : rbrKnowledgeSoundnessOfNodes plainRoles coin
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

/-- The counter starts at zero and the challenge handler draws an independent coin. -/
def coinOracle : StatefulOracle unifSpec (counter + challengeSpec plainRoles coin) :=
  (StatefulOracle.mk _ (pure 0) tick).prod (.ofStateless draw)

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
def coinVerifier : Verifier counter coin Bool (fun _ => Nat) where
  decide stmt _ v := OptionT.mk do
    let n ← liftM (counter.query ())
    pure (if (stmt || v.val.1) = true then some n else none)

theorem decide_run' (stmt : Bool) (path) (v) (st : Nat) :
    (simulateQ tick (coinVerifier.decide stmt path v).run).run' st =
      pure (if (stmt || v.val.1) = true then some st else none) := by
  rfl

@[instance_reducible] def boolRelation : Relation Bool where
  Witness _ := Unit
  rel b _ := b = true

@[instance_reducible] def anyOutput (_ : Path coin) : Relation Nat where
  Witness _ := Nat
  rel _ _ := True

theorem mem_anyOutput (path : Path coin) (out : Nat) : out ∈ (anyOutput path).language :=
  ⟨(0 : Nat), trivial⟩

theorem validAcceptance_iff {outputLanguage : Set Nat} (hl : ∀ t, t ∈ outputLanguage) (stmt : Bool)
    (tr : Generic.Transcript plainRoles coin) :
    coinVerifier.validAcceptance tick stmt tr outputLanguage ↔
      (stmt || (tr.1 : Bool)) = true := by
  rcases tr with ⟨x, ⟨⟩⟩
  have key : ∀ st, (simulateQ tick (coinVerifier.decide stmt _
      (toPlainView coin ⟨x, ⟨⟩⟩)).run).run' st =
        pure (if (stmt || (x : Bool)) = true then some st else none) :=
    fun st => decide_run' stmt _ _ st
  simp only [Verifier.validAcceptance, key, evalDist_pure]
  cases stmt <;> cases x <;> simp [hl]

/-- The state is true at the root of a true statement and at a leaf with a true challenge. -/
def coinState : StateFunction plainRoles coin Bool
    (boolRelation.language) (fun stmt tr => coinVerifier.validAcceptance tick stmt tr
      ((anyOutput tr.path).language)) where
  toFun {_} pathPrefix history stmt := match pathPrefix, history with
    | .root _, _ => stmt = true
    | .down _ _, history => (stmt || (history.1.1 : Bool)) = true
  emptyTranscript _ h := ⟨(), h⟩
  proverMove pathPrefix _ _ h := by
    cases pathPrefix with
    | root => exact nomatch h
    | down _ tail => cases tail
  fullTranscript pathPrefix history stmt h := by
    cases pathPrefix with
    | down _ tail =>
      cases tail
      rcases history with ⟨⟨x, _⟩, ⟨⟩⟩
      rw [validAcceptance_iff (mem_anyOutput _)]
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
  outcome _ := 𝒟[($ᵗ Bool : ProbComp Bool)].map fun b => (b, true)
  mass_le_one _ := by
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ]
    exact evalDist_apply_univ_le_one _

/-- The verifier accepts a false statement on half of the runs. -/
example (ε : ℝ≥0∞) :
    randomStatementModel.soundness trueBit.language (trueBit.const Unit).language
      (fun _ => ()) some ε ↔
      1 / 2 ≤ ε := by
  simp only [AdversaryModel.soundness, randomStatementModel, forall_const]
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, ← uniform_singleton false]
  refine Iff.of_eq (congrArg (fun event : Set Bool => 𝒟[($ᵗ Bool : ProbComp Bool)] event ≤ ε) ?_)
  ext b
  cases b <;> simp [Relation.language, trueBit]

/-- The extraction experiment keeps the sampled statement and returns the unit witness. -/
noncomputable def randomStatementExtraction :
    ExtractionInterface randomStatementModel trueBit.Witness where
  Ext := Unit
  experiment _ _ := 𝒟[($ᵗ Bool : ProbComp Bool)].map fun b => ⟨b, true, some ()⟩
  cost _ _ := 0

/-- The extractor fails precisely on the half of the runs with a false statement. -/
example (ε : ℝ≥0∞) :
    randomStatementModel.knowledgeSoundnessWith trueBit (trueBit.const Unit) (fun _ => judgement)
      randomStatementExtraction () ε ↔ 1 / 2 ≤ ε := by
  simp only [AdversaryModel.knowledgeSoundnessWith, randomStatementModel, randomStatementExtraction,
    forall_const, zero_le, true_and]
  rw [Measure.map_map ExtractionInterface.measurable_observation Measurable.of_discrete]
  simp only [Function.comp_def, ExtractionInterface.observation, eq_self, true_and]
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, ← uniform_singleton false]
  refine Iff.of_eq (congrArg (fun event : Set Bool => 𝒟[($ᵗ Bool : ProbComp Bool)] event ≤ ε) ?_)
  ext b
  cases b <;> simp [trueBit, OutputJudgement.valid, judgement]

/-- A false statement becomes true exactly when the challenge is true. -/
theorem coin_rbrSoundness :
    coinVerifier.rbrSoundness tick boolRelation.language (Relation.Family.language anyOutput) draw
      (fun _ => 1 / 2) := by
  refine ⟨coinState, ?_⟩
  intro stmt _ a next pathPrefix h history
  cases pathPrefix with
  | down _ tail => cases tail
  | root =>
    rw [sampleAt_root, ← uniform_true]
    refine measure_mono fun x hx => ?_
    obtain ⟨hstmt, hx⟩ := hx
    change ¬ stmt = true at hstmt
    change (stmt || (x : Bool)) = true at hx
    cases stmt
    · simpa using hx
    · exact absurd rfl hstmt

/-- No state function achieves an error below one half. -/
theorem coin_not_rbrSoundness (ε : ChallengeNode plainRoles coin → ℝ≥0∞)
    (hε : ε onlyChallenge < 1 / 2) :
    ¬ coinVerifier.rbrSoundness tick boolRelation.language
      (Relation.Family.language anyOutput) draw ε := by
  rintro ⟨F, hF⟩
  have hroot : ¬ F.toFun (.root coin) ⟨⟩ false := fun h => by
    obtain ⟨_, h⟩ := F.emptyTranscript false h
    exact Bool.false_ne_true h
  have hleaf : F.toFun (.down ⟨⟩ (.root _)) ⟨⟨true, rfl⟩, ⟨⟩⟩ false := by
    by_contra hc
    exact F.fullTranscript _ _ false hc ((validAcceptance_iff (mem_anyOutput _)
      _ _).2 rfl)
  have bound := hF false (fun ⟨_, h⟩ => Bool.false_ne_true h) _ _ (.root coin) rfl ⟨⟩
  erw [sampleAt_root] at bound
  refine absurd (lt_of_le_of_lt ?_ hε) (lt_irrefl _)
  refine le_trans ?_ bound
  rw [← uniform_true]
  refine measure_mono fun x hx => ?_
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact ⟨hroot, hleaf⟩

/-- The knowledge state tracks the soundness state; its leaf witness records the challenge read
from the transcript. -/
def coinKnowledge : KnowledgeStateFunction plainRoles coin Bool (fun _ _ => Unit) (fun _ => Unit)
    (fun b _ => b = true) (fun stmt tr (_ : Unit) =>
      coinVerifier.validAcceptance tick stmt tr Set.univ) where
  Witness _ {_} pathPrefix history := match pathPrefix, history with
    | .root _, _ => Unit
    | .down _ _, history => {b : Bool // b = history.1.1}
  toFun stmt {_} pathPrefix history _ := match pathPrefix, history with
    | .root _, _ => stmt = true
    | .down _ _, history => (stmt || (history.1.1 : Bool)) = true
  extractRoot _ _ := some ()
  extractStep _ {_ _} pathPrefix _ _ _ := by
    cases pathPrefix with
    | root => exact ()
    | down _ tail => cases tail
  extractLeaf _ pathPrefix history _ := by
    cases pathPrefix with
    | down _ tail =>
      cases tail
      exact ⟨history.1.1, rfl⟩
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

/-- Backwards extraction fails exactly when a false statement meets a true challenge. -/
theorem coin_rbrKnowledgeSoundness :
    Verifier.rbrKnowledgeSoundnessOfNodes coinVerifier tick
      (fun b (_ : Unit) => b = true)
      (fun _ _ (_ : Nat) (_ : Unit) => True) draw (fun _ => 1 / 2) := by
  refine ⟨coinKnowledge, ?_⟩
  intro stmt a next pathPrefix h history
  cases pathPrefix with
  | down _ tail => cases tail
  | root =>
    rw [prefixSampleAt_ofNodes, sampleAt_root, ← uniform_true]
    refine measure_mono fun x hx => ?_
    obtain ⟨_, hstmt, hx⟩ := hx
    change ¬ stmt = true at hstmt
    change (stmt || (x : Bool)) = true at hx
    cases stmt
    · simpa using hx
    · exact absurd rfl hstmt

/-- No knowledge state function achieves an error below one half. -/
theorem coin_not_rbrKnowledgeSoundness (ε : ChallengeNode plainRoles coin → ℝ≥0∞)
    (hε : ε onlyChallenge < 1 / 2) :
    ¬ Verifier.rbrKnowledgeSoundnessOfNodes coinVerifier tick
      (fun b (_ : Unit) => b = true)
      (fun _ _ (_ : Nat) (_ : Unit) => True) draw ε := by
  rintro ⟨F, hF⟩
  have hroot : ∀ w, ¬ F.toFun false (.root coin) ⟨⟩ w := by
    intro w h
    obtain ⟨_, _, hrel⟩ := F.emptyTranscript false w h
    exact Bool.false_ne_true hrel
  have hleaf := F.fullTranscript (.down ⟨⟩ (.root _)) ⟨⟨true, rfl⟩, ⟨⟩⟩ false ()
    ((validAcceptance_iff (fun _ => Set.mem_univ _) _ _).2 rfl)
  have bound := hF false _ _ (.root coin) rfl ⟨⟩
  let : MeasurableSpace (Interaction.TwoParty.Lens.Move plainRoles (.challenge Bool)) := ⊤
  change 𝒟[sampleAt plainRoles draw (.root coin) rfl] _ ≤ ε onlyChallenge at bound
  erw [sampleAt_root] at bound
  refine absurd (lt_of_le_of_lt ?_ hε) (lt_irrefl _)
  refine le_trans ?_ bound
  rw [← uniform_true]
  refine measure_mono fun x hx => ?_
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact ⟨_, hroot _, hleaf⟩

/-! ### A transcript-dependent output witness

The prover sends `payload : Nat` and the verifier accepts when it equals the statement. The
output witness is an index `Fin (payload + 1)`, whose type depends on the message. The leaf
extractor keeps that carrier as the intermediate witness; its bound together with the acceptance
equality gives `w ≤ stmt`. Unrestricted `Nat` cannot support the same identity/value extraction
contract.
-/

/-- One prover message carrying a natural number. -/
abbrev payloadMsg : Protocol := .liftBind (.message Nat) (fun _ => .pure ⟨⟩)

/-- The payload of a completed transcript. -/
def payloadOf (tr : Generic.Transcript plainRoles payloadMsg) : Nat := tr.1

/-- The output witness carrier: an index bounded by the payload. -/
abbrev BoundedIndex (tr : Generic.Transcript plainRoles payloadMsg) : Type := Fin (payloadOf tr + 1)

/-- Accepts when the payload equals the statement, and outputs the payload. -/
def payloadVerifier : Verifier counter payloadMsg Nat (fun _ => Nat) where
  decide stmt _ v := OptionT.mk
    (pure (if payloadOf v.val = stmt then some (payloadOf v.val) else none))

theorem payload_validAcceptance_iff {outputLanguage : Set Nat} (stmt : Nat)
    (tr : Generic.Transcript plainRoles payloadMsg) :
    payloadVerifier.validAcceptance tick stmt tr outputLanguage
      ↔ payloadOf tr = stmt ∧ stmt ∈ outputLanguage := by
  rcases tr with ⟨x, ⟨⟩⟩
  have key : ∀ st, (simulateQ tick (payloadVerifier.decide stmt _
      (toPlainView payloadMsg ⟨x, ⟨⟩⟩)).run).run' st =
        pure (if payloadOf ⟨x, ⟨⟩⟩ = stmt then some (payloadOf ⟨x, ⟨⟩⟩) else none) :=
    fun _ => rfl
  simp only [Verifier.validAcceptance, key, evalDist_pure]
  by_cases hx : payloadOf ⟨x, ⟨⟩⟩ = stmt <;> by_cases hl : stmt ∈ outputLanguage <;> simp [hx, hl]

/-- The root witness is the input witness; at the leaf it is the output witness `Fin (payload + 1)`
itself, so leaf extraction is the identity. -/
def payloadKnowledge : KnowledgeStateFunction plainRoles payloadMsg Nat (fun _ => BoundedIndex)
    (fun _
    => Nat) (fun stmt w => w ≤ stmt) (fun stmt tr (_ : BoundedIndex tr) =>
      payloadVerifier.validAcceptance tick stmt tr Set.univ) where
  Witness _ {_} pathPrefix history := match pathPrefix, history with
    | .root _, _ => Nat
    | .down _ _, history => Fin ((show Nat from history.1.1) + 1)
  toFun stmt {_} pathPrefix history w := match pathPrefix, history, w with
    | .root _, _, w => w ≤ stmt
    | .down _ _, history, _ => (show Nat from history.1.1) = stmt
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
theorem payload_rbrKnowledgeSoundness
    (draw : QueryImpl (challengeSpec plainRoles payloadMsg) ProbComp) :
    Verifier.rbrKnowledgeSoundnessOfNodes payloadVerifier tick
      (fun stmt (w : Nat) => w ≤ stmt)
      (fun _ tr (_ : Nat) (_ : BoundedIndex tr) => True) draw (fun _ => 0) := by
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

The prover sends `n` and outputs an index `w : Fin (n + 1)`. The game reads that output with the
identity `readWitness` into the carrier `BoundedIndex`, and the extractor receives it at its own
transcript.
-/

/-- Sends `n` and outputs the index `w`, whose type depends on the message. -/
def payloadProver (n : Nat) (w : Fin (n + 1)) :
    Generic.Prover plainRoles (unifSpec + counter) payloadMsg BoundedIndex :=
  pure ⟨sendPayload n, pure w⟩

/-- Returns the value of the transcript-indexed output witness. -/
def payloadExtractor :
    Extractor.StraightLine counter payloadMsg (fun _ : Nat => Nat) BoundedIndex :=
  fun _ _ w _ _ => pure w.val

/-- Answers every ambient query with zero; the payload protocol has no challenge. -/
def payloadHandler : QueryImpl (unifSpec + (counter + challengeSpec plainRoles payloadMsg)) Id where
  toFun
  | .inl n => pure (0 : Fin (n + 1))
  | .inr (.inl _) => (0 : Nat)
  | .inr (.inr ⟨.inl _, h⟩) => nomatch h
  | .inr (.inr ⟨.inr ⟨_, i⟩, _⟩) => i.elim

/-- On the accepting run with payload `7`, the extractor receives every prover output
`w : Fin 8` itself and returns its value. -/
theorem payload_extractionGame (w : Fin 8) :
    simulateQ payloadHandler (extractionGame payloadVerifier (fun obs _ _ => some obs.2.1)
      payloadExtractor 7 (payloadProver 7 w)) = ((⟨⟨sendPayload 7, ⟨⟩⟩, w, some 7⟩, some w.val) :
        Outcome plainRoles payloadMsg BoundedIndex (fun _ => Nat) × Option Nat) :=
  rfl

run_cmd do
  let (obs, extracted) := simulateQ payloadHandler
    (extractionGame payloadVerifier (fun obs _ _ => some obs.2.1)
      payloadExtractor 7 (payloadProver 7 5))
  unless obs.2.2 == some 7 && extracted == some 5 do
    throwError "the accepting payload run lost the dependent output witness"

/-- Reads the counter before the challenge and again after it, and outputs the second reading. -/
def countingProver : Generic.Prover plainRoles counter coin (fun _ => Nat) := do
  let _ ← liftM (counter.query ())
  pure fun _ => liftM (counter.query ())

private def countingProverWithCoins : Generic.Prover plainRoles (unifSpec + counter) coin (fun _ =>
    Nat) :=
  countingProver.simulate (QueryImpl.ofLift counter (OracleComp (unifSpec + counter)))

/-- The outcome of a run with challenge `b`. -/
def coinObs (stmt b : Bool) : Outcome plainRoles coin (fun _ => Nat) (fun _ => Nat) :=
  ⟨⟨b, ⟨⟩⟩, 1, if (stmt || b) = true then some 2 else none⟩

theorem experiment_counting (stmt : Bool) :
    coinOracle.experiment (liftComp (coinVerifier.run stmt countingProver) _) =
      (($ᵗ Bool : ProbComp Bool) >>= fun b => pure (coinObs stmt b)) := by
  rfl

/-- Every set of outcomes of the coin protocol is measurable. -/
instance : MeasurableSpace (Outcome plainRoles coin (fun _ => Nat) (fun _ => Nat)) := ⊤

/-- The outcomes of the coin protocol form a discrete measurable space. -/
instance : DiscreteMeasurableSpace (Outcome plainRoles coin (fun _ => Nat) (fun _ => Nat)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

instance : Countable (Generic.Transcript plainRoles coin) :=
  Function.Injective.countable (β := Bool) (f := fun tr => tr.1) fun
    | ⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩, rfl => rfl

/-- The classical model of the coin verifier, with fresh challenges and a shared counter. -/
noncomputable abbrev coinModel :=
  coinVerifier.classicalModel (ProverOut := fun _ => Nat) coinOracle

/-- The classical model pairs the counting prover's statement with the outcome from `coinObs`
on a uniform challenge. -/
theorem outcome_counting (stmt : Bool)
    (S : Set (Bool × Outcome plainRoles coin (fun _ => Nat) (fun _ => Nat))) :
    coinModel.outcome ⟨stmt, countingProverWithCoins⟩ S =
      𝒟[($ᵗ Bool : ProbComp Bool)] ((fun b => (stmt, coinObs stmt b)) ⁻¹' S) := by
  dsimp only [coinModel, Verifier.classicalModel, AdversaryModel.ofFamily]
  rw [(measurableEmbedding_prodMk_left stmt).map_apply, countingProverWithCoins,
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
@[instance_reducible] def coinInput : Relation Bool where
  Witness _ := Bool × Nat
  rel b w := (b || w.1) = true

instance : ∀ b, MeasurableSpace (coinInput.Witness b) := fun _ => ⊤

instance : ∀ b, DiscreteMeasurableSpace (coinInput.Witness b) :=
  fun _ => ⟨fun _ => MeasurableSpace.measurableSet_top⟩

instance : ∀ b, Countable (coinInput.Witness b) := fun _ =>
  inferInstanceAs (Countable (Bool × Nat))

/-- The payload is the claimed output and its witness. The extractor reads the same number. -/
def coinDecoder : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := fun _ => Nat)
    (WitOut := fun _ => Nat) anyOutput where
  claim _ n := some n
  witness obs _ _ := some obs.2.1
  convert _ _ n := n

/-- The prover's numeric payload is the witness at any accepted statement. -/
def coinReadWitness : Extractor.OutputReader (roles := plainRoles) (protocol := coin)
    (ProverOut := fun _ => Nat) (WitOut := fun _ => Nat) (StmtOut := fun _ => Nat) :=
  coinDecoder.reader

/-- Judge a coin outcome against `anyOutput`: the prover's output is its claimed statement,
and serves as its witness. -/
def coinJudgement :
    OutputJudgement (Outcome plainRoles coin (fun _ => Nat) (fun _ => Nat)) anyOutput :=
  coinDecoder.judgement

/-- Reads the challenge from the transcript and the sizes of both participant logs. -/
def coinLoggedExtractor :
    Extractor.StraightLine counter coin (coinInput.Witness) (fun _ => Nat) :=
  fun _ tr _ proveLog verifyLog => pure (tr.1, proveLog.length + verifyLog.length)

/-- Reads the challenge and the prover output from the transcript alone. -/
def coinTranscriptExtractor :
    Extractor.TranscriptOnly counter coin (coinInput.Witness) (fun _ => Nat) :=
  fun _ tr out => pure (tr.1, out)

theorem accepted_of_mem_support (stmt : Bool)
    (adv : Generic.Prover plainRoles (unifSpec + counter) coin (fun _ => Nat))
    {obs : Outcome plainRoles coin (fun _ => Nat) (fun _ => Nat)}
    (h : obs ∈ support (coinVerifier.runWithCoins (ambient := counter) stmt adv))
    {t : Nat} (ht : obs.2.2 = some t) : (stmt || (obs.1.1 : Bool)) = true := by
  rw [coinVerifier.runWithCoins_eq_reassocRight stmt adv (OracleSpec.SubSpec.identity counter),
    Verifier.liftWorld_self] at h
  have hv := Verifier.verdict_mem_support_run _ stmt adv (support_simulateQ_subset _ _ h)
  have hv := mem_support_of_mem_support_liftComp (unifSpec + counter)
    (coinVerifier.decide stmt _ _).run _ hv
  rw [ht] at hv
  change some t ∈ support ((liftM (counter.query ()) : OracleComp counter Nat) >>= fun n =>
    pure (if (stmt || (obs.1.1 : Bool)) = true then some n else none)) at hv
  by_contra hc
  simp [hc] at hv

/-- An extractor that returns the transcript's challenge bit never misses a witness in the
fixed-statement extraction game. -/
theorem bad_eq_zero (E : Extractor.StraightLine counter coin (coinInput.Witness) (fun _ => Nat))
    (hE : ∀ stmt tr out proveLog verifyLog, ∀ w ∈ support (E stmt tr out proveLog verifyLog).run,
      ∃ n, w = some ((tr.1 : Bool), n))
    (stmt : Bool) (adv : Generic.Prover plainRoles (unifSpec + counter) coin (fun _ => Nat)) :
    𝒟[coinOracle.experiment (extractionGame
      (ambient := counter) (ProverOut := fun _ => Nat) coinVerifier
      coinReadWitness E stmt adv (OracleSpec.SubSpec.identity counter))]
      {z | coinJudgement.valid z.1 ∧ ∀ wit ∈ z.2, ¬ coinInput.rel stmt wit} = 0 := by
  refine evalDist.apply_eq_zero_of_disjoint_support _ (Set.to_countable _).measurableSet ?_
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

/-- The logged extractor certifies classical knowledge soundness with zero error. -/
example : coinVerifier.classicalKnowledgeSoundnessWith coinOracle coinInput anyOutput coinDecoder
    coinLoggedExtractor 0 := by
  unfold Verifier.classicalKnowledgeSoundnessWith Verifier.classicalModel classicalStraightLine
  rw [AdversaryModel.knowledgeSoundnessWith_ofFamily_iff]
  intro stmt adv
  exact ⟨classicalStraightLine_marginal coinInput.Witness coinVerifier coinOracle
    coinReadWitness coinLoggedExtractor stmt adv (OracleSpec.SubSpec.identity counter),
    le_refl _,
    (bad_eq_zero coinLoggedExtractor
      (fun _ _ _ _ _ _ hw => ⟨_, OracleComp.eq_of_mem_support_pure _ hw⟩) stmt adv).le⟩

/-- The transcript-only extractor certifies the same bound without either log. -/
example : coinModel.knowledgeSoundnessWith coinInput anyOutput (fun _ => coinJudgement)
    (classicalTranscriptOnly (ambient := counter) (ProverOut := fun _ => Nat) coinInput.Witness
      coinVerifier coinOracle
      coinDecoder (OracleSpec.SubSpec.identity counter)
      (OracleSpec.SubSpec.identity_lawful counter) Function.injective_id)
    coinTranscriptExtractor 0 := by
  unfold coinModel Verifier.classicalModel classicalTranscriptOnly
  rw [AdversaryModel.knowledgeSoundnessWith_ofFamily_iff]
  intro stmt adv
  exact ⟨classicalTranscriptOnly_marginal coinInput.Witness coinVerifier coinOracle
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
      ``Interactive.AdversaryModel.knowledgeSoundnessWith, ``Interactive.classicalStraightLine,
      ``Interactive.classicalTranscriptOnly, ``Interactive.Verifier.runWithLog_fst,
      ``Interactive.OracleVerifier.classicalStraightLine, ``Interactive.rbrSoundness,
      ``Interactive.rbrKnowledgeSoundness, ``Interactive.Verifier.verdict_mem_support_run,
      ``Interactive.mem_support_extractionGame,
      ``Interactive.map_run_withLogging_addLift_fst,
      ``Interactive.OracleVerifier.runWithLog_fst,
      ``Interactive.classicalStraightLine_marginal,
      ``Interactive.classicalTranscriptOnly_marginal,
      ``Interactive.SecurityTests.coin_rbrSoundness,
      ``Interactive.SecurityTests.coin_not_rbrSoundness,
      ``Interactive.SecurityTests.coin_rbrKnowledgeSoundness,
      ``Interactive.SecurityTests.coin_not_rbrKnowledgeSoundness,
      ``Interactive.SecurityTests.payload_rbrKnowledgeSoundness,
      ``Interactive.SecurityTests.payloadKnowledge_extract,
      ``Interactive.SecurityTests.payload_extractionGame,
      ``Interactive.SecurityTests.bad_eq_zero] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
