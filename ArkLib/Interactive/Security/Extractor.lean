/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.QueriesByMove
public import ArkLib.Interactive.Security.Model
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-!
# Extractors

Knowledge soundness requires an extractor that can obtain an input witness from an accepting
run. A straight-line extractor sees the run once. A rewinding extractor may rerun the prover
with fresh challenges.

The game of a plain verifier uses a leading uniform coin slot, followed by the world and challenge
slots. Provers and extractors can query the first two slots. A verifier reaches the world through
its declared oracle embedding. The interaction logs omit coins. The run of an oracle verifier has
only the coin and challenge slots, and its decision log records the reads of input and message
oracles.

## Extraction interfaces and experiments

* **`ExtractionInterface`** defines extraction for an adaptive adversary model. Knowledge soundness
  chooses one extractor from `Ext` before quantifying over adversaries. For each adversary,
  `experiment` gives the joint distribution of its chosen statement, the run's outcome, and the
  extractor's optional witness for that statement. The field `cost` is the cost of running an
  extractor against an adversary; the interface decides what it counts.
* **`ExtractionInterface.ofFamily`** takes a fixed-statement experiment and tags its results
  with the adversary's statement.
* **`Extractor.StraightLine`** reads the input statement, the transcript and the decoded output
  witness. It also reads both participants' world query logs. The extractor can draw private
  coins, query the world and return failure (`none`).
* **`Extractor.TranscriptOnly`** is the same without the two logs.
* **`extractionGame`** runs the verifier with logging (`Verifier.runWithLog`). After acceptance
  it decodes the prover's witness and passes it to the extractor when decoding succeeds.
* **`Verifier.runWithProverLogSegments`** splits the prover log at each send. The partial
  transcript before the send identifies the message. The final segment includes any queries
  made while computing the prover's output. Concatenating the segments recovers the joint
  result of `Verifier.runWithLog`.
* **`nonAdaptiveStraightLine`** and **`nonAdaptiveTranscriptOnly`** use `ofFamily` with cost `0`.
  `nonAdaptiveStraightLine_marginal_tagged` shows that the extraction experiment preserves the
  model's joint distribution because the extractor runs after the statement and outcome are fixed.

For an oracle verifier, straight-line extraction (`Extractor.OracleStraightLine`) receives the
full transcript including oracle messages. The oracle verifier queries only its input and message
oracles, so the extractor gets no query log. `OracleVerifier.runWithLog` logs the decision's
queries to those oracles.
-/
@[expose] public section

universe uA w

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec MeasureTheory
open scoped ENNReal

/-- An extraction experiment for an adaptive adversary model `M`. The experiment records the
adversary's statement, the run's outcome, and the optional witness for that statement. Like the
model's outcome, it is a measure for the discrete measurable space `⊤` on the whole triple, so
every set of triples is an event. -/
structure ExtractionInterface {StmtIn Outcome : Type}
    (M : AdversaryModel.{w} StmtIn Outcome) (WitIn : Type) where
  /-- The type of extractors from which knowledge soundness chooses before the adversary. -/
  Ext : Type w
  /-- The joint distribution of the chosen statement, the outcome, and the extraction result. -/
  experiment : Ext → M.Adv → Measure[⊤] (StmtIn × Outcome × Option WitIn)
  /-- The cost of running an extractor against an adversary. What the cost counts depends on the
  interface: for example, the expected number of times the extractor reruns the adversary, the
  expected number of oracle queries the extractor makes, or the expected number of instructions
  its program executes. `AdversaryModel.knowledgeSoundnessWithExtractor` bounds this cost by a
  budget.

  Nothing in the structure relates `cost` to `experiment`. A bound on `cost` therefore constrains
  the extractor only when the interface defines `cost` from the extractor's program, for example
  through a cost model on its oracle queries. -/
  cost : Ext → M.Adv → ℝ≥0∞

namespace ExtractionInterface

/-- Project the chosen statement and the run's outcome from an extraction result. -/
def observation {StmtIn Outcome WitIn : Type} :
    StmtIn × Outcome × Option WitIn → StmtIn × Outcome :=
  fun z => (z.1, z.2.1)

/-- The projection that discards the extracted witness is measurable. -/
theorem measurable_observation {StmtIn Outcome WitIn : Type} [MeasurableSpace StmtIn]
    [MeasurableSpace Outcome] [MeasurableSpace WitIn] :
    Measurable (observation (StmtIn := StmtIn) (Outcome := Outcome) (WitIn := WitIn)) :=
  measurable_fst.prodMk (measurable_fst.comp measurable_snd)

/-- Turn a family of fixed-statement experiments into an extraction interface by tagging each
result with its statement. The same extractor type serves every statement. -/
noncomputable def ofFamily {StmtIn Outcome WitIn : Type}
    {Adv : StmtIn → Type w} {outcome : (stmt : StmtIn) → Adv stmt → Measure[⊤] Outcome}
    {mass_le_one : ∀ stmt adv, outcome stmt adv Set.univ ≤ 1}
    (Ext : Type w)
    (experiment : Ext → (stmt : StmtIn) → Adv stmt → Measure[⊤] (Outcome × Option WitIn))
    (cost : Ext → (stmt : StmtIn) → Adv stmt → ℝ≥0∞) :
    ExtractionInterface (AdversaryModel.ofFamily Adv outcome mass_le_one) WitIn where
  Ext := Ext
  experiment E adv := @Measure.map _ _ ⊤ ⊤ (Prod.mk adv.1) (experiment E adv.1 adv.2)
  cost E adv := cost E adv.1 adv.2

/-- A tagged experiment gives a set of triples the mass its fixed-statement experiment gives the
results paired with its statement. -/
theorem ofFamily_experiment_apply {StmtIn Outcome WitIn : Type}
    {Adv : StmtIn → Type w} {outcome : (stmt : StmtIn) → Adv stmt → Measure[⊤] Outcome}
    {mass_le_one : ∀ stmt adv, outcome stmt adv Set.univ ≤ 1}
    {Ext : Type w}
    {experiment : Ext → (stmt : StmtIn) → Adv stmt → Measure[⊤] (Outcome × Option WitIn)}
    {cost : Ext → (stmt : StmtIn) → Adv stmt → ℝ≥0∞}
    (E : Ext) (stmt : StmtIn) (adv : Adv stmt) (s : Set (StmtIn × Outcome × Option WitIn)) :
    (ofFamily (mass_le_one := mass_le_one) Ext experiment cost).experiment E ⟨stmt, adv⟩ s =
      experiment E stmt adv (Prod.mk stmt ⁻¹' s) := by
  let : MeasurableSpace (Outcome × Option WitIn) := ⊤
  let : MeasurableSpace (StmtIn × Outcome × Option WitIn) := ⊤
  exact Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top

/-- For a tagged adversary, the joint marginal agrees with the model exactly when the
fixed-statement marginal agrees with the original outcome distribution. Both sides compare every
set of results. -/
theorem ofFamily_marginal_iff {StmtIn Outcome WitIn : Type}
    {Adv : StmtIn → Type w} {outcome : (stmt : StmtIn) → Adv stmt → Measure[⊤] Outcome}
    {mass_le_one : ∀ stmt adv, outcome stmt adv Set.univ ≤ 1}
    {Ext : Type w}
    {experiment : Ext → (stmt : StmtIn) → Adv stmt → Measure[⊤] (Outcome × Option WitIn)}
    {cost : Ext → (stmt : StmtIn) → Adv stmt → ℝ≥0∞}
    (E : Ext) (stmt : StmtIn) (adv : Adv stmt) :
    @Measure.map _ _ ⊤ ⊤ observation
        ((ofFamily (mass_le_one := mass_le_one) Ext experiment cost).experiment E ⟨stmt, adv⟩) =
      (AdversaryModel.ofFamily Adv outcome mass_le_one).outcome ⟨stmt, adv⟩ ↔
      @Measure.map _ _ ⊤ ⊤ Prod.fst (experiment E stmt adv) = outcome stmt adv := by
  let : MeasurableSpace Outcome := ⊤
  let : MeasurableSpace (Outcome × Option WitIn) := ⊤
  let : MeasurableSpace (StmtIn × Outcome) := ⊤
  let : MeasurableSpace (StmtIn × Outcome × Option WitIn) := ⊤
  change ((experiment E stmt adv).map (Prod.mk stmt)).map observation =
    (outcome stmt adv).map (Prod.mk stmt) ↔ _
  rw [Measure.map_map measurable_from_top measurable_from_top]
  change (experiment E stmt adv).map (Prod.mk stmt ∘ Prod.fst) =
    (outcome stmt adv).map (Prod.mk stmt) ↔ _
  rw [← Measure.map_map measurable_from_top measurable_from_top]
  have embedding : MeasurableEmbedding (Prod.mk stmt : Outcome → StmtIn × Outcome) :=
    ⟨Prod.mk_right_injective stmt, measurable_from_top,
      fun _ _ => MeasurableSpace.measurableSet_top⟩
  exact embedding.map_injective.eq_iff

end ExtractionInterface

/-- Mapping the result of a computation preserves its query log. -/
theorem _root_.OracleComp.withQueryLog_map {κ A B : Type} {spec : OracleSpec κ} (f : A → B)
    (p : OracleComp spec A) :
    (f <$> p).withQueryLog = (fun z => (f z.1, z.2)) <$> p.withQueryLog := by
  rw [map_eq_pure_bind, withQueryLog_bind]
  simp only [withQueryLog_pure, LawfulMonad.pure_bind, Prod.map, id_eq, List.append_nil,
    map_eq_pure_bind]

/-- Log only the middle (world) slot of a program with leading coins and trailing challenges. -/
def _root_.OracleComp.withWorldQueryLog {ι κ α : Type}
    {ambient : OracleSpec ι} {chal : OracleSpec κ}
    (program : OracleComp (unifSpec + (ambient + chal)) α) :
    OracleComp (unifSpec + (ambient + chal)) (α × QueryLog ambient) :=
  (fun z => (z.1, z.2.publicQueries.fst)) <$> program.withQueryLog

/-- The world log is the world component of the coin-free projection of the full query log. -/
theorem _root_.OracleComp.withWorldQueryLog_eq {ι κ α : Type}
    {ambient : OracleSpec ι} {chal : OracleSpec κ}
    (program : OracleComp (unifSpec + (ambient + chal)) α) :
    program.withWorldQueryLog = (fun z => (z.1, z.2.publicQueries.fst)) <$> program.withQueryLog :=
  rfl

/-- Adding a world log preserves the budget on the selected public queries.
The predicate does not charge private coin queries. -/
theorem _root_.OracleComp.isQueryBoundP_withWorldQueryLog_iff {ι κ α : Type}
    {ambient : OracleSpec ι} {chal : OracleSpec κ}
    (program : OracleComp (unifSpec + (ambient + chal)) α)
    (counts : ι ⊕ κ → Prop) [DecidablePred counts] (budget : ℕ) :
    IsQueryBoundP program.withWorldQueryLog (publicQuerySelector counts) budget ↔
      IsQueryBoundP program (publicQuerySelector counts) budget := by
  rw [withWorldQueryLog_eq, isQueryBoundP_map_iff, isQueryBoundP_withQueryLog_iff]

/-- Dropping the world log recovers the original program. -/
theorem _root_.OracleComp.fst_map_withWorldQueryLog {ι κ α : Type}
    {ambient : OracleSpec ι} {chal : OracleSpec κ}
    (program : OracleComp (unifSpec + (ambient + chal)) α) :
    Prod.fst <$> program.withWorldQueryLog = program := by
  simp only [withWorldQueryLog, Functor.map_map, withQueryLog]
  change Prod.fst <$> (simulateQ (QueryImpl.id' _).withLogging program).run = program
  rw [QueryImpl.fst_map_run_withLogging, simulateQ_id']

/-- Run a prover with private coins, recording the prover's and verifier's world queries
in separate logs. -/
def Verifier.runWithLog {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec}
    {StmtOut : Type}
    {ProverOut : Transcript protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut) (stmt : StmtIn) (prover : ProverStrategy
      (unifSpec + ambient) protocol ProverOut) :
    OracleComp (unifSpec + (ambient + challengeSpec plainRoles protocol))
      (Outcome plainRoles protocol ProverOut StmtOut × QueryLog ambient × QueryLog ambient) := do
  let ⟨⟨tr, out, _⟩, proveLog⟩ ← OracleComp.withWorldQueryLog
    (Interaction.TwoParty.Lens.run protocol
      (prover.simulate QueryImpl.proverWithCoins)
      (sampler plainRoles protocol QueryImpl.challengeWithCoins))
  let ⟨verdict, verifyLog⟩ ←
    (simulateQ QueryImpl.verifierWithCoins.withLogging
      (V.verify stmt tr).run).run
  pure (⟨tr, out, verdict⟩, proveLog, verifyLog)

/-- The interaction log is the world component of the coin-free query log. The verifier logs
the world queries made by its decision. -/
theorem Verifier.runWithLog_eq {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol :
    ProtocolSpec}
    {StmtOut : Type} {ProverOut : Transcript protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut) (stmt : StmtIn) (prover : ProverStrategy
      (unifSpec + ambient) protocol ProverOut) :
    V.runWithLog stmt prover = (do
      let ⟨⟨tr, out, _⟩, queries⟩ ← (Interaction.TwoParty.Lens.run protocol
        (prover.simulate QueryImpl.proverWithCoins)
        (sampler plainRoles protocol QueryImpl.challengeWithCoins)).withQueryLog
      let ⟨verdict, verifyLog⟩ ← (simulateQ QueryImpl.verifierWithCoins.withLogging
        (V.verify stmt tr).run).run
      pure (⟨tr, out, verdict⟩, queries.publicQueries.fst, verifyLog)) := by
  simp only [runWithLog, OracleComp.withWorldQueryLog_eq, bind_map_left]

section ProverLog

variable {ι κ : Type} {ambient : OracleSpec ι} {chal : OracleSpec κ}

local notation "Full" => unifSpec + (ambient + chal)

/-- Forward each query and append just its world entries to the state. Projecting a singleton
log drops private coins and challenge draws without losing repeated world queries. -/
def worldLogImpl : QueryImpl Full (StateT (QueryLog ambient) (OracleComp Full)) :=
  ⟨fun query log => do
    let answer ← liftM (OracleSpec.query (spec := Full) query)
    let entry : QueryLog Full := [⟨query, answer⟩]
    pure (answer, log ++ entry.publicQueries.fst)⟩

/-- A run starting with `initial` adds exactly the world segment of the current computation.
This lets an extractor resume at a move boundary without replaying earlier queries. -/
theorem run_worldLogImpl {α : Type} (program : OracleComp Full α) (initial : QueryLog ambient) :
    (simulateQ worldLogImpl program).run initial =
      (fun result => (result.1, initial ++ result.2)) <$> program.withWorldQueryLog := by
  unfold OracleComp.withWorldQueryLog
  induction program using OracleComp.inductionOn generalizing initial with
  | pure value =>
    simp [QueryLog.publicQueries, QueryLog.snd, QueryLog.fst]
  | query_bind query next ih =>
    rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, withQueryLog_bind,
      withQueryLog_query]
    have stepEq : (worldLogImpl (ambient := ambient) (chal := chal) query).run initial =
        (do
          let answer ← liftM (OracleSpec.query (spec := Full) query)
          let entry : QueryLog Full := [⟨query, answer⟩]
          pure (answer, initial ++ entry.publicQueries.fst)) := rfl
    simp only [stepEq, bind_assoc, _root_.map_bind, LawfulMonad.pure_bind]
    refine bind_congr fun answer => ?_
    rw [ih]
    simp only [Functor.map_map, Prod.map, id_eq, QueryLog.publicQueries,
      QueryLog.snd_append, QueryLog.fst_append, List.append_assoc]

/-- A resumed run can only extend the previous log. In particular, the log at any earlier
move is a prefix of the log after the rest of the interaction. -/
theorem prefix_of_mem_support_worldLogImpl {α : Type} (program : OracleComp Full α)
    (initial : QueryLog ambient) {result : α × QueryLog ambient}
    (h : result ∈ support ((simulateQ worldLogImpl program).run initial)) :
    initial <+: result.2 := by
  rw [run_worldLogImpl, _root_.support_map] at h
  obtain ⟨record, _, rfl⟩ := h
  exact ⟨record.2, rfl⟩

/-- The prover can draw private coins and query the world. Route those queries into the full
interaction while recording only the world answers in its state. -/
def proverLogImpl : QueryImpl (unifSpec + ambient)
    (StateT (QueryLog ambient) (OracleComp Full)) :=
  ⟨fun query => simulateQ worldLogImpl (QueryImpl.proverWithCoins query)⟩

private theorem lift_samplerNode {m : Type → Type} [Monad m] [LawfulMonad m]
    {X σ : Type} {A : X → Type} (role : Interaction.TwoParty.Role)
    (draw : role = .receiver → m X) (next : ∀ x, A x) :
    (liftM (samplerNode role draw next) : StateT σ m _) =
      samplerNode role (fun h => liftM (draw h)) next := by
  cases role <;> simp only [samplerNode, _root_.liftM_pure, _root_.liftM_map]

private theorem liftCounterpart_sampler {m : Type → Type} [Monad m] [LawfulMonad m] (σ : Type) :
    (protocol : ProtocolSpec) →
    (draw : (c : ChallengeNode plainRoles protocol) → m (challengeSpec plainRoles protocol c)) →
    Generic.ProverStrategy.liftCounterpart σ (sampler plainRoles protocol draw) =
      sampler plainRoles protocol (fun c => liftM (draw c))
  | .pure ⟨⟩, _ => by
    change (liftM (pure () : m Unit) : StateT σ m Unit) = pure ()
    rw [_root_.liftM_pure]
  | .liftBind a rest, draw => by
    rw [Generic.ProverStrategy.liftCounterpart, sampler_node, sampler_node,
      _root_.liftM_map, lift_samplerNode]
    simp only [samplerNode_map, liftCounterpart_sampler σ]
    rfl

variable {protocol : ProtocolSpec} {ProverOut : Transcript protocol → Type}
  (prover : ProverStrategy (unifSpec + ambient) protocol ProverOut)

/-- The state returned by the simulated prover is the initial log followed by all prover world
queries, including the final output step. Neither the sampler nor private coins add entries. -/
theorem run_simulateWithState_proverLog (initial : QueryLog ambient) :
    Interaction.TwoParty.Lens.run protocol (prover.simulateWithState proverLogImpl initial)
      (sampler plainRoles protocol QueryImpl.challengeWithCoins) =
      (fun result => ⟨result.1.1, (result.1.2.1, initial ++ result.2), result.1.2.2⟩) <$>
        (Interaction.TwoParty.Lens.run protocol (prover.simulate QueryImpl.proverWithCoins)
          (sampler plainRoles protocol QueryImpl.challengeWithCoins)).withWorldQueryLog := by
  have hchal (c : ChallengeNode plainRoles protocol) :
      simulateQ (worldLogImpl (ambient := ambient) (chal := challengeSpec plainRoles protocol))
        (QueryImpl.challengeWithCoins c) =
        liftM (QueryImpl.challengeWithCoins (ambient := ambient)
          (chal := challengeSpec plainRoles protocol) c) := by
    erw [simulateQ_spec_query]
    apply StateT.ext
    intro log
    let draw := QueryImpl.challengeWithCoins (ambient := ambient)
      (chal := challengeSpec plainRoles protocol) c
    change (draw >>= fun value => pure (value, log ++ [])) =
      (draw >>= fun value => pure (value, log))
    rw [List.append_nil]
  rw [Generic.ProverStrategy.run_simulateWithState, liftCounterpart_sampler]
  have hrun := run_worldLogImpl
    (Interaction.TwoParty.Lens.run protocol (prover.simulate QueryImpl.proverWithCoins)
      (sampler plainRoles protocol QueryImpl.challengeWithCoins)) initial
  rw [simulateQ_run_simulate_sampler] at hrun
  simp only [hchal] at hrun
  unfold proverLogImpl
  rw [hrun, Functor.map_map]

/-- In `runWithLog` the prover log is exactly the final state of the simulation from `[]`.
The equation preserves the full outcome and the separate verifier log, so extraction can
use this state without changing its joint distribution with the transcript. -/
theorem Verifier.runWithLog_proverLog_eq {StmtIn StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut) (stmt : StmtIn) :
    V.runWithLog stmt prover = (do
      let ⟨tr, (out, proveLog), _⟩ ← Interaction.TwoParty.Lens.run protocol
        (prover.simulateWithState proverLogImpl [])
        (sampler plainRoles protocol QueryImpl.challengeWithCoins)
      let ⟨verdict, verifyLog⟩ ←
        (simulateQ QueryImpl.verifierWithCoins.withLogging (V.verify stmt tr).run).run
      pure (⟨tr, out, verdict⟩, proveLog, verifyLog)) := by
  rw [run_simulateWithState_proverLog, bind_map_left]
  rfl

end ProverLog

section Segments

variable {ι κ : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}

/-- The world queries between successive prover messages of a single interaction.
Even a message that required no queries has an entry, so the message index determines the cut. -/
structure ProverLogSegments (ambient : OracleSpec ι) (protocol : ProtocolSpec) where
  /-- Each send records the preceding moves and the queries since the previous send, or
  since the start of play for the first send. -/
  messages : List (PartialTranscript plainRoles protocol × QueryLog ambient)
  /-- Queries after the last send, including the leaf action. This is the entire log when
  there are no sends. -/
  finalQueries : QueryLog ambient

namespace ProverLogSegments

/-- Reassemble the prover's world log in execution order, including the final segment. -/
def concat (segments : ProverLogSegments ambient protocol) : QueryLog ambient :=
  segments.messages.flatMap Prod.snd ++ segments.finalQueries

/-- The world log available to an online extractor when the prover sends message `index`. -/
def cumulative (segments : ProverLogSegments ambient protocol)
    (index : Fin segments.messages.length) : QueryLog ambient :=
  (segments.messages.take (index.val + 1)).flatMap Prod.snd

/-- At each send the extractor has a prefix of the reassembled log. Later messages and
the final segment supply exactly the remaining queries. -/
theorem cumulative_prefix (segments : ProverLogSegments ambient protocol)
    (index : Fin segments.messages.length) :
    segments.cumulative index <+: segments.concat := by
  refine ⟨(segments.messages.drop (index.val + 1)).flatMap Prod.snd ++ segments.finalQueries, ?_⟩
  unfold cumulative concat
  rw [← List.append_assoc, ← List.flatMap_append, List.take_append_drop]

/-- A participant action's full log. A partial transcript marks a prover send and identifies
the moves before it. All other actions have marker `none`. -/
abbrev Entry (spec : OracleSpec ι) (root : ProtocolSpec) :=
  Option (PartialTranscript plainRoles root) × QueryLog spec

/-- Log an action and mark the end of a segment exactly when the prover sends a message.
The embedding puts the marker in the coordinates of the original protocol. -/
def logAction {spec : OracleSpec ι} {root current : ProtocolSpec} {A : Type}
    (embed : PartialTranscript plainRoles current → PartialTranscript plainRoles root)
    (agent : Participant) (program : OracleComp spec A) :
    WriterT (List (Entry spec root)) (OracleComp spec) A :=
  let before := embed .empty
  let marker := match agent, current with
    | .focal, .liftBind (.message _) _ => some before
    | _, _ => none
  WriterT.mk ((fun result => (result.1, [(marker, result.2)])) <$> program.withQueryLog)

/-- Extend the transcript embedding by the move just played so later send markers retain
the entire history, including challenges. -/
def descend {root : ProtocolSpec} (position : PlainPos)
    (next : PlainPoly.B position → ProtocolSpec) (move : Move plainRoles position)
    (embed : PartialTranscript plainRoles (.liftBind position next) →
      PartialTranscript plainRoles root) :
    PartialTranscript plainRoles (next (plainRoles.toFunB position move)) →
      PartialTranscript plainRoles root :=
  fun tail => embed (.cons move tail)

/-- Instrument both participants in a plain protocol. Recording every action retains queries
made while receiving a challenge or computing an output at the leaf. -/
def runPlainMoves {ι : Type} {spec : OracleSpec ι} (protocol : ProtocolSpec)
    {OutP OutC : Transcript protocol → Type}
    (prover : Focal plainRoles (OracleComp spec) protocol OutP)
    (counterpart : Counterpart plainRoles (OracleComp spec) protocol OutC) :
    OracleComp spec (((tr : Transcript protocol) × OutP tr × OutC tr) ×
      List (Entry spec protocol)) :=
  (Interaction.TwoParty.Lens.run protocol
    (MoveInstrumentation.mapMovesWith
      (C := fun t => PartialTranscript plainRoles t → PartialTranscript plainRoles protocol)
      (@logAction ι spec protocol) (@descend protocol) id .focal prover)
    (MoveInstrumentation.mapMovesWith
      (C := fun t => PartialTranscript plainRoles t → PartialTranscript plainRoles protocol)
      (@logAction ι spec protocol) (@descend protocol) id .counterpart counterpart)).run

/-- Erasing the send markers and joining all action logs recovers the ordinary logged run
before projecting away private coins and challenge draws. -/
theorem runPlainMoves_log {ι : Type} {spec : OracleSpec ι} (protocol : ProtocolSpec)
    {OutP OutC : Transcript protocol → Type}
    (prover : Focal plainRoles (OracleComp spec) protocol OutP)
    (counterpart : Counterpart plainRoles (OracleComp spec) protocol OutC) :
    (fun result => (result.1, result.2.flatMap Prod.snd)) <$>
      runPlainMoves protocol prover counterpart =
      (Interaction.TwoParty.Lens.run protocol prover counterpart).withQueryLog := by
  have comm {t A} (env : PartialTranscript plainRoles t → PartialTranscript plainRoles protocol)
      agent (program : OracleComp spec A) :
      (MoveInstrumentation.writerMap (fun entry : Entry spec protocol => entry.2))
        (logAction env agent program) = simulateQ spec.loggingOracle program := by
    apply WriterT.ext
    simp only [MoveInstrumentation.writerMap, logAction, WriterT.run_mk, Functor.map_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change (fun a => (a.1, a.2)) <$> program.withQueryLog = program.withQueryLog
    exact LawfulFunctor.id_map _
  have natural := MoveInstrumentation.run_mapMovesWith
    (MoveInstrumentation.writerMap (fun entry : Entry spec protocol => entry.2))
    (simulateQ' spec.loggingOracle) (@logAction ι spec protocol)
    (@descend protocol)
    (fun env agent program => comm env agent program) protocol id prover counterpart
  exact congrArg WriterT.run natural

variable {chal : OracleSpec κ}

/-- Project action logs to world queries and close a segment at each marked send. The second
argument holds the queries already accumulated since the previous send. -/
def splitAtSends :
    List (Entry (unifSpec + (ambient + chal)) protocol) → QueryLog ambient →
      ProverLogSegments ambient protocol
  | [], pending => ⟨[], pending⟩
  | (none, queries) :: rest, pending =>
    splitAtSends rest (pending ++ queries.publicQueries.fst)
  | (some before, queries) :: rest, pending =>
    let tail := splitAtSends rest []
    ⟨(before, pending ++ queries.publicQueries.fst) :: tail.messages, tail.finalQueries⟩

/-- Splitting retains every world query once, after any pending queries from earlier actions. -/
theorem concat_splitAtSends
    (entries : List (Entry (unifSpec + (ambient + chal)) protocol)) (pending : QueryLog ambient) :
    (splitAtSends entries pending).concat =
      pending ++ (QueryLog.publicQueries (privateSpec := unifSpec) (publicSpec := ambient + chal)
        (entries.flatMap Prod.snd)).fst := by
  induction entries generalizing pending with
  | nil => exact (List.append_nil pending).symm
  | cons entry rest ih =>
    obtain ⟨marker, queries⟩ := entry
    cases marker
    · simp only [splitAtSends, ih, List.flatMap_cons, QueryLog.publicQueries,
        QueryLog.snd_append, QueryLog.fst_append, List.append_assoc]
    · have tail := ih []
      simp only [concat, List.nil_append, QueryLog.publicQueries] at tail
      simp only [splitAtSends, concat, List.flatMap_cons, QueryLog.publicQueries,
        QueryLog.snd_append, QueryLog.fst_append, List.append_assoc, tail]

end ProverLogSegments

open ProverLogSegments

variable {StmtIn StmtOut : Type} {ProverOut : Transcript protocol → Type}

/-- Run a plain verifier with a cut in the world log at each prover message. Actions while
receiving challenges contribute to the next segment. The decision has its own log. -/
def Verifier.runWithProverLogSegments
    (V : Verifier ambient protocol StmtIn StmtOut) (stmt : StmtIn)
    (prover : ProverStrategy (unifSpec + ambient) protocol ProverOut) :
    OracleComp (unifSpec + (ambient + challengeSpec plainRoles protocol))
      (Outcome plainRoles protocol ProverOut StmtOut × ProverLogSegments ambient protocol ×
        QueryLog ambient) := do
  let ⟨⟨tr, out, _⟩, entries⟩ ← ProverLogSegments.runPlainMoves protocol
    (prover.simulate QueryImpl.proverWithCoins)
    (sampler plainRoles protocol QueryImpl.challengeWithCoins)
  let ⟨verdict, verifyLog⟩ ←
    (simulateQ QueryImpl.verifierWithCoins.withLogging (V.verify stmt tr).run).run
  pure (⟨tr, out, verdict⟩, splitAtSends entries [], verifyLog)

variable (V : Verifier ambient protocol StmtIn StmtOut) (stmt : StmtIn)
  (prover : ProverStrategy (unifSpec + ambient) protocol ProverOut)

/-- Concatenating the message segments and the remainder gives the ordinary logged run,
preserving the outcome and the verifier's queries jointly with the prover's log. -/
theorem Verifier.runWithProverLogSegments_concat :
    (fun result => (result.1, result.2.1.concat, result.2.2)) <$>
      V.runWithProverLogSegments stmt prover = V.runWithLog stmt prover := by
  rw [V.runWithLog_eq, ← ProverLogSegments.runPlainMoves_log]
  simp only [runWithProverLogSegments, _root_.map_bind, bind_map_left,
    LawfulApplicative.map_pure, concat_splitAtSends, List.nil_append]

/-- All cuts in a supported run give prefixes of the prover log of one and the same
`runWithLog` outcome. In particular the choice of message does not change the witness run. -/
theorem Verifier.runWithProverLogSegments_prefix
    {obs : Outcome plainRoles protocol ProverOut StmtOut}
    {segments : ProverLogSegments ambient protocol} {verifyLog : QueryLog ambient}
    (h : (obs, segments, verifyLog) ∈ support (V.runWithProverLogSegments stmt prover)) :
    (obs, segments.concat, verifyLog) ∈ support (V.runWithLog stmt prover) ∧
      ∀ index, segments.cumulative index <+: segments.concat := by
  rw [← V.runWithProverLogSegments_concat, _root_.support_map]
  exact ⟨⟨_, h, rfl⟩, segments.cumulative_prefix⟩

end Segments

private theorem bind_logged {ι α β : Type} {spec : OracleSpec ι}
    {m : Type → Type} [Monad m] [LawfulMonad m] (impl : QueryImpl spec m)
    (program : OracleComp spec α) (next : α → m β) :
    ((simulateQ impl.withLogging program).run >>= fun z => next z.1) =
      simulateQ impl program >>= next := by
  rw [← bind_map_left Prod.fst, QueryImpl.fst_map_run_withLogging]

/-- Dropping the logs from `runWithLog` gives `Verifier.runWithCoins`. -/
theorem Verifier.runWithLog_fst {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol :
    ProtocolSpec}
    {StmtOut : Type}
    {ProverOut : Transcript protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut) (stmt : StmtIn) (prover : ProverStrategy
      (unifSpec + ambient) protocol ProverOut) :
    Prod.fst <$> V.runWithLog stmt prover = V.runWithCoins stmt prover := by
  simp only [runWithLog, runWithCoins, liftWorld_self, _root_.map_bind,
    LawfulApplicative.map_pure]
  conv_lhs =>
    arg 2
    intro a
    rw [bind_logged _ _ (fun verdict =>
      pure (⟨a.1.1, a.1.2.1, verdict⟩ : Outcome plainRoles protocol ProverOut StmtOut))]
  conv_rhs =>
    arg 1
    apply (OracleComp.fst_map_withWorldQueryLog _).symm
  rw [bind_map_left]

namespace Extractor

/-- A straight-line extractor. It receives the input statement, the transcript, the decoded
output witness of type `DecodedWit`, the prover's query log and the verifier's query log. It can
draw private coins, query the world and return failure. It receives only the data from the
completed run. -/
abbrev StraightLine {ι : Type} (ambient : OracleSpec ι) (protocol : ProtocolSpec)
    (StmtIn WitIn DecodedWit : Type) :=
  StmtIn → Transcript protocol → DecodedWit → QueryLog ambient → QueryLog ambient →
    OptionT (OracleComp (unifSpec + ambient)) WitIn

/-- A straight-line extractor that does not see the query logs: it receives the input
statement, the transcript and the decoded output witness of type `DecodedWit`. -/
abbrev TranscriptOnly {ι : Type} (ambient : OracleSpec ι) (protocol : ProtocolSpec)
    (StmtIn WitIn DecodedWit : Type) :=
  StmtIn → Transcript protocol → DecodedWit → OptionT (OracleComp (unifSpec + ambient)) WitIn

/-- A transcript-only extractor as a straight-line extractor that ignores the logs. -/
def TranscriptOnly.withLogs {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol :
    ProtocolSpec}
    {WitIn DecodedWit : Type}
    (E : TranscriptOnly ambient protocol StmtIn WitIn DecodedWit) :
    StraightLine ambient protocol StmtIn WitIn DecodedWit := fun stmt tr out _ _ => E stmt tr out

end Extractor

/-- An output witness reader takes the outcome, the accepted statement and its acceptance proof.
It returns an optional decoded output witness of type `DecodedWit`. -/
abbrev Extractor.OutputReader {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly}
    {protocol : FreeM P PUnit} {ProverOut : Generic.Transcript roles protocol → Type}
    {StmtOut DecodedWit : Type} :=
  ∀ (obs : Outcome roles protocol ProverOut StmtOut) t, obs.2.2 = some t → Option DecodedWit

/-- Read the witness in the second component of the prover's output. -/
def Extractor.OutputReader.ofPair {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly}
    {protocol : FreeM P PUnit} {Claim : Generic.Transcript roles protocol → Type}
    {StmtOut DecodedWit : Type} :
    OutputReader (ProverOut := fun tr => Claim tr × DecodedWit) (StmtOut := StmtOut)
      (DecodedWit := DecodedWit) :=
  fun obs _ _ => some obs.2.1.2

/-- An output decoder reads two things from a run. `claim` reads the prover's optional claimed
output statement; only completeness (`OutputJudgement.honest`) uses it. `witness` reads an
optional output witness of type `DecodedWit` for the statement the verifier accepts. Extractors
and output relations both take the decoded witness as it is. -/
structure Extractor.OutputDecoder {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly}
    {protocol : FreeM P PUnit} {ProverOut : Generic.Transcript roles protocol → Type}
    (StmtOut DecodedWit : Type) where
  /-- Read the prover's claimed output statement, if present. -/
  claim : ∀ tr, ProverOut tr → Option StmtOut
  /-- Decode the prover's witness for the statement accepted by the verifier. -/
  witness : ∀ (obs : Outcome roles protocol ProverOut StmtOut) t, obs.2.2 = some t →
    Option DecodedWit

/-- The decoder for a protocol whose output witness carries no data. It reads no claim and
decodes the witness `()` from every accepted run. -/
def Extractor.OutputDecoder.unit {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly}
    {protocol : FreeM P PUnit} {ProverOut : Generic.Transcript roles protocol → Type}
    {StmtOut : Type} :
    OutputDecoder (roles := roles) (protocol := protocol) (ProverOut := ProverOut) StmtOut
      Unit where
  claim _ _ := none
  witness _ _ _ := some ()

/-- Build an outcome judgement from the verifier verdict and the decoder's claim and witness
readers. -/
def Extractor.OutputDecoder.judgement {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly}
    {protocol : FreeM P PUnit} {ProverOut : Generic.Transcript roles protocol → Type}
    {StmtOut DecodedWit : Type}
    (D : OutputDecoder (roles := roles) (ProverOut := ProverOut) StmtOut DecodedWit) :
    OutputJudgement (Outcome roles protocol ProverOut StmtOut) StmtOut DecodedWit :=
  OutputJudgement.ofOutcome D.claim D.witness

/-- For the universal output relation, the unit decoder judges an outcome valid exactly when
the verifier accepts. -/
theorem Extractor.OutputDecoder.unit_judgement_valid_univ_iff {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly} {protocol : FreeM P PUnit}
    {ProverOut : Generic.Transcript roles protocol → Type} {StmtOut : Type}
    (obs : Outcome roles protocol ProverOut StmtOut) :
    (OutputDecoder.unit (ProverOut := ProverOut)).judgement.valid Set.univ obs ↔
      obs.2.2.isSome := by
  constructor
  · rintro ⟨stmt, h, -⟩
    exact Option.isSome_iff_exists.2 ⟨stmt, h⟩
  · intro h
    obtain ⟨stmt, hs⟩ := Option.isSome_iff_exists.1 h
    exact ⟨stmt, hs, (), rfl, Set.mem_univ _⟩

/-- Run `V` with logging and return the outcome with the optional input witness. After acceptance
and successful decoding, give `E` the transcript, decoded output witness and both world query logs.
The input witness is `none` if the verifier rejects, decoding fails or extraction fails. -/
def extractionGame {ι κ : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {verifierSpec : OracleSpec κ} {protocol : ProtocolSpec}
    {StmtOut : Type}
    {ProverOut : Transcript protocol → Type} {WitIn DecodedWit : Type}
    (V : Verifier verifierSpec protocol StmtIn StmtOut)
    (readOut : Extractor.OutputReader (roles := plainRoles) (ProverOut := ProverOut)
      (StmtOut := StmtOut) (DecodedWit := DecodedWit))
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit)
    (stmt : StmtIn) (prover : ProverStrategy (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    OracleComp (unifSpec + (ambient + challengeSpec plainRoles protocol))
      (Outcome plainRoles protocol ProverOut StmtOut × Option WitIn) := do
  let (obs, proveLog, verifyLog) ← (V.liftWorld embedding).runWithLog stmt prover
  Prod.mk obs <$> (match h : obs.2.2 with
    | none => pure none
    | some t => (readOut obs t h).elim (pure none) (fun out =>
        OracleComp.liftComp (E stmt obs.1 out proveLog verifyLog).run
          (unifSpec + (ambient + challengeSpec plainRoles protocol))))

/-- Lifting the verifier before extraction preserves both query logs and the extraction game. -/
theorem extractionGame_liftWorld {ι κ : Type}
    {verifierSpec : OracleSpec ι} {ambient : OracleSpec κ}
    {protocol : ProtocolSpec} {StmtIn StmtOut WitIn DecodedWit : Type}
    {ProverOut : Transcript protocol → Type}
    (V : Verifier verifierSpec protocol StmtIn StmtOut) (embedding : verifierSpec ⊂ₒ ambient)
    (readOut : Extractor.OutputReader (roles := plainRoles) (ProverOut := ProverOut)
      (StmtOut := StmtOut) (DecodedWit := DecodedWit))
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit)
    (stmt : StmtIn) (prover : ProverStrategy (unifSpec + ambient) protocol ProverOut) :
    extractionGame (V.liftWorld embedding) readOut E stmt prover =
      extractionGame V readOut E stmt prover embedding := by
  simp only [extractionGame, Verifier.liftWorld_self]

/-- Each result of `extractionGame` includes a possible run of the verifier. After rejection
or failed decoding, extraction gives no witness. After acceptance and successful decoding, the
extraction result comes from `E` on the decoded witness and some logs. -/
theorem mem_support_extractionGame {ι κ : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {verifierSpec : OracleSpec κ} {protocol : ProtocolSpec}
    {StmtOut : Type}
    {ProverOut : Transcript protocol → Type} {WitIn DecodedWit : Type}
    (V : Verifier verifierSpec protocol StmtIn StmtOut)
    (readOut : Extractor.OutputReader (roles := plainRoles) (ProverOut := ProverOut)
      (StmtOut := StmtOut) (DecodedWit := DecodedWit))
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit)
    (stmt : StmtIn) (prover : ProverStrategy (unifSpec + ambient) protocol ProverOut)
    {z : Outcome plainRoles protocol ProverOut StmtOut × Option WitIn}
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (h : z ∈ support (extractionGame V readOut E stmt prover embedding)) :
    z.1 ∈ support (V.runWithCoins stmt prover embedding) ∧ (z.1.2.2 = none → z.2 = none) ∧
      ∀ t (ht : z.1.2.2 = some t),
        (readOut z.1 t ht = none → z.2 = none) ∧
        ∀ out, readOut z.1 t ht = some out → ∃ proveLog verifyLog,
          z.2 ∈ support (E stmt z.1.1 out proveLog verifyLog).run := by
  simp only [extractionGame, mem_support_bind_iff] at h
  obtain ⟨⟨obs, proveLog, verifyLog⟩, hy, hz⟩ := h
  have hobs : obs ∈ support (V.runWithCoins stmt prover embedding) := by
    rw [← show Prod.fst <$> (V.liftWorld embedding).runWithLog stmt prover =
        V.runWithCoins stmt prover embedding from by
      simpa only [Verifier.runWithCoins, Verifier.liftWorld_self] using
        (V.liftWorld embedding).runWithLog_fst stmt prover]
    rw [map_eq_bind_pure_comp]
    simp only [mem_support_bind_iff, Function.comp_apply, support_pure, Set.mem_singleton_iff]
    exact ⟨_, hy, rfl⟩
  rcases obs with ⟨tr, out, verdict⟩
  cases verdict with
  | none =>
    simp only [LawfulApplicative.map_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hobs, fun _ => rfl, fun _ h => nomatch h⟩
  | some t =>
    cases hread : readOut ⟨tr, out, some t⟩ t rfl with
    | none =>
      simp only [hread, Option.elim_none, LawfulApplicative.map_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      refine ⟨hobs, fun _ => rfl, ?_⟩
      intro t' ht
      cases Option.some.inj ht
      exact ⟨fun _ => rfl, fun _ hw => (Option.some_ne_none _ (hw.symm.trans hread)).elim⟩
    | some decoded =>
      simp only [hread, Option.elim_some, map_eq_bind_pure_comp, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff, mem_support_liftComp_iff, Function.comp_apply] at hz
      obtain ⟨e, he, rfl⟩ := hz
      refine ⟨hobs, fun h => (Option.some_ne_none _ h).elim, ?_⟩
      intro t' ht
      cases Option.some.inj ht
      exact ⟨by simp [hread], fun _ hw => by
        cases Option.some.inj (hread.symm.trans hw)
        exact ⟨proveLog, verifyLog, he⟩⟩

/-- The tagged interface for non-adaptive straight-line extraction. Each adversary selects
a fixed statement. The experiment runs `extractionGame` with the non-adaptive model's oracle.
The extractor resumes from the joint oracle state, including updates from challenge queries.
It can draw private coins and query the world. The interface assigns cost `0`. -/
noncomputable def nonAdaptiveStraightLine {ι κ : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {verifierSpec : OracleSpec κ}
    {protocol : ProtocolSpec} {StmtOut : Type} {ProverOut : Transcript
      protocol → Type}
    (WitIn : Type)
    (V : Verifier verifierSpec protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    {DecodedWit : Type}
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    ExtractionInterface (V.nonAdaptiveModel (ProverOut := ProverOut) oracle embedding lawful
      injective) WitIn :=
  ExtractionInterface.ofFamily (Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit)
    (fun E stmt adv =>
      letI : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut × Option WitIn) := ⊤
      𝒟[oracle.experiment (extractionGame V D.witness E stmt adv embedding)]) (fun _ _ _ => 0)

/-- The tagged non-adaptive interface for straight-line extractors that ignore the logs. -/
noncomputable def nonAdaptiveTranscriptOnly {ι κ : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {verifierSpec : OracleSpec κ}
    {protocol : ProtocolSpec} {StmtOut : Type} {ProverOut : Transcript
      protocol → Type}
    (WitIn : Type)
    (V : Verifier verifierSpec protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    {DecodedWit : Type}
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    ExtractionInterface (V.nonAdaptiveModel (ProverOut := ProverOut) oracle embedding lawful
      injective) WitIn :=
  ExtractionInterface.ofFamily (Extractor.TranscriptOnly ambient protocol StmtIn WitIn DecodedWit)
    (fun E stmt adv =>
      letI : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut × Option WitIn) := ⊤
      𝒟[oracle.experiment (extractionGame V D.witness E.withLogs stmt adv embedding)])
    (fun _ _ _ => 0)

/-- Once a stage has produced its result, discarding the output and final state of a later
oracle program preserves the distribution of the first result. -/
theorem run'_bind_map_const {ι σ α γ : Type} {β : α → Type} {spec : OracleSpec ι}
    (H : QueryImpl spec (StateT σ ProbComp)) (A : OracleComp spec α)
    (K : (a : α) → OracleComp spec (β a)) (f : α → γ) (st : σ) :
    (simulateQ H (A >>= fun a => (fun _ => f a) <$> K a)).run' st =ᵈ
      (simulateQ H (f <$> A)).run' st := by
  simp only [simulateQ_bind, simulateQ_map, StateT.run'_eq, StateT.run_bind, StateT.run_map,
    _root_.map_bind, Functor.map_map]
  rw [map_eq_bind_pure_comp]
  refine EvalDistEq.bind_right (m := ProbComp) _ fun z => ?_
  exact EvalDistEq.map_const ((simulateQ H (K z.1)).run z.2) (f z.1)

/-- At a fixed statement, the non-adaptive straight-line experiment gives the verifier's run as
its outcome marginal. The extractor queries the ambient oracle only after the outcome is fixed. -/
theorem nonAdaptiveStraightLine_marginal {ι κ : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {verifierSpec : OracleSpec κ}
    {protocol : ProtocolSpec} {StmtOut : Type} {ProverOut : Transcript
      protocol → Type}
    {DecodedWit : Type} (WitIn : Type)
    (V : Verifier verifierSpec protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (readOut : Extractor.OutputReader (roles := plainRoles) (ProverOut := ProverOut)
      (StmtOut := StmtOut) (DecodedWit := DecodedWit))
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit)
    (stmt : StmtIn) (adv : ProverStrategy (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    letI : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut) := ⊤
    letI : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut × Option WitIn) := ⊤
    (𝒟[oracle.experiment (extractionGame V readOut E stmt adv embedding)]).map
      Prod.fst = 𝒟[oracle.experiment (V.runWithCoins stmt adv embedding)] := by
  let : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut) := ⊤
  let : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut × Option WitIn) := ⊤
  rw [← evalDist_map _ measurable_from_top]
  refine EvalDistEq.evalDist_eq ?_
  simp only [StatefulOracle.experiment, StatefulOracle.runGame, _root_.map_bind]
  refine EvalDistEq.bind_right (m := ProbComp) _ fun st => ?_
  have hgame : Prod.fst <$> extractionGame V readOut E stmt adv embedding =
      (V.liftWorld embedding).runWithLog stmt adv >>= fun y =>
        (fun _ => y.1) <$> (match h : y.1.2.2 with
          | none => pure none
          | some t => (readOut y.1 t h).elim (pure none) fun out =>
              OracleComp.liftComp (E stmt y.1.1 out y.2.1 y.2.2).run
                (unifSpec + (ambient + challengeSpec plainRoles protocol))) := by
    simp only [extractionGame, _root_.map_bind, Functor.map_map]
  have hmap : ∀ H : QueryImpl (unifSpec + (ambient + challengeSpec plainRoles protocol))
      (StateT oracle.State ProbComp),
      Prod.fst <$> (simulateQ H (extractionGame V readOut E stmt adv embedding)).run' st =
        (simulateQ H (Prod.fst <$> extractionGame V readOut E stmt adv embedding)).run' st := by
    intro H
    simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]
  rw [hmap, hgame]
  refine (run'_bind_map_const _ _ _ _ st).trans ?_
  rw [Verifier.runWithLog_fst]
  simp only [Verifier.runWithCoins, Verifier.liftWorld_self]
  exact EvalDistEq.refl _

/-- At a fixed statement, the non-adaptive transcript-only experiment gives the verifier's run
as its outcome marginal. -/
theorem nonAdaptiveTranscriptOnly_marginal {ι κ : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {verifierSpec : OracleSpec κ}
    {protocol : ProtocolSpec} {StmtOut : Type} {ProverOut : Transcript
      protocol → Type}
    {DecodedWit : Type} (WitIn : Type)
    (V : Verifier verifierSpec protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (readOut : Extractor.OutputReader (roles := plainRoles) (ProverOut := ProverOut)
      (StmtOut := StmtOut) (DecodedWit := DecodedWit))
    (E : Extractor.TranscriptOnly ambient protocol StmtIn WitIn DecodedWit)
    (stmt : StmtIn) (adv : ProverStrategy (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    letI : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut) := ⊤
    letI : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut × Option WitIn) := ⊤
    (𝒟[oracle.experiment
      (extractionGame V readOut E.withLogs stmt adv embedding)]).map Prod.fst =
        𝒟[oracle.experiment (V.runWithCoins stmt adv embedding)] :=
  nonAdaptiveStraightLine_marginal WitIn V oracle readOut E.withLogs stmt adv embedding

/-- The non-adaptive straight-line extraction experiment preserves the tagged adversary's joint
distribution of the statement and outcome. -/
theorem nonAdaptiveStraightLine_marginal_tagged {ι κ : Type} {StmtIn : Type}
    {ambient : OracleSpec ι}
    {verifierSpec : OracleSpec κ}
    {protocol : ProtocolSpec} {StmtOut : Type} {ProverOut : Transcript
      protocol → Type}
    (WitIn : Type)
    (V : Verifier verifierSpec protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    {DecodedWit : Type}
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit)
    (adv : Σ _ : StmtIn, ProverStrategy (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    @Measure.map _ _ ⊤ ⊤ ExtractionInterface.observation
      ((nonAdaptiveStraightLine WitIn V oracle D embedding lawful injective).experiment E adv) =
        (V.nonAdaptiveModel oracle embedding lawful injective).outcome adv := by
  rcases adv with ⟨stmt, p⟩
  simpa only [nonAdaptiveStraightLine, Verifier.nonAdaptiveModel,
    ExtractionInterface.ofFamily_marginal_iff] using
    nonAdaptiveStraightLine_marginal WitIn V oracle D.witness E stmt p embedding

/-- The non-adaptive transcript-only extraction experiment preserves the tagged adversary's joint
distribution of the statement and outcome. -/
theorem nonAdaptiveTranscriptOnly_marginal_tagged {ι κ : Type} {StmtIn : Type} {ambient : OracleSpec
    ι}
    {verifierSpec : OracleSpec κ}
    {protocol : ProtocolSpec} {StmtOut : Type} {ProverOut : Transcript
      protocol → Type}
    (WitIn : Type)
    (V : Verifier verifierSpec protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    {DecodedWit : Type}
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (E : Extractor.TranscriptOnly ambient protocol StmtIn WitIn DecodedWit)
    (adv : Σ _ : StmtIn, ProverStrategy (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    @Measure.map _ _ ⊤ ⊤ ExtractionInterface.observation
      ((nonAdaptiveTranscriptOnly WitIn V oracle D embedding lawful injective).experiment E adv) =
        (V.nonAdaptiveModel oracle embedding lawful injective).outcome adv :=
  nonAdaptiveStraightLine_marginal_tagged WitIn V oracle D E.withLogs adv
    embedding lawful injective

/-- Logging every query of a routed program, then keeping the ambient entries, is the same as
logging only its ambient queries. Answers to the routed queries come from pure behaviors. -/
theorem map_run_withLogging_addLift_fst {ι κ ι' α : Type} {ambient : OracleSpec ι}
    {R : OracleSpec κ} {full : OracleSpec ι'} (lift : QueryImpl ambient (OracleComp full))
    (beh : QueryImpl R Id) (oa : OracleComp (ambient + R) α) :
    (fun z => (z.1, z.2.fst)) <$> (simulateQ (QueryImpl.addLift lift beh).withLogging oa).run =
      (simulateQ (QueryImpl.addLift lift.withLogging beh :
        QueryImpl (ambient + R) (WriterT (QueryLog ambient) (OracleComp full))) oa).run := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp [QueryLog.fst]
  | query_bind t k ih =>
    simp only [QueryImpl.addLift_def, QueryImpl.liftTarget_self] at ih
    rcases t with q | r
    · simp [QueryImpl.addLift_def, WriterT.run_liftM, WriterT.run_tell, ← ih, Functor.map_map,
        QueryLog.fst]
    · refine Eq.trans ?_ ((ih (beh r)).trans ?_)
      · have hl : (liftM (beh r) : OracleComp full _) = pure (beh r) := rfl
        simp [QueryImpl.addLift_def, WriterT.run_liftM, WriterT.run_tell, hl, QueryLog.fst]
      · have hl : ((liftM (beh r) : WriterT (QueryLog ambient) (OracleComp full) _).run) =
            pure (beh r, ∅) := rfl
        simp [QueryImpl.addLift_def, hl]

/-- Logging only the ambient queries of a routed program, then forgetting the log, is the plain
routed program. Answers to the routed queries come from pure behaviors. -/
theorem map_fst_run_addLift_withLogging {ι ι' α : Type} {κ : Type} {ambient : OracleSpec ι}
    {R : OracleSpec.{0, 0} κ} {full : OracleSpec ι'} (lift : QueryImpl ambient (OracleComp full))
    (beh : QueryImpl R Id) (oa : OracleComp (ambient + R) α) :
    Prod.fst <$> (simulateQ (QueryImpl.addLift lift.withLogging beh :
        QueryImpl (ambient + R) (WriterT (QueryLog ambient) (OracleComp full))) oa).run =
      simulateQ (QueryImpl.addLift lift beh) oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih =>
    simp only [QueryImpl.addLift_def, QueryImpl.liftTarget_self] at ih
    rcases t with q | r
    · simp only [QueryImpl.addLift_def, simulateQ_bind, simulateQ_query, OracleQuery.cont_query,
        WriterT.run_bind, QueryImpl.liftTarget_self, _root_.map_bind, Functor.map_map]
      simp [QueryImpl.withLogging_apply, WriterT.run_tell, ← ih]
    · have hl : ((liftM (beh r) : WriterT (QueryLog ambient) (OracleComp full) _).run) =
          pure (beh r, ∅) := rfl
      have hl' : (liftM (beh r) : OracleComp full _) = pure (beh r) := rfl
      simp [QueryImpl.addLift_def, hl, hl', ← ih]

namespace OracleVerifier

section Logged
variable {StmtIn : Type} {protocol : OracleProtocolSpec}
  {StmtOut : Type} {inputOracles : OracleBundle}
  {outputOracles : OracleBundle} {ProverOut : OracleTranscript protocol → Type}

local notation "Full" => unifSpec + challengeSpec oracleRoles protocol

/-- Execute an oracle verifier against a prover with private coins, and log the decision's queries
to the input oracles and the oracle messages, in order and with repeats. The decision queries no
other oracle. The prover's coins and the challenge draws are not logged.

The type of the decision log depends on the path of the transcript's view, so the result pairs
the outcome with the log as a dependent pair. -/
def runWithLog (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn) (data : inputOracles.Data)
    (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    OracleComp Full
      ((obs : Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut outputOracles))
        × QueryLog (pathBundle inputOracles protocol (toView protocol obs.1).path).spec) :=
  (fun r => ⟨r.1, r.2.2⟩) <$> V.executeWith stmt data (m := OracleComp Full)
    (ITrace := PUnit)
    (DTrace := fun path => QueryLog (pathBundle inputOracles protocol path).spec)
    (fun action => (fun result => (result, PUnit.unit)) <$> action)
    (prover.simulate (QueryImpl.ofLift unifSpec (OracleComp Full)))
    (sampler oracleRoles protocol
      (QueryImpl.ofLift (challengeSpec oracleRoles protocol) (OracleComp Full)))
    (fun view pathData => pure (V.verifyWithLog stmt view pathData))

/-- `OracleVerifier.runWithLog` runs the interaction with private coins. It then runs the decision
with its input and message queries answered from the data, and logs them. The result is the
outcome and the decision log. -/
theorem runWithLog_eq (V : OracleVerifier protocol StmtIn StmtOut inputOracles
    outputOracles) (stmt : StmtIn)
    (data : inputOracles.Data) (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    V.runWithLog stmt data prover = (do
  let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run protocol
    (prover.simulate (QueryImpl.ofLift unifSpec (OracleComp Full)))
    (sampler oracleRoles protocol
      (QueryImpl.ofLift (challengeSpec oracleRoles protocol) (OracleComp Full)))
  let view := toView protocol tr
  let pathData : (pathBundle inputOracles protocol view.path).Data :=
    (data, viewMessages protocol tr)
  let logged := V.verifyWithLog stmt view pathData
  pure ⟨⟨tr, out, logged.1.map fun t => (t, (V.outputMap stmt view).f pathData)⟩,
    logged.2⟩) := by
  simp only [runWithLog, executeWith, _root_.map_bind, bind_map_left, LawfulApplicative.map_pure]
  rfl

/-- Dropping the log from `OracleVerifier.runWithLog` gives `OracleVerifier.run`. -/
theorem map_fst_runWithLog (V : OracleVerifier protocol StmtIn StmtOut inputOracles
    outputOracles)
    (stmt : StmtIn) (data : inputOracles.Data)
    (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    Sigma.fst <$> V.runWithLog stmt data prover = V.run stmt data prover := by
  rw [runWithLog_eq, run_eq, _root_.map_bind]
  refine bind_congr fun r => ?_
  obtain ⟨tr, out, _⟩ := r
  rw [LawfulApplicative.map_pure]
  dsimp only
  erw [V.fst_verifyWithLog stmt (toView protocol tr) (data, viewMessages protocol tr)]

end Logged

end OracleVerifier

namespace Extractor

/-- `Extractor.StraightLine` for an oracle protocol. The extractor receives the input statement,
the transcript and the decoded output witness of type `DecodedWit`. The transcript includes the
prover's oracle messages, and the input statement is a pair `(x, d)` with the input oracle data.
The extractor can draw private coins and return failure (`none`). An oracle verifier queries only
its input and message oracles, whose values the extractor already reads, so there is no query log
to pass. -/
abbrev OracleStraightLine (protocol : OracleProtocolSpec) (StmtIn WitIn DecodedWit : Type) :=
  StmtIn → OracleTranscript protocol → DecodedWit → OptionT ProbComp WitIn

end Extractor

namespace OracleVerifier
variable {StmtIn : Type} {protocol : OracleProtocolSpec}
  {StmtOut : Type} {inputOracles : OracleBundle}
  {outputOracles : OracleBundle}
  {ProverOut : OracleTranscript protocol → Type} {DecodedWit : Type}

/-- `extractionGame` for an oracle verifier. The run is `OracleVerifier.run` on the input
`(stmt.1, stmt.2)`. After an accepted run, the game decodes the prover's output witness and passes
it to the extractor with the transcript. -/
def extractionGame (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    {WitIn : Type}
    (readOut : Extractor.OutputReader (roles := oracleRoles) (ProverOut := ProverOut)
      (StmtOut := OracleVerifier.Output StmtOut outputOracles) (DecodedWit := DecodedWit))
    (E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn DecodedWit)
    (stmt : StmtIn × inputOracles.Data)
    (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    OracleComp (unifSpec + challengeSpec oracleRoles protocol)
      (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut outputOracles)
        × Option WitIn) := do
  let obs ← V.run stmt.1 stmt.2 prover
  Prod.mk obs <$> (match h : obs.2.2 with
    | none => pure none
    | some t => (readOut obs t h).elim (pure none) (fun out =>
        OracleComp.liftComp (E stmt obs.1 out).run
          (unifSpec + challengeSpec oracleRoles protocol)))

/-- The tagged interface for non-adaptive oracle straight-line extraction. The experiment runs
`OracleVerifier.extractionGame` with the adversary's statement and input oracle data, and `oracle`
answers the challenge queries. The extractor can draw private coins. The interface assigns cost
`0`. -/
noncomputable def nonAdaptiveStraightLine (WitIn : Type)
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (Output StmtOut outputOracles) DecodedWit) :
    ExtractionInterface (V.nonAdaptiveModel (ProverOut := ProverOut) oracle) WitIn :=
  ExtractionInterface.ofFamily (Extractor.OracleStraightLine protocol
      (StmtIn × inputOracles.Data) WitIn DecodedWit)
    (fun E stmt adv =>
      letI : MeasurableSpace (Outcome oracleRoles protocol ProverOut
        (OracleVerifier.Output StmtOut outputOracles) × Option WitIn) := ⊤
      𝒟[oracle.experiment (V.extractionGame D.witness E stmt adv)]) (fun _ _ _ => 0)

/-- At a fixed statement and input oracle data, the non-adaptive straight-line oracle experiment
gives the verifier's run as its outcome marginal. -/
theorem nonAdaptiveStraightLine_marginal (WitIn : Type)
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (readOut : Extractor.OutputReader (roles := oracleRoles) (ProverOut := ProverOut)
      (StmtOut := OracleVerifier.Output StmtOut outputOracles) (DecodedWit := DecodedWit))
    (E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn DecodedWit)
    (stmt : StmtIn × inputOracles.Data)
    (adv : OracleProverStrategy unifSpec protocol ProverOut) :
    letI : MeasurableSpace (Outcome oracleRoles protocol ProverOut
      (OracleVerifier.Output StmtOut outputOracles)) := ⊤
    letI : MeasurableSpace (Outcome oracleRoles protocol ProverOut
      (OracleVerifier.Output StmtOut outputOracles) × Option WitIn) := ⊤
    (𝒟[oracle.experiment (V.extractionGame readOut E stmt adv)]).map
      Prod.fst = 𝒟[oracle.experiment (V.run stmt.1 stmt.2 adv)] := by
  let : MeasurableSpace (Outcome oracleRoles protocol ProverOut
    (OracleVerifier.Output StmtOut outputOracles)) := ⊤
  let : MeasurableSpace (Outcome oracleRoles protocol ProverOut
    (OracleVerifier.Output StmtOut outputOracles) × Option WitIn) := ⊤
  rw [← evalDist_map _ measurable_from_top]
  refine EvalDistEq.evalDist_eq ?_
  simp only [StatefulOracle.experiment, StatefulOracle.runGame, _root_.map_bind]
  refine EvalDistEq.bind_right (m := ProbComp) _ fun st => ?_
  have hgame : Prod.fst <$> V.extractionGame readOut E stmt adv =
      V.run stmt.1 stmt.2 adv >>= fun y =>
        (fun _ => y) <$> (match h : y.2.2 with
          | none => pure none
          | some t => (readOut y t h).elim (pure none) fun out =>
              OracleComp.liftComp (E stmt y.1 out).run
                (unifSpec + challengeSpec oracleRoles protocol)) := by
    simp only [extractionGame, _root_.map_bind, Functor.map_map]
  have hmap : ∀ H : QueryImpl (unifSpec + challengeSpec oracleRoles protocol)
      (StateT oracle.State ProbComp),
      Prod.fst <$> (simulateQ H (V.extractionGame readOut E stmt adv)).run' st =
        (simulateQ H (Prod.fst <$> V.extractionGame readOut E stmt adv)).run' st := by
    intro H
    simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]
  rw [hmap, hgame]
  refine (run'_bind_map_const _ _ _ id st).trans ?_
  have hid : (id <$> V.run stmt.1 stmt.2 adv) = V.run stmt.1 stmt.2 adv := LawfulFunctor.id_map _
  rw [hid]

/-- The non-adaptive straight-line oracle extraction experiment preserves the tagged adversary's
joint distribution of the statement, input oracle data, and outcome. -/
theorem nonAdaptiveStraightLine_marginal_tagged (WitIn : Type)
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (Output StmtOut outputOracles) DecodedWit)
    (E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn DecodedWit)
    (adv : Σ _ : StmtIn × inputOracles.Data, OracleProverStrategy unifSpec protocol ProverOut) :
    @Measure.map _ _ ⊤ ⊤ ExtractionInterface.observation
      ((V.nonAdaptiveStraightLine WitIn oracle D).experiment E adv) =
        (V.nonAdaptiveModel oracle).outcome adv := by
  rcases adv with ⟨stmt, p⟩
  simpa only [nonAdaptiveStraightLine, nonAdaptiveModel, ExtractionInterface.ofFamily_marginal_iff]
    using V.nonAdaptiveStraightLine_marginal WitIn oracle D.witness E stmt p

end OracleVerifier

end Interactive
