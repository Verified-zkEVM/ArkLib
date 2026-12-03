/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.Model
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-!
# Extractors

Knowledge soundness requires an extractor that can obtain an input witness from an accepting
run. A straight-line extractor sees the run once. A rewinding extractor may rerun the prover
with fresh challenges.

The game uses a leading uniform coin slot, followed by the world and challenge slots.
Provers and extractors can query the first two slots. A verifier reaches the world through its
declared oracle embedding. The interaction logs omit coins. An oracle verifier's decision log
also records reads of input and message oracles. Its ambient projection contains only world queries.

## Extraction interfaces and experiments

* **`ExtractionInterface`** defines extraction for an adaptive adversary model. Knowledge
  soundness chooses one extractor from `Ext` before quantifying over adversaries. For each
  adversary, `experiment` gives the joint law of its chosen statement, the run's outcome, and
  the extractor's optional witness for that statement. The field `cost` is the cost of running
  an extractor against an adversary; the interface decides what it counts.
* **`ExtractionInterface.ofFamily`** takes a fixed-statement experiment and tags its results
  with the adversary's statement.
* **`Extractor.StraightLine`** reads the input statement, the transcript and the decoded output
  witness. It also reads both participants' world query logs. The extractor can draw private
  coins, query the world and return failure (`none`).
* **`Extractor.TranscriptOnly`** is the same without the two logs.
* **`extractionGame`** runs the verifier with logging (`Verifier.runWithLog`). After acceptance
  it decodes the prover's witness and passes it to the extractor when decoding succeeds.
* **`classicalStraightLine`** and **`classicalTranscriptOnly`** use `ofFamily` with cost `0`.
  `classicalStraightLine_marginal_tagged` shows that the extraction experiment preserves the
  model's joint law because the extractor runs after the statement and outcome are fixed.

For an oracle verifier, straight-line extraction receives the full transcript including oracle
messages. `OracleVerifier.runWithAmbientLog` supplies the prover's and verifier's world logs.
-/
@[expose] public section

universe uA w

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle OracleSpec MeasureTheory
open scoped ENNReal

/-- An extraction experiment for an adaptive adversary model `M`. The experiment records the
adversary's statement, the run's outcome, and the optional witness for that statement. -/
structure ExtractionInterface {S Obs : Type} [MeasurableSpace S] [MeasurableSpace Obs]
    (M : AdversaryModel.{w} S Obs) (Witness : S → Type)
    [∀ stmt, MeasurableSpace (Witness stmt)] where
  /-- The type of extractors from which knowledge soundness chooses before the adversary. -/
  Ext : Type w
  /-- The joint law of the chosen statement, the outcome, and the extraction result. -/
  experiment : Ext → M.Adv → Measure (Σ stmt, Obs × Option (Witness stmt))
  /-- The cost of running an extractor against an adversary. What the cost counts depends on the
  interface: for example, the expected number of times the extractor reruns the adversary, the
  expected number of oracle queries the extractor makes, or the expected number of instructions
  its program executes. `AdversaryModel.knowledgeSoundnessWith` bounds this cost by a budget.

  Nothing in the structure relates `cost` to `experiment`. A bound on `cost` therefore constrains
  the extractor only when the interface defines `cost` from the extractor's program, for example
  through a cost model on its oracle queries. -/
  cost : Ext → M.Adv → ℝ≥0∞

namespace ExtractionInterface

/-- Measurability on a dependent sum means measurability on each fiber. -/
private theorem measurableSet_sigma_iff {S : Type} {Fiber : S → Type}
    [∀ stmt, MeasurableSpace (Fiber stmt)] {s : Set (Σ stmt, Fiber stmt)} :
    MeasurableSet s ↔ ∀ stmt, MeasurableSet (Sigma.mk stmt ⁻¹' s) :=
  MeasurableSpace.measurableSet_iInf

/-- Tagging a value with its index is a measurable embedding into the dependent sum. -/
theorem measurableEmbedding_sigmaMk {S : Type} {Fiber : S → Type}
    [∀ stmt, MeasurableSpace (Fiber stmt)] (stmt : S) :
    MeasurableEmbedding (Sigma.mk stmt : Fiber stmt → Σ stmt, Fiber stmt) where
  injective := sigma_mk_injective
  measurable := fun _ hs => measurableSet_sigma_iff.mp hs stmt
  measurableSet_image' := by
    intro s hs
    apply measurableSet_sigma_iff.mpr
    intro stmt'
    rcases eq_or_ne stmt' stmt with rfl | hne
    · rwa [sigma_mk_preimage_image_eq_self]
    · rw [sigma_mk_preimage_image' hne.symm]
      exact MeasurableSet.empty

/-- Project the chosen statement and the run's outcome from an extraction result. -/
def observation {S Obs : Type} {Witness : S → Type} :
    (Σ stmt, Obs × Option (Witness stmt)) → S × Obs :=
  fun z => (z.1, z.2.1)

/-- The projection that discards the extracted witness is measurable. -/
theorem measurable_observation {S Obs : Type} [MeasurableSpace S] [MeasurableSpace Obs]
    {Witness : S → Type} [∀ stmt, MeasurableSpace (Witness stmt)] :
    Measurable (observation (Obs := Obs) (Witness := Witness)) := by
  intro s hs
  exact measurableSet_sigma_iff.mpr fun stmt =>
    (measurable_prodMk_left.comp measurable_fst : Measurable (Prod.mk stmt ∘ Prod.fst)) hs

/-- Turn a family of fixed-statement experiments into an extraction interface by tagging each
result with its statement. The same extractor type serves every statement. -/
noncomputable def ofFamily {S Obs : Type} [MeasurableSpace S] [MeasurableSpace Obs]
    {Witness : S → Type} [∀ stmt, MeasurableSpace (Witness stmt)]
    {Adv : S → Type w} {outcome : (stmt : S) → Adv stmt → Measure Obs}
    {mass_le_one : ∀ stmt adv, outcome stmt adv Set.univ ≤ 1}
    (Ext : Type w)
    (experiment : Ext → (stmt : S) → Adv stmt → Measure (Obs × Option (Witness stmt)))
    (cost : Ext → (stmt : S) → Adv stmt → ℝ≥0∞) :
    ExtractionInterface (AdversaryModel.ofFamily Adv outcome mass_le_one) Witness where
  Ext := Ext
  experiment E adv := (experiment E adv.1 adv.2).map (Sigma.mk adv.1)
  cost E adv := cost E adv.1 adv.2

/-- For a tagged adversary, the joint marginal agrees with the model exactly when the
fixed-statement marginal agrees with the original outcome law. -/
theorem ofFamily_marginal_iff {S Obs : Type} [MeasurableSpace S] [MeasurableSpace Obs]
    [MeasurableSingletonClass S] {Witness : S → Type} [∀ stmt, MeasurableSpace (Witness stmt)]
    {Adv : S → Type w} {outcome : (stmt : S) → Adv stmt → Measure Obs}
    {mass_le_one : ∀ stmt adv, outcome stmt adv Set.univ ≤ 1}
    {Ext : Type w}
    {experiment : Ext → (stmt : S) → Adv stmt → Measure (Obs × Option (Witness stmt))}
    {cost : Ext → (stmt : S) → Adv stmt → ℝ≥0∞}
    (E : Ext) (stmt : S) (adv : Adv stmt) :
    ((ofFamily (mass_le_one := mass_le_one) Ext experiment cost).experiment E
      ⟨stmt, adv⟩).map observation = (AdversaryModel.ofFamily Adv outcome mass_le_one).outcome
        ⟨stmt, adv⟩ ↔
      (experiment E stmt adv).map Prod.fst = outcome stmt adv := by
  change ((experiment E stmt adv).map (Sigma.mk stmt)).map observation =
    (outcome stmt adv).map (Prod.mk stmt) ↔ _
  rw [Measure.map_map measurable_observation (measurableEmbedding_sigmaMk stmt).measurable]
  change (experiment E stmt adv).map (Prod.mk stmt ∘ Prod.fst) =
    (outcome stmt adv).map (Prod.mk stmt) ↔ _
  rw [← Measure.map_map measurable_prodMk_left measurable_fst]
  exact (measurableEmbedding_prodMk_left stmt).map_injective.eq_iff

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
def Verifier.runWithLog {ι : Type} {S : Type} {ambient : OracleSpec ι} {s : Protocol}
    {T : Path s → Type}
    {Out : Transcript plainRoles s → Type}
    (V : Verifier ambient s S T) (stmt : S) (prover : Prover plainRoles (unifSpec + ambient) s Out)
      :
    OracleComp (unifSpec + (ambient + challengeSpec plainRoles s))
      (Outcome plainRoles s Out T × QueryLog ambient × QueryLog ambient) := do
  let ⟨⟨tr, out, _⟩, proveLog⟩ ← OracleComp.withWorldQueryLog
    (Interaction.TwoParty.Lens.run s
      (prover.simulate QueryImpl.proverWithCoins)
      (sampler plainRoles s QueryImpl.challengeWithCoins))
  let ⟨verdict, verifyLog⟩ ←
    (simulateQ QueryImpl.verifierWithCoins.withLogging
      (V.decide stmt (Transcript.path tr) (toPlainView s tr)).run).run
  pure (⟨tr, out, verdict⟩, proveLog, verifyLog)

/-- The interaction log is the world component of the coin-free query log. The verifier logs
the world queries made by its decision. -/
theorem Verifier.runWithLog_eq {ι : Type} {S : Type} {ambient : OracleSpec ι} {s : Protocol}
    {T : Path s → Type} {Out : Transcript plainRoles s → Type}
    (V : Verifier ambient s S T) (stmt : S) (prover : Prover plainRoles (unifSpec + ambient) s Out)
      :
    V.runWithLog stmt prover = (do
      let ⟨⟨tr, out, _⟩, queries⟩ ← (Interaction.TwoParty.Lens.run s
        (prover.simulate QueryImpl.proverWithCoins)
        (sampler plainRoles s QueryImpl.challengeWithCoins)).withQueryLog
      let ⟨verdict, verifyLog⟩ ← (simulateQ QueryImpl.verifierWithCoins.withLogging
        (V.decide stmt (Transcript.path tr) (toPlainView s tr)).run).run
      pure (⟨tr, out, verdict⟩, queries.publicQueries.fst, verifyLog)) := by
  simp only [runWithLog, OracleComp.withWorldQueryLog_eq, bind_map_left]

private theorem bind_logged {ι α β : Type} {spec : OracleSpec ι}
    {m : Type → Type} [Monad m] [LawfulMonad m] (impl : QueryImpl spec m)
    (program : OracleComp spec α) (next : α → m β) :
    ((simulateQ impl.withLogging program).run >>= fun z => next z.1) =
      simulateQ impl program >>= next := by
  rw [← bind_map_left Prod.fst, QueryImpl.fst_map_run_withLogging]

/-- Dropping the logs from `runWithLog` gives `Verifier.runWithCoins`. -/
theorem Verifier.runWithLog_fst {ι : Type} {S : Type} {ambient : OracleSpec ι} {s : Protocol}
    {T : Path s → Type}
    {Out : Transcript plainRoles s → Type}
    (V : Verifier ambient s S T) (stmt : S) (prover : Prover plainRoles (unifSpec + ambient) s Out)
      :
    Prod.fst <$> V.runWithLog stmt prover = V.runWithCoins stmt prover := by
  simp only [runWithLog, runWithCoins, liftWorld_self, _root_.map_bind,
    LawfulApplicative.map_pure]
  conv_lhs =>
    arg 2
    intro a
    rw [bind_logged _ _ (fun verdict =>
      pure (⟨a.1.1, a.1.2.1, verdict⟩ : Outcome plainRoles s Out T))]
  conv_rhs =>
    arg 1
    apply (OracleComp.fst_map_withWorldQueryLog _).symm
  rw [bind_map_left]

namespace Extractor

/-- A straight-line extractor. It receives the input statement, the transcript `tr`, the
prover's output witness of type `Wout tr`, the prover's query log and the verifier's query log.
It can draw private coins, query the world and return failure. It receives only the data from
the completed run. -/
abbrev StraightLine {ι : Type} {S : Type} (ambient : OracleSpec ι) (s : Protocol)
    (Witness : S → Type) (Wout : Transcript plainRoles s → Type) :=
  (stmt : S) → (tr : Transcript plainRoles s) → Wout tr → QueryLog ambient → QueryLog ambient →
    OptionT (OracleComp (unifSpec + ambient)) (Witness stmt)

/-- A straight-line extractor that does not see the query logs: it receives the input
statement, the transcript `tr` and the prover's output witness of type `Wout tr`. -/
abbrev TranscriptOnly {ι : Type} {S : Type} (ambient : OracleSpec ι) (s : Protocol)
    (Witness : S → Type) (Wout : Transcript plainRoles s → Type) :=
  (stmt : S) → (tr : Transcript plainRoles s) → Wout tr →
    OptionT (OracleComp (unifSpec + ambient)) (Witness stmt)

/-- A transcript-only extractor as a straight-line extractor that ignores the logs. -/
def TranscriptOnly.withLogs {ι : Type} {S : Type} {ambient : OracleSpec ι} {s : Protocol}
    {Witness : S → Type} {Wout : Transcript plainRoles s → Type}
    (E : TranscriptOnly ambient s Witness Wout) :
    StraightLine ambient s Witness Wout := fun stmt tr out _ _ => E stmt tr out

end Extractor

/-- An output witness reader takes the outcome, the accepted statement and its acceptance proof.
It returns an optional witness in the extractor's input type at the outcome's transcript. -/
abbrev Extractor.OutputReader {P : PFunctor.{uA, 0}} {l : PFunctor.Lens P rolePoly}
    {s : FreeM P PUnit} {Out Wout : Transcript l s → Type} {T : Path s → Type} :=
  ∀ (obs : Outcome l s Out T) t, obs.2.2 = some t → Option (Wout obs.1)

/-- Read the witness in the second component of the prover's output. -/
def Extractor.OutputReader.ofPair {P : PFunctor.{uA, 0}} {l : PFunctor.Lens P rolePoly}
    {s : FreeM P PUnit} {Claim Wout : Transcript l s → Type} {T : Path s → Type} :
    OutputReader (Out := fun tr => Claim tr × Wout tr) (Wout := Wout) (T := T) :=
  fun obs _ _ => some obs.2.1.2

/-- A decoder reads an optional prover claim and an optional relation witness for the statement
the verifier accepts. It converts a decoded witness to the extractor's input type. -/
structure Extractor.OutputDecoder {P : PFunctor.{uA, 0}} {l : PFunctor.Lens P rolePoly}
    {s : FreeM P PUnit} {Out Wout : Transcript l s → Type} {T : Path s → Type}
    (output : PromiseRelation.Family (Path s) T) where
  /-- Read the prover's claimed output statement, if present. -/
  claim : ∀ tr, Out tr → Option (T tr.path)
  /-- Decode the prover's witness for the statement accepted by the verifier. -/
  witness : ∀ (obs : Outcome l s Out T) t, obs.2.2 = some t →
    Option ((output obs.1.path).Witness t)
  /-- Convert a decoded witness to the extractor's input type at the transcript. -/
  convert : ∀ (tr : Transcript l s) t, (output tr.path).Witness t → Wout tr

/-- Build an outcome judgement from the verifier verdict and the decoder's claim and relation
witness readers. -/
def Extractor.OutputDecoder.judgement {P : PFunctor.{uA, 0}} {l : PFunctor.Lens P rolePoly}
    {s : FreeM P PUnit} {Out Wout : Transcript l s → Type} {T : Path s → Type}
    {output : PromiseRelation.Family (Path s) T}
    (D : OutputDecoder (l := l) (Out := Out) (Wout := Wout) output) :
    OutputJudgement (Outcome l s Out T) output :=
  OutputJudgement.ofOutcome output D.claim D.witness

/-- Decode a relation witness for the accepted statement and convert it to the extractor's
input type if decoding succeeds. -/
def Extractor.OutputDecoder.reader {P : PFunctor.{uA, 0}} {l : PFunctor.Lens P rolePoly}
    {s : FreeM P PUnit} {Out Wout : Transcript l s → Type} {T : Path s → Type}
    {output : PromiseRelation.Family (Path s) T}
    (D : OutputDecoder (l := l) (Out := Out) (Wout := Wout) output) :
    OutputReader (l := l) (Out := Out) (Wout := Wout) (T := T) :=
  fun obs t h => (D.witness obs t h).map (D.convert obs.1 t)

/-- Run `V` with logging and return the outcome with the optional input witness. After acceptance
and successful decoding, give `E` the transcript, decoded output witness and both world query logs.
The input witness is `none` if the verifier rejects, decoding fails or extraction fails. -/
def extractionGame {ι κ : Type} {S : Type} {ambient : OracleSpec ι}
    {verifierSpec : OracleSpec κ} {s : Protocol}
    {T : Path s → Type}
    {Out Wout : Transcript plainRoles s → Type} {Witness : S → Type}
    (V : Verifier verifierSpec s S T)
    (readOut : Extractor.OutputReader (l := plainRoles) (Out := Out) (Wout := Wout) (T := T))
    (E : Extractor.StraightLine ambient s Witness Wout)
    (stmt : S) (prover : Prover plainRoles (unifSpec + ambient) s Out)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    OracleComp (unifSpec + (ambient + challengeSpec plainRoles s))
      (Outcome plainRoles s Out T × Option (Witness stmt)) := do
  let (obs, proveLog, verifyLog) ← (V.liftWorld embedding).runWithLog stmt prover
  Prod.mk obs <$> (match h : obs.2.2 with
    | none => pure none
    | some t => (readOut obs t h).elim (pure none) (fun out =>
        OracleComp.liftComp (E stmt obs.1 out proveLog verifyLog).run
          (unifSpec + (ambient + challengeSpec plainRoles s))))

/-- Each result of `extractionGame` includes a possible run of the verifier. After rejection
or failed decoding, extraction gives no witness. After acceptance and successful decoding, the
extraction result comes from `E` on the decoded witness and some logs. -/
theorem mem_support_extractionGame {ι κ : Type} {S : Type} {ambient : OracleSpec ι}
    {verifierSpec : OracleSpec κ} {s : Protocol}
    {T : Path s → Type}
    {Out Wout : Transcript plainRoles s → Type} {Witness : S → Type}
    (V : Verifier verifierSpec s S T)
    (readOut : Extractor.OutputReader (l := plainRoles) (Out := Out) (Wout := Wout) (T := T))
    (E : Extractor.StraightLine ambient s Witness Wout)
    (stmt : S) (prover : Prover plainRoles (unifSpec + ambient) s Out)
    {z : Outcome plainRoles s Out T × Option (Witness stmt)}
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

/-- The tagged interface for classical straight-line extraction. Each adversary selects
a fixed statement. The experiment runs `extractionGame` with the classical model's oracle.
The extractor resumes from the joint oracle state, including updates from challenge queries.
It can draw private coins and query the world. The interface assigns cost `0`. -/
noncomputable def classicalStraightLine {ι κ : Type} {S : Type} {ambient : OracleSpec ι}
    {verifierSpec : OracleSpec κ}
    {s : Protocol} {T : Path s → Type} {Out Wout : Transcript plainRoles s → Type}
    (Witness : S → Type)
    [MeasurableSpace S] [MeasurableSpace (Outcome plainRoles s Out T)]
    [∀ stmt, MeasurableSpace (Witness stmt)]
    (V : Verifier verifierSpec s S T)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles s))
    {output : PromiseRelation.Family (Path s) T}
    (D : Extractor.OutputDecoder (l := plainRoles) (Out := Out) (Wout := Wout) output)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    ExtractionInterface (V.classicalModel (Out := Out) oracle embedding lawful injective) Witness :=
  ExtractionInterface.ofFamily (Extractor.StraightLine ambient s Witness Wout)
    (fun E stmt adv => 𝒟[oracle.experiment
      (extractionGame V D.reader E stmt adv embedding)]) (fun _ _ _ => 0)

/-- The tagged classical interface for straight-line extractors that ignore the logs. -/
noncomputable def classicalTranscriptOnly {ι κ : Type} {S : Type} {ambient : OracleSpec ι}
    {verifierSpec : OracleSpec κ}
    {s : Protocol} {T : Path s → Type} {Out Wout : Transcript plainRoles s → Type}
    (Witness : S → Type)
    [MeasurableSpace S] [MeasurableSpace (Outcome plainRoles s Out T)]
    [∀ stmt, MeasurableSpace (Witness stmt)]
    (V : Verifier verifierSpec s S T)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles s))
    {output : PromiseRelation.Family (Path s) T}
    (D : Extractor.OutputDecoder (l := plainRoles) (Out := Out) (Wout := Wout) output)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    ExtractionInterface (V.classicalModel (Out := Out) oracle embedding lawful injective) Witness :=
  ExtractionInterface.ofFamily (Extractor.TranscriptOnly ambient s Witness Wout)
    (fun E stmt adv => 𝒟[oracle.experiment
      (extractionGame V D.reader E.withLogs stmt adv embedding)]) (fun _ _ _ => 0)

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

/-- At a fixed statement, the classical straight-line experiment gives the verifier's run as
its outcome marginal. The extractor queries the ambient oracle only after the outcome is fixed. -/
theorem classicalStraightLine_marginal {ι κ : Type} {S : Type} {ambient : OracleSpec ι}
    {verifierSpec : OracleSpec κ}
    {s : Protocol} {T : Path s → Type} {Out Wout : Transcript plainRoles s → Type}
    (Witness : S → Type)
    [MeasurableSpace (Outcome plainRoles s Out T)] [∀ stmt, MeasurableSpace (Witness stmt)]
    (V : Verifier verifierSpec s S T)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles s))
    (readOut : Extractor.OutputReader (l := plainRoles) (Out := Out) (Wout := Wout) (T := T))
    (E : Extractor.StraightLine ambient s Witness Wout)
    (stmt : S) (adv : Prover plainRoles (unifSpec + ambient) s Out)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    (𝒟[oracle.experiment (extractionGame V readOut E stmt adv embedding)]).map
      Prod.fst = 𝒟[oracle.experiment (V.runWithCoins stmt adv embedding)] := by
  rw [← evalDist_map _ measurable_fst]
  refine EvalDistEq.evalDist_eq ?_
  simp only [StatefulOracle.experiment, StatefulOracle.runGame, _root_.map_bind]
  refine EvalDistEq.bind_right (m := ProbComp) _ fun st => ?_
  have hgame : Prod.fst <$> extractionGame V readOut E stmt adv embedding =
      (V.liftWorld embedding).runWithLog stmt adv >>= fun y =>
        (fun _ => y.1) <$> (match h : y.1.2.2 with
          | none => pure none
          | some t => (readOut y.1 t h).elim (pure none) fun out =>
              OracleComp.liftComp (E stmt y.1.1 out y.2.1 y.2.2).run
                (unifSpec + (ambient + challengeSpec plainRoles s))) := by
    simp only [extractionGame, _root_.map_bind, Functor.map_map]
    refine bind_congr fun y => ?_
    rcases y with ⟨⟨tr, out, verdict⟩, proveLog, verifyLog⟩
    cases verdict <;> rfl
  have hmap : ∀ H : QueryImpl (unifSpec + (ambient + challengeSpec plainRoles s))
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

/-- At a fixed statement, the classical transcript-only experiment gives the verifier's run
as its outcome marginal. -/
theorem classicalTranscriptOnly_marginal {ι κ : Type} {S : Type} {ambient : OracleSpec ι}
    {verifierSpec : OracleSpec κ}
    {s : Protocol} {T : Path s → Type} {Out Wout : Transcript plainRoles s → Type}
    (Witness : S → Type)
    [MeasurableSpace (Outcome plainRoles s Out T)] [∀ stmt, MeasurableSpace (Witness stmt)]
    (V : Verifier verifierSpec s S T)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles s))
    (readOut : Extractor.OutputReader (l := plainRoles) (Out := Out) (Wout := Wout) (T := T))
    (E : Extractor.TranscriptOnly ambient s Witness Wout)
    (stmt : S) (adv : Prover plainRoles (unifSpec + ambient) s Out)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    (𝒟[oracle.experiment
      (extractionGame V readOut E.withLogs stmt adv embedding)]).map Prod.fst =
        𝒟[oracle.experiment (V.runWithCoins stmt adv embedding)] :=
  classicalStraightLine_marginal Witness V oracle readOut E.withLogs stmt adv embedding

/-- The classical straight-line extraction experiment preserves the tagged adversary's joint
law of the statement and outcome. -/
theorem classicalStraightLine_marginal_tagged {ι κ : Type} {S : Type} {ambient : OracleSpec ι}
    {verifierSpec : OracleSpec κ}
    {s : Protocol} {T : Path s → Type} {Out Wout : Transcript plainRoles s → Type}
    (Witness : S → Type) [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace (Outcome plainRoles s Out T)] [∀ stmt, MeasurableSpace (Witness stmt)]
    (V : Verifier verifierSpec s S T)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles s))
    {output : PromiseRelation.Family (Path s) T}
    (D : Extractor.OutputDecoder (l := plainRoles) (Out := Out) (Wout := Wout) output)
    (E : Extractor.StraightLine ambient s Witness Wout)
    (adv : Σ _ : S, Prover plainRoles (unifSpec + ambient) s Out)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    ((classicalStraightLine Witness V oracle D embedding lawful injective).experiment
      E adv).map
      ExtractionInterface.observation =
        (V.classicalModel oracle embedding lawful injective).outcome adv := by
  rcases adv with ⟨stmt, p⟩
  simpa only [classicalStraightLine, Verifier.classicalModel,
    ExtractionInterface.ofFamily_marginal_iff] using
    classicalStraightLine_marginal Witness V oracle D.reader E stmt p embedding

/-- The classical transcript-only extraction experiment preserves the tagged adversary's joint
law of the statement and outcome. -/
theorem classicalTranscriptOnly_marginal_tagged {ι κ : Type} {S : Type} {ambient : OracleSpec ι}
    {verifierSpec : OracleSpec κ}
    {s : Protocol} {T : Path s → Type} {Out Wout : Transcript plainRoles s → Type}
    (Witness : S → Type) [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace (Outcome plainRoles s Out T)] [∀ stmt, MeasurableSpace (Witness stmt)]
    (V : Verifier verifierSpec s S T)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles s))
    {output : PromiseRelation.Family (Path s) T}
    (D : Extractor.OutputDecoder (l := plainRoles) (Out := Out) (Wout := Wout) output)
    (E : Extractor.TranscriptOnly ambient s Witness Wout)
    (adv : Σ _ : S, Prover plainRoles (unifSpec + ambient) s Out)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    ((classicalTranscriptOnly Witness V oracle D embedding lawful injective).experiment
      E adv).map
      ExtractionInterface.observation =
        (V.classicalModel oracle embedding lawful injective).outcome adv :=
  classicalStraightLine_marginal_tagged Witness V oracle D E.withLogs adv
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
variable {ι : Type} {S : Type} {ambient : OracleSpec ι} {s : OracleProtocol}
  {T : Path s → Type} {inputs : OracleBundle}
  {outputs : Path s → OracleBundle} {Out : Transcript oracleRoles s → Type}

local notation "Full" => unifSpec + (ambient + challengeSpec oracleRoles s)

/-- Execute an oracle verifier against a prover with private coins. The interaction log holds
the prover's world queries. The decision log records every decision query before routing,
including world queries and reads of the input and message oracles.

The type of the decision log depends on the transcript's shape path, so the result pairs the
outcome with the logs as a dependent pair. `executeWith` traces the interaction with
`withWorldQueryLog` and the decision with `withLogging`. -/
def runWithLog (V : OracleVerifier ambient s S T inputs outputs) (stmt : S) (data : inputs.Data)
    (prover : Prover oracleRoles (unifSpec + ambient) s Out) :
    OracleComp Full
      ((obs : Outcome oracleRoles s Out (OracleVerifier.Output T outputs)) × QueryLog ambient ×
        QueryLog (ambient + (pathBundle inputs s (Transcript.path obs.1)).spec)) :=
  let toFull : QueryImpl ambient (OracleComp Full) := QueryImpl.verifierWithCoins
  V.executeWith stmt data (m := OracleComp Full)
    (ITrace := QueryLog ambient)
    (DTrace := fun p => QueryLog (ambient + (pathBundle inputs s p).spec))
    OracleComp.withWorldQueryLog
    (prover.simulate QueryImpl.proverWithCoins)
    (sampler oracleRoles s QueryImpl.challengeWithCoins)
    (fun p view pathData => (simulateQ (QueryImpl.addLift toFull
      ((pathBundle inputs s p).answer pathData)).withLogging
      (V.decide stmt p view).run).run)

/-- `OracleVerifier.runWithLog` runs the interaction with private coins and keeps the world
queries in its log. It then runs the decision with world queries forwarded and input and
message queries answered from the data, logging every decision query. The result is the
outcome, the interaction's world log and the full decision log. -/
theorem runWithLog_eq (V : OracleVerifier ambient s S T inputs outputs) (stmt : S)
    (data : inputs.Data) (prover : Prover oracleRoles (unifSpec + ambient) s Out) :
    V.runWithLog stmt data prover = (do
  let ⟨⟨tr, out, _⟩, proveLog⟩ ← OracleComp.withWorldQueryLog
    (Interaction.TwoParty.Lens.run s
      (prover.simulate QueryImpl.proverWithCoins)
      (sampler oracleRoles s QueryImpl.challengeWithCoins))
  let p := Transcript.path tr
  let view := toView s tr
  let pathData : (pathBundle inputs s p).Data := (data, oracleMessages s tr)
  let toFull : QueryImpl ambient (OracleComp Full) := QueryImpl.verifierWithCoins
  let handler : QueryImpl (ambient + (pathBundle inputs s p).spec) (OracleComp Full) :=
    QueryImpl.addLift toFull ((pathBundle inputs s p).answer pathData)
  let ⟨verdict, verifyLog⟩ ← (simulateQ handler.withLogging (V.decide stmt p view).run).run
  pure ⟨⟨tr, out, verdict.map fun t => (t, (V.outputMap stmt p view).f pathData)⟩,
    proveLog, verifyLog⟩) := rfl

/-- The interaction returns the world component of its coin-free log. The decision retains
its world, input and message reads. -/
theorem runWithLog_publicQueries (V : OracleVerifier ambient s S T inputs outputs) (stmt : S)
    (data : inputs.Data) (prover : Prover oracleRoles (unifSpec + ambient) s Out) :
    V.runWithLog stmt data prover = (do
  let ⟨⟨tr, out, _⟩, queries⟩ ←
    (Interaction.TwoParty.Lens.run s
      (prover.simulate QueryImpl.proverWithCoins)
      (sampler oracleRoles s QueryImpl.challengeWithCoins)).withQueryLog
  let p := Transcript.path tr
  let view := toView s tr
  let pathData : (pathBundle inputs s p).Data := (data, oracleMessages s tr)
  let toFull : QueryImpl ambient (OracleComp Full) := QueryImpl.verifierWithCoins
  let handler : QueryImpl (ambient + (pathBundle inputs s p).spec) (OracleComp Full) :=
    QueryImpl.addLift toFull ((pathBundle inputs s p).answer pathData)
  let ⟨verdict, verifyLog⟩ ← (simulateQ handler.withLogging (V.decide stmt p view).run).run
  pure ⟨⟨tr, out, verdict.map fun t => (t, (V.outputMap stmt p view).f pathData)⟩,
    queries.publicQueries.fst, verifyLog⟩) := by
  simp only [runWithLog_eq, OracleComp.withWorldQueryLog_eq, bind_map_left]

/-- Restricting the decision log of `OracleVerifier.runWithLog` to its world entries gives the
run that logs only the decision's world queries. The outcome and the interaction log stay the
same. -/
theorem runWithLog_fst (V : OracleVerifier ambient s S T inputs outputs) (stmt : S)
    (data : inputs.Data) (prover : Prover oracleRoles (unifSpec + ambient) s Out) :
    let toFull : QueryImpl ambient (OracleComp Full) := QueryImpl.verifierWithCoins
    (fun z => (z.1, z.2.1, z.2.2.fst)) <$> V.runWithLog stmt data prover =
      OracleComp.withWorldQueryLog (TwoParty.Lens.run s
        (prover.simulate QueryImpl.proverWithCoins)
        (sampler oracleRoles s QueryImpl.challengeWithCoins)) >>= fun x =>
      let tr := x.1.1
      let p := Transcript.path tr
      let pathData : (pathBundle inputs s p).Data := (data, oracleMessages s tr)
      (simulateQ (QueryImpl.addLift toFull.withLogging
          ((pathBundle inputs s p).answer pathData) :
            QueryImpl _ (WriterT (QueryLog ambient) (OracleComp Full)))
        (V.decide stmt p (toView s tr)).run).run >>= fun y =>
      pure (⟨tr, x.1.2.1, y.1.map fun t => (t, (V.outputMap stmt p (toView s tr)).f pathData)⟩,
        x.2, y.2) := by
  simp only [runWithLog_eq, _root_.map_bind]
  refine bind_congr fun x => ?_
  rw [← map_run_withLogging_addLift_fst, bind_map_left]
  simp

/-- Dropping both logs from `OracleVerifier.runWithLog` gives `OracleVerifier.runWithCoins`. -/
theorem map_fst_runWithLog (V : OracleVerifier ambient s S T inputs outputs)
    (stmt : S) (data : inputs.Data) (prover : Prover oracleRoles (unifSpec + ambient) s Out) :
    Sigma.fst <$> V.runWithLog stmt data prover = V.runWithCoins stmt data prover := by
  simp only [runWithLog_eq, runWithCoins, liftWorld_self, executeWith, _root_.map_bind,
    LawfulApplicative.map_pure, bind_map_left]
  conv_lhs =>
    arg 2
    intro a
    rw [bind_logged _ _ (fun (verdict : Option (T (Transcript.path a.1.1))) =>
      pure (⟨a.1.1, a.1.2.1, verdict.map fun t =>
        (t, (V.outputMap stmt (Transcript.path a.1.1) (toView s a.1.1)).f
          ((data, oracleMessages s a.1.1) : (pathBundle inputs s _).Data))⟩ :
            Outcome oracleRoles s Out (OracleVerifier.Output T outputs)))]
  conv_rhs =>
    arg 1
    apply (OracleComp.fst_map_withWorldQueryLog _).symm
  rw [bind_map_left]

/-- Run an oracle verifier against a prover with private coins, returning the prover's and the
verifier's world queries in separate logs. -/
def runWithAmbientLog (V : OracleVerifier ambient s S T inputs outputs) (stmt : S)
    (data : inputs.Data) (prover : Prover oracleRoles (unifSpec + ambient) s Out) :
    OracleComp Full
      (Outcome oracleRoles s Out (OracleVerifier.Output T outputs) × QueryLog ambient ×
        QueryLog ambient) :=
  let toFull : QueryImpl ambient (OracleComp Full) := QueryImpl.verifierWithCoins
  (fun r => (r.1, r.2.1, r.2.2)) <$> V.executeWith stmt data (m := OracleComp Full)
    (ITrace := QueryLog ambient) (DTrace := fun _ => QueryLog ambient)
    OracleComp.withWorldQueryLog
    (prover.simulate QueryImpl.proverWithCoins)
    (sampler oracleRoles s QueryImpl.challengeWithCoins)
    (fun p view pathData => (simulateQ
      (QueryImpl.addLift toFull.withLogging ((pathBundle inputs s p).answer pathData) :
        QueryImpl _ (WriterT (QueryLog ambient) (OracleComp Full)))
      (V.decide stmt p view).run).run)

/-- `OracleVerifier.runWithAmbientLog` runs the interaction with private coins and logs its
world queries, then runs the decision with input and message queries answered from the data and
only its world queries logged. The result is the outcome and the world logs of both phases. -/
theorem runWithAmbientLog_eq (V : OracleVerifier ambient s S T inputs outputs) (stmt : S)
    (data : inputs.Data) (prover : Prover oracleRoles (unifSpec + ambient) s Out) :
    V.runWithAmbientLog stmt data prover = (
      let toFull : QueryImpl ambient (OracleComp Full) := QueryImpl.verifierWithCoins
      OracleComp.withWorldQueryLog (TwoParty.Lens.run s
        (prover.simulate QueryImpl.proverWithCoins)
        (sampler oracleRoles s QueryImpl.challengeWithCoins)) >>= fun x =>
      let tr := x.1.1
      let p := Transcript.path tr
      let pathData : (pathBundle inputs s p).Data := (data, oracleMessages s tr)
      (simulateQ (QueryImpl.addLift toFull.withLogging
          ((pathBundle inputs s p).answer pathData) :
            QueryImpl _ (WriterT (QueryLog ambient) (OracleComp Full)))
        (V.decide stmt p (toView s tr)).run).run >>= fun y =>
      pure (⟨tr, x.1.2.1, y.1.map fun t => (t, (V.outputMap stmt p (toView s tr)).f pathData)⟩,
        x.2, y.2)) := by
  simp only [runWithAmbientLog, executeWith, _root_.map_bind, LawfulApplicative.map_pure]

/-- Both logs contain only world queries. The interaction projects out coins and challenges,
and the decision logs its ambient handler. -/
theorem runWithAmbientLog_publicQueries (V : OracleVerifier ambient s S T inputs outputs) (stmt : S)
    (data : inputs.Data) (prover : Prover oracleRoles (unifSpec + ambient) s Out) :
    V.runWithAmbientLog stmt data prover = (
      let toFull : QueryImpl ambient (OracleComp Full) := QueryImpl.verifierWithCoins
      (TwoParty.Lens.run s
        (prover.simulate QueryImpl.proverWithCoins)
        (sampler oracleRoles s QueryImpl.challengeWithCoins)).withQueryLog >>= fun x =>
      let tr := x.1.1
      let p := Transcript.path tr
      let pathData : (pathBundle inputs s p).Data := (data, oracleMessages s tr)
      (simulateQ (QueryImpl.addLift toFull.withLogging
          ((pathBundle inputs s p).answer pathData) :
            QueryImpl _ (WriterT (QueryLog ambient) (OracleComp Full)))
        (V.decide stmt p (toView s tr)).run).run >>= fun y =>
      pure (⟨tr, x.1.2.1, y.1.map fun t => (t, (V.outputMap stmt p (toView s tr)).f pathData)⟩,
        x.2.publicQueries.fst, y.2)) := by
  simp only [runWithAmbientLog_eq, OracleComp.withWorldQueryLog_eq, bind_map_left]

/-- The ambient-log run is the full-log run with the decision log restricted to its world
entries. -/
theorem map_runWithLog_eq_runWithAmbientLog (V : OracleVerifier ambient s S T inputs outputs)
    (stmt : S) (data : inputs.Data) (prover : Prover oracleRoles (unifSpec + ambient) s Out) :
    (fun z => (z.1, z.2.1, z.2.2.fst)) <$> V.runWithLog stmt data prover =
      V.runWithAmbientLog stmt data prover := by
  rw [runWithAmbientLog_eq]
  exact V.runWithLog_fst stmt data prover

/-- Dropping both logs from `OracleVerifier.runWithAmbientLog` gives
`OracleVerifier.runWithCoins`. -/
theorem map_fst_runWithAmbientLog (V : OracleVerifier ambient s S T inputs outputs)
    (stmt : S) (data : inputs.Data) (prover : Prover oracleRoles (unifSpec + ambient) s Out) :
    Prod.fst <$> V.runWithAmbientLog stmt data prover = V.runWithCoins stmt data prover := by
  rw [← V.map_runWithLog_eq_runWithAmbientLog, Functor.map_map]
  exact V.map_fst_runWithLog stmt data prover

end Logged

end OracleVerifier

namespace Extractor

/-- `Extractor.StraightLine` for an oracle protocol. The transcript `tr` includes the prover's
oracle messages, and the input statement is a pair `(x, d)` with the input oracle data. -/
abbrev OracleStraightLine {ι : Type} {S : Type} (ambient : OracleSpec ι)
    (s : OracleProtocol)
    (Witness : S → Type) (Wout : Transcript oracleRoles s → Type) :=
  (stmt : S) → (tr : Transcript oracleRoles s) → Wout tr → QueryLog ambient → QueryLog ambient →
    OptionT (OracleComp (unifSpec + ambient)) (Witness stmt)

/-- `Extractor.OracleStraightLine` without the two query logs. -/
abbrev OracleTranscriptOnly {ι : Type} {S : Type} (ambient : OracleSpec ι)
    (s : OracleProtocol)
    (Witness : S → Type) (Wout : Transcript oracleRoles s → Type) :=
  (stmt : S) → (tr : Transcript oracleRoles s) → Wout tr →
    OptionT (OracleComp (unifSpec + ambient)) (Witness stmt)

/-- An oracle transcript-only extractor as a straight-line extractor that ignores the logs. -/
def OracleTranscriptOnly.withLogs {ι : Type} {S : Type} {ambient : OracleSpec ι}
    {s : OracleProtocol}
    {Witness : S → Type} {Wout : Transcript oracleRoles s → Type}
    (E : OracleTranscriptOnly ambient s Witness Wout) :
    OracleStraightLine ambient s Witness Wout := fun stmt tr out _ _ => E stmt tr out

end Extractor

namespace OracleVerifier
variable {ι κ : Type} {S : Type} {ambient : OracleSpec ι}
  {verifierSpec : OracleSpec κ} {s : OracleProtocol}
  {T : Path s → Type} {inputs : OracleBundle}
  {outputs : Path s → OracleBundle}
  {Out Wout : Transcript oracleRoles s → Type}

/-- `extractionGame` for an oracle verifier. The run is `runWithAmbientLog` on the input
`(stmt.1, stmt.2)`, so the extractor gets the ambient logs only. Queries to the input oracles
and the oracle messages are not logged, since the extractor already sees that data. -/
def extractionGame (V : OracleVerifier verifierSpec s S T inputs outputs)
    {Witness : (S × inputs.Data) → Type}
    (readOut : Extractor.OutputReader (l := oracleRoles) (Out := Out) (Wout := Wout)
      (T := OracleVerifier.Output T outputs))
    (E : Extractor.OracleStraightLine ambient s Witness Wout)
    (stmt : S × inputs.Data) (prover : Prover oracleRoles (unifSpec + ambient) s Out)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    OracleComp (unifSpec + (ambient + challengeSpec oracleRoles s))
      (Outcome oracleRoles s Out (OracleVerifier.Output T outputs) × Option (Witness stmt)) := do
  let ⟨obs, proveLog, verifyLog⟩ ←
    (V.liftWorld embedding).runWithAmbientLog stmt.1 stmt.2 prover
  Prod.mk obs <$> (match h : obs.2.2 with
    | none => pure none
    | some t => (readOut obs t h).elim (pure none) (fun out =>
        OracleComp.liftComp (E stmt obs.1 out proveLog verifyLog).run
          (unifSpec + (ambient + challengeSpec oracleRoles s))))

/-- The tagged interface for classical oracle straight-line extraction. The experiment runs
`OracleVerifier.extractionGame` with the adversary's statement and input oracle data.
The extractor resumes from the joint oracle state, including updates from challenge queries.
It can draw private coins and query the world. The interface assigns cost `0`. -/
noncomputable def classicalStraightLine (Witness : (S × inputs.Data) → Type)
    [MeasurableSpace (S × inputs.Data)]
    [MeasurableSpace (Outcome oracleRoles s Out (OracleVerifier.Output T outputs))]
    [∀ stmt, MeasurableSpace (Witness stmt)]
    (V : OracleVerifier verifierSpec s S T inputs outputs)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles s))
    {output : PromiseRelation.Family (Path s) (Output T outputs)}
    (D : Extractor.OutputDecoder (l := oracleRoles) (Out := Out) (Wout := Wout) output)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    ExtractionInterface (V.classicalModel (Out := Out) oracle embedding lawful injective) Witness :=
  ExtractionInterface.ofFamily (Extractor.OracleStraightLine ambient s Witness Wout)
    (fun E stmt adv => 𝒟[oracle.experiment
      (V.extractionGame D.reader E stmt adv embedding)]) (fun _ _ _ => 0)

/-- The tagged classical oracle interface for straight-line extractors that ignore the logs. -/
noncomputable def classicalTranscriptOnly (Witness : (S × inputs.Data) → Type)
    [MeasurableSpace (S × inputs.Data)]
    [MeasurableSpace (Outcome oracleRoles s Out (OracleVerifier.Output T outputs))]
    [∀ stmt, MeasurableSpace (Witness stmt)]
    (V : OracleVerifier verifierSpec s S T inputs outputs)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles s))
    {output : PromiseRelation.Family (Path s) (Output T outputs)}
    (D : Extractor.OutputDecoder (l := oracleRoles) (Out := Out) (Wout := Wout) output)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    ExtractionInterface (V.classicalModel (Out := Out) oracle embedding lawful injective) Witness :=
  ExtractionInterface.ofFamily (Extractor.OracleTranscriptOnly ambient s Witness Wout)
    (fun E stmt adv => 𝒟[oracle.experiment
      (V.extractionGame D.reader E.withLogs stmt adv embedding)]) (fun _ _ _ => 0)

/-- At a fixed statement and input oracle data, the classical straight-line oracle experiment
gives the verifier's run as its outcome marginal. -/
theorem classicalStraightLine_marginal (Witness : (S × inputs.Data) → Type)
    [MeasurableSpace (Outcome oracleRoles s Out (OracleVerifier.Output T outputs))]
    [∀ stmt, MeasurableSpace (Witness stmt)]
    (V : OracleVerifier verifierSpec s S T inputs outputs)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles s))
    (readOut : Extractor.OutputReader (l := oracleRoles) (Out := Out) (Wout := Wout)
      (T := OracleVerifier.Output T outputs))
    (E : Extractor.OracleStraightLine ambient s Witness Wout)
    (stmt : S × inputs.Data) (adv : Prover oracleRoles (unifSpec + ambient) s Out)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    (𝒟[oracle.experiment (V.extractionGame readOut E stmt adv embedding)]).map
      Prod.fst = 𝒟[oracle.experiment (V.runWithCoins stmt.1 stmt.2 adv embedding)] := by
  rw [← evalDist_map _ measurable_fst]
  refine EvalDistEq.evalDist_eq ?_
  simp only [StatefulOracle.experiment, StatefulOracle.runGame, _root_.map_bind]
  refine EvalDistEq.bind_right (m := ProbComp) _ fun st => ?_
  have hgame : Prod.fst <$> V.extractionGame readOut E stmt adv embedding =
      (V.liftWorld embedding).runWithAmbientLog stmt.1 stmt.2 adv >>= fun y =>
        (fun _ => y.1) <$> (match h : y.1.2.2 with
          | none => pure none
          | some t => (readOut y.1 t h).elim (pure none) fun out =>
              OracleComp.liftComp (E stmt y.1.1 out y.2.1 y.2.2).run
                (unifSpec + (ambient + challengeSpec oracleRoles s))) := by
    simp only [extractionGame, _root_.map_bind, Functor.map_map]
    refine bind_congr fun y => ?_
    rcases y with ⟨⟨tr, out, verdict⟩, proveLog, verifyLog⟩
    cases verdict <;> rfl
  have hmap : ∀ H : QueryImpl (unifSpec + (ambient + challengeSpec oracleRoles s))
      (StateT oracle.State ProbComp),
      Prod.fst <$> (simulateQ H (V.extractionGame readOut E stmt adv embedding)).run' st =
        (simulateQ H (Prod.fst <$> V.extractionGame readOut E stmt adv embedding)).run' st := by
    intro H
    simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]
  rw [hmap, hgame]
  refine (run'_bind_map_const _ _ _ _ st).trans ?_
  rw [map_fst_runWithAmbientLog]
  simp only [runWithCoins, liftWorld_self]
  exact EvalDistEq.refl _

/-- At a fixed statement and input oracle data, the classical transcript-only oracle experiment
gives the verifier's run as its outcome marginal. -/
theorem classicalTranscriptOnly_marginal (Witness : (S × inputs.Data) → Type)
    [MeasurableSpace (Outcome oracleRoles s Out (OracleVerifier.Output T outputs))]
    [∀ stmt, MeasurableSpace (Witness stmt)]
    (V : OracleVerifier verifierSpec s S T inputs outputs)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles s))
    (readOut : Extractor.OutputReader (l := oracleRoles) (Out := Out) (Wout := Wout)
      (T := OracleVerifier.Output T outputs))
    (E : Extractor.OracleTranscriptOnly ambient s Witness Wout)
    (stmt : S × inputs.Data) (adv : Prover oracleRoles (unifSpec + ambient) s Out)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    (𝒟[oracle.experiment
      (V.extractionGame readOut E.withLogs stmt adv embedding)]).map Prod.fst =
        𝒟[oracle.experiment (V.runWithCoins stmt.1 stmt.2 adv embedding)] :=
  V.classicalStraightLine_marginal Witness oracle readOut E.withLogs stmt adv embedding

/-- The classical straight-line oracle extraction experiment preserves the tagged adversary's
joint law of the statement, input oracle data, and outcome. -/
theorem classicalStraightLine_marginal_tagged (Witness : (S × inputs.Data) → Type)
    [MeasurableSpace (S × inputs.Data)] [MeasurableSingletonClass (S × inputs.Data)]
    [MeasurableSpace (Outcome oracleRoles s Out (OracleVerifier.Output T outputs))]
    [∀ stmt, MeasurableSpace (Witness stmt)]
    (V : OracleVerifier verifierSpec s S T inputs outputs)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles s))
    {output : PromiseRelation.Family (Path s) (Output T outputs)}
    (D : Extractor.OutputDecoder (l := oracleRoles) (Out := Out) (Wout := Wout) output)
    (E : Extractor.OracleStraightLine ambient s Witness Wout)
    (adv : Σ _ : S × inputs.Data, Prover oracleRoles (unifSpec + ambient) s Out)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    ((V.classicalStraightLine Witness oracle D embedding lawful injective).experiment
      E adv).map
      ExtractionInterface.observation =
        (V.classicalModel oracle embedding lawful injective).outcome adv := by
  rcases adv with ⟨stmt, p⟩
  simpa only [classicalStraightLine, classicalModel, ExtractionInterface.ofFamily_marginal_iff]
    using V.classicalStraightLine_marginal Witness oracle D.reader E stmt p embedding

/-- The classical transcript-only oracle extraction experiment preserves the tagged adversary's
joint law of the statement, input oracle data, and outcome. -/
theorem classicalTranscriptOnly_marginal_tagged (Witness : (S × inputs.Data) → Type)
    [MeasurableSpace (S × inputs.Data)] [MeasurableSingletonClass (S × inputs.Data)]
    [MeasurableSpace (Outcome oracleRoles s Out (OracleVerifier.Output T outputs))]
    [∀ stmt, MeasurableSpace (Witness stmt)]
    (V : OracleVerifier verifierSpec s S T inputs outputs)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles s))
    {output : PromiseRelation.Family (Path s) (Output T outputs)}
    (D : Extractor.OutputDecoder (l := oracleRoles) (Out := Out) (Wout := Wout) output)
    (E : Extractor.OracleTranscriptOnly ambient s Witness Wout)
    (adv : Σ _ : S × inputs.Data, Prover oracleRoles (unifSpec + ambient) s Out)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    ((V.classicalTranscriptOnly Witness oracle D embedding lawful injective).experiment
      E adv).map
      ExtractionInterface.observation =
        (V.classicalModel oracle embedding lawful injective).outcome adv :=
  V.classicalStraightLine_marginal_tagged Witness oracle D E.withLogs adv
    embedding lawful injective

end OracleVerifier

end Interactive
