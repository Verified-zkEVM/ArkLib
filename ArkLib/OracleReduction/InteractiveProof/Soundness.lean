/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuxi Zheng, Chung Thai Nguyen, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.Adapter
public import ArkLib.OracleReduction.Security.UnboundedExtraction
public import VCVio.OracleComp.QueryTracking.QueryBound.Simulation
public import VCVio.OracleComp.QueryTracking.QueryLog

/-!
# Adaptive public-coin interactive security

This module uses the legacy `ProtocolSpec`, `Prover`, and `Verifier` representation.
Shared game execution is independent of that representation and lives in `ArkLib.Security`.

After the shared oracle is initialized, the adversary chooses a statement and private state,
then continues as an interactive prover. Verifier messages come from a separate challenge
interface. Admissibility may constrain the total selected queries of both adversary phases,
and a statement-size bound may be applied to the verifier's decision. The verifier's oracle
interface contains the shared public queries, and its random messages come from the separate
challenge handler.

## References

* [Chiesa, A. and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal ProbabilityTheory QueryImpl

/-- The statement chooser and interactive prover share an oracle interface. The continuation
receives the chooser's output state and the chosen statement. -/
structure AdaptiveProver {ι : Type} (spec : OracleSpec ι) (Stmt Out WitOut : Type)
    {n : ℕ} (pSpec : ProtocolSpec n) where
  Aux : Type
  choose : OracleComp spec (Stmt × Aux)
  prover : Prover spec Stmt Aux Out WitOut pSpec

namespace AdaptiveProver

variable {ι : Type} {spec : OracleSpec ι} {Stmt Out WitOut : Type} {n : ℕ}
  {pSpec : ProtocolSpec n}

/-- Embed a fixed statement and auxiliary input as a chooser that makes no oracle queries. -/
def fixed {Aux : Type} (stmt : Stmt) (aux : Aux)
    (P : Prover spec Stmt Aux Out WitOut pSpec) : AdaptiveProver spec Stmt Out WitOut pSpec :=
  ⟨Aux, pure (stmt, aux), P⟩

/-- Run a public-oracle adversary in a game that also offers private uniform coins. -/
instance coeAddPrivateOracles :
    CoeTail (AdaptiveProver spec Stmt Out WitOut pSpec)
      (AdaptiveProver (unifSpec + spec) Stmt Out WitOut pSpec) where
  coe A := {
    Aux := A.Aux
    choose := liftCompRight A.choose
    prover := {
      PrvState := A.prover.PrvState
      input := A.prover.input
      sendMessage i s := liftCompRight (A.prover.sendMessage i s)
      receiveChallenge i s := liftCompRight (A.prover.receiveChallenge i s)
      output s := liftCompRight (A.prover.output s) } }

/-- Run both adversarial phases, drawing verifier messages through the challenge interface. -/
def run (P : AdaptiveProver spec Stmt Out WitOut pSpec) :
    OracleComp (spec + [pSpec.Challenge]ₒ) (Stmt × FullTranscript pSpec × WitOut) := do
  let a ← liftComp P.choose (spec + [pSpec.Challenge]ₒ)
  let pr ← P.prover.run a.1 a.2
  return (a.1, pr.1, pr.2.2)

/-- Select the adversary's own queries in a run for a budget; verifier messages never count. -/
def runQuerySelector {κ : Type} (counts : ι → Prop) : ι ⊕ κ → Prop
  | .inl q => counts q
  | .inr _ => False

instance {κ : Type} (counts : ι → Prop) [DecidablePred counts] :
    DecidablePred (runQuerySelector (κ := κ) counts) := fun q =>
  match q with
  | .inl q => inferInstanceAs (Decidable (counts q))
  | .inr _ => isFalse id

/-- Bound the combined chooser and prover queries satisfying `counts`. Verifier messages are
excluded. A selector on the public summand, `publicQuerySelector`, also excludes private
draws. -/
def IsQueryBound (P : AdaptiveProver spec Stmt Out WitOut pSpec)
    (counts : ι → Prop) [DecidablePred counts] (t : ℕ) : Prop :=
  P.run.IsQueryBoundP (runQuerySelector counts) t

end AdaptiveProver

private theorem fst_map_withQueryLog {ι α : Type} {spec : OracleSpec ι}
    (p : OracleComp spec α) : Prod.fst <$> p.withQueryLog = p :=
  loggingOracle.fst_map_run_simulateQ p

/-- Relation extraction fails when every returned witness is invalid and the output is valid. -/
theorem relationKSFailEvent_iff {X W Y Z : Type} (r : Set (X × W)) (s : Set (Y × Z))
    (x : X) (w : Option W) (y : Option Y) (z : Z) :
    relationKSFailEvent r s (x, w, y, z) ↔
      (∀ v ∈ w, (x, v) ∉ r) ∧ ∃ v ∈ y, (v, z) ∈ s := by
  cases w <;> cases y <;> simp [relationKSFailEvent, and_comm]

namespace Verifier

variable {ι σ Stmt Out Wit WitOut : Type} {n : ℕ} {pSpec : ProtocolSpec n}
  [∀ i, SampleableType (pSpec.Challenge i)]
  {oSpec : OracleSpec ι}
  (V : Verifier oSpec Stmt Out pSpec)
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

/-- Initialize the shared oracle, choose the statement, and run the public-coin interaction.
The prover can sample through `unifSpec`, while the verifier queries `oSpec`. -/
def adaptiveSoundnessExp (P : AdaptiveProver (unifSpec + oSpec) Stmt Out WitOut pSpec) :
    ProbComp (Option (Stmt × Out)) :=
  AdaptiveGame.run init
    (QueryImpl.id' unifSpec + impl + challengeQueryImpl) P.run
    (fun (x, tr, _) => liftCompLeft (liftCompRight (V.run x tr).run))
    (fun a out => out.map (a.1, ·))

/-- Interactive adaptive soundness with an explicit adversary-admissibility condition. -/
def adaptiveSoundness (langIn : Set Stmt) (langOut : Set Out)
    (admissible : (WitOut : Type) →
      AdaptiveProver (unifSpec + oSpec) Stmt Out WitOut pSpec → Prop)
    (error : ENNReal) : Prop :=
  ∀ WitOut, AdaptiveGame.Bounded (admissible WitOut)
    (V.adaptiveSoundnessExp init impl) (nargSoundFailEvent langIn langOut) error

/-- Adaptive soundness at a public-query budget shared by the chooser and prover. -/
def adaptiveSoundnessQueryBounded (langIn : Set Stmt) (langOut : Set Out)
    (counts : ι → Prop) [DecidablePred counts] (t : ℕ) (error : ENNReal) : Prop :=
  V.adaptiveSoundness init impl langIn langOut
    (fun _ P => P.IsQueryBound (publicQuerySelector counts) t) error

/-- Run the interactive knowledge experiment with a straight-line extractor. The extractor
receives the prover's public log from both phases, the verifier's public log, and the full
transcript. It runs after the execution, in the final shared state: its public queries go to
`impl` and its private coins are uniform. -/
def adaptiveKnowledgeSoundnessExp
    (extract : Extractor.StraightlineWithCoins oSpec Stmt Wit WitOut pSpec)
    (P : AdaptiveProver (unifSpec + oSpec) Stmt Out WitOut pSpec) :
    ProbComp (Stmt × Option Wit × Option Out × WitOut) :=
  AdaptiveGame.runWithExtractor init
    (QueryImpl.id' unifSpec + impl + challengeQueryImpl)
    ((QueryImpl.id' unifSpec).addLift impl) P.run.withQueryLog
    (fun ((x, tr, _), _) => liftCompLeft (liftCompRight (V.run x tr).run.withQueryLog))
    (fun ((x, tr, wOut), logP) (_, logV) => extract x wOut tr logP.fst.publicQueries logV)
    (fun ((x, _, wOut), _) (out, _) wIn => (x, wIn, out, wOut))

/-- Run adaptive interaction, retaining the output witness supplied by the prover. -/
def adaptiveRelationSoundnessExp
    (P : AdaptiveProver (unifSpec + oSpec) Stmt Out WitOut pSpec) :
    ProbComp (Stmt × Option Out × WitOut) :=
  AdaptiveGame.run init (QueryImpl.id' unifSpec + impl + challengeQueryImpl) P.run
    (fun (x, tr, _) => liftCompLeft (liftCompRight (V.run x tr).run))
    (fun a out => (a.1, out, a.2.2))

/-- Discarding extraction and query logs preserves every event on the actual output witness. -/
theorem adaptiveKnowledgeSoundnessExp_prEvent
    (E : Extractor.StraightlineWithCoins oSpec Stmt Wit WitOut pSpec)
    (P : AdaptiveProver (unifSpec + oSpec) Stmt Out WitOut pSpec)
    (bad : Stmt × Option Wit × Option Out × WitOut → Prop)
    (base : Stmt × Option Out × WitOut → Prop)
    (h : ∀ x w y z, bad (x, w, y, z) ↔ base (x, y, z)) :
    Pr{let out ← V.adaptiveKnowledgeSoundnessExp init impl E P}[bad out] =
      Pr{let out ← V.adaptiveRelationSoundnessExp init impl P}[base out] := by
  rw [adaptiveKnowledgeSoundnessExp]
  rw [AdaptiveGame.prEvent_runWithExtractor_eq init _ _ P.run.withQueryLog _ _ _ bad
    (fun a v => base (a.1.1, v.1, a.1.2.2)) (by
      rintro ⟨⟨x, tr, z⟩, logP⟩ ⟨y, logV⟩ w
      exact h x w y z)]
  have erase : (do
      let a ← P.run.withQueryLog
      let v ← liftCompLeft (liftCompRight (V.run a.1.1 a.1.2.1).run.withQueryLog)
      pure (base (a.1.1, v.1, a.1.2.2))) = (do
      let a ← P.run
      let v ← liftCompLeft (liftCompRight (V.run a.1 a.2.1).run)
      pure (base (a.1, v, a.2.2))) := by
    rw [← bind_map_left Prod.fst P.run.withQueryLog
      (fun a : Stmt × FullTranscript pSpec × WitOut => do
        let v ← liftCompLeft (liftCompRight (V.run a.1 a.2.1).run.withQueryLog)
        pure (base (a.1, v.1, a.2.2))), fst_map_withQueryLog]
    apply bind_congr
    rintro ⟨x, tr, z⟩
    rw [← bind_map_left Prod.fst (liftCompLeft (liftCompRight (V.run x tr).run.withQueryLog))
      (fun v => pure (base (x, v, z)))]
    simp only [liftCompLeft, liftCompRight, ← liftComp_map, fst_map_withQueryLog]
  simp only [adaptiveRelationSoundnessExp, AdaptiveGame.run]
  rw [erase]
  simp only [StateT.run'_eq, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, map_bind, map_pure]

/-- Bound extraction failure for one named straight-line extractor against every admissible
adversary. -/
def adaptiveKnowledgeSoundnessWithExtractor
    (relIn : Set (Stmt × Wit)) (relOut : Set (Out × WitOut))
    (extract : Extractor.StraightlineWithCoins oSpec Stmt Wit WitOut pSpec)
    (admissible : AdaptiveProver (unifSpec + oSpec) Stmt Out WitOut pSpec → Prop)
    (error : ENNReal) : Prop :=
  AdaptiveGame.Bounded admissible
    (V.adaptiveKnowledgeSoundnessExp init impl extract)
    (relationKSFailEvent relIn relOut) error

/-- Bound extraction failure for one named extractor and a public-query budget. -/
def adaptiveKnowledgeSoundnessQueryBoundedWithExtractor
    (relIn : Set (Stmt × Wit)) (relOut : Set (Out × WitOut))
    (extract : Extractor.StraightlineWithCoins oSpec Stmt Wit WitOut pSpec)
    (counts : ι → Prop) [DecidablePred counts] (t : ℕ) (error : ENNReal) : Prop :=
  V.adaptiveKnowledgeSoundnessWithExtractor init impl
    relIn relOut extract (fun P => P.IsQueryBound (publicQuerySelector counts) t) error

/-- One extractor for all query budgets, chosen before the budget and adversary.
The query bound constrains the adversary, not the extractor; no computability or efficiency
requirement is imposed on extraction. Classical witness selection can therefore recover an
input witness whenever one exists. See
`Verifier.adaptiveKnowledgeSoundnessQueryBounded_iff_adaptiveRelationSoundnessQueryBounded`
for the collapse to relation soundness. -/
def adaptiveKnowledgeSoundnessQueryBounded
    (relIn : Set (Stmt × Wit)) (relOut : Set (Out × WitOut))
    (counts : ι → Prop) [DecidablePred counts] (error : ℕ → ENNReal) : Prop :=
  ∃ extract, ∀ t, V.adaptiveKnowledgeSoundnessQueryBoundedWithExtractor init impl
    relIn relOut extract counts t (error t)

/-- Bound false inputs producing an actual output-witness pair in the output relation. -/
def adaptiveRelationSoundnessQueryBounded
    (relIn : Set (Stmt × Wit)) (relOut : Set (Out × WitOut))
    (counts : ι → Prop) [DecidablePred counts] (t : ℕ) (error : ENNReal) : Prop :=
  AdaptiveGame.Bounded (fun P => P.IsQueryBound (publicQuerySelector counts) t)
    (V.adaptiveRelationSoundnessExp init impl)
    (fun a => a.1 ∉ relIn.language ∧ ∃ y ∈ a.2.1, (y, a.2.2) ∈ relOut) error

/-- With no extraction resource bound, adaptive knowledge soundness is relation soundness. -/
theorem adaptiveKnowledgeSoundnessQueryBounded_iff_adaptiveRelationSoundnessQueryBounded
    (relIn : Set (Stmt × Wit)) (relOut : Set (Out × WitOut))
    (counts : ι → Prop) [DecidablePred counts] (error : ℕ → ENNReal) :
    V.adaptiveKnowledgeSoundnessQueryBounded init impl relIn relOut counts error ↔
      ∀ t, V.adaptiveRelationSoundnessQueryBounded init impl relIn relOut counts t (error t) := by
  let base := fun a : Stmt × Option Out × WitOut =>
    a.1 ∉ relIn.language ∧ ∃ y ∈ a.2.1, (y, a.2.2) ∈ relOut
  have marginal (E : Extractor.StraightlineWithCoins oSpec Stmt Wit WitOut pSpec) P :=
    V.adaptiveKnowledgeSoundnessExp_prEvent init impl E P
    (fun a => base (a.1, a.2.2.1, a.2.2.2)) base (fun _ _ _ _ => Iff.rfl)
  constructor
  · rintro ⟨E, hE⟩ t P hP
    change Pr{let a ← V.adaptiveRelationSoundnessExp init impl P}[base a] ≤ _
    rw [← marginal E P]
    refine (prEvent_mono _ _ _ ?_).trans (hE t P hP)
    rintro ⟨x, w, y, z⟩ ⟨hx, hy⟩
    exact (relationKSFailEvent_iff _ _ _ _ _ _).2
      ⟨fun v _ => (Set.not_mem_language_iff _ _).1 hx v, hy⟩
  · intro h
    refine ⟨(Extractor.Straightline.choose relIn).withCoins, fun t P hP => ?_⟩
    have hm := marginal (Extractor.Straightline.choose relIn).withCoins P
    have hc (x : Stmt) (y : Option Out) (z : WitOut) :
        relationKSFailEvent relIn relOut (x, relIn.chooseWitness x, y, z) ↔ base (x, y, z) := by
      simp only [relationKSFailEvent_iff, Set.forall_mem_chooseWitness_notMem_iff, base]
    have he : Pr{let a ← (V.adaptiveKnowledgeSoundnessExp init impl
        (Extractor.Straightline.choose relIn).withCoins P)}[relationKSFailEvent relIn relOut a] =
        Pr{let a ← V.adaptiveRelationSoundnessExp init impl P}[base a] := by
      rw [← hm]
      simp only [adaptiveKnowledgeSoundnessExp, AdaptiveGame.runWithExtractor,
        AdaptiveGame.execute, simulateQ_bind, simulateQ_pure,
        Extractor.Straightline.simulateQ_withCoins, Extractor.Straightline.choose,
        Extractor.Straightline.ofTranscript, OptionT.run_mk, simulateQ_pure,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_bind, map_pure,
        bind_assoc, pure_bind, hc]
    exact he.le.trans (h t P hP)

end Verifier

section FixedProver

variable {ι κ Stmt Aux Out WitOut : Type} {src : OracleSpec ι} {dst : OracleSpec κ}
  {n : ℕ} {pSpec : ProtocolSpec n}

/-- Route a prover's oracle queries through `route`, leaving its messages and state unchanged. -/
def mapProverOracles (route : QueryImpl src (OracleComp dst))
    (P : Prover src Stmt Aux Out WitOut pSpec) : Prover dst Stmt Aux Out WitOut pSpec where
  PrvState := P.PrvState
  input := P.input
  sendMessage i s := simulateQ route (P.sendMessage i s)
  receiveChallenge i s := simulateQ route (P.receiveChallenge i s)
  output s := simulateQ route (P.output s)

/-- Interpreting a routed prover equals interpreting the original prover with the composed
handler. -/
theorem simulateQ_run_mapProverOracles {m : Type → Type} [Monad m] [LawfulMonad m]
    (route : QueryImpl src (OracleComp dst)) (impl : QueryImpl src m) (impl' : QueryImpl dst m)
    (challenges : QueryImpl [pSpec.Challenge]ₒ m)
    (hRoute : ∀ q, simulateQ impl' (route q) = impl q)
    (P : Prover src Stmt Aux Out WitOut pSpec) (stmt : Stmt) (aux : Aux) :
    simulateQ (impl' + challenges) ((mapProverOracles route P).run stmt aux) =
      simulateQ (impl + challenges) (P.run stmt aux) := by
  have hComp {α : Type} (oa : OracleComp src α) :
      simulateQ impl' (simulateQ route oa) = simulateQ impl oa := by
    rw [← QueryImpl.simulateQ_compose]
    exact congrArg (fun handler => simulateQ handler oa) (QueryImpl.ext hRoute)
  have hRound (i : Fin (n + 1)) :
      simulateQ (impl' + challenges) ((mapProverOracles route P).runToRound i stmt aux) =
        simulateQ (impl + challenges) (P.runToRound i stmt aux) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      simp only [Prover.runToRound, Fin.induction_succ] at ih ⊢
      simp only [Prover.processRound, simulateQ_bind, ih]
      refine bind_congr fun ⟨tr, s⟩ => ?_
      split
      · simp [mapProverOracles, hComp, QueryImpl.simulateQ_add_liftM_left, simulateQ_bind]
        congr 1
      · simp [mapProverOracles, hComp, QueryImpl.simulateQ_add_liftM_left]
  simp only [Prover.run, simulateQ_bind, hRound]
  refine bind_congr fun ⟨tr, s⟩ => ?_
  simp [mapProverOracles, hComp, QueryImpl.simulateQ_add_liftM_left]

private theorem run_mapProverOracles_inr
    {ι Stmt Aux Out WitOut : Type} {oSpec : OracleSpec ι} {n : ℕ}
    {pSpec : ProtocolSpec n} (P : Prover oSpec Stmt Aux Out WitOut pSpec)
    (stmt : Stmt) (aux : Aux) :
    (mapProverOracles (dst := unifSpec + oSpec)
      ⟨fun q => query (spec := unifSpec + oSpec) (.inr q)⟩ P).run stmt aux =
      (P.run stmt aux).insertLeft (c := unifSpec) := by
  let left : QueryImpl (unifSpec + oSpec)
      (OracleComp ((unifSpec + oSpec) + [pSpec.Challenge]ₒ)) :=
    ⟨fun q => query (spec := (unifSpec + oSpec) + [pSpec.Challenge]ₒ) (.inl q)⟩
  let right : QueryImpl [pSpec.Challenge]ₒ
      (OracleComp ((unifSpec + oSpec) + [pSpec.Challenge]ₒ)) :=
    ⟨fun q => query (spec := (unifSpec + oSpec) + [pSpec.Challenge]ₒ) (.inr q)⟩
  have hid : left + right = QueryImpl.id' _ := by
    ext q : 1
    cases q <;> rfl
  have h := simulateQ_run_mapProverOracles
    ⟨fun q => query (spec := unifSpec + oSpec) (.inr q)⟩
    ⟨fun q => query (spec := (unifSpec + oSpec) + [pSpec.Challenge]ₒ) (.inl (.inr q))⟩
    left right (fun q => by simp [left]) P stmt aux
  rw [hid, simulateQ_id'] at h
  exact h

end FixedProver

section PrivateCoins

namespace AdaptiveProver

variable {ι κ Stmt Out WitOut : Type} {oSpec : OracleSpec ι} {privateSpec : OracleSpec κ}
  {n : ℕ} {pSpec : ProtocolSpec n}

/-- The oracles of a uniform-coin adversary run. -/
local notation "RunSpec" => (unifSpec + oSpec) + [pSpec.Challenge]ₒ

/-- Compile an adversary's custom private sampler to uniform private coins. Each private
request runs `sampler` on `unifSpec`; public queries pass through unchanged. -/
def normalizePrivateCoins (sampler : QueryImpl privateSpec ProbComp)
    (P : AdaptiveProver (privateSpec + oSpec) Stmt Out WitOut pSpec) :
    AdaptiveProver (unifSpec + oSpec) Stmt Out WitOut pSpec where
  Aux := P.Aux
  choose := OracleComp.normalizePrivateCoins sampler P.choose
  prover := mapProverOracles (privateCoinsImpl sampler) P.prover

/-- Forward the public and private-coin queries of a run to the left summand. -/
@[simps]
private def runLeft : QueryImpl (unifSpec + oSpec) (OracleComp RunSpec) where
  toFun q := liftM ((RunSpec).query (.inl q))

/-- Forward the verifier messages of a run to the right summand. -/
@[simps]
private def runRight : QueryImpl [pSpec.Challenge]ₒ (OracleComp RunSpec) where
  toFun q := liftM ((RunSpec).query (.inr q))

/-- Route a whole adversary run: compile private requests with `sampler`, and forward public
queries and verifier messages unchanged. -/
def privateCoinsRunImpl (sampler : QueryImpl privateSpec ProbComp) :
    QueryImpl ((privateSpec + oSpec) + [pSpec.Challenge]ₒ) (OracleComp RunSpec) :=
  (⟨fun q => liftCompLeft (extraSpec := [pSpec.Challenge]ₒ)
      (privateCoinsImpl (publicSpec := oSpec) sampler q)⟩ :
      QueryImpl (privateSpec + oSpec) (OracleComp RunSpec)) +
    (⟨fun q => liftM ((RunSpec).query (.inr q))⟩ :
      QueryImpl [pSpec.Challenge]ₒ (OracleComp RunSpec))

private theorem runLeft_add_runRight :
    (runLeft (oSpec := oSpec) (pSpec := pSpec) + runRight (oSpec := oSpec) (pSpec := pSpec)) =
      QueryImpl.id' RunSpec := by
  ext q : 1
  rcases q with q | q <;> rfl

private theorem simulateQ_runLeft {α : Type} (x : OracleComp (unifSpec + oSpec) α) :
    simulateQ (runLeft (pSpec := pSpec)) x =
      liftCompLeft (extraSpec := [pSpec.Challenge]ₒ) x := by
  rw [← QueryImpl.simulateQ_add_liftComp_left _ (runRight (oSpec := oSpec) (pSpec := pSpec)) x,
    runLeft_add_runRight, simulateQ_id']
  rfl

/-- The compiled adversary runs the original adversary with private requests compiled. -/
theorem run_normalizePrivateCoins (sampler : QueryImpl privateSpec ProbComp)
    (P : AdaptiveProver (privateSpec + oSpec) Stmt Out WitOut pSpec) :
    (P.normalizePrivateCoins sampler).run = simulateQ (privateCoinsRunImpl sampler) P.run := by
  have hProver (stmt : Stmt) (aux : P.Aux) :
      (mapProverOracles (privateCoinsImpl sampler) P.prover).run stmt aux =
        simulateQ (privateCoinsRunImpl sampler) (P.prover.run stmt aux) := by
    have h := simulateQ_run_mapProverOracles (m := OracleComp RunSpec)
      (privateCoinsImpl (publicSpec := oSpec) sampler)
      ⟨fun q => liftCompLeft (extraSpec := [pSpec.Challenge]ₒ)
        (privateCoinsImpl (publicSpec := oSpec) sampler q)⟩
      runLeft runRight (fun _ => simulateQ_runLeft _) P.prover stmt aux
    rw [runLeft_add_runRight, simulateQ_id'] at h
    rw [h]
    rfl
  have hChoose :
      liftCompLeft (extraSpec := [pSpec.Challenge]ₒ)
          (OracleComp.normalizePrivateCoins sampler P.choose) =
        simulateQ (privateCoinsRunImpl sampler)
          (liftCompLeft (extraSpec := [pSpec.Challenge]ₒ) P.choose) := by
    rw [OracleComp.normalizePrivateCoins, ← simulateQ_runLeft, ← QueryImpl.simulateQ_compose,
      privateCoinsRunImpl, liftCompLeft, QueryImpl.simulateQ_add_liftComp_left]
    congr 1
  simp only [liftCompLeft] at hChoose
  simp only [run, normalizePrivateCoins]
  rw [hChoose]
  simp only [simulateQ_bind, simulateQ_pure, hProver]

/-- Running a program rewritten by `privateCoinsRunImpl sampler` with uniform coins equals
running the original program with `sampler`. -/
theorem simulateQ_privateCoinsRunImpl {σ α : Type}
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (sampler : QueryImpl privateSpec ProbComp)
    (challenges : QueryImpl [pSpec.Challenge]ₒ (StateT σ ProbComp))
    (x : OracleComp ((privateSpec + oSpec) + [pSpec.Challenge]ₒ) α) :
    simulateQ (((QueryImpl.id' unifSpec).addLift impl : QueryImpl _ (StateT σ ProbComp)) +
        challenges) (simulateQ (privateCoinsRunImpl sampler) x) =
      simulateQ ((sampler.addLift impl : QueryImpl _ (StateT σ ProbComp)) + challenges) x := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  ext q : 1
  rcases q with q | q
  · have h := simulateQ_normalizePrivateCoins impl sampler
      (liftM ((privateSpec + oSpec).query q) : OracleComp (privateSpec + oSpec) _)
    simp only [OracleComp.normalizePrivateCoins, simulateQ_spec_query] at h
    have hLeft : (((QueryImpl.id' unifSpec).addLift impl : QueryImpl _ (StateT σ ProbComp)) +
        challenges) ∘ₛ runLeft (pSpec := pSpec) =
        ((QueryImpl.id' unifSpec).addLift impl : QueryImpl _ (StateT σ ProbComp)) := by
      ext t : 1
      rw [QueryImpl.apply_compose, runLeft_apply, simulateQ_spec_query, QueryImpl.add_apply_inl]
    rw [QueryImpl.apply_compose]
    change simulateQ _ (liftCompLeft (extraSpec := [pSpec.Challenge]ₒ)
      (privateCoinsImpl (publicSpec := oSpec) sampler q)) = _
    rw [← simulateQ_runLeft, ← QueryImpl.simulateQ_compose, hLeft, h]
    rfl
  · rw [QueryImpl.apply_compose]
    change simulateQ _ (liftM ((RunSpec).query (.inr q))) = _
    rw [simulateQ_spec_query, QueryImpl.add_apply_inr]
    rfl

/-- Compiling a custom sampler leaves the interpreted adversary run unchanged: running the
compiled adversary with uniform coins equals running the original with `sampler`. -/
theorem simulateQ_run_normalizePrivateCoins {σ : Type}
    (impl : QueryImpl oSpec (StateT σ ProbComp)) (sampler : QueryImpl privateSpec ProbComp)
    (challenges : QueryImpl [pSpec.Challenge]ₒ (StateT σ ProbComp))
    (P : AdaptiveProver (privateSpec + oSpec) Stmt Out WitOut pSpec) :
    simulateQ (((QueryImpl.id' unifSpec).addLift impl : QueryImpl _ (StateT σ ProbComp)) +
        challenges) (P.normalizePrivateCoins sampler).run =
      simulateQ ((sampler.addLift impl : QueryImpl _ (StateT σ ProbComp)) + challenges)
        P.run := by
  rw [run_normalizePrivateCoins, simulateQ_privateCoinsRunImpl]

/-- Compiling a custom sampler keeps the adversary's log of `oSpec` queries: the compiled run
logs the same public queries as the original run. -/
theorem publicLog_withQueryLog_run_normalizePrivateCoins
    (sampler : QueryImpl privateSpec ProbComp)
    (P : AdaptiveProver (privateSpec + oSpec) Stmt Out WitOut pSpec) :
    (fun z => (z.1, z.2.fst.snd)) <$> (P.normalizePrivateCoins sampler).run.withQueryLog =
      simulateQ (privateCoinsRunImpl sampler)
        ((fun z => (z.1, z.2.fst.snd)) <$> P.run.withQueryLog) := by
  rw [run_normalizePrivateCoins]
  refine withQueryLog_simulateQ_project _ (fun l => l.fst.snd) (fun l => l.fst.snd) rfl rfl
    (fun _ _ => by simp only [QueryLog.fst_append, QueryLog.snd_append])
    (fun _ _ => by simp only [QueryLog.fst_append, QueryLog.snd_append]) ?_ P.run
  rintro ((q | q) | q)
  · change (fun z => (z.1, z.2.fst.snd)) <$>
        (liftCompLeft (extraSpec := [pSpec.Challenge]ₒ)
          (liftComp (sampler q) (unifSpec + oSpec))).withQueryLog = _
    rw [liftCompLeft, withQueryLog_liftComp_left]
    simp only [Functor.map_map, QueryLog.fst_inl]
    have h := congrArg (liftCompLeft (extraSpec := [pSpec.Challenge]ₒ))
      (snd_withQueryLog_liftComp_left (publicSpec := oSpec) (sampler q))
    simp only [liftCompLeft, liftComp_map] at h
    refine Eq.trans ?_ (h.trans ?_)
    · rfl
    · simp [privateCoinsRunImpl, privateCoinsImpl, QueryLog.fst, QueryLog.snd, liftCompLeft]
  · change (fun z => (z.1, z.2.fst.snd)) <$>
        (liftCompLeft (extraSpec := [pSpec.Challenge]ₒ)
          (liftM ((unifSpec + oSpec).query (.inr q)) :
            OracleComp (unifSpec + oSpec) _)).withQueryLog = _
    rw [← simulateQ_runLeft, simulateQ_spec_query]
    simp [runLeft, privateCoinsRunImpl, privateCoinsImpl, withQueryLog_query, QueryLog.fst,
      QueryLog.snd]
    rfl
  · change (fun z => (z.1, z.2.fst.snd)) <$>
        (liftM ((RunSpec).query (.inr q)) : OracleComp RunSpec _).withQueryLog = _
    simp [privateCoinsRunImpl, withQueryLog_query, QueryLog.fst, QueryLog.snd]

/-- Compiling a custom sampler preserves every budget on selected public queries. -/
theorem IsQueryBound.normalizePrivateCoins (sampler : QueryImpl privateSpec ProbComp)
    (counts : ι → Prop) [DecidablePred counts]
    {P : AdaptiveProver (privateSpec + oSpec) Stmt Out WitOut pSpec} {t : ℕ}
    (h : P.IsQueryBound (publicQuerySelector counts) t) :
    (P.normalizePrivateCoins sampler).IsQueryBound (publicQuerySelector counts) t := by
  unfold IsQueryBound at h ⊢
  rw [run_normalizePrivateCoins]
  apply h.simulateQ_of_step
  · intro q hq
    rcases q with (q | q) | q
    · exact hq.elim
    · change (liftCompLeft (extraSpec := [pSpec.Challenge]ₒ)
        (liftM ((unifSpec + oSpec).query (.inr q)) :
          OracleComp (unifSpec + oSpec) _)).IsQueryBoundP _ 1
      rw [← simulateQ_runLeft, simulateQ_spec_query]
      simp [runLeft, runQuerySelector, publicQuerySelector, isQueryBoundP_query_iff]
    · exact hq.elim
  · intro q hq
    rcases q with (q | q) | q
    · change (liftCompLeft (extraSpec := [pSpec.Challenge]ₒ)
        (privateCoinsImpl (publicSpec := oSpec) sampler (.inl q))).IsQueryBoundP
        (runQuerySelector (publicQuerySelector (κ := ℕ) counts)) 0
      rw [← simulateQ_runLeft]
      refine (isQueryBoundP_lift_private counts (sampler q)).simulateQ_of_step ?_ ?_ <;>
        intro u hu <;> rcases u with u | u <;>
        simp_all [runLeft, runQuerySelector, publicQuerySelector, isQueryBoundP_query_iff]
    · change (liftCompLeft (extraSpec := [pSpec.Challenge]ₒ)
        (liftM ((unifSpec + oSpec).query (.inr q)) :
          OracleComp (unifSpec + oSpec) _)).IsQueryBoundP _ 0
      rw [← simulateQ_runLeft, simulateQ_spec_query]
      simpa [runLeft, runQuerySelector, publicQuerySelector, isQueryBoundP_query_iff] using hq
    · change (liftM ((RunSpec).query (.inr q)) : OracleComp RunSpec _).IsQueryBoundP _ 0
      simp [runQuerySelector, isQueryBoundP_query_iff]

end AdaptiveProver

namespace Verifier

variable {ι κ σ Stmt Out WitOut : Type} {oSpec : OracleSpec ι} {privateSpec : OracleSpec κ}
  {n : ℕ} {pSpec : ProtocolSpec n} [∀ i, SampleableType (pSpec.Challenge i)]
  (V : Verifier oSpec Stmt Out pSpec)
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

/-- An adversary with a custom private sampler is a uniform-coin adversary: its compiled
form has the same soundness experiment, interpreted with `sampler`. -/
theorem adaptiveSoundnessExp_normalizePrivateCoins (sampler : QueryImpl privateSpec ProbComp)
    (P : AdaptiveProver (privateSpec + oSpec) Stmt Out WitOut pSpec) :
    V.adaptiveSoundnessExp init impl (P.normalizePrivateCoins sampler) =
      AdaptiveGame.run init (sampler + impl + challengeQueryImpl) P.run
        (fun (x, tr, _) => liftCompLeft (liftCompRight (V.run x tr).run))
        (fun a out => out.map (a.1, ·)) := by
  have h := AdaptiveProver.simulateQ_run_normalizePrivateCoins impl sampler
    ((challengeQueryImpl (pSpec := pSpec)).liftTarget (StateT σ ProbComp)) P
  simp only [QueryImpl.addLift_def, QueryImpl.liftTarget_self] at h
  simp only [adaptiveSoundnessExp, AdaptiveGame.run, QueryImpl.add_lift_right,
    QueryImpl.add_lift_left, simulateQ_bind, simulateQ_pure, h, liftCompLeft, liftCompRight,
    QueryImpl.simulateQ_add_liftComp_left, QueryImpl.simulateQ_add_liftComp_right]

/-- A query-bounded soundness guarantee for uniform-coin adversaries also bounds adversaries
that use any private sampler, with the same public-query budget. -/
theorem adaptiveSoundnessQueryBounded.apply_sampler {langIn : Set Stmt} {langOut : Set Out}
    {counts : ι → Prop} [DecidablePred counts] {t : ℕ} {error : ENNReal}
    (h : V.adaptiveSoundnessQueryBounded init impl langIn langOut counts t error)
    (sampler : QueryImpl privateSpec ProbComp)
    (P : AdaptiveProver (privateSpec + oSpec) Stmt Out WitOut pSpec)
    (hP : P.IsQueryBound (publicQuerySelector counts) t) :
    Pr{let out ← AdaptiveGame.run init (sampler + impl + challengeQueryImpl) P.run
        (fun (x, tr, _) => liftCompLeft (liftCompRight (V.run x tr).run))
        (fun a out => out.map (a.1, ·))}[nargSoundFailEvent langIn langOut out] ≤ error := by
  rw [← adaptiveSoundnessExp_normalizePrivateCoins]
  exact h WitOut _ (AdaptiveProver.IsQueryBound.normalizePrivateCoins sampler counts hP)

omit [∀ i, SampleableType (pSpec.Challenge i)] in
private theorem runWithExtractor_publicLog {κ' Wit : Type} {spec : OracleSpec κ'}
    (H : QueryImpl ((spec + oSpec) + [pSpec.Challenge]ₒ) (StateT σ ProbComp))
    (extractorImpl : QueryImpl (unifSpec + oSpec) (StateT σ ProbComp))
    (extract : Extractor.StraightlineWithCoins oSpec Stmt Wit WitOut pSpec)
    (Q : OracleComp ((spec + oSpec) + [pSpec.Challenge]ₒ) (Stmt × FullTranscript pSpec × WitOut))
    (verify : Stmt × FullTranscript pSpec × WitOut →
      OracleComp ((spec + oSpec) + [pSpec.Challenge]ₒ) (Option Out × QueryLog oSpec)) :
    AdaptiveGame.runWithExtractor init H extractorImpl Q.withQueryLog
      (fun a => verify a.1)
      (fun ((x, tr, wOut), logP) (_, logV) => extract x wOut tr logP.fst.publicQueries logV)
      (fun ((x, _, wOut), _) (out, _) wIn => (x, wIn, out, wOut)) =
    AdaptiveGame.runWithExtractor init H extractorImpl
      ((fun z => (z.1, z.2.fst.snd)) <$> Q.withQueryLog)
      (fun a => verify a.1)
      (fun ((x, tr, wOut), logP) (_, logV) => extract x wOut tr logP logV)
      (fun ((x, _, wOut), _) (out, _) wIn => (x, wIn, out, wOut)) := by
  simp only [AdaptiveGame.runWithExtractor, AdaptiveGame.execute, simulateQ_bind, simulateQ_pure,
    bind_assoc, pure_bind, bind_map_left]

/-- An adversary with a custom private sampler is a uniform-coin adversary for knowledge
soundness: its compiled form has the same extraction experiment, interpreted with `sampler`.
The extractor receives the same public query log. -/
theorem adaptiveKnowledgeSoundnessExp_normalizePrivateCoins {Wit : Type}
    (extract : Extractor.StraightlineWithCoins oSpec Stmt Wit WitOut pSpec)
    (sampler : QueryImpl privateSpec ProbComp)
    (P : AdaptiveProver (privateSpec + oSpec) Stmt Out WitOut pSpec) :
    V.adaptiveKnowledgeSoundnessExp init impl extract
        (P.normalizePrivateCoins sampler) =
      AdaptiveGame.runWithExtractor init (sampler + impl + challengeQueryImpl)
        ((QueryImpl.id' unifSpec).addLift impl)
        P.run.withQueryLog
        (fun ((x, tr, _), _) => liftCompLeft (liftCompRight (V.run x tr).run.withQueryLog))
        (fun ((x, tr, wOut), logP) (_, logV) => extract x wOut tr logP.fst.publicQueries logV)
        (fun ((x, _, wOut), _) (out, _) wIn => (x, wIn, out, wOut)) := by
  have h : ∀ {α : Type} (x : OracleComp ((privateSpec + oSpec) + [pSpec.Challenge]ₒ) α), _ :=
    fun x => AdaptiveProver.simulateQ_privateCoinsRunImpl impl sampler
      ((challengeQueryImpl (pSpec := pSpec)).liftTarget (StateT σ ProbComp)) x
  simp only [QueryImpl.addLift_def, QueryImpl.liftTarget_self] at h
  unfold adaptiveKnowledgeSoundnessExp
  rw [runWithExtractor_publicLog (verify := fun a =>
      liftCompLeft (liftCompRight (V.run a.1 a.2.1).run.withQueryLog)),
    runWithExtractor_publicLog (verify := fun a =>
      liftCompLeft (liftCompRight (V.run a.1 a.2.1).run.withQueryLog)),
    AdaptiveProver.publicLog_withQueryLog_run_normalizePrivateCoins]
  simp only [AdaptiveGame.runWithExtractor, AdaptiveGame.execute, QueryImpl.add_lift_right,
    QueryImpl.add_lift_left, simulateQ_bind, simulateQ_pure, h, liftCompLeft, liftCompRight,
    QueryImpl.simulateQ_add_liftComp_left, QueryImpl.simulateQ_add_liftComp_right]

end Verifier

end PrivateCoins

namespace Verifier

variable {ι σ Stmt Out : Type} {oSpec : OracleSpec ι}
  {n : ℕ} {pSpec : ProtocolSpec n} [∀ i, SampleableType (pSpec.Challenge i)]
  (V : Verifier oSpec Stmt Out pSpec)
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

/-- A constant chooser makes the same execution as the fixed-statement reduction game. -/
theorem adaptiveSoundnessExp_fixed {Aux WitOut : Type} (stmt : Stmt) (aux : Aux)
    (P : Prover (unifSpec + oSpec) Stmt Aux Out WitOut pSpec) :
    V.adaptiveSoundnessExp init impl (AdaptiveProver.fixed stmt aux P) =
      (fun out : Option ((FullTranscript pSpec × Out × WitOut) × Out) =>
        out.map (fun result => (stmt, result.2))) <$>
        (do StateT.run' (simulateQ
          (QueryImpl.id' unifSpec + impl + challengeQueryImpl)
          ((Reduction.mk P V.liftOracles).run stmt aux).run) (← init)) := by
  rw [Reduction.run_run_eq_bind]
  simp only [adaptiveSoundnessExp, AdaptiveGame.run, AdaptiveProver.run, AdaptiveProver.fixed,
    liftCompLeft, Verifier.liftOracles,
    liftComp_pure, pure_bind, simulateQ_bind, simulateQ_pure, bind_assoc,
    StateT.run'_eq, map_bind, StateT.run_bind, StateT.run_pure, Functor.map_map]
  congr 1
  funext st
  congr 1
  funext a
  congr 1
  funext v
  cases v.1 <;> rfl

/-- Ordinary soundness is equivalent to adaptive soundness for constant choosers whose
prover uses the public oracles. -/
theorem soundness_iff_adaptiveSoundness_fixed (langIn : Set Stmt) (langOut : Set Out)
    (error : ℝ≥0) :
    V.soundness init impl langIn langOut error ↔
      V.adaptiveSoundness init impl langIn langOut
        (fun WitOut A => ∃ (Aux : Type) (stmt : Stmt) (aux : Aux)
          (P : Prover oSpec Stmt Aux Out WitOut pSpec),
          A = AdaptiveProver.fixed stmt aux P) error := by
  let combined := QueryImpl.id' unifSpec + impl
  let challenges : QueryImpl [pSpec.Challenge]ₒ (StateT σ ProbComp) :=
    challengeQueryImpl.liftTarget _
  have hEvent (stmt : Stmt) {Aux WitOut : Type} (aux : Aux)
      (P : Prover oSpec Stmt Aux Out WitOut pSpec) :
      let A := AdaptiveProver.fixed stmt aux P
      Pr{let out ← V.adaptiveSoundnessExp (WitOut := WitOut) init impl A}[
        nargSoundFailEvent langIn langOut out] =
      Pr{let ⟨_, stmtOut⟩ ← OptionT.mk do
        StateT.run' (simulateQ (impl + challengeQueryImpl)
          ((Reduction.mk P V).run stmt aux).run) (← init)}[stmt ∉ langIn ∧ stmtOut ∈ langOut] := by
    dsimp only
    let fixed := AdaptiveProver.fixed stmt aux P
    let A : AdaptiveProver (unifSpec + oSpec) Stmt Out WitOut pSpec := fixed
    let lifted : Prover (unifSpec + oSpec) Stmt Aux Out WitOut pSpec :=
      mapProverOracles ⟨fun q => query (spec := unifSpec + oSpec) (.inr q)⟩ P
    have hFixed : A = AdaptiveProver.fixed stmt aux lifted := by
      simp [A, fixed, AdaptiveProver.fixed, liftCompRight]
      rfl
    have hRun : simulateQ (combined + challenges) (lifted.run stmt aux) =
        simulateQ (impl + challenges) (P.run stmt aux) := by
      apply simulateQ_run_mapProverOracles
      intro q
      simp [combined]
    have hReduction :
        simulateQ (combined + challenges) ((Reduction.mk lifted V.liftOracles).run stmt aux).run =
          simulateQ (impl + challenges) ((Reduction.mk P V).run stmt aux).run := by
      rw [Reduction.run_run_eq_bind, Reduction.run_run_eq_bind]
      simp only [simulateQ_bind, hRun, Verifier.run, Verifier.liftOracles, OptionT.run_mk,
        QueryImpl.simulateQ_add_liftComp_left, simulateQ_pure]
      simp only [combined, QueryImpl.add_lift_left, QueryImpl.simulateQ_add_liftComp_right]
    change Pr{let out ← V.adaptiveSoundnessExp init impl A}[
      nargSoundFailEvent langIn langOut out] = _
    rw [hFixed, adaptiveSoundnessExp_fixed, prEvent_map, OptionT.prEvent_mk]
    simp only [combined, QueryImpl.add_lift_right] at hReduction ⊢
    rw [hReduction]
    simp only [challenges]
    congr 2
    funext out
    cases out <;> simp [nargSoundFailEvent]
  constructor
  · intro h WitOut A hA
    obtain ⟨Aux, stmt, aux, P, rfl⟩ := hA
    rw [hEvent stmt aux P]
    by_cases hStmt : stmt ∉ langIn
    · simpa only [hStmt, not_false_eq_true, true_and, QueryImpl.addLift_def,
        QueryImpl.add_lift_right, QueryImpl.liftTarget_self] using h Aux WitOut aux P stmt hStmt
    · rw [OptionT.prEvent_mk]
      refine (prEvent_mono _ _ (fun _ => False) (fun out ho => ?_)).trans ?_
      · cases out <;> simp_all
      · simp
  · intro h Aux WitOut aux P stmt hStmt
    let fixed := AdaptiveProver.fixed stmt aux P
    have hA := h WitOut fixed ⟨Aux, stmt, aux, P, rfl⟩
    rw [hEvent stmt aux P] at hA
    simpa only [hStmt, not_false_eq_true, true_and, QueryImpl.addLift_def, QueryImpl.add_lift_right,
      QueryImpl.liftTarget_self] using hA

end Verifier

namespace AdaptiveProver

variable {ι Stmt Proof Out : Type} {spec : OracleSpec ι}

local instance : ProverOnly (⟨!v[.P_to_V], !v[Proof]⟩ : ProtocolSpec 1) where
  prover_first' := rfl

local instance : ∀ i, SampleableType ((⟨!v[.P_to_V], !v[Proof]⟩ : ProtocolSpec 1).Challenge i) :=
  fun i => isEmptyElim i

/-- Treat a NARG adversary as a one-message prover by sending the NARG string it has already
generated in its chooser phase. The message phase uses no queries. The prover returns
a dummy output statement; the verifier supplies the output used by the experiment. -/
def ofNARG [Inhabited Out] (P : OracleComp spec (Stmt × Proof)) :
    AdaptiveProver spec Stmt Out Unit (⟨!v[.P_to_V], !v[Proof]⟩ : ProtocolSpec 1) where
  Aux := Proof
  choose := P
  prover :=
    { PrvState := fun _ => Proof
      input := Prod.snd
      sendMessage := fun i π => by
        have hi : i = ⟨0, rfl⟩ := Subtype.ext (Fin.eq_zero _)
        subst i
        exact pure (π, π)
      receiveChallenge := fun i => isEmptyElim i
      output := fun _ => pure (default, ()) }

theorem run_ofNARG [Inhabited Out] (P : OracleComp spec (Stmt × Proof)) :
    (ofNARG (Out := Out) P).run =
      (fun a => (a.1, Fin.cons a.2 (fun i => i.elim0), ())) <$>
        liftComp P (spec + [(⟨!v[.P_to_V], !v[Proof]⟩ : ProtocolSpec 1).Challenge]ₒ'
          challengeOracleInterface) := by
  unfold run
  simp only [Prover.run_of_prover_first, ofNARG, monadLift_pure, liftComp_pure,
    map_pure, bind_pure_comp]
  congr 1
  funext a
  congr 2
  funext i
  exact Fin.eq_zero i ▸ rfl

/-- The embedding of a NARG adversary preserves its public-query budget. -/
theorem isQueryBound_ofNARG [Inhabited Out] (P : OracleComp spec (Stmt × Proof))
    (counts : ι → Prop) [DecidablePred counts] (t : ℕ)
    (hP : P.IsQueryBoundP counts t) : (ofNARG (Out := Out) P).IsQueryBound counts t := by
  rw [IsQueryBound, run_ofNARG]
  simp only [isQueryBoundP_map_iff]
  rw [liftComp_def]
  let target := spec + [(⟨!v[.P_to_V], !v[Proof]⟩ : ProtocolSpec 1).Challenge]ₒ'
    challengeOracleInterface
  apply hP.simulateQ_of_step
  · intro q _
    change (liftM (target.query (.inl q)) : OracleComp target _).IsQueryBoundP
      (runQuerySelector counts) 1
    simp [isQueryBoundP_query_iff]
  · intro q hq
    change (liftM (target.query (.inl q)) : OracleComp target _).IsQueryBoundP
      (runQuerySelector counts) 0
    simp [isQueryBoundP_query_iff, runQuerySelector, hq]

end AdaptiveProver

namespace Verifier

variable {ι σ Stmt Proof Out : Type} {oSpec : OracleSpec ι}
  [Inhabited Out]
  (V : NonInteractiveVerifier Proof oSpec Stmt Out)
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

/-- The one-message interactive game on an embedded NARG adversary is the NARG experiment. -/
theorem adaptiveSoundnessExp_ofNARG
    (P : OracleComp (unifSpec + oSpec) (Stmt × Proof)) :
    V.adaptiveSoundnessExp init impl (AdaptiveProver.ofNARG P) =
      adaptiveNARGSoundnessExp init impl V.toNARG P := by
  simp only [adaptiveSoundnessExp, adaptiveNARGSoundnessExp, Verifier.toNARG, AdaptiveGame.run,
    AdaptiveProver.run_ofNARG, liftCompLeft, liftCompRight, bind_map_left, simulateQ_bind,
    simulateQ_pure]
  simp only [QueryImpl.addLift_def, QueryImpl.add_lift_left, QueryImpl.add_lift_right,
    QueryImpl.liftTarget_self]
  simp only [QueryImpl.simulateQ_add_liftComp_left, QueryImpl.simulateQ_add_liftComp_right]

end Verifier

namespace Verifier

variable {ι σ Stmt Out Wit WitOut : Type} {oSpec : OracleSpec ι}
  {n : ℕ} {pSpec : ProtocolSpec n} [∀ i, SampleableType (pSpec.Challenge i)]
  (V : Verifier oSpec Stmt Out pSpec)
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

/-- Embed a public-oracle extractor into the combined legacy interface, exposing only public
queries from the legacy logs. -/
def _root_.Extractor.Straightline.forCombinedOracles
    (extract : Extractor.Straightline oSpec Stmt Wit WitOut pSpec) :
    Extractor.Straightline (unifSpec + oSpec) Stmt Wit WitOut pSpec :=
  fun x wOut tr logP logV =>
    OptionT.mk (liftCompRight (extract x wOut tr logP.publicQueries logV.publicQueries).run)

/-- For a fixed chooser, the named adaptive extractor has exactly the same failure probability
as the ordinary straightline extractor. -/
theorem adaptiveKnowledgeSoundness_fixed_probability
    (relIn : Set (Stmt × Wit)) (relOut : Set (Out × WitOut))
    (extract : Extractor.Straightline oSpec Stmt Wit WitOut pSpec)
    {Aux : Type} (stmt : Stmt) (aux : Aux)
    (P : Prover (unifSpec + oSpec) Stmt Aux Out WitOut pSpec) :
    Pr{let out ← (V.adaptiveKnowledgeSoundnessExp init impl extract.withCoins
      (AdaptiveProver.fixed stmt aux P))}[relationKSFailEvent relIn relOut out] =
    let pImpl := QueryImpl.id' unifSpec + impl + challengeQueryImpl (pSpec := pSpec)
    let exec := do
      let ⟨⟨⟨transcript, ⟨_, witOut⟩⟩, stmtOut⟩, proveQueryLog, verifyQueryLog⟩
        ← (Reduction.mk P V.liftOracles).runWithLog stmt aux
      let wit ← OptionT.lift (liftCompLeft
        (Extractor.Straightline.forCombinedOracles extract stmt witOut transcript
          proveQueryLog.fst verifyQueryLog).run)
      return (stmt, wit, stmtOut, witOut)
    Pr{let ⟨x, wit, out, outWit⟩ ← OptionT.mk do
      (simulateQ pImpl exec.run).run' (← init)}[
        (∀ w ∈ wit, (x, w) ∉ relIn) ∧ (out, outWit) ∈ relOut] := by
  have hP : (AdaptiveProver.fixed stmt aux P).run.withQueryLog =
      (fun a => ((stmt, a.1.1, a.1.2.2), a.2)) <$> P.runWithLog stmt aux := by
    simp only [AdaptiveProver.fixed, AdaptiveProver.run, liftComp_pure, pure_bind,
      bind_pure_comp, Prover.runWithLog, withQueryLog, simulateQ_map, WriterT.run_map]
    rfl
  have hV (tr : FullTranscript pSpec) :
      (simulateQ loggingOracle
        ((V.liftOracles (targetSpec := unifSpec + oSpec)).run stmt tr)).run =
        (fun a => (a.1, QueryLog.inr a.2)) <$>
          liftCompRight (V.run stmt tr).run.withQueryLog := by
    change (liftCompRight (V.run stmt tr).run).withQueryLog = _
    simp only [liftCompRight, withQueryLog_liftComp_right, map_eq_pure_bind]
  rw [OptionT.prEvent_mk]
  simp only [adaptiveKnowledgeSoundnessExp, AdaptiveGame.runWithExtractor, AdaptiveGame.execute,
    hP, bind_map_left, monadLift_self, Reduction.runWithLog,
    OptionT.run_bind, OptionT.lift, ← monadLift_liftM_OptionT, OptionT.run_monadLift, Option.elimM,
    Option.elim_some, OptionT.run_pure, hV, Option.getM, bind_assoc, simulateQ_bind,
    StateT.run'_bind', simulateQ_pure, pure_bind]
  simp only [QueryImpl.add_lift_right, QueryImpl.add_lift_left, liftCompLeft, liftCompRight,
    ← liftComp_eq_liftM, QueryImpl.simulateQ_add_liftComp_left,
    QueryImpl.simulateQ_add_liftComp_right,
    simulateQ_map, StateT.run_map, bind_map_left, QueryLog.publicQueries]
  -- Compare the extraction event after each of the three common stateful draws.
  apply prEvent_bind_congr
  intro state
  apply prEvent_bind_congr
  intro proverResult
  apply prEvent_bind_congr
  rintro ⟨⟨out, log⟩, state'⟩
  cases out with
  | none => simp [relationKSFailEvent]
  | some out =>
    simp only [OptionT.run_pure, simulateQ_pure, StateT.run_pure, pure_bind, Option.elim_some,
      Extractor.Straightline.forCombinedOracles, OptionT.run_mk, QueryLog.publicQueries,
      QueryLog.snd_inr, Extractor.Straightline.simulateQ_withCoins,
      liftCompRight, simulateQ_map, QueryImpl.simulateQ_add_liftComp_left,
      QueryImpl.simulateQ_add_liftComp_right,
      StateT.run_map,
      bind_map_left, bind_pure_comp, StateT.run'_eq, Functor.map_map, map_pure]
    apply prEvent_congr
    intro w
    cases w.1 <;> simp [relationKSFailEvent, and_comm]

/-- The private-coin extension of ordinary knowledge soundness for a named extractor is the
adaptive predicate on constant choosers, using the same extractor. -/
theorem knowledgeSoundnessWith_iff_adaptiveKnowledgeSoundnessWithExtractor_fixed_privateCoins
    (relIn : Set (Stmt × Wit)) (relOut : Set (Out × WitOut))
    (extract : Extractor.Straightline oSpec Stmt Wit WitOut pSpec) (error : ℝ≥0) :
    V.liftOracles.knowledgeSoundnessWith init (QueryImpl.id' unifSpec + impl) relIn relOut
      (Extractor.Straightline.forCombinedOracles extract) error ↔
      V.adaptiveKnowledgeSoundnessWithExtractor init impl relIn relOut extract.withCoins
        (fun A => ∃ (Aux : Type) (stmt : Stmt) (aux : Aux)
          (P : Prover (unifSpec + oSpec) Stmt Aux Out WitOut pSpec),
          A = AdaptiveProver.fixed stmt aux P)
        error := by
  constructor
  · intro h A hA
    obtain ⟨Aux, stmt, aux, P, rfl⟩ := hA
    refine (adaptiveKnowledgeSoundness_fixed_probability V init impl relIn relOut
      extract stmt aux P).le.trans ?_
    simpa only [← monadLift_liftM_OptionT, ← liftComp_eq_liftM, liftCompLeft,
      OptionT.run_bind, OptionT.run_monadLift, OptionT.lift, OptionT.run_mk,
      monadLift_self, map_eq_pure_bind, QueryImpl.addLift_def, QueryImpl.add_lift_right,
      QueryImpl.add_lift_left, QueryImpl.liftTarget_self] using h Aux stmt aux P
  · intro h Aux stmt aux P
    have hBound := (adaptiveKnowledgeSoundness_fixed_probability V init impl
      relIn relOut extract stmt aux P).ge.trans (h _ ⟨Aux, stmt, aux, P, rfl⟩)
    simpa only [← monadLift_liftM_OptionT, ← liftComp_eq_liftM, liftCompLeft,
      OptionT.run_bind, OptionT.run_monadLift, OptionT.lift, OptionT.run_mk,
      monadLift_self, map_eq_pure_bind, QueryImpl.addLift_def, QueryImpl.add_lift_right,
      QueryImpl.add_lift_left, QueryImpl.liftTarget_self] using hBound

/-- Ordinary fixed-statement knowledge soundness, `knowledgeSoundnessWith`, is exactly the
adaptive predicate restricted to
constant choosers with public-oracle provers, using the same extractor. -/
theorem knowledgeSoundnessWith_iff_adaptiveKnowledgeSoundnessWithExtractor_fixed
    (relIn : Set (Stmt × Wit)) (relOut : Set (Out × WitOut))
    (extract : Extractor.Straightline oSpec Stmt Wit WitOut pSpec) (error : ℝ≥0) :
    V.knowledgeSoundnessWith init impl relIn relOut extract error ↔
      V.adaptiveKnowledgeSoundnessWithExtractor init impl relIn relOut extract.withCoins
        (fun A => ∃ (Aux : Type) (stmt : Stmt) (aux : Aux)
          (P : Prover oSpec Stmt Aux Out WitOut pSpec),
          A = AdaptiveProver.fixed stmt aux P) error := by
  have hEvent {Aux : Type} (stmt : Stmt) (aux : Aux)
      (P : Prover oSpec Stmt Aux Out WitOut pSpec) :
      Pr{let out ← (V.adaptiveKnowledgeSoundnessExp init impl extract.withCoins
        (AdaptiveProver.fixed (spec := oSpec) stmt aux P))}[relationKSFailEvent relIn relOut out] =
      let exec := do
        let ⟨⟨⟨tr, ⟨_, wOut⟩⟩, out⟩, logP, logV⟩ ← (Reduction.mk P V).runWithLog stmt aux
        let w ← liftM (extract stmt wOut tr logP.fst logV).run
        return (stmt, w, out, wOut)
      Pr{let a ← OptionT.mk do
        (simulateQ (impl.addLift challengeQueryImpl : QueryImpl _ (StateT σ ProbComp))
          exec.run).run' (← init)}[
        (∀ w ∈ a.2.1, (a.1, w) ∉ relIn) ∧ (a.2.2.1, a.2.2.2) ∈ relOut] := by
    let lifted : Prover (unifSpec + oSpec) Stmt Aux Out WitOut pSpec := mapProverOracles
      ⟨fun q => query (spec := unifSpec + oSpec) (.inr q)⟩ P
    have hFixed : (AdaptiveProver.fixed (spec := oSpec) stmt aux P :
        AdaptiveProver (unifSpec + oSpec) Stmt Out WitOut pSpec) =
        AdaptiveProver.fixed stmt aux lifted := by
      simp [AdaptiveProver.fixed, lifted, liftCompRight]
      rfl
    have hP : lifted.runWithLog stmt aux =
        (fun a => (a.1, a.2.insertLeft)) <$>
          (P.runWithLog stmt aux).insertLeft := by
      exact (congrArg OracleComp.withQueryLog (run_mapProverOracles_inr P stmt aux)).trans
        (withQueryLog_insertLeft _)
    have hV (tr : FullTranscript pSpec) :
        (simulateQ loggingOracle
          ((V.liftOracles (targetSpec := unifSpec + oSpec)).run stmt tr)).run =
          (fun a => (a.1, QueryLog.inr a.2)) <$>
            liftCompRight (V.run stmt tr).run.withQueryLog := by
      change (liftCompRight (V.run stmt tr).run).withQueryLog = _
      simp only [liftCompRight, withQueryLog_liftComp_right, map_eq_pure_bind]
    rw [hFixed, adaptiveKnowledgeSoundness_fixed_probability, OptionT.prEvent_mk,
      OptionT.prEvent_mk]
    simp only [Reduction.runWithLog, hP, bind_map_left,
      hV, OptionT.run_mk, liftCompLeft, liftCompRight,
      OptionT.run_bind, OptionT.run_monadLift,
      OptionT.lift, ← monadLift_liftM_OptionT, ← liftComp_eq_liftM, monadLift_self, Option.elimM,
      Option.getM, Option.elim_some, OptionT.run_pure, bind_assoc, pure_bind, simulateQ_bind,
      QueryImpl.addLift_def, QueryImpl.add_lift_right, QueryImpl.add_lift_left,
      QueryImpl.liftTarget_self, QueryImpl.simulateQ_add_liftComp_left,
      QueryImpl.simulateQ_add_liftComp_right, simulateQ_insertLeft,
      simulateQ_map, StateT.run'_eq, StateT.run_bind, map_bind,
      QueryLog.fst_insertLeft, QueryLog.publicQueries, QueryLog.snd_inr,
      Extractor.Straightline.forCombinedOracles, OptionT.run_mk]
    congr 1
    apply bind_congr
    intro st
    apply bind_congr
    intro pr
    apply bind_congr
    rintro ⟨⟨out, logV⟩, st'⟩
    cases out with
    | none => simp [OptionT.run_failure]
    | some out =>
      simp [-liftComp_eq_liftM, OptionT.run_pure, QueryImpl.simulateQ_add_liftComp_left,
        QueryImpl.simulateQ_add_liftComp_right]
  constructor
  · intro h A hA
    obtain ⟨Aux, stmt, aux, P, rfl⟩ := hA
    exact (hEvent stmt aux P).le.trans (h Aux stmt aux P)
  · intro h Aux stmt aux P
    exact (hEvent stmt aux P).ge.trans (h _ ⟨Aux, stmt, aux, P, rfl⟩)

end Verifier

/-! ## One-message specializations -/

private theorem withQueryLog_map {ι α β : Type} {spec : OracleSpec ι}
    (f : α → β) (p : OracleComp spec α) :
    (f <$> p).withQueryLog = (fun a => (f a.1, a.2)) <$> p.withQueryLog := by
  simp [withQueryLog, simulateQ_map, WriterT.run_map]

namespace AdaptiveProver
variable {ι Stmt Proof Out WitOut : Type} {spec : OracleSpec ι}

local instance : ∀ i, OracleInterface
    ((⟨!v[.P_to_V], !v[Proof]⟩ : ProtocolSpec 1).Challenge i) := challengeOracleInterface

/-- Eliminate the empty challenge interface of a one-message protocol. -/
@[simps -isSimp]
def eraseChallenges :
    QueryImpl (spec + [(⟨!v[.P_to_V], !v[Proof]⟩ : ProtocolSpec 1).Challenge]ₒ)
      (OracleComp spec) where
  toFun
  | .inl q => query q
  | .inr q => isEmptyElim q.1

private theorem lift_eraseChallenges {α : Type}
    (p : OracleComp (spec + [(⟨!v[.P_to_V], !v[Proof]⟩ : ProtocolSpec 1).Challenge]ₒ) α) :
    liftComp (simulateQ eraseChallenges p) _ = p := by
  induction p using OracleComp.inductionOn with
  | pure x => simp
  | query_bind q next ih =>
    rcases q with q | q
    · simp only [simulateQ_bind, simulateQ_spec_query, eraseChallenges_apply, liftComp_bind]
      let target := spec + [(⟨!v[.P_to_V], !v[Proof]⟩ : ProtocolSpec 1).Challenge]ₒ
      change (liftM (target.query (.inl q)) >>= _) = _
      simp only [ih]
    · exact isEmptyElim q.1

/-- Flatten a one-message interactive adversary, retaining all chooser and prover queries. -/
def toNARG (P : AdaptiveProver spec Stmt Out WitOut
    (⟨!v[.P_to_V], !v[Proof]⟩ : ProtocolSpec 1)) : OracleComp spec (Stmt × Proof) :=
  (fun a => (a.1, a.2.1 0)) <$> simulateQ eraseChallenges P.run

/-- Flattening followed by the oracle lift only forgets the trivial interaction structure. -/
theorem lift_toNARG (P : AdaptiveProver spec Stmt Out WitOut
    (⟨!v[.P_to_V], !v[Proof]⟩ : ProtocolSpec 1)) :
    liftComp P.toNARG _ = (fun a => (a.1, a.2.1 0)) <$> P.run := by
  rw [toNARG, liftComp_map, lift_eraseChallenges]

private theorem lift_toNARG_withQueryLog
    (P : AdaptiveProver spec Stmt Out WitOut
      (⟨!v[.P_to_V], !v[Proof]⟩ : ProtocolSpec 1)) :
    liftComp P.toNARG.withQueryLog _ =
      (fun a => ((a.1.1, a.1.2.1 0), a.2.fst)) <$> P.run.withQueryLog := by
  have h := congrArg (fun p => (fun a => (a.1, a.2.fst)) <$> p.withQueryLog)
    (lift_toNARG P)
  simpa only [withQueryLog_liftComp_left, withQueryLog_map, Functor.map_map,
    QueryLog.fst_inl, id_map'] using h

/-- Flattening keeps the public-query budget of the entire interactive adversary. -/
theorem isQueryBound_toNARG (P : AdaptiveProver spec Stmt Out WitOut
    (⟨!v[.P_to_V], !v[Proof]⟩ : ProtocolSpec 1))
    (counts : ι → Prop) [DecidablePred counts] (t : ℕ)
    (h : P.IsQueryBound counts t) : P.toNARG.IsQueryBoundP counts t := by
  rw [toNARG, isQueryBoundP_map_iff]
  apply h.simulateQ_of_step
  · intro q hq
    rcases q with q | q
    · simp [eraseChallenges, isQueryBoundP_query_iff, runQuerySelector] at hq ⊢
    · exact isEmptyElim q.1
  · intro q hq
    rcases q with q | q
    · simpa [eraseChallenges, isQueryBoundP_query_iff, runQuerySelector] using hq
    · exact isEmptyElim q.1
end AdaptiveProver

namespace Verifier
variable {ι σ Stmt Proof Out WitOut : Type} {oSpec : OracleSpec ι}
  (V : NonInteractiveVerifier Proof oSpec Stmt Out)
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

/-- Flattening a one-message adversary leaves the soundness experiment unchanged. -/
theorem adaptiveSoundnessExp_toNARG
    (P : AdaptiveProver (unifSpec + oSpec) Stmt Out WitOut
      (⟨!v[.P_to_V], !v[Proof]⟩ : ProtocolSpec 1)) :
    adaptiveNARGSoundnessExp init impl V.toNARG P.toNARG =
      V.adaptiveSoundnessExp init impl P := by
  have h := AdaptiveProver.lift_toNARG P
  have heq (tr : FullTranscript (⟨!v[.P_to_V], !v[Proof]⟩ : ProtocolSpec 1)) :
      Fin.cons (tr 0) (fun i => i.elim0) = tr := by
    funext i
    have hi := Fin.eq_zero i
    subst i
    rfl
  unfold adaptiveNARGSoundnessExp adaptiveSoundnessExp AdaptiveGame.run Verifier.toNARG
  congr 1
  funext s
  simp only [QueryImpl.addLift_def, QueryImpl.add_lift_left, QueryImpl.liftTarget_self]
  rw [← QueryImpl.simulateQ_add_liftComp_left ((QueryImpl.id' unifSpec).liftTarget _ + impl)
    (QueryImpl.liftTarget (StateT σ ProbComp) (challengeQueryImpl (pSpec :=
      (⟨!v[.P_to_V], !v[Proof]⟩ : ProtocolSpec 1))))]
  simp only [liftComp_bind, liftComp_pure]
  rw [h]
  simp only [bind_map_left, heq]
  rfl
end Verifier

namespace Verifier
variable {ι σ Stmt Proof Out Wit : Type} {oSpec : OracleSpec ι} [Inhabited Out]
  (V : NonInteractiveVerifier Proof oSpec Stmt Out)
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

/-- Use a NARG extractor on the single proof message, ignoring the trivial output witness. -/
def _root_.Extractor.StraightlineWithCoins.ofNARG
    (E : Stmt → Proof → QueryLog oSpec → QueryLog oSpec →
      OptionT (OracleComp (unifSpec + oSpec)) Wit) :
    Extractor.StraightlineWithCoins oSpec Stmt Wit Unit
      (⟨!v[.P_to_V], !v[Proof]⟩ : ProtocolSpec 1) :=
  fun x _ tr => E x (tr 0)

/-- The embedded NARG experiment has the same logs and extraction result, with a unit witness. -/
theorem adaptiveKnowledgeSoundnessExp_ofNARG
    (E : Stmt → Proof → QueryLog oSpec → QueryLog oSpec →
      OptionT (OracleComp (unifSpec + oSpec)) Wit)
    (P : OracleComp (unifSpec + oSpec) (Stmt × Proof)) :
    V.adaptiveKnowledgeSoundnessExp init impl
      (Extractor.StraightlineWithCoins.ofNARG E) (AdaptiveProver.ofNARG P) =
      (fun a => (a.1, a.2.1, a.2.2, ())) <$>
        adaptiveNARGKnowledgeSoundnessExp init impl V.toNARG E P := by
  simp only [adaptiveKnowledgeSoundnessExp, AdaptiveProver.run_ofNARG,
    withQueryLog_map, withQueryLog_liftComp_left, AdaptiveGame.runWithExtractor,
    AdaptiveGame.execute, adaptiveNARGKnowledgeSoundnessExp,
    map_bind, bind_map_left, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Functor.map_map, StateT.run'_bind', StateT.run'_pure']
  simp only [QueryImpl.addLift_def, QueryImpl.add_lift_right, QueryImpl.liftTarget_self,
    QueryImpl.simulateQ_add_liftComp_left,
    Extractor.StraightlineWithCoins.ofNARG, QueryLog.fst_inl, Fin.cons_zero, Verifier.run]
  simp [NARG.Verifier.runWithLog, Verifier.toNARG, liftCompLeft, liftCompRight,
    QueryImpl.simulateQ_add_liftM_left, QueryImpl.simulateQ_add_liftM_right,
    QueryLog.publicQueries]
end Verifier

namespace Verifier
variable {ι σ Stmt Proof Out Wit : Type} {oSpec : OracleSpec ι}
  (V : NonInteractiveVerifier Proof oSpec Stmt Out)
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

/-- Flattening preserves the one-message knowledge experiment for the supplied extractor. -/
theorem adaptiveKnowledgeSoundnessExp_toNARG
    (E : Stmt → Proof → QueryLog oSpec → QueryLog oSpec →
      OptionT (OracleComp (unifSpec + oSpec)) Wit)
    (P : AdaptiveProver (unifSpec + oSpec) Stmt Out Unit
      (⟨!v[.P_to_V], !v[Proof]⟩ : ProtocolSpec 1)) :
    V.adaptiveKnowledgeSoundnessExp init impl
      (Extractor.StraightlineWithCoins.ofNARG E) P =
      (fun a => (a.1, a.2.1, a.2.2, ())) <$>
        adaptiveNARGKnowledgeSoundnessExp init impl V.toNARG E P.toNARG := by
  have heq (tr : FullTranscript (⟨!v[.P_to_V], !v[Proof]⟩ : ProtocolSpec 1)) :
      Fin.cons (tr 0) (fun i => i.elim0) = tr := by
    funext i
    have hi := Fin.eq_zero i
    subst i
    rfl
  simp only [adaptiveKnowledgeSoundnessExp, adaptiveNARGKnowledgeSoundnessExp,
    AdaptiveGame.runWithExtractor, AdaptiveGame.execute, simulateQ_bind, simulateQ_pure,
    pure_bind, bind_assoc, map_bind, NARG.Verifier.runWithLog, Verifier.toNARG]
  simp only [QueryImpl.addLift_def, QueryImpl.add_lift_left, QueryImpl.liftTarget_self]
  rw [← QueryImpl.simulateQ_add_liftComp_left ((QueryImpl.id' unifSpec).liftTarget _ + impl)
    (QueryImpl.liftTarget (StateT σ ProbComp) (challengeQueryImpl (pSpec :=
      (⟨!v[.P_to_V], !v[Proof]⟩ : ProtocolSpec 1)))) P.toNARG.withQueryLog]
  rw [AdaptiveProver.lift_toNARG_withQueryLog]
  simp [simulateQ_map, bind_map_left, liftCompLeft, liftCompRight, heq,
    Extractor.StraightlineWithCoins.ofNARG, QueryImpl.simulateQ_add_liftM_left,
    Verifier.run, QueryImpl.simulateQ_add_liftM_right,
    StateT.run'_eq, map_bind, QueryLog.publicQueries]
end Verifier

/-- With a trivial output witness, the relation-valued failure event is the NARG event. -/
theorem relationKSFailEvent_unit {Stmt Wit Out : Type}
    (relIn : Set (Stmt × Wit)) (langOut : Set Out) (a : Stmt × Option Wit × Option Out) :
    relationKSFailEvent relIn (langOut ×ˢ Set.univ) (a.1, a.2.1, a.2.2, ()) =
      nargKSFailEvent relIn langOut a := by
  rcases a with ⟨x, w, y⟩
  cases w <;> cases y <;> simp [relationKSFailEvent, nargKSFailEvent]

/-! ## NARG security of one-message verifiers

The NARG predicates of `ArkLib.NonInteractiveArgument.NARG` are stated on a plain verifier
function. For a one-message verifier `V`, the theorems below prove that each predicate of
`V.toNARG` is the adaptive interactive predicate of `V` at the protocol
`⟨!v[.P_to_V], !v[Proof]⟩`. Lemmas proved for the adaptive game reach the NARG predicates through
these theorems. -/

namespace Verifier
variable {ι σ Stmt Proof Out Wit : Type} {oSpec : OracleSpec ι}
  (V : NonInteractiveVerifier Proof oSpec Stmt Out)
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

/-- Adaptive NARG soundness is adaptive soundness of the one-message protocol, against every
adaptive prover. -/
theorem adaptiveNARGSoundness_iff_adaptiveSoundness (langIn : Set Stmt) (langOut : Set Out)
    (error : ENNReal) :
    V.toNARG.adaptiveNARGSoundness init impl langIn langOut error ↔
      V.adaptiveSoundness init impl langIn langOut (fun _ _ => True) error := by
  rw [Iff.comm]
  unfold NARG.Verifier.adaptiveNARGSoundness
  constructor
  · intro h P
    rcases isEmpty_or_nonempty Out with hOut | hOut
    · exact (NARG.Verifier.prEvent_nargSoundFailEvent_of_isEmpty V.toNARG init impl
        langIn langOut P).trans_le zero_le
    · have := Classical.inhabited_of_nonempty hOut
      simpa only [adaptiveSoundnessExp_ofNARG] using h Unit (AdaptiveProver.ofNARG P) True.intro
  · intro h WitOut P _
    simpa only [adaptiveSoundnessExp_toNARG] using h P.toNARG

/-- Query-bounded adaptive NARG soundness is query-bounded adaptive soundness of the one-message
protocol, with the same query selector and budget. -/
theorem adaptiveNARGSoundnessQueryBounded_iff_adaptiveSoundnessQueryBounded
    (langIn : Set Stmt) (langOut : Set Out)
    (counts : ι → Prop) [DecidablePred counts] (t : ℕ) (error : ENNReal) :
    V.toNARG.adaptiveNARGSoundnessQueryBounded init impl langIn langOut counts t error ↔
      V.adaptiveSoundnessQueryBounded init impl langIn langOut counts t error := by
  rw [Iff.comm]
  unfold NARG.Verifier.adaptiveNARGSoundnessQueryBounded
  constructor
  · intro h P hP
    rcases isEmpty_or_nonempty Out with hOut | hOut
    · exact (NARG.Verifier.prEvent_nargSoundFailEvent_of_isEmpty V.toNARG init impl
        langIn langOut P).trans_le zero_le
    · have := Classical.inhabited_of_nonempty hOut
      simpa only [adaptiveSoundnessExp_ofNARG] using
        h Unit (AdaptiveProver.ofNARG P) (AdaptiveProver.isQueryBound_ofNARG P _ _ hP)
  · intro h WitOut P hP
    simpa only [adaptiveSoundnessExp_toNARG] using h P.toNARG (P.isQueryBound_toNARG _ _ hP)

/-- Adaptive NARG knowledge soundness is adaptive knowledge soundness of the one-message
protocol, for the NARG extractor viewed as a straight-line extractor with coins. -/
theorem adaptiveNARGKnowledgeSoundnessWithExtractor_iff_adaptiveKnowledgeSoundnessWithExtractor
    (relIn : Set (Stmt × Wit)) (langOut : Set Out) (E : NARG.Extractor oSpec Stmt Wit Proof)
    (error : ENNReal) :
    V.toNARG.adaptiveNARGKnowledgeSoundnessWithExtractor init impl relIn langOut E error ↔
      V.adaptiveKnowledgeSoundnessWithExtractor init impl relIn (langOut ×ˢ Set.univ)
        (Extractor.StraightlineWithCoins.ofNARG E) (fun _ => True) error := by
  rw [Iff.comm]
  unfold NARG.Verifier.adaptiveNARGKnowledgeSoundnessWithExtractor
  constructor
  · intro h P
    rcases isEmpty_or_nonempty Out with hOut | hOut
    · exact (NARG.Verifier.prEvent_nargKSFailEvent_of_isEmpty V.toNARG init impl
        relIn langOut E P).trans_le zero_le
    · have := Classical.inhabited_of_nonempty hOut
      simpa only [adaptiveKnowledgeSoundnessExp_ofNARG, prEvent_map, relationKSFailEvent_unit]
        using h (AdaptiveProver.ofNARG P) True.intro
  · intro h P _
    simpa only [adaptiveKnowledgeSoundnessExp_toNARG, prEvent_map, relationKSFailEvent_unit]
      using h P.toNARG

/-- Query-bounded adaptive NARG knowledge soundness is query-bounded adaptive knowledge soundness
of the one-message protocol, with the same query selector and budget. -/
theorem adaptiveNARGKnowledgeSoundnessQueryBoundedWithExtractor_iff_adaptive
    (relIn : Set (Stmt × Wit)) (langOut : Set Out) (E : NARG.Extractor oSpec Stmt Wit Proof)
    (counts : ι → Prop) [DecidablePred counts] (t : ℕ) (error : ENNReal) :
    V.toNARG.adaptiveNARGKnowledgeSoundnessQueryBoundedWithExtractor init impl
        relIn langOut E counts t error ↔
      V.adaptiveKnowledgeSoundnessQueryBoundedWithExtractor init impl relIn (langOut ×ˢ Set.univ)
        (Extractor.StraightlineWithCoins.ofNARG E) counts t error := by
  rw [Iff.comm]
  unfold NARG.Verifier.adaptiveNARGKnowledgeSoundnessQueryBoundedWithExtractor
  constructor
  · intro h P hP
    rcases isEmpty_or_nonempty Out with hOut | hOut
    · exact (NARG.Verifier.prEvent_nargKSFailEvent_of_isEmpty V.toNARG init impl
        relIn langOut E P).trans_le zero_le
    · have := Classical.inhabited_of_nonempty hOut
      simpa only [adaptiveKnowledgeSoundnessExp_ofNARG, prEvent_map, relationKSFailEvent_unit]
        using h (AdaptiveProver.ofNARG P) (AdaptiveProver.isQueryBound_ofNARG P _ _ hP)
  · intro h P hP
    simpa only [adaptiveKnowledgeSoundnessExp_toNARG, prEvent_map, relationKSFailEvent_unit]
      using h P.toNARG (P.isQueryBound_toNARG _ _ hP)

end Verifier
