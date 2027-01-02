/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/
module
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Completeness
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.FirstHybridBound
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.HonestBudget
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.HybridHandler
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.HybridProver
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.ProgrammedHonestSponge
/-!
# Helper definitions for quantitative duplex-sponge completeness
Against `randomSpongeOracle`, duplex-sponge Fiat–Shamir preserves completeness up to the
capacity-collision loss `min 1 (T² / |U|^C)` (where `T = rateBlocks U δ + H` counts the salt
and codec walk) and the total decoder bias `bias.total`, for an arbitrary stateful ambient world
and an arbitrary private-coin salt sampler.
## Main results
* `Reduction.duplexSpongeFiatShamir_completeness`: if the source reduction is complete with
  error `ε` against `world.prod (.fresh _)`, then the compiled reduction is complete with error
  `ε + min 1 (T² / |U|^C) + bias.total` against `world.prod (randomSpongeOracle StmtIn U)`.
-/
@[expose] public section
namespace Interactive.DuplexSponge.Quantitative
open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open MeasureTheory PermutationProgramming ProgrammedHonestSponge ProgrammedSqueeze
open scoped ENNReal NNReal
variable {ι StmtIn U : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U]
/-- Forward permutation answers from a fixed bijection. -/
abbrev fwdImpl (p : Equiv.Perm (CanonicalSpongeState U)) :
    QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) Id :=
  ⟨fun q => p q⟩
/-- Combine a stateful `unifSpec + ambient` handler with a stateless challenge sampler. -/
def withChallenges {protocol : ProtocolSpec} {σ : Type}
    (impl : QueryImpl (unifSpec + ambient) (StateT σ ProbComp))
    (draw : (c : ChallengeNode plainRoles protocol) →
      ProbComp (challengeSpec plainRoles protocol c)) :
    QueryImpl (unifSpec + (ambient + challengeSpec plainRoles protocol)) (StateT σ ProbComp) where
  toFun
    | .inl q => impl (.inl q)
    | .inr (.inl q) => impl (.inr q)
    | .inr (.inr q) => StateT.mk fun s => (·, s) <$> draw q
/-- Running a lifted private-coin computation under a `StatefulOracle` preserves its state. -/
theorem run_withImports_liftM_probComp {β : Type}
    (world : StatefulOracle unifSpec ambient) (oa : ProbComp β) (s : world.State) :
    (simulateQ world.withImports.impl (liftM oa : OracleComp (unifSpec + ambient) β)).run s =
      (·, s) <$> oa := by
  simp only [StatefulOracle.withImports, QueryImpl.passthrough_add,
    QueryImpl.simulateQ_add_liftM_left]
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih => simp
/-- Helper: `prEvent` of a `ProbComp` bind is a `tsum` over support draws. -/
theorem prEvent_probComp_bind {α β : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (P : β → Prop) :
    Pr{let y ← mx >>= f}[P y] = ∑' x, Pr{let a ← mx}[a = x] * Pr{let y ← f x}[P y] := by
  exact prEvent_bind_eq_tsum mx f P
/-- Helper: total probability mass of `ProbComp` singletons is `1`. -/
theorem tsum_prEvent_eq_self {α : Type} (mx : ProbComp α) :
    ∑' x, Pr{let a ← mx}[a = x] = 1 := by
  have h := prEvent_bind_eq_tsum mx (fun _ => (pure () : ProbComp Unit)) (fun _ => True)
  have hone : Pr{let _ ← mx >>= (fun _ => (pure () : ProbComp Unit))}[True] = 1 :=
    prEvent_eq_one_of_forall_mem_support _ _ (fun _ _ => trivial)
  rw [hone] at h
  simp only [prEvent_pure, ite_true, mul_one] at h
  exact h.symm
/-! ## Transcript-retaining tagged honest prover -/
/-- Like `TaggedProver.runProverSpongeTagged`, but retains the full transcript instead of
forgetting verifier messages into `Path`. -/
def runProverSpongeTranscriptTagged {Out : Type} : (protocol : ProtocolSpec) →
    (codec : Codec protocol U) →
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) →
    (sponge : CanonicalDuplexSponge U) →
    OracleComp (CapacityMonitor.HonestSpec (TaggedProver.Full ambient StmtIn U)
      (CanonicalSpongeState U)) (Transcript protocol × Out)
  | .pure _, _, prover, _ => do
    let out ← simulateQ TaggedProver.route (liftAmbient prover)
    pure (⟨⟩, out)
  | .liftBind (.message _) rest, codec, prover, sponge => do
    let ⟨message, nextProver⟩ ← simulateQ TaggedProver.route (liftAmbient prover)
    let root : MessageNode (.liftBind (.message _) rest) := ⟨.inl (), rfl⟩
    let next ← simulateQ TaggedProver.route
      (liftForwardPermutation (sponge.absorb (codec.encode root message).toList))
    let (tr, out) ← runProverSpongeTranscriptTagged (rest message) (codec.child message)
      nextProver next
    pure (⟨message, tr⟩, out)
  | .liftBind (.challenge _) rest, codec, prover, sponge => do
    let continuations ← simulateQ TaggedProver.route (liftAmbient prover)
    let root : ChallengeNode plainRoles (.liftBind (.challenge _) rest) := ⟨.inl (), rfl⟩
    let (encoded, next) ← simulateQ TaggedProver.routeProgram
      (liftForwardPermutation (sponge.squeeze (codec.challengeSize root)))
    let message := codec.decode root encoded
    let (tr, out) ← runProverSpongeTranscriptTagged (rest ()) (codec.child ())
      (continuations message) next
    pure (⟨message, tr⟩, out)
/-- Full tagged honest prover from statement hash and salt absorption, retaining `(salt, tr)`. -/
def runProverFromStartTranscriptTagged {protocol : ProtocolSpec} {δ : Nat} {Out : Type}
    (codec : Codec protocol U)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ)) (stmt : StmtIn)
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) :
    OracleComp (CapacityMonitor.HonestSpec (TaggedProver.Full ambient StmtIn U)
      (CanonicalSpongeState U)) ((Vector U δ × Transcript protocol) × Out) := do
  let sponge0 ← simulateQ TaggedProver.route (liftM (_root_.DuplexSponge.start stmt))
  let salt ← simulateQ TaggedProver.route (liftAmbient sampleSalt)
  let sponge ← simulateQ TaggedProver.route
    (liftForwardPermutation (sponge0.absorb salt.toList))
  let (tr, out) ← runProverSpongeTranscriptTagged protocol codec prover sponge
  pure ((salt, tr), out)
/-- Projecting the transcript to its path recovers `TaggedProver.runProverSpongeTagged`. -/
theorem map_path_runProverSpongeTranscriptTagged {Out : Type} :
    (protocol : ProtocolSpec) → (codec : Codec protocol U) →
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) →
    (sponge : CanonicalDuplexSponge U) →
    (fun z => (z.1.path, z.2)) <$>
      runProverSpongeTranscriptTagged (StmtIn := StmtIn) protocol codec prover sponge =
    TaggedProver.runProverSpongeTagged (StmtIn := StmtIn) protocol codec prover sponge
  | .pure _, _, prover, _ => by
    simp [runProverSpongeTranscriptTagged, TaggedProver.runProverSpongeTagged,
      map_eq_bind_pure_comp]
  | .liftBind (.message _) rest, codec, prover, sponge => by
    simp only [runProverSpongeTranscriptTagged, TaggedProver.runProverSpongeTagged,
      _root_.map_bind]
    refine bind_congr fun step => ?_
    obtain ⟨message, nextProver⟩ := step
    simp only [_root_.map_bind]
    refine bind_congr fun next => ?_
    rw [← map_path_runProverSpongeTranscriptTagged (rest message) (codec.child message)
      nextProver next]
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, LawfulMonad.pure_bind]
    rfl
  | .liftBind (.challenge _) rest, codec, prover, sponge => by
    simp only [runProverSpongeTranscriptTagged, TaggedProver.runProverSpongeTagged,
      _root_.map_bind]
    refine bind_congr fun continuations => ?_
    refine bind_congr fun resp => ?_
    obtain ⟨encoded, next⟩ := resp
    rw [← map_path_runProverSpongeTranscriptTagged (rest ()) (codec.child ())
      (continuations (codec.decode ⟨.inl (), rfl⟩ encoded)) next]
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, LawfulMonad.pure_bind]
    rfl
/-- Projecting `(salt, tr)` to `(salt, tr.path)` gives `TaggedProver.runProverFromStartTagged`. -/
theorem map_path_runProverFromStartTranscriptTagged {protocol : ProtocolSpec} {δ : Nat}
    {Out : Type} (codec : Codec protocol U)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ)) (stmt : StmtIn)
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) :
    (fun z => ((z.1.1, z.1.2.path), z.2)) <$>
      runProverFromStartTranscriptTagged codec sampleSalt stmt prover =
    TaggedProver.runProverFromStartTagged codec sampleSalt stmt prover := by
  simp only [runProverFromStartTranscriptTagged, TaggedProver.runProverFromStartTagged,
    _root_.map_bind]
  refine bind_congr fun sponge0 => ?_
  refine bind_congr fun salt => ?_
  refine bind_congr fun sponge => ?_
  rw [← map_path_runProverSpongeTranscriptTagged protocol codec prover sponge]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, LawfulMonad.pure_bind]

/-! ## Fixed-source routing and query-log helpers -/


omit [SpongeUnit U] in
/-- Routing `liftAmbient` through `fixedSourceHandler` yields `world.withImports.impl`. -/
theorem fixedSource_liftAmbient
    (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) {α : Type}
    (x : OracleComp (unifSpec + ambient) α) :
    simulateQ (FixedWorld.fixedSourceHandler world hash p)
      (simulateQ ProgrammingRoute.route
        (simulateQ TaggedProver.route (liftAmbient (StmtIn := StmtIn) (U := U) x))) =
    simulateQ world.withImports.impl x := by
  induction x using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    have hq : ∀ (t : (unifSpec + ambient).Domain),
        simulateQ (FixedWorld.fixedSourceHandler world hash p)
          (simulateQ ProgrammingRoute.route
            (simulateQ TaggedProver.route
              (liftAmbient (StmtIn := StmtIn) (U := U) (liftM (OracleSpec.query t))))) =
        world.withImports.impl t := by
      rintro (t | t)
      · ext s
        simp [liftAmbient, FixedWorld.fixedSourceHandler, ProgrammingRoute.route,
          TaggedProver.route, StatefulOracle.withImports, OracleSpec.passthrough]
      · simp [liftAmbient, FixedWorld.fixedSourceHandler, ProgrammingRoute.route,
          TaggedProver.route, StatefulOracle.withImports]
    have hbind : liftAmbient (StmtIn := StmtIn) (U := U) (liftM (OracleSpec.query q) >>= k) =
        liftAmbient (StmtIn := StmtIn) (U := U) (liftM (OracleSpec.query q)) >>=
          fun r => liftAmbient (StmtIn := StmtIn) (U := U) (k r) := by
      simp [liftAmbient, simulateQ_bind]
    rw [hbind, simulateQ_bind, simulateQ_bind, simulateQ_bind, hq q]
    exact bind_congr ih
omit [SpongeUnit U] in
/-- Routing a normal forward permutation call through `fixedSourceHandler` evaluates `p`. -/
theorem fixedSource_liftForward_normal
    (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) {α : Type}
    (x : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α) :
    simulateQ (FixedWorld.fixedSourceHandler world hash p)
      (simulateQ ProgrammingRoute.route
        (simulateQ TaggedProver.route
          (liftForwardPermutation (ambient := ambient) (StmtIn := StmtIn) x))) =
    pure (evalWithAnswerFn (fwdImpl p) x) := by
  induction x using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    simp only [liftForwardPermutation, simulateQ_bind, simulateQ_spec_query,
      evalWithAnswerFn_bind]
    exact (LawfulMonad.pure_bind _ _).trans (ih (p q))
omit [SpongeUnit U] in
/-- Routing a programmed forward permutation call through `fixedSourceHandler` evaluates `p`. -/
theorem fixedSource_liftForward_program
    (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) {α : Type}
    (x : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α) :
    simulateQ (FixedWorld.fixedSourceHandler world hash p)
      (simulateQ ProgrammingRoute.route
        (simulateQ TaggedProver.routeProgram
          (liftForwardPermutation (ambient := ambient) (StmtIn := StmtIn) x))) =
    pure (evalWithAnswerFn (fwdImpl p) x) := by
  induction x using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    simp only [liftForwardPermutation, simulateQ_bind, simulateQ_spec_query,
      evalWithAnswerFn_bind]
    exact (LawfulMonad.pure_bind _ _).trans (ih (p q))
/-- Erasing contextual tags and answering with a fixed sponge recovers `runProverTranscript`. -/
theorem fixedSource_runProverSpongeTranscriptTagged
    (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) {Out : Type} :
    (protocol : ProtocolSpec) → (codec : Codec protocol U) →
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) →
    (sponge : CanonicalDuplexSponge U) →
    simulateQ (FixedWorld.fixedSourceHandler world hash p)
      (simulateQ ProgrammingRoute.route
        (runProverSpongeTranscriptTagged (StmtIn := StmtIn) protocol codec prover sponge)) =
    simulateQ world.withImports.impl
      (runProverTranscript (fwdImpl p) protocol codec prover sponge)
  | .pure _, _, prover, _ => by
    simp only [runProverSpongeTranscriptTagged, runProverTranscript, simulateQ_bind,
      simulateQ_pure, fixedSource_liftAmbient]
  | .liftBind (.message _) rest, codec, prover, sponge => by
    simp only [runProverSpongeTranscriptTagged, runProverTranscript, simulateQ_bind,
      fixedSource_liftAmbient]
    refine bind_congr fun step => ?_
    obtain ⟨message, nextProver⟩ := step
    simp only [simulateQ_bind, simulateQ_pure, fixedSource_liftForward_normal,
      LawfulMonad.pure_bind]
    rw [fixedSource_runProverSpongeTranscriptTagged world hash p (rest message)
      (codec.child message) nextProver]
  | .liftBind (.challenge _) rest, codec, prover, sponge => by
    simp only [runProverSpongeTranscriptTagged, runProverTranscript, simulateQ_bind,
      fixedSource_liftAmbient]
    refine bind_congr fun continuations => ?_
    simp only [fixedSource_liftForward_program, LawfulMonad.pure_bind, simulateQ_pure]
    rw [fixedSource_runProverSpongeTranscriptTagged world hash p (rest ()) (codec.child _)]
/-- Fixed-oracle execution of `runProverFromStartTranscriptTagged` matches `runProverTranscript`
started from the fixed hash and absorbed salt. -/
theorem fixedSource_runProverFromStartTranscriptTagged
    (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) {protocol : ProtocolSpec} {δ : Nat} {Out : Type}
    (codec : Codec protocol U) (sampleSalt : ProbComp (Vector U δ)) (stmt : StmtIn)
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out))
    (s : world.State) :
    (simulateQ (FixedWorld.fixedSourceHandler world hash p)
      (simulateQ ProgrammingRoute.route
        (runProverFromStartTranscriptTagged codec (liftM sampleSalt) stmt prover))).run s =
    (do
      let salt ← sampleSalt
      let r ← (simulateQ world.withImports.impl
        (runProverTranscript (fwdImpl p) protocol codec prover
          (fixedSpongeStart (hash, p) stmt salt))).run s
      pure (((salt, r.1.1), r.1.2), r.2)) := by
  have hstart : simulateQ (FixedWorld.fixedSourceHandler world hash p)
      (simulateQ ProgrammingRoute.route
        (simulateQ TaggedProver.route
          (liftM (_root_.DuplexSponge.start (U := U) (C := CanonicalSpongeState U) stmt) :
            OracleComp (TaggedProver.Full ambient StmtIn U) _))) =
      pure (evalWithAnswerFn hash (_root_.DuplexSponge.start stmt)) := by
    unfold _root_.DuplexSponge.start
    simp only [_root_.liftM_bind, _root_.liftM_pure, simulateQ_bind, simulateQ_pure,
      evalWithAnswerFn_bind, evalWithAnswerFn_pure, evalWithAnswerFn_query]
    rfl
  simp only [runProverFromStartTranscriptTagged, simulateQ_bind, simulateQ_pure,
    hstart, LawfulMonad.pure_bind, StateT.run_bind, fixedSource_liftAmbient]
  rw [run_withImports_liftM_probComp, bind_map_left]
  refine bind_congr fun salt => ?_
  rw [fixedSource_liftForward_normal, StateT.run_pure, LawfulMonad.pure_bind,
    fixedSource_runProverSpongeTranscriptTagged world hash p protocol codec prover]
  simp only [StateT.run_pure, fixedSpongeStart]
/-! ## Stateful hybrid and source runs -/

omit [SpongeUnit U] in
/-- Helper: drop unused query log from a `LazyTable.logImpl` run. -/
theorem logImpl_withQueryLog_erase {σ β : Type} {aux : OracleSpec σ}
    [Fintype U] [DecidableEq U] [SampleableType (CanonicalSpongeState U)]
    (auxImpl : QueryImpl aux ProbComp)
    (oa : OracleComp (LazyTable.Source (aux := aux) (S := CanonicalSpongeState U)) β)
    (st : LazyTable.State (CanonicalSpongeState U)) :
    (fun z => (z.1.1, z.2)) <$> (simulateQ (LazyTable.logImpl auxImpl) oa.withQueryLog).run st =
      (simulateQ (LazyTable.logImpl auxImpl) oa).run st := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind q next ih =>
    simp only [withQueryLog_bind, withQueryLog_query, simulateQ_bind, simulateQ_map,
      simulateQ_spec_query, StateT.run_bind, StateT.run_map, _root_.map_bind, bind_assoc,
      LawfulMonad.pure_bind, Functor.map_map]
    exact bind_congr fun pair => ih pair.1 pair.2

end Interactive.DuplexSponge.Quantitative
