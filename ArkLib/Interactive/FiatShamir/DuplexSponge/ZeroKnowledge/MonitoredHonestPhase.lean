/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.HonestTraversal
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.FixedWorld
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.LazyTable

/-!
# The routed honest phase as a monitored run

The tagged honest prover never calls the public permutation slots. Routed into the generic
dual-table source and run against the lazy conditional permutation, it has exactly the law of
the honest-capacity handler with the fixed statement hash, started from the current lazy
history.
-/

@[expose] public section

namespace Interactive.DuplexSponge.MonitoredHonestPhase

open OracleComp OracleSpec

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeUnit U] [SpongeSize U]

/-- Calls other than the inverse permutation slot. -/
def NoInverse : (TaggedProver.Full ambient StmtIn U).Domain → Prop
  | .inr (.inr (.inr (.inr _))) => False
  | _ => True

/-- Tagged calls other than the public permutation slots. -/
def Clean : (CapacityMonitor.HonestSpec (TaggedProver.Full ambient StmtIn U)
    (CanonicalSpongeState U)).Domain → Prop
  | .inl (.inr (.inr (.inr _))) => False
  | _ => True

omit [SpongeUnit U] in
/-- Normal routing of a computation without inverse calls has only clean calls. -/
private theorem route_clean {α : Type} {X : OracleComp (TaggedProver.Full ambient StmtIn U) α}
    (hX : AllQueriesSatisfy X (NoInverse (ambient := ambient))) :
    AllQueriesSatisfy (simulateQ TaggedProver.route X) (Clean (ambient := ambient)) := by
  refine hX.simulateQ ?_
  intro t ht
  rcases t with q | q | q | q | q <;> simp_all [NoInverse, Clean, TaggedProver.route]

omit [SpongeUnit U] in
/-- Programming routing of a computation without inverse calls has only clean calls. -/
private theorem routeProgram_clean {α : Type}
    {X : OracleComp (TaggedProver.Full ambient StmtIn U) α}
    (hX : AllQueriesSatisfy X (NoInverse (ambient := ambient))) :
    AllQueriesSatisfy (simulateQ TaggedProver.routeProgram X)
      (Clean (ambient := ambient)) := by
  refine hX.simulateQ ?_
  intro t ht
  rcases t with q | q | q | q | q <;>
    simp_all [NoInverse, Clean, TaggedProver.routeProgram]

omit [SpongeUnit U] in
/-- Lifted source steps make no inverse calls. -/
private theorem liftAmbient_noInverse {α : Type} (p : OracleComp (unifSpec + ambient) α) :
    AllQueriesSatisfy (liftAmbient (StmtIn := StmtIn) (U := U) p)
      (NoInverse (ambient := ambient)) := by
  refine (allQueriesSatisfy_of_forall (P := fun _ => True) (fun _ => trivial) p).simulateQ ?_
  intro t _
  rcases t with q | q <;> simp [NoInverse]

omit [SpongeUnit U] in
/-- Lifted sponge permutation calls make no inverse calls. -/
private theorem liftForward_noInverse {α : Type}
    (p : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α) :
    AllQueriesSatisfy (liftForwardPermutation (ambient := ambient) (StmtIn := StmtIn) p)
      (NoInverse (ambient := ambient)) := by
  refine (allQueriesSatisfy_of_forall (P := fun _ => True) (fun _ => trivial) p).simulateQ ?_
  intro t _
  simp [NoInverse]

/-- Starting the sponge makes no inverse calls. -/
private theorem start_noInverse (stmt : StmtIn) :
    AllQueriesSatisfy
      (liftM (DuplexSponge.start (U := U) (C := CanonicalSpongeState U) stmt) :
        OracleComp (TaggedProver.Full ambient StmtIn U) _)
      (NoInverse (ambient := ambient)) := by
  simp only [DuplexSponge.start, liftM_bind, liftM_pure]
  refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
  change AllQueriesSatisfy (liftM (OracleSpec.query
    (spec := TaggedProver.Full ambient StmtIn U) (.inr (.inr (.inl stmt))))) _
  simp [NoInverse]

open Interaction in
/-- The tagged prover makes only clean calls. -/
private theorem tagged_clean (schedule : StaticProtocol) :
    ∀ (codec : Codec schedule.toProtocol U)
      {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
      (prover : Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut)
      (sp : CanonicalDuplexSponge U),
      AllQueriesSatisfy (TaggedProver.runProverSpongeTagged (StmtIn := StmtIn) schedule
        codec prover sp) (Clean (ambient := ambient)) := by
  induction schedule with
  | done => exact fun _ _ _ _ => allQueriesSatisfy_pure _ _
  | message X tail ih =>
      intro codec ProverOut prover sp
      refine allQueriesSatisfy_bind (route_clean (liftAmbient_noInverse _)) fun w => ?_
      obtain ⟨message, nextProver⟩ := w
      dsimp only
      split_ifs
      · exact allQueriesSatisfy_bind (route_clean (liftForward_noInverse _)) fun _ =>
          allQueriesSatisfy_bind (ih _ _ _) fun _ => allQueriesSatisfy_pure _ _
      · exact allQueriesSatisfy_bind (allQueriesSatisfy_pure _ _) fun _ =>
          allQueriesSatisfy_bind (ih _ _ _) fun _ => allQueriesSatisfy_pure _ _
  | challenge C tail ih =>
      intro codec ProverOut prover sp
      rw [TaggedProver.runProverSpongeTagged]
      split
      · exact allQueriesSatisfy_pure _ _
      · refine allQueriesSatisfy_bind (route_clean (liftAmbient_noInverse _)) fun w => ?_
        refine allQueriesSatisfy_bind (routeProgram_clean (liftForward_noInverse _)) fun r => ?_
        obtain ⟨encoded, next⟩ := r
        exact allQueriesSatisfy_bind (ih _ _ _) fun _ => allQueriesSatisfy_pure _ _

open Interaction in
/-- The tagged prover from its start makes only clean calls. -/
theorem fromStart_clean {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ)) (stmt : StmtIn)
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut) :
    AllQueriesSatisfy (TaggedProver.runProverFromStartTagged schedule codec sampleSalt
      stmt prover) (Clean (ambient := ambient)) := by
  refine allQueriesSatisfy_bind (route_clean (start_noInverse stmt)) fun sp0 => ?_
  refine allQueriesSatisfy_bind (route_clean (liftAmbient_noInverse _)) fun salt => ?_
  refine allQueriesSatisfy_bind (route_clean (liftForward_noInverse _)) fun sp => ?_
  exact allQueriesSatisfy_bind (tagged_clean schedule codec prover sp) fun _ =>
    allQueriesSatisfy_pure _ _

section Relation

variable [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]
  [SampleableType (CanonicalSpongeState U)]

omit [SpongeUnit U] in
/-- One clean routed call against the lazy history is one honest-handler call. -/
private theorem query_step (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (q : (CapacityMonitor.HonestSpec (TaggedProver.Full ambient StmtIn U)
      (CanonicalSpongeState U)).Domain) (hq : Clean (ambient := ambient) q)
    (s : world.State) (st : LazyTable.State (CanonicalSpongeState U)) :
    (fun z => (z.1.1, z.1.2, CapacityMonitor.toHistory z.2.1 z.2.2)) <$>
      (simulateQ (LazyTable.logImpl (FixedWorld.auxImpl world))
        ((simulateQ (FixedWorld.route hash)
          (ProgrammingRoute.route q)).run s)).run st =
    (CapacityMonitor.handler (FixedWorld.fixedWorldHandler world hash (Equiv.refl _)) q).run
      (s, CapacityMonitor.toHistory st.1 st.2) := by
  rcases q with q | ⟨kind, x⟩
  · rcases q with n | a | stmt | p | p <;>
      first
      | exact hq.elim
      | simp [ProgrammingRoute.route, FixedWorld.route,
          LazyTable.logImpl, FixedWorld.auxImpl, CapacityMonitor.handler,
          FixedWorld.fixedWorldHandler, StateT.run_mk, Functor.map_map]
  · cases kind with
    | normal =>
        have h := CapacityMonitor.lazy_normal_eq_step
          (CapacityMonitor.toHistory st.1 st.2) x
        have hm := congrArg
          (fun c : ProbComp (CanonicalSpongeState U ×
              CapacityMonitor.History (CanonicalSpongeState U)) =>
            (fun z => (z.1, s, z.2)) <$> c) h
        simpa [ProgrammingRoute.route, FixedWorld.route,
          LazyTable.logImpl, CapacityMonitor.handler, StateT.run_mk,
          Functor.map_map, CapacityMonitor.toHistory] using hm
    | program =>
        simp [ProgrammingRoute.route, FixedWorld.route,
          LazyTable.logImpl, CapacityMonitor.handler, CapacityMonitor.step,
          CapacityMonitor.toHistory, StateT.run_mk, Functor.map_map]

omit [SpongeUnit U] in
/-- A clean tagged computation, routed and run against the lazy history, has the law of the
honest handler started from that history. -/
theorem lazy_eq_handler (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) {β : Type}
    (T : OracleComp (CapacityMonitor.HonestSpec (TaggedProver.Full ambient StmtIn U)
      (CanonicalSpongeState U)) β)
    (hT : AllQueriesSatisfy T (Clean (ambient := ambient))) (s : world.State)
    (st : LazyTable.State (CanonicalSpongeState U)) :
    (fun z => (z.1.1, z.1.2, CapacityMonitor.toHistory z.2.1 z.2.2)) <$>
      (simulateQ (LazyTable.logImpl (FixedWorld.auxImpl world))
        ((simulateQ (FixedWorld.route hash)
          (simulateQ ProgrammingRoute.route T)).run s)).run st =
    (simulateQ (CapacityMonitor.handler
      (FixedWorld.fixedWorldHandler world hash (Equiv.refl _))) T).run
      (s, CapacityMonitor.toHistory st.1 st.2) := by
  induction T using OracleComp.inductionOn generalizing s st with
  | pure a => simp
  | query_bind q next ih =>
      rw [allQueriesSatisfy_query_bind_iff] at hT
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, _root_.map_bind]
      rw [← query_step world hash q hT.1 s st, bind_map_left]
      exact bind_congr fun w => ih w.1.1 (hT.2 _) w.1.2 w.2

end Relation

end Interactive.DuplexSponge.MonitoredHonestPhase
