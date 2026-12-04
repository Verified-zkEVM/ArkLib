/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.FirstHybrid

/-!
# A direct handler for the programmed honest game

The programmed honest game runs the routed chooser and honest prover through the ambient-state
route and then through the generic eager hybrid oracle with its dual tables. Only the programmed
table matters for the second adversarial stage. `hybridHandler` answers the routed queries
directly, threading the ambient state and the programmed edges, and the programmed honest game
is the chooser and honest prover under this handler followed by the second stage on the
installed permutation. The chooser never programs, so it runs under the fixed handler.
-/

@[expose] public section

namespace Interactive.DuplexSponge.HybridHandler

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec Oracle
  Interactive.NARG PermutationProgramming

section Generic

variable {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂} {σ τ τ' : Type}

/-- A reduction with its own state, followed by a stateful inner handler, agrees with a single
handler on the reduction state and a projection of the inner state, once it agrees per query. -/
private theorem map_run_simulateQ_nested
    (red : QueryImpl spec₁ (StateT σ (OracleComp spec₂)))
    (impl : QueryImpl spec₂ (StateT τ ProbComp))
    (game : QueryImpl spec₁ (StateT (σ × τ') ProbComp)) (proj : τ → τ')
    (bridge : ∀ q s t, (fun z => (z.1.1, (z.1.2, proj z.2))) <$>
      (simulateQ impl ((red q).run s)).run t = (game q).run (s, proj t))
    {α : Type} (oa : OracleComp spec₁ α) (s : σ) (t : τ) :
    (fun z => (z.1.1, (z.1.2, proj z.2))) <$> (simulateQ impl ((simulateQ red oa).run s)).run t =
      (simulateQ game oa).run (s, proj t) := by
  induction oa using OracleComp.inductionOn generalizing s t with
  | pure x => simp [StateT.run_pure]
  | query_bind q f ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, _root_.map_bind]
    rw [← bridge q s t, bind_map_left]
    exact bind_congr fun z => ih z.1.1 z.1.2 z.2

/-- A handler that leaves an extra state component untouched on every query leaves it
untouched on every computation. -/
private theorem run_simulateQ_frame
    (outer : QueryImpl spec₁ (StateT (σ × τ) ProbComp))
    (inner : QueryImpl spec₁ (StateT σ ProbComp))
    (hframe : ∀ q s l, (outer q).run (s, l) = (fun z => (z.1, (z.2, l))) <$> (inner q).run s)
    {α : Type} (oa : OracleComp spec₁ α) (s : σ) (l : τ) :
    (simulateQ outer oa).run (s, l) =
      (fun z => (z.1, (z.2, l))) <$> (simulateQ inner oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp [StateT.run_pure]
  | query_bind q f ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, _root_.map_bind]
    rw [hframe q s l, bind_map_left]
    exact bind_congr fun z => ih z.1 z.2

/-- A handler that never changes its state runs a computation as a stateless handler. -/
theorem run_simulateQ_stateless
    (outer : QueryImpl spec₁ (StateT σ ProbComp)) (inner : QueryImpl spec₁ ProbComp)
    (hstateless : ∀ q s, (outer q).run s = (fun r => (r, s)) <$> inner q)
    {α : Type} (oa : OracleComp spec₁ α) (s : σ) :
    (simulateQ outer oa).run s = (fun r => (r, s)) <$> simulateQ inner oa := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp [StateT.run_pure]
  | query_bind q f ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, _root_.map_bind]
    rw [hstateless q s, bind_map_left]
    exact bind_congr fun r => ih r s

end Generic

variable {ι StmtIn U Output : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U]
  [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]

noncomputable local instance : SampleableType (CanonicalSpongeState U) :=
  SampleableType.ofFintype _

noncomputable local instance : SampleableType (Equiv.Perm (CanonicalSpongeState U)) :=
  SampleableType.ofFintype _

/-- The routed chooser and honest prover against a fixed permutation, with the ambient state
and the programmed challenge-squeeze edges as state. Normal permutation calls read `p`, and
each programming call draws a fresh uniform state and records its edge. A proof device,
noncomputable through the uniform state sampler `SampleableType.ofFintype`. -/
noncomputable def hybridHandler (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) :
    QueryImpl (ProgrammingRoute.Target (ambient := ambient) (StmtIn := StmtIn) (U := U))
      (StateT (world.State × PermutationProgram U) ProbComp) where
  toFun
  | .inl (.inl q) => StateT.mk fun st => (fun r => (r, st)) <$> query (spec := unifSpec) q
  | .inl (.inr (.inl q)) => StateT.mk fun st =>
      (fun r => (r.1, (r.2, st.2))) <$> (world.impl q).run st.1
  | .inl (.inr (.inr stmt)) => pure (hash stmt)
  | .inr (.inl (.inl x)) => pure (p x)
  | .inr (.inl (.inr y)) => pure (p.symm y)
  | .inr (.inr x) => StateT.mk fun st =>
      (fun y => (y, (st.1, st.2 ++ ([(x, y)] : PermutationProgram U)))) <$>
        ($ᵗ (CanonicalSpongeState U))

omit [VCVCompatible StmtIn] [DecidableEq U] in
/-- The ambient-state route followed by the eager hybrid oracle answers each query like the
hybrid handler, after forgetting the original table. -/
private theorem hybrid_bridge (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U))
    (q : (ProgrammingRoute.Target (ambient := ambient) (StmtIn := StmtIn) (U := U)).Domain)
    (s : world.State) (t : KilledProgramming.Tables (CanonicalSpongeState U)) :
    (fun z => (z.1.1, (z.1.2, z.2.programmed))) <$>
      (simulateQ (Endpoints.withAuxTotal (FixedWorld.auxImpl world)
        (Endpoints.eagerHybridImpl p)) ((FixedWorld.route hash q).run s)).run t =
      (hybridHandler world hash p q).run (s, t.programmed) := by
  rcases q with ((priv | (amb | stmt)) | ((x | y) | x))
  all_goals first
    | rfl
    | simp [FixedWorld.route, hybridHandler, Endpoints.withAuxTotal,
        Endpoints.eagerHybridImpl, FixedWorld.auxImpl,
        KilledProgramming.Tables.recordNormal, KilledProgramming.Tables.recordProgram]

/-- The programmed honest game is the routed chooser and honest prover under the hybrid
handler, followed by the second stage against the permutation with the program installed. -/
theorem programmedHonestGame_eq {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ))
    {WitIn : StmtIn → Type} {StmtOut : Path schedule.toProtocol → Type}
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (R : Interactive.Reduction ambient schedule.toProtocol StmtIn WitIn StmtOut ProverOut)
    {inputRelation : PromiseRelation StmtIn}
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (adv : ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U) inputRelation
      (Proof U δ schedule.toProtocol) Output)
    (world : StatefulOracle unifSpec ambient) :
    FirstHybrid.programmedHonestGame schedule codec sampleSalt R witness adv world = (do
      let s ← world.init
      let hash ← duplexSpongeHashOracleDistribution StmtIn U
      let p ← $ᵗ (Equiv.Perm (CanonicalSpongeState U))
      let z ← (simulateQ (hybridHandler world hash p)
        (ProgrammingRoute.routedProgram schedule codec sampleSalt R witness adv)).run (s, [])
      some <$> (simulateQ (FixedWorld.fixedWorldHandler world hash
        (PermutationConditioning.install p z.2.2)) (adv.distinguish z.1.1 z.1.2)).run' z.2.1) := by
  unfold FirstHybrid.programmedHonestGame FirstHybrid.hybridEndpoint
    Endpoints.eagerHybridWithAux Endpoints.eagerHybridFinishWithAux FirstHybrid.honestCore
  refine bind_congr fun s => bind_congr fun hash => ?_
  simp only [bind_assoc, LawfulMonad.pure_bind]
  refine bind_congr fun p => ?_
  have h := map_run_simulateQ_nested (FixedWorld.route hash)
    (Endpoints.withAuxTotal (FixedWorld.auxImpl world) (Endpoints.eagerHybridImpl p))
    (hybridHandler world hash p) KilledProgramming.Tables.programmed (hybrid_bridge world hash p)
    (ProgrammingRoute.routedProgram schedule codec sampleSalt R witness adv) s
    Endpoints.emptyTables
  change _ = StateT.run (simulateQ (hybridHandler world hash p)
    (ProgrammingRoute.routedProgram schedule codec sampleSalt R witness adv)) (s, []) at h
  rw [← h, bind_map_left]
  rfl

/-- The chooser only makes public calls, so the hybrid handler runs it like the fixed
handler and leaves the programmed edges unchanged. -/
theorem chooser_frame (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) {α : Type}
    (oa : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (s : world.State) (l : PermutationProgram U) :
    (simulateQ (hybridHandler world hash p) (simulateQ ProgrammingRoute.routePublic oa)).run
      (s, l) = (fun z => (z.1, (z.2, l))) <$>
        (simulateQ (FixedWorld.fixedWorldHandler world hash p) oa).run s := by
  rw [← QueryImpl.simulateQ_compose]
  refine run_simulateQ_frame _ _ (fun q s l => ?_) oa s l
  rcases q with priv | amb | stmt | x | y
  all_goals first
    | rfl
    | simp [ProgrammingRoute.routePublic, hybridHandler, FixedWorld.fixedWorldHandler]

end Interactive.DuplexSponge.HybridHandler
