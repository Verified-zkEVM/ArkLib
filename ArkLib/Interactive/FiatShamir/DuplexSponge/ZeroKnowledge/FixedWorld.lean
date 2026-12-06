/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.TaggedProver
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.Defs
public import ArkLib.Security.PermutationProgramming.PermutationTrace
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.ProgrammingRoute

/-!
# The ideal world with a fixed hash and permutation

The ideal world after fixing its sampled hash and permutation, with the ambient state reified
in the generic programming source, and the real endpoint of that source.
-/

@[expose] public section

/-!
## The ideal world with a fixed hash and permutation

`fixedHandler` answers hash and permutation queries from one sampled hash and permutation and
threads only the ambient state. Running it agrees with the ideal-world handler.
-/

namespace Interactive.DuplexSponge.FixedWorld

open OracleComp OracleSpec Oracle PermutationConditioning

variable {ι StmtIn U : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U]

/-- The ideal world's fixed hash and permutation, with only ambient state threaded. -/
def fixedWorldHandler [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]
    (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) :
    QueryImpl (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (StateT world.State ProbComp) where
  toFun
  | .inl q => StateT.mk fun s => (fun r => (r, s)) <$> query (spec := unifSpec) q
  | .inr (.inl q) => world.impl q
  | .inr (.inr (.inl stmt)) => pure (hash stmt)
  | .inr (.inr (.inr (.inl input))) => pure (p input)
  | .inr (.inr (.inr (.inr output))) => pure (p.symm output)

/-- The fixed handler is the ideal-world handler after fixing its sampled hash and
permutation; the ambient state is the only changing component. -/
private theorem idealWorld_fixed_query [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]
    (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) (s : world.State)
    (q : (unifSpec + (ambient + duplexSpongeOracle StmtIn U)).Domain) :
    ((idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle.withImports.impl q).run
      (s, hash, p) =
      (fun z => (z.1, z.2, hash, p)) <$> (fixedWorldHandler world hash p q).run s := by
  rcases q with priv | amb | stmt | input | output
  · change (fun r => (r, s, hash, p)) <$> (query (spec := unifSpec) priv : ProbComp _) =
        (fun z => (z.1, z.2, hash, p)) <$>
          ((fun r => (r, s)) <$> (query (spec := unifSpec) priv : ProbComp _))
    rw [Functor.map_map]
  · rfl
  all_goals rfl

/-- The fixed product handler and ambient-only handler have the same law. -/
private theorem explicit_fixed_run [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]
    {α : Type} (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (s : world.State) :
    ((simulateQ
      (unifSpec.passthrough + QueryImpl.parallelStateT world.impl
        DuplexSpongeOracleFamily.answer) program).run (s, hash, p)) =
      (fun z => (z.1, z.2, hash, p)) <$>
        (simulateQ (fixedWorldHandler world hash p) program).run s := by
  induction program using OracleComp.inductionOn generalizing s with
  | pure a => rfl
  | query_bind q next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      have hbridge := idealWorld_fixed_query world hash p s q
      dsimp only [StatefulOracle.withImports, idealWorldWith, ambientWorld,
        ProgrammableOracle.prod, idealWorld, StatefulOracle.prod] at hbridge
      rw [hbridge]
      simp only [bind_map_left, map_bind]
      apply bind_congr
      intro z
      simpa only [Function.comp_def] using ih z.1 z.2

/-- The explicit product handler is the one used in `idealWorldWith`. -/
theorem idealWorld_fixed_run [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]
    {α : Type} (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (s : world.State) :
    ((simulateQ
      (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle.withImports.impl
      program).run (s, hash, p)) =
      (fun z => (z.1, z.2, hash, p)) <$>
        (simulateQ (fixedWorldHandler world hash p) program).run s := by
  dsimp only [StatefulOracle.withImports, idealWorldWith, ambientWorld,
    ProgrammableOracle.prod, idealWorld, StatefulOracle.prod]
  exact explicit_fixed_run world hash p program s

end Interactive.DuplexSponge.FixedWorld

/-!
## Auxiliary oracles of the chooser

Private coins and ambient-world queries, with the ambient state passed explicitly, form the
auxiliary oracle of the generic permutation-programming game.
-/

namespace Interactive.DuplexSponge.FixedWorld

open OracleComp OracleSpec Oracle MeasureTheory PermutationTrace
open scoped ENNReal

variable {ι StmtIn U : Type} {ambient : OracleSpec ι}
  [SpongeSize U] [SpongeUnit U]

abbrev Aux (ambient : OracleSpec ι) (σ : Type) : OracleSpec (Nat ⊕ (ι × σ)) :=
  unifSpec + OracleSpec.ofFn (fun q : ι × σ => ambient.Range q.1 × σ)

def auxImpl (world : StatefulOracle unifSpec ambient) :
    QueryImpl (Aux ambient world.State) ProbComp where
  toFun
  | .inl q => query (spec := unifSpec) q
  | .inr (q, s) => (world.impl q).run s

end Interactive.DuplexSponge.FixedWorld

/-!
## Reify ambient state in the generic programming source

The shared comparison expects a stateless auxiliary handler. Each ambient query carries its
incoming state explicitly, while a local state transformer threads that state through the
chooser, honest prover, and distinguisher. The public statement hash is fixed for this run.
-/

namespace Interactive.DuplexSponge.FixedWorld

open OracleComp OracleSpec

variable {ι StmtIn U σ : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U]

abbrev Auxiliary := FixedWorld.Aux ambient σ

abbrev Target := Auxiliary (ambient := ambient) (σ := σ) +
  ProgrammingRoute.Source (U := U)

/-- Carry the actual ambient state through a source program without making the shared
auxiliary law stateful. -/
def route (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) :
    QueryImpl (ProgrammingRoute.Target (ambient := ambient) (StmtIn := StmtIn) (U := U))
      (StateT σ (OracleComp (Target (ambient := ambient) (U := U) (σ := σ)))) where
  toFun
  | .inl (.inl q) => StateT.mk fun s =>
      (fun a => (a, s)) <$> liftM (OracleSpec.query (spec := Target (ambient := ambient)
        (U := U) (σ := σ)) (.inl (.inl q)))
  | .inl (.inr (.inl q)) => StateT.mk fun s =>
      liftM (OracleSpec.query (spec := Target (ambient := ambient)
        (U := U) (σ := σ)) (.inl (.inr (q, s))))
  | .inl (.inr (.inr stmt)) => pure (hash stmt)
  | .inr q => StateT.mk fun s =>
      (fun a => (a, s)) <$> liftM (OracleSpec.query (spec := Target (ambient := ambient)
        (U := U) (σ := σ)) (.inr q))

end Interactive.DuplexSponge.FixedWorld

/-!
## Real endpoint of the generic source is the fixed world

The real source answers normal and programming queries using the same fixed permutation.
The state-reified auxiliary query carries the ambient state. Query-wise equality lifts
to arbitrary adaptive source computations by `simulateQ_StateT_compose`.
-/

namespace Interactive.DuplexSponge.FixedWorld

open OracleComp OracleSpec Oracle

variable {ι StmtIn U : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U]

/-- Fixed answers for the generic tagged source. -/
def fixedSourceHandler (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) :
    QueryImpl (ProgrammingRoute.Target (ambient := ambient) (StmtIn := StmtIn) (U := U))
      (StateT world.State ProbComp) where
  toFun
  | .inl (.inl q) => StateT.mk fun s =>
      (fun r => (r, s)) <$> query (spec := unifSpec) q
  | .inl (.inr (.inl q)) => world.impl q
  | .inl (.inr (.inr stmt)) => pure (hash stmt)
  | .inr (.inl (.inl x)) => pure (p x)
  | .inr (.inl (.inr y)) => pure (p.symm y)
  | .inr (.inr x) => pure (p x)

omit [SpongeUnit U] in
/-- Interpreting the state-reified route under the shared real answer handler agrees on each
query with the actual fixed hash, ambient state, and permutation. -/
private theorem query_real (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U))
    (q : (ProgrammingRoute.Target (ambient := ambient) (StmtIn := StmtIn) (U := U)).Domain)
    (s : world.State) :
    simulateQ
      (PermutationProgramming.Endpoints.eagerRealAnswersWithAux
        (FixedWorld.auxImpl world) p)
      ((FixedWorld.route hash q).run s) =
      (fixedSourceHandler world hash p q).run s := by
  rcases q with ((priv | (amb | stmt)) | ((x | y) | program))
  all_goals first
    | rfl
    | simp [FixedWorld.route, FixedWorld.auxImpl,
        PermutationProgramming.Endpoints.eagerRealAnswersWithAux, fixedSourceHandler]

omit [SpongeUnit U] in
/-- The shared eager real answer semantics equal the fixed-permutation semantics for
every adaptive routed computation, retaining the final ambient state. -/
theorem program_real (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U))
    {β : Type}
    (program : OracleComp (ProgrammingRoute.Target (ambient := ambient)
      (StmtIn := StmtIn) (U := U)) β)
    (s : world.State) :
    simulateQ
      (PermutationProgramming.Endpoints.eagerRealAnswersWithAux
        (FixedWorld.auxImpl world) p)
      ((simulateQ (FixedWorld.route hash) program).run s) =
      (simulateQ (fixedSourceHandler world hash p) program).run s := by
  exact simulateQ_StateT_compose _ _ _ (query_real world hash p) program s

omit [SpongeUnit U] in
/-- Erasing generic tags and using the actual fixed handler gives the same answers
as the tagged source's fixed handler. -/
theorem erase_fixed [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]
    (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) {β : Type}
    (program : OracleComp (ProgrammingRoute.Target (ambient := ambient)
      (StmtIn := StmtIn) (U := U)) β) :
    simulateQ (FixedWorld.fixedWorldHandler world hash p)
      (simulateQ ProgrammingRoute.eraseRoute program) =
      simulateQ (fixedSourceHandler world hash p) program := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  rcases q with ((priv | (amb | stmt)) | ((x | y) | program))
  all_goals first
    | rfl
    | simp [ProgrammingRoute.eraseRoute, FixedWorld.fixedWorldHandler, fixedSourceHandler]

end Interactive.DuplexSponge.FixedWorld

/-!
## Projection of the eager real endpoint

After discarding bookkeeping tables, the generic eager real endpoint samples one permutation
and answers the program against it, retaining the permutation.
-/

namespace Interactive.DuplexSponge.FixedWorld

open OracleComp OracleSpec Oracle PermutationProgramming

variable {ι StmtIn U : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U]
  [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]

noncomputable local instance : SampleableType (Equiv.Perm (CanonicalSpongeState U)) :=
  SampleableType.ofFintype _

omit [SpongeUnit U] in
/-- Erasing only the generic real endpoint's tables keeps its output and sampled permutation
jointly, which is the data needed by the second adversarial stage. -/
theorem eagerReal_project {σ β : Type}
    (auxImpl : QueryImpl (FixedWorld.Auxiliary (ambient := ambient)
      (σ := σ)) ProbComp)
    (program : OracleComp (FixedWorld.Target (ambient := ambient) (U := U)
      (σ := σ)) β) :
    (fun z => (z.1.1, z.2)) <$> Endpoints.eagerRealWithAux auxImpl program =
    (do
      let p ← $ᵗ (Equiv.Perm (CanonicalSpongeState U))
      let a ← simulateQ (Endpoints.eagerRealAnswersWithAux auxImpl p) program
      pure (a, p)) := by
  simp only [Endpoints.eagerRealWithAux, map_bind,
    Endpoints.eagerRealFinishWithAux, Functor.map_map, bind_pure_comp]
  refine bind_congr fun p => ?_
  calc
    _ = (fun a => (a, p)) <$>
      (Prod.fst <$> (simulateQ (Endpoints.withAuxTotal auxImpl (Endpoints.eagerRealImpl p))
        program).run Endpoints.emptyTables) := by rw [Functor.map_map]
    _ = _ := by rw [Endpoints.eagerRealWithAux_run_forget_tables]

end Interactive.DuplexSponge.FixedWorld
