/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.HybridProver

/-!
# The simulated game against fixed oracles

The zero-knowledge simulated game samples the ambient state, statement hash and
permutation, runs the chooser and the simulator against them, installs the simulator's program,
and runs the second stage. Under a stateless ambient world, the simulator's core is a sampled
view, a uniform salt, the hash start, salt absorption, and the compilation of the view's
transcript against the fixed permutation.
-/

@[expose] public section

namespace Interactive.DuplexSponge.SimulatedGame

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec Oracle
open HybridHandler HybridProver
  Interactive.NARG PermutationProgramming ProgrammedHonestSponge

/-- A two-stage game whose middle step updates the second state component runs as three
explicit state-passing stages. -/
private theorem programmedGame_run {κ : Type} {spec : OracleSpec κ} {σ₁ σ₂ C A P Prog O : Type}
    (impl : QueryImpl spec (StateT (σ₁ × σ₂) ProbComp)) (update : σ₂ → Prog → σ₂)
    (choose : OracleComp spec (C × A)) (core : C → OracleComp spec (P × Prog))
    (distinguish : A → P → OracleComp spec O) (st : σ₁ × σ₂) :
    (do
      let x ← simulateQ impl choose
      let y ← simulateQ impl (core x.1)
      let state ← get
      set (state.1, update state.2 y.2)
      let o ← simulateQ impl (distinguish x.2 y.1)
      pure (some o) : StateT (σ₁ × σ₂) ProbComp (Option O)).run' st = (do
      let z ← (simulateQ impl choose).run st
      let w ← (simulateQ impl (core z.1.1)).run z.2
      some <$> (simulateQ impl (distinguish z.1.2 w.1.1)).run' (w.2.1, update w.2.2 w.1.2)) := by
  simp [StateT.run'_eq, StateT.run_bind, bind_assoc, map_eq_bind_pure_comp]

/-- Binding three independent draws returned as a tuple. -/
private theorem bind_three_pure {α β γ δ : Type} (a : ProbComp α) (b : α → ProbComp β)
    (c : α → β → ProbComp γ) (f : α × β × γ → ProbComp δ) :
    ((do
      let x ← a
      let y ← b x
      let z ← c x y
      pure (x, y, z)) >>= f) = (do
      let x ← a
      let y ← b x
      let z ← c x y
      f (x, y, z)) := by
  simp [bind_assoc]

variable {ι StmtIn U Output : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]

/-- In the simulated game, a DSFS program installs into the permutation state before
the distinguisher's second stage. -/
private theorem zkSimExp_programmed {ProofType : Type}
    (world : StatefulOracle unifSpec ambient)
    (inputRelation : PromiseRelation StmtIn)
    (simCore : StmtIn → OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (ProofType × PermutationProgram U))
    (adv : ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U)
      inputRelation ProofType Output) :
    zkSimExp (idealWorldWith (StmtIn := StmtIn) (U := U) world)
      (fun stmt => do
        let (proof, program) ← simCore stmt
        pure (proof, (none, some program))) adv =
      let base := (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle
      base.runGame do
        let (choice, aux) ← simulateQ base.withImports.impl adv.choose
        let (proof, program) ← simulateQ base.withImports.impl (simCore choice.1)
        let state : base.State ← get
        let updated : base.State := (state.1, programmedRealization state.2 program)
        set updated
        return some (← simulateQ base.withImports.impl (adv.distinguish aux proof)) := by
  simp only [zkSimExp, simulateQ_bind, simulateQ_pure,
    LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  congr 1

/-- The simulated game with a simulator that returns a proof and a permutation program is the
chooser, the simulator core, and the second stage against fixed sampled oracles, with the
program installed before the second stage. -/
theorem zkSimExp_fixed {ProofType : Type} (world : StatefulOracle unifSpec ambient)
    (inputRelation : PromiseRelation StmtIn)
    (simCore : StmtIn → OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (ProofType × PermutationProgram U))
    (adv : ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U) inputRelation ProofType
      Output) :
    zkSimExp (idealWorldWith (StmtIn := StmtIn) (U := U) world)
      (fun stmt => do
        let (proof, program) ← simCore stmt
        pure (proof, (none, some program))) adv = (do
      let s ← world.init
      let hash ← duplexSpongeHashOracleDistribution StmtIn U
      let p ← duplexSpongePermutationOracleDistribution U
      let z ← (simulateQ (FixedWorld.fixedWorldHandler world hash p) adv.choose).run s
      let w ← (simulateQ (FixedWorld.fixedWorldHandler world hash p) (simCore z.1.1.1)).run
        z.2
      some <$> (simulateQ (FixedWorld.fixedWorldHandler world hash
        (PermutationConditioning.install p w.1.2)) (adv.distinguish z.1.2 w.1.1)).run' w.2) := by
  rw [zkSimExp_programmed]
  simp only [StatefulOracle.runGame]
  refine (bind_congr fun st => programmedGame_run
    ((idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle.withImports.impl)
    programmedRealization adv.choose (fun c => simCore c.1) adv.distinguish st).trans ?_
  have hinit : (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle.init = (do
      let s ← world.init
      let hash ← duplexSpongeHashOracleDistribution StmtIn U
      let p ← duplexSpongePermutationOracleDistribution U
      pure ((s, (hash, p)) : (idealWorldWith (StmtIn := StmtIn) (U := U) world).State)) := by
    simp only [idealWorldWith, ProgrammableOracle.prod, StatefulOracle.prod, ambientWorld,
      idealWorld, DuplexSpongeOracleFamily.sample, bind_assoc, LawfulMonad.pure_bind]
  rw [hinit]
  refine (bind_three_pure _ _ _ _).trans ?_
  refine bind_congr fun s => bind_congr fun hash => bind_congr fun p => ?_
  refine (congrArg (· >>= _)
    (FixedWorld.idealWorld_fixed_run world hash p adv.choose s)).trans ?_
  refine (bind_map_left _ _ _).trans ?_
  refine bind_congr fun z => ?_
  refine (congrArg (· >>= _)
    (FixedWorld.idealWorld_fixed_run world hash p (simCore z.1.1.1) z.2)).trans ?_
  refine (bind_map_left _ _ _).trans ?_
  refine bind_congr fun w => ?_
  have h := FixedWorld.idealWorld_fixed_run world hash
    (PermutationConditioning.install p w.1.2) (adv.distinguish z.1.2 w.1.1) w.2
  simp only [StateT.run'_eq] at h ⊢
  refine (congrArg (fun x => some <$> (Prod.fst <$> x)) h).trans ?_
  have key : ∀ {τ : Type} (x : ProbComp (Output × world.State)) (c : τ),
      some <$> (Prod.fst <$> ((fun z => (z.1, z.2, c)) <$> x)) =
        some <$> ((fun a => a.1) <$> x) := by
    intro τ x c
    simp only [Functor.map_map]
  exact key _ _

/-- Ambient, hash and permutation calls answered by a stateless ambient handler, a fixed hash
and a fixed permutation. -/
def fixedRest (ambImpl : QueryImpl ambient ProbComp)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) :
    QueryImpl (ambient + duplexSpongeOracle StmtIn U) ProbComp where
  toFun
  | .inl q => ambImpl q
  | .inr (.inl stmt) => pure (hash stmt)
  | .inr (.inr (.inl x)) => pure (p x)
  | .inr (.inr (.inr y)) => pure (p.symm y)

/-- Private coins pass through; all other calls use fixed oracles. -/
abbrev fixedImpl (ambImpl : QueryImpl ambient ProbComp)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) :
    QueryImpl (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) ProbComp :=
  QueryImpl.id' unifSpec + fixedRest ambImpl hash p

omit [SpongeUnit U] in
/-- Under a stateless ambient world, the fixed handler never changes its state. -/
theorem fixedHandler_stateless (ambImpl : QueryImpl ambient ProbComp)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) {α : Type}
    (oa : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) (u : PUnit) :
    (simulateQ (FixedWorld.fixedWorldHandler (StatefulOracle.ofStateless ambImpl) hash p)
      oa).run u = (fun r => (r, u)) <$> simulateQ (fixedImpl ambImpl hash p) oa := by
  refine run_simulateQ_stateless _ _ (fun q u => ?_) oa u
  rcases q with priv | amb | stmt | x | y
  all_goals simp [FixedWorld.fixedWorldHandler, fixedRest, QueryImpl.Stateful.ofStateless]

section Core

variable [FinEnum U] [Nonempty U]

omit [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U] in
/-- The simulator's core against fixed oracles: a sampled view, a uniform salt, the hash start,
salt absorption, and the compilation of the view's transcript. -/
theorem simCore_fixed (ambImpl : QueryImpl ambient ProbComp)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) (protocol : Protocol) {δ : Nat}
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    (viewSimulator : HonestVerifierSimulator StmtIn protocol) (stmt : StmtIn) :
    simulateQ (fixedImpl ambImpl hash p) (do
      let view ← liftM (viewSimulator stmt)
      compileView (ambient := ambient) protocol codec sampler (uniformSalt (U := U) δ) stmt
        view) = (do
      let view ← viewSimulator stmt
      let salt ← uniformSalt (U := U) δ
      let sponge0 ← simulateQ (hashImpl hash) (DuplexSponge.start stmt)
      let sponge ← simulateQ (fixedForward p) (sponge0.absorb salt.toList)
      let program ← compileFixed p protocol codec sampler view.2.1 sponge
      pure ((salt, view.1), program)) := by
  have hhash : ∀ {α : Type} (x : OracleComp (StmtIn →ₒ Vector U (SpongeSize.C U)) α),
      simulateQ (fixedImpl ambImpl hash p) (simulateQ
        (⟨fun q => query (spec := unifSpec + (ambient + duplexSpongeOracle StmtIn U))
          (.inr (.inr (.inl q)))⟩ : QueryImpl _ _) x) = simulateQ (hashImpl hash) x := by
    intro α x
    refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun q => ?_) x
    simp [fixedRest, hashImpl]
  have hforward : ∀ {α : Type}
      (x : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α),
      simulateQ (fixedImpl ambImpl hash p) (simulateQ
        (⟨fun q => query (spec := unifSpec + (ambient + duplexSpongeOracle StmtIn U))
          (.inr (.inr (.inr (.inl q))))⟩ : QueryImpl _ _) x) = simulateQ (fixedForward p) x := by
    intro α x
    refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun q => ?_) x
    simp [fixedRest, fixedForward]
  have hcompile : ∀ {α : Type}
      (x : OracleComp (unifSpec + forwardPermutationOracle (CanonicalSpongeState U)) α),
      simulateQ (fixedImpl ambImpl hash p) (simulateQ
        (⟨fun
          | .inl q => query (spec := unifSpec + (ambient + duplexSpongeOracle StmtIn U)) (.inl q)
          | .inr q => query (spec := unifSpec + (ambient + duplexSpongeOracle StmtIn U))
              (.inr (.inr (.inr (.inl q))))⟩ : QueryImpl _ _) x) =
        simulateQ (coinsForward p) x := by
    intro α x
    refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun q => ?_) x
    rcases q with q | q
    · simp [coinsForward]
    · simp [fixedRest, coinsForward, fixedForward]
  simp only [compileView, simulateQ_bind, simulateQ_pure, QueryImpl.simulateQ_add_liftM_left,
    simulateQ_id', hhash, hforward, compileFixed]
  refine bind_congr fun view => bind_congr fun salt => bind_congr fun sponge0 =>
    bind_congr fun sponge => ?_
  exact congrArg (· >>= _) (hcompile _)

end Core

end Interactive.DuplexSponge.SimulatedGame
