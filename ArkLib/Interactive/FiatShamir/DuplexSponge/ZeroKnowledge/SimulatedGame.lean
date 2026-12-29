/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Simulator
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.HybridHandler

/-!
# The simulated game against fixed oracles

The zero-knowledge simulated game samples the ambient state, statement hash and
permutation, runs the chooser and the simulator against them, installs the simulator's program,
and runs the second stage if the simulator returns a view. Under a stateless ambient world,
the simulator's core is a sampled
view, a uniform salt, the hash start, salt absorption, and the compilation of the view's
transcript against the fixed permutation.
-/

@[expose] public section

namespace Interactive.DuplexSponge.SimulatedGame

open OracleComp OracleSpec HybridHandler Interactive.NARG PermutationProgramming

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

variable {ι StmtIn WitIn U Output : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]

/-- Package a simulator's proof and permutation program for the combined oracle world. -/
def packSimulatorCore {ProofType : Type} (world : StatefulOracle unifSpec ambient)
    (simCore : StmtIn → OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (Option (ProofType × PermutationProgram U))) :
    ZKSimulator (idealWorldWith (StmtIn := StmtIn) (U := U) world) StmtIn ProofType :=
  fun stmt => do
    let some (proof, program) ← simCore stmt | return none
    pure (some (proof, (none, some program)))

/-- In the simulated game, a DSFS program installs into the permutation state before
the distinguisher's second stage. -/
private theorem zkSimExp_programmed {ProofType : Type}
    (world : StatefulOracle unifSpec ambient)
    (inputRelation : Set (StmtIn × WitIn))
    (simCore : StmtIn → OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (Option (ProofType × PermutationProgram U)))
    (adv : ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U)
      inputRelation ProofType Output) :
    zkSimExp (idealWorldWith (StmtIn := StmtIn) (U := U) world)
      (packSimulatorCore world simCore) adv =
      let base := (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle
      base.runGame do
        let (choice, aux) ← simulateQ base.withImports.impl adv.choose
        let some (proof, program) ← simulateQ base.withImports.impl (simCore choice.val.1)
          | return none
        let state : base.State ← get
        let updated : base.State := (state.1, programmedRealization state.2 program)
        set updated
        return some (← simulateQ base.withImports.impl (adv.distinguish aux proof)) := by
  simp only [zkSimExp, packSimulatorCore, simulateQ_bind, LawfulMonad.bind_assoc]
  congr 1
  apply bind_congr
  rintro ⟨choice, aux⟩
  apply bind_congr
  rintro (_ | ⟨proof, program⟩) <;> simp only [simulateQ_pure, LawfulMonad.pure_bind]
  rfl

/-- Continue the fixed-oracle game on success, installing the program before distinguishing. -/
def finishFixedGame {ProofType : Type} (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U))
    (distinguish : ProofType → OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      Output) (w : Option (ProofType × PermutationProgram U) × world.State) :
    ProbComp (Option Output) :=
  match w.1 with
  | none => pure none
  | some (proof, program) =>
    some <$> (simulateQ (FixedWorld.fixedWorldHandler world hash
      (PermutationConditioning.install p program)) (distinguish proof)).run' w.2

/-- The simulated game with a simulator that returns a proof and a permutation program is the
chooser, the simulator core, and the second stage against fixed sampled oracles, with the
program installed before the second stage. -/
theorem zkSimExp_fixed {ProofType : Type} (world : StatefulOracle unifSpec ambient)
    (inputRelation : Set (StmtIn × WitIn))
    (simCore : StmtIn → OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (Option (ProofType × PermutationProgram U)))
    (adv : ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U) inputRelation ProofType
      Output) :
    zkSimExp (idealWorldWith (StmtIn := StmtIn) (U := U) world)
      (packSimulatorCore world simCore) adv = (do
      let s ← world.init
      let hash ← duplexSpongeHashOracleDistribution StmtIn U
      let p ← duplexSpongePermutationOracleDistribution U
      let z ← (simulateQ (FixedWorld.fixedWorldHandler world hash p) adv.choose).run s
      let w ← (simulateQ (FixedWorld.fixedWorldHandler world hash p)
        (simCore z.1.1.val.1)).run z.2
      finishFixedGame world hash p (adv.distinguish z.1.2) w) := by
  refine (zkSimExp_programmed world inputRelation simCore adv).trans ?_
  simp only [StatefulOracle.runGame]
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
  let impl : QueryImpl (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (StateT (world.State × DuplexSpongeOracleFamily StmtIn U) ProbComp) :=
    (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle.withImports.impl
  change (do
      let (choice, aux) ← simulateQ impl adv.choose
      let some (proof, program) ← simulateQ impl (simCore choice.val.1) | return none
      let state ← get
      set (state.1, programmedRealization state.2 program)
      return some (← simulateQ impl (adv.distinguish aux proof)) :
      StateT (world.State × DuplexSpongeOracleFamily StmtIn U) ProbComp
        (Option Output)).run' (s, hash, p) = _
  simp only [StateT.run'_eq, StateT.run_bind, _root_.map_bind]
  refine (congrArg (· >>= _)
    (FixedWorld.idealWorld_fixed_run world hash p adv.choose s)).trans ?_
  refine (bind_map_left _ _ _).trans ?_
  refine bind_congr fun z => ?_
  refine (congrArg (· >>= _)
    (FixedWorld.idealWorld_fixed_run world hash p (simCore z.1.1.val.1) z.2)).trans ?_
  refine (bind_map_left _ _ _).trans ?_
  refine bind_congr fun w => ?_
  unfold finishFixedGame
  rcases w with ⟨_ | ⟨proof, program⟩, state⟩
  · simp [StateT.run_pure]
  simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
    LawfulMonad.pure_bind, _root_.map_bind]
  let p' := PermutationConditioning.install p program
  let respond := adv.distinguish z.1.2 proof
  have h :
      (simulateQ impl respond).run (state, hash, p') =
        (fun a : Output × world.State => (a.1, a.2, hash, p')) <$>
          (simulateQ (FixedWorld.fixedWorldHandler world hash p') respond).run state :=
    FixedWorld.idealWorld_fixed_run world hash p' respond state
  have hm := congrArg
    (fun x : ProbComp (Output × world.State × DuplexSpongeOracleFamily StmtIn U) =>
      (fun a => some a.1) <$> x) h
  simp only [Functor.map_map] at hm
  simpa only [map_eq_bind_pure_comp, LawfulMonad.pure_bind, bind_assoc, Function.comp_def,
    StateT.run'_eq, programmedRealization] using hm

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

/-- Answer statement hashes with a fixed hash. -/
abbrev fixedHash (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) :
    QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) ProbComp :=
  ⟨fun stmt => pure (hash stmt)⟩

/-- Answer forward queries with a fixed permutation. -/
abbrev fixedPermutation (p : Equiv.Perm (CanonicalSpongeState U)) :
    QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp :=
  ⟨fun x => pure (p x)⟩

omit [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U] in
/-- A sampled view compiles against the fixed hash and permutation. -/
theorem compileView_fixed (ambImpl : QueryImpl ambient ProbComp)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) (protocol : ProtocolSpec) {δ : Nat}
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    (sampleSalt : ProbComp (Vector U δ)) (stmt : StmtIn)
    (view : HonestVerifierView ambient protocol) :
    simulateQ (fixedImpl ambImpl hash p)
      (compileView protocol codec sampler sampleSalt stmt view) = (do
      let salt ← sampleSalt
      let sponge0 ← simulateQ (fixedHash hash) (DuplexSponge.start stmt)
      let sponge ← simulateQ (fixedPermutation p) (sponge0.absorb salt.toList)
      let some program ← simulateQ (QueryImpl.id' unifSpec + fixedPermutation p)
        (compileTranscriptSponge protocol codec sampler view.2.1.val sponge) | return none
      pure (some ((salt, view.1), program))) := by
  have hhash : ∀ {α : Type} (x : OracleComp (StmtIn →ₒ Vector U (SpongeSize.C U)) α),
      simulateQ (fixedImpl ambImpl hash p) (simulateQ
        (⟨fun q => query (spec := unifSpec + (ambient + duplexSpongeOracle StmtIn U))
          (.inr (.inr (.inl q)))⟩ : QueryImpl _ _) x) = simulateQ (fixedHash hash) x := by
    intro α x
    refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun q => ?_) x
    simp [fixedRest]
  have hforward : ∀ {α : Type}
      (x : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α),
      simulateQ (fixedImpl ambImpl hash p) (simulateQ
        (⟨fun q => query (spec := unifSpec + (ambient + duplexSpongeOracle StmtIn U))
          (.inr (.inr (.inr (.inl q))))⟩ : QueryImpl _ _) x) =
        simulateQ (fixedPermutation p) x := by
    intro α x
    refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun q => ?_) x
    simp [fixedRest]
  have hcompile : ∀ {α : Type}
      (x : OracleComp (unifSpec + forwardPermutationOracle (CanonicalSpongeState U)) α),
      simulateQ (fixedImpl ambImpl hash p) (simulateQ
        (⟨fun
          | .inl q => query (spec := unifSpec + (ambient + duplexSpongeOracle StmtIn U)) (.inl q)
          | .inr q => query (spec := unifSpec + (ambient + duplexSpongeOracle StmtIn U))
              (.inr (.inr (.inr (.inl q))))⟩ : QueryImpl _ _) x) =
        simulateQ (QueryImpl.id' unifSpec + fixedPermutation p) x := by
    intro α x
    refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun q => ?_) x
    rcases q with q | q
    · simp
    · simp [fixedRest, fixedPermutation]
  simp only [compileView, simulateQ_bind, QueryImpl.simulateQ_add_liftM_left,
    simulateQ_id', hhash, hforward]
  refine bind_congr fun salt => bind_congr fun sponge0 => bind_congr fun sponge => ?_
  refine (congrArg (· >>= _) (hcompile _)).trans (bind_congr fun r => ?_)
  cases r <;> simp

/-- The simulator before packaging its program, carrying view-simulation failure through. -/
def simulatorCore {δ : Nat} (protocol : ProtocolSpec) (codec : Codec protocol U)
    (sampler : ChallengeSampler protocol codec)
    (viewSimulator : HonestVerifierSimulator ambient StmtIn protocol) (stmt : StmtIn) :
    OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (Option (Proof U δ protocol × PermutationProgram U)) := do
  let some view ← liftM (viewSimulator stmt) | return none
  compileView (ambient := ambient) protocol codec sampler (uniformSalt (U := U) δ) stmt view

/-- The simulator core with all hash and permutation queries answered by fixed oracles. -/
def simulatedCore (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) {δ : Nat} (protocol : ProtocolSpec)
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    (viewSimulator : HonestVerifierSimulator ambient StmtIn protocol) (stmt : StmtIn) :
    ProbComp (Option (Proof U δ protocol × PermutationProgram U)) := do
  let some view ← viewSimulator stmt | return none
  let salt ← uniformSalt (U := U) δ
  let sponge0 ← simulateQ (fixedHash hash) (DuplexSponge.start stmt)
  let sponge ← simulateQ (fixedPermutation p) (sponge0.absorb salt.toList)
  let some program ← simulateQ (QueryImpl.id' unifSpec + fixedPermutation p)
    (compileTranscriptSponge protocol codec sampler view.2.1.val sponge) | return none
  pure (some ((salt, view.1), program))

omit [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U] in
/-- The simulator core returns failure or compiles the sampled view against fixed oracles. -/
theorem simCore_fixed (ambImpl : QueryImpl ambient ProbComp)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) (protocol : ProtocolSpec) {δ : Nat}
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    (viewSimulator : HonestVerifierSimulator ambient StmtIn protocol) (stmt : StmtIn) :
    simulateQ (fixedImpl ambImpl hash p)
      (simulatorCore (δ := δ) protocol codec sampler viewSimulator stmt) =
      simulatedCore hash p protocol codec sampler viewSimulator stmt := by
  simp only [simulatorCore, simulatedCore, simulateQ_bind, QueryImpl.simulateQ_add_liftM_left,
    simulateQ_id']
  refine bind_congr fun result => ?_
  rcases result with _ | view
  · rfl
  exact compileView_fixed ambImpl hash p protocol codec sampler _ stmt view

end Core

end Interactive.DuplexSponge.SimulatedGame
