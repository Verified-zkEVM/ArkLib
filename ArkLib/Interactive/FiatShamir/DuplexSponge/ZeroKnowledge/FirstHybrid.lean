/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.FixedWorld
public import VCVio.OracleComp.EvalDist.Sum

/-!
# The first zero-knowledge hybrid

The real NARG experiment, the eager real endpoint of the programming comparison, and the
programmed honest game. Their distance is at most the probability of a bad dual table.
-/

@[expose] public section

/-!
## The eager real endpoint and the NARG experiment

The NARG proof-only prover for the compiler is exactly `runProverFromStart`.
-/

namespace Interactive.DuplexSponge.FirstHybrid

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec Oracle

variable {ι StmtIn U : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U]

/-- The NARG real-game proof program computes the original salted proof. -/
private theorem zkProofProgram_compiled {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ))
    {WitIn : StmtIn → Type} {StmtOut : Path schedule.toProtocol → Type}
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (R : Interactive.Reduction ambient schedule.toProtocol StmtIn WitIn StmtOut ProverOut)
    (stmt : StmtIn) (wit : WitIn stmt) :
    Interactive.NARG.zkProofProgram
      (Reduction.duplexSpongeFiatShamir schedule R codec δ sampleSalt) stmt wit =
    runProverFromStart schedule codec sampleSalt stmt (R.prover stmt wit) := by
  simp [Interactive.NARG.zkProofProgram, Reduction.duplexSpongeFiatShamir]

/-- The public NARG real experiment executes the same program as the generic source
endpoint, including the second distinguishing stage. -/
private theorem zkRealExp_compiled [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]
    {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ))
    {WitIn : StmtIn → Type} {StmtOut : Path schedule.toProtocol → Type}
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (R : Interactive.Reduction ambient schedule.toProtocol StmtIn WitIn StmtOut ProverOut)
    {inputRelation : PromiseRelation StmtIn}
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    {Output : Type}
    (adv : Interactive.NARG.ZKDistinguisher
      (ambient + duplexSpongeOracle StmtIn U) inputRelation
      (Proof U δ schedule.toProtocol) Output)
    (world : StatefulOracle unifSpec ambient) :
    Interactive.NARG.zkRealExp
      (Reduction.duplexSpongeFiatShamir schedule R codec δ sampleSalt)
      (idealWorldWith world).toStatefulOracle witness adv =
    some <$> ((idealWorldWith world).toStatefulOracle.experiment
      (do
        let ⟨⟨stmt, wit⟩, aux⟩ ← adv.choose
        let proof ← runProverFromStart schedule codec sampleSalt stmt
          (R.prover stmt (witness stmt wit.val))
        adv.distinguish aux proof)) := by
  simp only [Interactive.NARG.zkRealExp, StatefulOracle.experiment,
    StatefulOracle.runGame, simulateQ_bind, zkProofProgram_compiled]
  simp only [StateT.run'_eq, map_eq_bind_pure_comp, StateT.run_bind,
    StateT.run_pure, bind_assoc, Function.comp_apply]
  rfl

end Interactive.DuplexSponge.FirstHybrid

/-!
## Outer sampling law for the shared eager real endpoint

The ideal world initializes the ambient state and samples an independent public hash and
permutation. The generic eager real endpoint uses exactly this sampling order.
-/

namespace Interactive.DuplexSponge.FirstHybrid

open OracleComp OracleSpec Oracle PermutationProgramming

variable {ι StmtIn U : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U]
  [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]

private theorem init_eq (world : StatefulOracle unifSpec ambient) :
    (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle.init =
      (do
        let s ← world.init
        let hash ← duplexSpongeHashOracleDistribution StmtIn U
        let p ← duplexSpongePermutationOracleDistribution U
        pure (s, hash, p)) := by
  change (do
    let s ← world.init
    let realization ← DuplexSpongeOracleFamily.sample StmtIn U
    pure (s, realization)) = _
  rw [DuplexSpongeOracleFamily.sample_eq]
  simp only [bind_assoc]
  apply bind_congr
  intro s
  apply bind_congr
  intro hash
  rfl

/-- Whole-world execution samples ambient state, hash, and permutation once, then runs
the same fixed handler on the routed prefix. -/
private theorem idealWorld_fixedExperiment {β : Type}
    (world : StatefulOracle unifSpec ambient)
    (program : OracleComp (ProgrammingRoute.Target (ambient := ambient)
      (StmtIn := StmtIn) (U := U)) β) :
    (idealWorldWith world).toStatefulOracle.experiment
      (simulateQ ProgrammingRoute.eraseRoute program) =
    (do
      let s ← world.init
      let hash ← duplexSpongeHashOracleDistribution StmtIn U
      let p ← duplexSpongePermutationOracleDistribution U
      (fun z => z.1) <$>
        (simulateQ (FixedWorld.fixedWorldHandler world hash p)
          (simulateQ ProgrammingRoute.eraseRoute program)).run s) := by
  unfold StatefulOracle.experiment StatefulOracle.runGame
  simp only [StateT.run'_eq]
  rw [init_eq]
  simp only [bind_assoc]
  apply bind_congr
  intro s
  apply bind_congr
  intro hash
  apply bind_congr
  intro p
  change (fun z : β × (world.State × DuplexSpongeOracleFamily StmtIn U) => z.1) <$>
    (simulateQ (idealWorldWith world).toStatefulOracle.withImports.impl
      (simulateQ ProgrammingRoute.eraseRoute program)).run (s, hash, p) = _
  have h := FixedWorld.idealWorld_fixed_run world hash p
    (simulateQ ProgrammingRoute.eraseRoute program) s
  rw [h]
  rw [Functor.map_map]

end Interactive.DuplexSponge.FirstHybrid

/-!
## Fixed-world comparison for the chooser and honest prover

The shared adaptive programming theorem applies to the chooser and actual tagged honest prover,
with a fixed public hash and starting ambient state. The second adversarial stage is a common
continuation after comparison. A separate event proof bounds the bad dual-table event by salt
replay and honest capacity hits.
-/

namespace Interactive.DuplexSponge.FirstHybrid

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec Oracle
  Interactive.NARG PermutationProgramming

variable {ι StmtIn U Output : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U]
  [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]

noncomputable local instance : SampleableType (CanonicalSpongeState U) :=
  SampleableType.ofFintype _

noncomputable local instance : SampleableType (Equiv.Perm (CanonicalSpongeState U)) :=
  SampleableType.ofFintype _

omit [VCVCompatible StmtIn] in
/-- The shared adaptive dual-table comparison on the actual chooser and prover. -/
private theorem fixedGame_tv_le_bad {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ))
    {WitIn : StmtIn → Type} {StmtOut : Path schedule.toProtocol → Type}
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (R : Interactive.Reduction ambient schedule.toProtocol StmtIn WitIn StmtOut ProverOut)
    {inputRelation : PromiseRelation StmtIn}
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (adv : ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U) inputRelation
      (Proof U δ schedule.toProtocol) Output)
    (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (s : world.State) :
    let core := (simulateQ (FixedWorld.route hash)
      (ProgrammingRoute.routedProgram schedule codec sampleSalt R witness adv)).run s
    discreteTVDist
      (Endpoints.eagerHybridWithAux (FixedWorld.auxImpl world) core)
      (Endpoints.eagerRealWithAux (FixedWorld.auxImpl world) core) ≤
    (Pr{let z ← Endpoints.eagerHybridWithAux (FixedWorld.auxImpl world) core}[
      ¬KilledMass.Good z.1.2]).toReal := by
  dsimp only
  exact Comparison.tvDist_eagerWithAux_le_bad _ _

end Interactive.DuplexSponge.FirstHybrid

/-!
## Common post-proof distinguishing continuation

The second adversarial stage starts from the final ambient state and completed permutation.
It is applied identically to both compared endpoints, so it incurs no additional bad-table
charge.
-/

namespace Interactive.DuplexSponge.FirstHybrid

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec Oracle
  Interactive.NARG PermutationProgramming

variable {ι StmtIn U Output : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U]
  [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]

noncomputable local instance : SampleableType (CanonicalSpongeState U) :=
  SampleableType.ofFintype _

noncomputable local instance : SampleableType (Equiv.Perm (CanonicalSpongeState U)) :=
  SampleableType.ofFintype _

/-- The same second stage on both endpoints, using the completed public permutation and
the ambient state reached after the honest proof. -/
def distinguishAfter {δ : Nat} {schedule : StaticProtocol}
    (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    {inputRelation : PromiseRelation StmtIn}
    (adv : ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U) inputRelation
      (Proof U δ schedule.toProtocol) Output)
    (z : (((adv.State × Proof U δ schedule.toProtocol) × world.State) ×
      KilledProgramming.Tables (CanonicalSpongeState U)) ×
      Equiv.Perm (CanonicalSpongeState U)) : ProbComp (Option Output) :=
  some <$> (simulateQ (FixedWorld.fixedWorldHandler world hash z.2)
    (adv.distinguish z.1.1.1.1 z.1.1.1.2)).run' z.1.1.2

/-- The generic eager-real prefix followed by the common second stage is exactly the
fixed-permutation chooser, honest prover, and distinguisher, with the ambient state threaded
across all three stages. -/
private theorem eagerReal_afterDistinguish_fixed {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ))
    {WitIn : StmtIn → Type} {StmtOut : Path schedule.toProtocol → Type}
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (R : Interactive.Reduction ambient schedule.toProtocol StmtIn WitIn StmtOut ProverOut)
    {inputRelation : PromiseRelation StmtIn}
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (adv : ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U) inputRelation
      (Proof U δ schedule.toProtocol) Output)
    (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (s : world.State) :
    let program := ProgrammingRoute.routedProgram schedule codec sampleSalt R witness adv
    (Endpoints.eagerRealWithAux (FixedWorld.auxImpl world)
      ((simulateQ (FixedWorld.route hash) program).run s) >>=
      distinguishAfter world hash adv) =
    (do
      let p ← $ᵗ (Equiv.Perm (CanonicalSpongeState U))
      let z ← (simulateQ (FixedWorld.fixedWorldHandler world hash p)
        (simulateQ ProgrammingRoute.eraseRoute program)).run s
      some <$> (simulateQ (FixedWorld.fixedWorldHandler world hash p)
        (adv.distinguish z.1.1 z.1.2)).run' z.2) := by
  dsimp only
  let program := ProgrammingRoute.routedProgram schedule codec sampleSalt R witness adv
  have h := congrArg (· >>= fun z :
    (((adv.State × Proof U δ schedule.toProtocol) × world.State) ×
      Equiv.Perm (CanonicalSpongeState U)) =>
    some <$> (simulateQ (FixedWorld.fixedWorldHandler world hash z.2)
      (adv.distinguish z.1.1.1 z.1.1.2)).run' z.1.2)
    (FixedWorld.eagerReal_project (FixedWorld.auxImpl world)
      ((simulateQ (FixedWorld.route hash) program).run s))
  simp only [bind_map_left, bind_assoc] at h
  dsimp only [program] at h
  unfold distinguishAfter
  rw [h]
  apply bind_congr
  intro p
  rw [FixedWorld.program_real,
    ← FixedWorld.erase_fixed]
  rfl

/-- Postprocessing by the second adversarial stage preserves the shared fixed-world bound.
The bad event is measured before the second stage starts. -/
private theorem fixedGame_afterDistinguish_tv_le_bad {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ))
    {WitIn : StmtIn → Type} {StmtOut : Path schedule.toProtocol → Type}
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (R : Interactive.Reduction ambient schedule.toProtocol StmtIn WitIn StmtOut ProverOut)
    {inputRelation : PromiseRelation StmtIn}
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (adv : ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U) inputRelation
      (Proof U δ schedule.toProtocol) Output)
    (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (s : world.State) :
    let core := (simulateQ (FixedWorld.route hash)
      (ProgrammingRoute.routedProgram schedule codec sampleSalt R witness adv)).run s
    discreteTVDist
      (Endpoints.eagerHybridWithAux (FixedWorld.auxImpl world) core >>=
        distinguishAfter world hash adv)
      (Endpoints.eagerRealWithAux (FixedWorld.auxImpl world) core >>=
        distinguishAfter world hash adv) ≤
    (Pr{let z ← Endpoints.eagerHybridWithAux (FixedWorld.auxImpl world) core}[
      ¬KilledMass.Good z.1.2]).toReal := by
  dsimp only
  exact (discreteTVDist.bind_le _ _ _).trans
    (FirstHybrid.fixedGame_tv_le_bad schedule codec sampleSalt R
      witness adv world hash s)

end Interactive.DuplexSponge.FirstHybrid

/-!
## The first zero-knowledge hybrid

The programmed honest game samples the ambient state and statement hash, runs the chooser and
honest prover against one eager permutation whose challenge-squeeze replies are fresh uniform
states, installs those replies as a program, and runs the second adversarial stage. Its distance
from the real game is at most the probability of a bad dual table.
-/

namespace Interactive.DuplexSponge.FirstHybrid

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec Oracle
  Interactive.NARG PermutationProgramming

variable {ι StmtIn U Output : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U]
  [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]

noncomputable local instance : SampleableType (CanonicalSpongeState U) :=
  SampleableType.ofFintype _

noncomputable local instance : SampleableType (Equiv.Perm (CanonicalSpongeState U)) :=
  SampleableType.ofFintype _

local instance (α : Type) : MeasurableSpace α := ⊤

omit [SpongeUnit U] [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U] in
/-- Uniform sampling from a finite type does not depend on the chosen finiteness witness. -/
private theorem ofFintype_congr {α : Type} (f g : Fintype α) (n m : Nonempty α) :
    @uniformSample α (@SampleableType.ofFintype α f n) =
      @uniformSample α (@SampleableType.ofFintype α g m) := by
  obtain rfl := Subsingleton.elim f g
  rfl

omit [SpongeUnit U] in
/-- The world's permutation sampler is the uniform permutation sampler used by the eager
endpoints. -/
theorem permutationDistribution_eq :
    duplexSpongePermutationOracleDistribution U =
      $ᵗ (Equiv.Perm (CanonicalSpongeState U)) := by
  unfold duplexSpongePermutationOracleDistribution
  generalize_proofs
  exact ofFintype_congr _ _ _ _

/-- The chooser and honest prover, routed into the generic dual-table source, after the
ambient state has been reified. -/
def honestCore {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ))
    {WitIn : StmtIn → Type} {StmtOut : Path schedule.toProtocol → Type}
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (R : Interactive.Reduction ambient schedule.toProtocol StmtIn WitIn StmtOut ProverOut)
    {inputRelation : PromiseRelation StmtIn}
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (adv : ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U) inputRelation
      (Proof U δ schedule.toProtocol) Output)
    (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) (s : world.State) :=
  (simulateQ (FixedWorld.route hash)
    (ProgrammingRoute.routedProgram schedule codec sampleSalt R witness adv)).run s

/-- The eager hybrid endpoint on the routed chooser and honest prover. Normal queries read one
base permutation and challenge squeezes receive fresh uniform states. A proof device, noncomputable
through the uniform state sampler `SampleableType.ofFintype`. -/
noncomputable def hybridEndpoint {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ))
    {WitIn : StmtIn → Type} {StmtOut : Path schedule.toProtocol → Type}
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (R : Interactive.Reduction ambient schedule.toProtocol StmtIn WitIn StmtOut ProverOut)
    {inputRelation : PromiseRelation StmtIn}
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (adv : ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U) inputRelation
      (Proof U δ schedule.toProtocol) Output)
    (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) (s : world.State) :=
  Endpoints.eagerHybridWithAux (FixedWorld.auxImpl world)
    (honestCore schedule codec sampleSalt R witness adv world hash s)

/-- The programmed honest game: challenge-squeeze replies of the honest prover are fresh
uniform states, installed into the permutation before the second adversarial stage. A proof device,
noncomputable through `duplexSpongeHashOracleDistribution` and the uniform state sampler
`SampleableType.ofFintype`. -/
noncomputable def programmedHonestGame {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ))
    {WitIn : StmtIn → Type} {StmtOut : Path schedule.toProtocol → Type}
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (R : Interactive.Reduction ambient schedule.toProtocol StmtIn WitIn StmtOut ProverOut)
    {inputRelation : PromiseRelation StmtIn}
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (adv : ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U) inputRelation
      (Proof U δ schedule.toProtocol) Output)
    (world : StatefulOracle unifSpec ambient) : ProbComp (Option Output) := do
  let s ← world.init
  let hash ← duplexSpongeHashOracleDistribution StmtIn U
  let z ← hybridEndpoint schedule codec sampleSalt R witness adv world hash s
  FirstHybrid.distinguishAfter world hash adv z

/-- The real game is the eager real endpoint followed by the common second stage. -/
private theorem zkRealExp_eq_eagerReal {δ : Nat} (schedule : StaticProtocol)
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
    zkRealExp (Reduction.duplexSpongeFiatShamir schedule R codec δ sampleSalt)
      (idealWorldWith world).toStatefulOracle witness adv =
    (do
      let s ← world.init
      let hash ← duplexSpongeHashOracleDistribution StmtIn U
      let z ← Endpoints.eagerRealWithAux (FixedWorld.auxImpl world)
        (honestCore schedule codec sampleSalt R witness adv world hash s)
      FirstHybrid.distinguishAfter world hash adv z) := by
  rw [FirstHybrid.zkRealExp_compiled]
  have hprog : (do
      let ⟨⟨stmt, wit⟩, aux⟩ ← adv.choose
      let proof ← runProverFromStart schedule codec sampleSalt stmt
        (R.prover stmt (witness stmt wit.val))
      adv.distinguish aux proof) =
      (simulateQ ProgrammingRoute.eraseRoute
        (ProgrammingRoute.routedProgram schedule codec sampleSalt R witness adv) >>=
        fun x => adv.distinguish x.1 x.2) := by
    rw [ProgrammingRoute.routedProgram_real]
    simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  rw [hprog]
  have herase : (simulateQ ProgrammingRoute.eraseRoute
        (ProgrammingRoute.routedProgram schedule codec sampleSalt R witness adv) >>=
        fun x => adv.distinguish x.1 x.2) =
      simulateQ ProgrammingRoute.eraseRoute
        (ProgrammingRoute.routedProgram schedule codec sampleSalt R witness adv >>=
          fun x => simulateQ ProgrammingRoute.routePublic (adv.distinguish x.1 x.2)) := by
    simp only [simulateQ_bind, ProgrammingRoute.public_roundtrip]
  rw [herase, FirstHybrid.idealWorld_fixedExperiment]
  simp only [_root_.map_bind]
  refine bind_congr fun s => bind_congr fun hash => ?_
  have h := FirstHybrid.eagerReal_afterDistinguish_fixed schedule codec
    sampleSalt R witness adv world hash s
  dsimp only at h
  unfold honestCore
  rw [h, permutationDistribution_eq]
  refine bind_congr fun p => ?_
  simp only [simulateQ_bind, StateT.run_bind, ProgrammingRoute.public_roundtrip,
    _root_.map_bind, Functor.map_map, StateT.run'_eq]

/-- The first hybrid transition: the real game and the programmed honest game differ by
at most a uniform bound on the probability of a bad dual table, for every ambient state and
statement hash. -/
theorem zkRealExp_tv_programmedHonestGame_le {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ))
    {WitIn : StmtIn → Type} {StmtOut : Path schedule.toProtocol → Type}
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (R : Interactive.Reduction ambient schedule.toProtocol StmtIn WitIn StmtOut ProverOut)
    {inputRelation : PromiseRelation StmtIn}
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (adv : ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U) inputRelation
      (Proof U δ schedule.toProtocol) Output)
    (world : StatefulOracle unifSpec ambient) {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : ∀ s hash, (Pr{let z ← (hybridEndpoint schedule codec sampleSalt R witness adv world
      hash s)}[¬KilledMass.Good z.1.2]).toReal ≤ ε) :
    discreteTVDist
      (zkRealExp (Reduction.duplexSpongeFiatShamir schedule R codec δ sampleSalt)
        (idealWorldWith world).toStatefulOracle witness adv)
      (programmedHonestGame schedule codec sampleSalt R witness adv world) ≤ ε := by
  rw [zkRealExp_eq_eagerReal, discreteTVDist.comm]
  let : MeasurableSpace (Option Output) := ⊤
  change measureTVDist _ _ ≤ ε
  refine measureTVDist_bind_left_le_of_forall_le _ _ _ hε fun s => ?_
  refine measureTVDist_bind_left_le_of_forall_le _ _ _ hε fun hash => ?_
  exact (FirstHybrid.fixedGame_afterDistinguish_tv_le_bad schedule codec
    sampleSalt R witness adv world hash s).trans (hbad s hash)

end Interactive.DuplexSponge.FirstHybrid
