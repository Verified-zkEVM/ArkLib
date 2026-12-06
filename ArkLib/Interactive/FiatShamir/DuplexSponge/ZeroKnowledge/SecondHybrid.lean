/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.SecondHybridStatement

/-!
# The second zero-knowledge hybrid

Under a stateless ambient world, the programmed honest game and the simulated game
differ by at most the honest-verifier simulation error and the total decoder bias. The
simulator's challenge sampler must draw uniform preimages, and the schedule must satisfy
`NondegenerateRounds`, which separates the programmed challenge squeezes. Together with
`FirstHybrid.zkRealExp_tv_programmedHonestGame_le`, the triangle inequality bounds the distance
between the real and simulated games.
-/

@[expose] public section

namespace Interactive.DuplexSponge.SecondHybrid

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec Oracle
open HybridHandler HybridProver SimulatedGame SecondHybridStatement
  Interactive.NARG PermutationProgramming ProgrammedHonestSponge
open scoped NNReal ENNReal

variable {ι StmtIn U Output : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]
  [FinEnum U] [Nonempty U]

/-- The simulator before packaging its program: a sampled view and its compilation. -/
def simulatorCore {δ : Nat} (protocol : Protocol) (codec : Codec protocol U)
    (sampler : ChallengeSampler protocol codec)
    (viewSimulator : HonestVerifierSimulator StmtIn protocol) (stmt : StmtIn) :
    OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (Proof U δ protocol × PermutationProgram U) := do
  let view ← liftM (viewSimulator stmt)
  compileView (ambient := ambient) protocol codec sampler (uniformSalt (U := U) δ) stmt view

/-- The simulator is its core followed by packaging the program for the world. -/
private theorem zkSimulator_eq {δ : Nat} (protocol : Protocol) (codec : Codec protocol U)
    (sampler : ChallengeSampler protocol codec) (world : StatefulOracle unifSpec ambient)
    (viewSimulator : HonestVerifierSimulator StmtIn protocol) :
    zkSimulator protocol codec sampler (uniformSalt (U := U) δ) world viewSimulator =
      (fun stmt => do
        let (proof, program) ← simulatorCore (ambient := ambient) (δ := δ) protocol codec
          sampler viewSimulator stmt
        pure (proof, (none, some program))) := by
  funext stmt
  simp only [zkSimulator, simulatorCore, bind_assoc]

/-- **Second zero-knowledge hybrid.** Under a stateless ambient world, the programmed
honest game and the simulated game differ by at most the honest-verifier simulation
error and the total decoder bias. -/
theorem programmedHonestGame_tv_zkSimExp_le {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U) (sampler : ChallengeSampler schedule.toProtocol codec)
    [∀ c, SampleableType (challengeSpec plainRoles schedule.toProtocol c)]
    {WitIn : StmtIn → Type} {StmtOut : Path schedule.toProtocol → Type}
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (R : Interactive.Reduction ambient schedule.toProtocol StmtIn WitIn StmtOut ProverOut)
    {inputRelation : PromiseRelation StmtIn}
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (adv : ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U) inputRelation
      (Proof U δ schedule.toProtocol) Output)
    (ambImpl : QueryImpl ambient ProbComp)
    (viewSimulator : HonestVerifierSimulator StmtIn schedule.toProtocol) (hvzkError : ℝ≥0)
    (hvzk : R.hvzkWith (StatefulOracle.ofStateless ambImpl) inputRelation witness viewSimulator
      (fun _ => (hvzkError : ℝ≥0∞)))
    [SampleableType U] (bias : Codec.PositionBias schedule codec)
    (hsampler : SamplesUniformPreimages codec sampler)
    (hrounds : NondegenerateRounds schedule codec) :
    discreteTVDist
      (FirstHybrid.programmedHonestGame schedule codec (liftM (uniformSalt (U := U) δ)) R
        witness adv (StatefulOracle.ofStateless ambImpl))
      (zkSimExp (idealWorldWith (StatefulOracle.ofStateless ambImpl))
        (zkSimulator schedule.toProtocol codec sampler (uniformSalt (U := U) δ)
          (StatefulOracle.ofStateless ambImpl) viewSimulator) adv) ≤
      hvzkError + bias.total := by
  rw [programmedHonestGame_eq, zkSimulator_eq, zkSimExp_fixed,
    ← FirstHybrid.permutationDistribution_eq]
  have hnonneg : (0 : ℝ) ≤ hvzkError + bias.total :=
    add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ hnonneg fun s => ?_
  refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ hnonneg fun hash => ?_
  refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ hnonneg fun p => ?_
  simp only [ProgrammingRoute.routedProgram, simulateQ_bind, StateT.run_bind, bind_assoc]
  rw [chooser_frame, bind_map_left]
  refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ hnonneg fun z => ?_
  simp only [simulateQ_pure, StateT.run_pure, LawfulMonad.pure_bind]
  rw [← QueryImpl.simulateQ_compose]
  change discreteTVDist ((simulateQ (honestHandler ambImpl hash p) _).run _ >>= _) _ ≤ _
  rw [fixedHandler_stateless, simulatorCore, simCore_fixed]
  have hreal := (taggedFromStart_run ambImpl hash p (δ := δ) schedule codec z.1.1.1
    (R.prover z.1.1.1 (witness z.1.1.1 z.1.1.2.val)) z.2 []).bind_left
    (fun x => some <$> (simulateQ (FixedWorld.fixedWorldHandler
      (StatefulOracle.ofStateless ambImpl) hash (PermutationConditioning.install p x.2.2))
      (adv.distinguish z.1.2 x.1)).run' x.2.1)
  refine le_of_eq_of_le (discreteTVDist.congr_evalDistEq hreal EvalDistEq.rfl) ?_
  change discreteTVDist (_ >>= _)
    ((fun r => (r, z.2)) <$> simulatedCore hash p schedule.toProtocol codec sampler
      viewSimulator z.1.1.1 >>= _) ≤ _
  simp only [bind_map_left, List.nil_append]
  refine (discreteTVDist.bind_le _ _ _).trans ?_
  refine (hybridCore_tv_simulatedCore_le ambImpl hash p schedule codec sampler R viewSimulator
    z.1.1.1 (witness z.1.1.1 z.1.1.2.val)
    (Codec.PositionBias.withUnitSampler _ (SampleableType.ofFintype U) bias) hsampler
    hrounds).trans ?_
  have h := hvzk z.1.1.1 z.1.1.2.val z.1.1.2.property
  rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal] at h
  exact add_le_add h le_rfl

end Interactive.DuplexSponge.SecondHybrid
