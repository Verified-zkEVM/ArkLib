/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.SecondHybridStatement
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.SimulatedGame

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

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open HybridHandler HybridProver SimulatedGame SecondHybridStatement
  Interactive.NARG PermutationProgramming ProgrammedHonestSponge
open scoped NNReal ENNReal

variable {ι StmtIn U Output : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]
  [FinEnum U] [Nonempty U]

private theorem zkSimulator_eq {δ : Nat} (protocol : ProtocolSpec) (codec : Codec protocol U)
    (sampler : ChallengeSampler protocol codec) (world : StatefulOracle unifSpec ambient)
    (viewSimulator : HonestVerifierSimulator ambient StmtIn protocol) :
    zkSimulator protocol codec sampler (uniformSalt (U := U) δ) world viewSimulator =
      packSimulatorCore world
        (simulatorCore (δ := δ) protocol codec sampler viewSimulator) := by
  funext stmt
  simp only [zkSimulator, packSimulatorCore, simulatorCore, bind_assoc]
  refine bind_congr fun view => ?_
  cases view with
  | none => simp
  | some =>
    simp only [map_eq_bind_pure_comp, bind_assoc]
    exact bind_congr fun ⟨_, _⟩ => rfl

omit [VCVCompatible StmtIn] [DecidableEq U] in
/-- Apply any proof-and-program continuation after the fixed-oracle second hop. -/
private theorem chosenCore_tv_le {δ : Nat} (protocol : ProtocolSpec)
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    {WitIn StmtOut WitOut : Type}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (ambImpl : QueryImpl ambient ProbComp)
    (viewSimulator : HonestVerifierSimulator ambient StmtIn protocol) (hvzkError : ℝ≥0)
    [SampleableType U] (bias : Codec.PathBias protocol codec)
    (hsampler : SamplesUniformPreimages codec sampler)
    (hrounds : NondegenerateRounds protocol codec)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) (stmt : StmtIn) (wit : WitIn)
    (hview : discreteTVDist
      (some <$> R.honestVerifierView (StatefulOracle.ofStateless ambImpl) stmt wit)
      (viewSimulator stmt) ≤ hvzkError)
    (finish : Option (Proof U δ protocol × PermutationProgram U) → ProbComp (Option Output)) :
    discreteTVDist
      (hybridCore ambImpl hash p protocol codec stmt (R.prover stmt wit) >>=
        fun x => finish (some x))
      (simulatedCore hash p protocol codec sampler viewSimulator stmt >>= finish) ≤
    hvzkError + bias.total := by
  rw [← bind_map_left]
  refine (discreteTVDist.bind_le _ _ finish).trans ?_
  refine (hybridCore_tv_simulatedCore_le ambImpl hash p protocol codec sampler R viewSimulator
    stmt wit (Codec.PathBias.withUnitSampler _ (SampleableType.ofFintype U) bias) hsampler
    hrounds).trans ?_
  exact add_le_add hview le_rfl

/-- The second transition after fixing the world draws and the chooser's result. -/
private theorem chosenGame_tv_le {δ : Nat} (protocol : ProtocolSpec)
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    {WitIn StmtOut WitOut : Type}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    {inputRelation : Set (StmtIn × WitIn)}
    (adv : ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U) inputRelation
      (Proof U δ protocol) Output)
    (ambImpl : QueryImpl ambient ProbComp)
    (viewSimulator : HonestVerifierSimulator ambient StmtIn protocol) (hvzkError : ℝ≥0)
    (hvzk : R.hvzkWith (StatefulOracle.ofStateless ambImpl) inputRelation viewSimulator
      (fun _ => (hvzkError : ℝ≥0∞)))
    [SampleableType U] (bias : Codec.PathBias protocol codec)
    (hsampler : SamplesUniformPreimages codec sampler)
    (hrounds : NondegenerateRounds protocol codec)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U))
    (z : ({ pair : StmtIn × WitIn // pair ∈ inputRelation } × adv.State) × PUnit) :
    discreteTVDist
      (do
        let x ← (simulateQ (honestHandler ambImpl hash p)
          (TaggedProver.runProverFromStartTagged codec (liftM (uniformSalt (U := U) δ))
            z.1.1.val.1 (R.prover z.1.1.val.1 z.1.1.val.2))).run (z.2, [])
        some <$> (simulateQ (FixedWorld.fixedWorldHandler (StatefulOracle.ofStateless ambImpl)
          hash (PermutationConditioning.install p x.2.2))
          (adv.distinguish z.1.2 x.1.1)).run' x.2.1)
      (do
        let w ← (simulateQ
          (FixedWorld.fixedWorldHandler (StatefulOracle.ofStateless ambImpl) hash p)
          (simulatorCore (δ := δ) protocol codec sampler viewSimulator z.1.1.val.1)).run z.2
        finishFixedGame (StatefulOracle.ofStateless ambImpl) hash p
          (adv.distinguish z.1.2) w) ≤ hvzkError + bias.total := by
  let stmt : StmtIn := z.1.1.val.1
  let wit : WitIn := z.1.1.val.2
  have hstateless := fixedHandler_stateless ambImpl hash p
    (simulatorCore (δ := δ) protocol codec sampler viewSimulator stmt) z.2
  have hcore := simCore_fixed ambImpl hash p protocol (δ := δ) codec sampler viewSimulator stmt
  rw [hstateless, hcore, bind_map_left]
  let finish (result : Option (Proof U δ protocol × PermutationProgram U)) :
      ProbComp (Option Output) :=
    finishFixedGame (StatefulOracle.ofStateless ambImpl) hash p (adv.distinguish z.1.2)
      (result, z.2)
  have hreal := (taggedFromStart_run ambImpl hash p (δ := δ) protocol codec stmt
    (R.prover stmt wit) z.2 []).bind_left (fun x => finish (some (x.1, x.2.2)))
  simp only [bind_map_left, List.nil_append] at hreal
  change discreteTVDist _
    (simulatedCore hash p protocol codec sampler viewSimulator stmt >>= finish) ≤ _
  refine le_of_eq_of_le (discreteTVDist.congr_evalDistEq hreal EvalDistEq.rfl) ?_
  have h := hvzk stmt wit z.1.1.property
  rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal] at h
  exact chosenCore_tv_le protocol codec sampler R ambImpl viewSimulator hvzkError bias
    hsampler hrounds hash p stmt wit h finish

/-- Under a stateless ambient world, the second transition costs the honest-verifier view
error and the accumulated decoder bias. -/
theorem programmedHonestGame_tv_zkSimExp_le {δ : Nat} (protocol : ProtocolSpec)
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    {WitIn StmtOut WitOut : Type}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    {inputRelation : Set (StmtIn × WitIn)}
    (adv : ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U) inputRelation
      (Proof U δ protocol) Output)
    (ambImpl : QueryImpl ambient ProbComp)
    (viewSimulator : HonestVerifierSimulator ambient StmtIn protocol) (hvzkError : ℝ≥0)
    (hvzk : R.hvzkWith (StatefulOracle.ofStateless ambImpl) inputRelation viewSimulator
      (fun _ => (hvzkError : ℝ≥0∞)))
    [SampleableType U] (bias : Codec.PathBias protocol codec)
    (hsampler : SamplesUniformPreimages codec sampler)
    (hrounds : NondegenerateRounds protocol codec) :
    discreteTVDist
      (FirstHybrid.programmedHonestGame protocol codec (liftM (uniformSalt (U := U) δ)) R
        adv (StatefulOracle.ofStateless ambImpl))
      (zkSimExp (idealWorldWith (StatefulOracle.ofStateless ambImpl))
        (zkSimulator protocol codec sampler (uniformSalt (U := U) δ)
          (StatefulOracle.ofStateless ambImpl) viewSimulator) adv) ≤
      hvzkError + bias.total := by
  have hsim := zkSimExp_fixed (StatefulOracle.ofStateless ambImpl) inputRelation
    (simulatorCore (δ := δ) protocol codec sampler viewSimulator) adv
  rw [programmedHonestGame_eq, zkSimulator_eq, hsim, ← FirstHybrid.permutationDistribution_eq]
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
  exact chosenGame_tv_le protocol codec sampler R adv ambImpl viewSimulator hvzkError hvzk
    bias hsampler hrounds hash p z

end Interactive.DuplexSponge.SecondHybrid
