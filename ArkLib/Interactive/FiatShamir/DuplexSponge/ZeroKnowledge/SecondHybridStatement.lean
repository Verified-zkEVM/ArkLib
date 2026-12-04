/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.SimulatedGame
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Nondegeneracy

/-!
# The second hybrid for one statement

For fixed oracles and one chosen statement, the honest prover with recorded challenge squeezes
and the simulator's core differ by at most the honest-verifier simulation error and the total
decoder bias. Recorded squeezes are first replaced by sampled preimages of drawn challenges;
the resulting run is an honest interaction followed by the simulator's compilation.
-/

@[expose] public section

namespace Interactive.DuplexSponge.SecondHybridStatement

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec Oracle
open HybridHandler HybridProver SimulatedGame
  Interactive.NARG PermutationProgramming ProgrammedHonestSponge HonestInteraction
open scoped NNReal

/-- Alternating schedules never place two challenges next to each other, so the programmed
challenge squeezes of the DSFS prover are separated. -/
private theorem challengesSeparated_of_alternating :
    (schedule : StaticProtocol) → alternatingSchedule schedule → ChallengesSeparated schedule
  | .done, _ => trivial
  | .message _ .done, _ => trivial
  | .message _ (.message _ _), h => h.elim
  | .message _ (.challenge C tail), h =>
      challengesSeparated_of_alternating (.challenge C tail) h
  | .challenge _ .done, _ => ⟨(fun _ _ h => nomatch h), trivial⟩
  | .challenge _ (.challenge _ _), h => h.elim
  | .challenge _ (.message X tail), h =>
      ⟨(fun _ _ h' => nomatch h'), challengesSeparated_of_alternating (.message X tail) h⟩

variable {ι StmtIn U : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [FinEnum U] [Nonempty U]

omit [VCVCompatible U] [FinEnum U] [Nonempty U] in
/-- The started sponge has an exhausted squeeze cursor. -/
private theorem start_squeezePos (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (stmt : StmtIn) :
    ∀ sponge ∈ support (simulateQ (hashImpl hash) (DuplexSponge.start (U := U)
      (C := CanonicalSpongeState U) stmt)), sponge.squeezePos = Fin.last (SpongeSize.R U) := by
  intro sponge hsponge
  unfold DuplexSponge.start at hsponge
  rw [simulateQ_bind, mem_support_bind_iff] at hsponge
  obtain ⟨_, _, h⟩ := hsponge
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at h
  rw [h]

/-- The honest prover's core against fixed oracles, with recorded challenge squeezes: the hash
start, a uniform salt, normal salt absorption, and `hybridSponge`. A proof device, noncomputable
through `hybridSponge`. -/
noncomputable def hybridCore (ambImpl : QueryImpl ambient ProbComp)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U) (stmt : StmtIn)
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut) :
    ProbComp (Proof U δ schedule.toProtocol × PermutationProgram U) := do
  let sponge0 ← simulateQ (hashImpl hash) (DuplexSponge.start stmt)
  let salt ← uniformSalt (U := U) δ
  let sponge ← simulateQ (fixedForward p) (sponge0.absorb salt.toList)
  let r ← hybridSponge (QueryImpl.id' unifSpec + ambImpl) p schedule codec prover sponge
  pure ((salt, r.1), r.2)

/-- The simulator's core against fixed oracles. -/
def simulatedCore (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) {δ : Nat} (protocol : Protocol)
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    (viewSimulator : HonestVerifierSimulator StmtIn protocol) (stmt : StmtIn) :
    ProbComp (Proof U δ protocol × PermutationProgram U) := do
  let view ← viewSimulator stmt
  let salt ← uniformSalt (U := U) δ
  let sponge0 ← simulateQ (hashImpl hash) (DuplexSponge.start stmt)
  let sponge ← simulateQ (fixedForward p) (sponge0.absorb salt.toList)
  let program ← compileFixed p protocol codec sampler view.2.1 sponge
  pure ((salt, view.1), program)

section Bound

noncomputable local instance : SampleableType U := SampleableType.ofFintype _

omit [SpongeUnit U] [SpongeSize U] [FinEnum U] in
/-- A uniform challenge is close to a decoded uniform encoded word. -/
private theorem decode_tv_uniform_le {schedule : StaticProtocol}
    {codec : Codec schedule.toProtocol U}
    [∀ c, SampleableType (challengeSpec plainRoles schedule.toProtocol c)]
    (bias : Codec.PositionBias schedule codec)
    (node : ChallengeNode plainRoles schedule.toProtocol) :
    discreteTVDist (codec.decode node <$> ($ᵗ (Vector U (codec.challengeSize node))))
      ($ᵗ (challengeSpec plainRoles schedule.toProtocol node)) ≤
      bias.bound (schedule.challengePosition node) :=
  (le_of_eq (discreteTVDist.comm _ _)).trans (bias.decode_isBiased node)

/-- For one statement and fixed oracles, the honest core with recorded challenge squeezes and
the simulator's core differ by at most the honest-verifier view distance and the total
decoder bias. -/
theorem hybridCore_tv_simulatedCore_le (ambImpl : QueryImpl ambient ProbComp)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U) (sampler : ChallengeSampler schedule.toProtocol codec)
    [∀ c, SampleableType (challengeSpec plainRoles schedule.toProtocol c)]
    {WitIn : StmtIn → Type} {StmtOut : Path schedule.toProtocol → Type}
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (R : Interactive.Reduction ambient schedule.toProtocol StmtIn WitIn StmtOut ProverOut)
    (viewSimulator : HonestVerifierSimulator StmtIn schedule.toProtocol) (stmt : StmtIn)
    (wit : WitIn stmt) (bias : Codec.PositionBias schedule codec)
    (hsampler : SamplesUniformPreimages codec sampler)
    (hrounds : NondegenerateRounds schedule codec) :
    discreteTVDist (hybridCore ambImpl hash p (δ := δ) schedule codec stmt (R.prover stmt wit))
      (simulatedCore hash p schedule.toProtocol codec sampler viewSimulator stmt) ≤
      discreteTVDist (R.honestVerifierView (StatefulOracle.ofStateless ambImpl) stmt wit)
        (viewSimulator stmt) + bias.total := by
  have hreal : hybridCore ambImpl hash p (δ := δ) schedule codec stmt (R.prover stmt wit) =ᵈ
      (do
        let salt ← uniformSalt (U := U) δ
        let sponge0 ← simulateQ (hashImpl hash) (DuplexSponge.start stmt)
        let sponge ← simulateQ (fixedForward p) (sponge0.absorb salt.toList)
        let r ← hybridSponge (QueryImpl.id' unifSpec + ambImpl) p schedule codec
          (R.prover stmt wit) sponge
        pure ((salt, r.1), r.2)) :=
    OracleComp.EvalDistEq.bind_bind_swap _ _ _
  have hsim : simulatedCore hash p (δ := δ) schedule.toProtocol codec sampler viewSimulator
      stmt =ᵈ (do
        let salt ← uniformSalt (U := U) δ
        let sponge0 ← simulateQ (hashImpl hash) (DuplexSponge.start stmt)
        let sponge ← simulateQ (fixedForward p) (sponge0.absorb salt.toList)
        let view ← viewSimulator stmt
        let program ← compileFixed p schedule.toProtocol codec sampler view.2.1 sponge
        pure ((salt, view.1), program)) := by
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine EvalDistEq.bind_right _ fun salt => ?_
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine EvalDistEq.bind_right _ fun sponge0 => ?_
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  rw [discreteTVDist.congr_evalDistEq hreal hsim]
  have hnonneg : (0 : ℝ) ≤ discreteTVDist
      (R.honestVerifierView (StatefulOracle.ofStateless ambImpl) stmt wit) (viewSimulator stmt) +
      (bias.total : ℝ) := add_nonneg (discreteTVDist.nonneg _ _) (NNReal.coe_nonneg _)
  refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ hnonneg fun salt => ?_
  refine discreteTVDist.bind_bind_le_of_support _ _ _ _ fun sponge0 hsponge0 => ?_
  refine discreteTVDist.bind_bind_le_of_support _ _ _ _ fun sponge hsponge => ?_
  let impl := QueryImpl.id' unifSpec + ambImpl
  let k := fun (r : Path schedule.toProtocol × PermutationProgram U) =>
    (pure ((salt, r.1), r.2) : ProbComp (Proof U δ schedule.toProtocol × PermutationProgram U))
  let g := fun (view : HonestVerifierView schedule.toProtocol) => (do
    let program ← compileFixed p schedule.toProtocol codec sampler view.2.1 sponge
    pure (view.1, program) : ProbComp (Path schedule.toProtocol × PermutationProgram U))
  have hM : (do
      let view ← viewSimulator stmt
      let program ← compileFixed p schedule.toProtocol codec sampler view.2.1 sponge
      pure ((salt, view.1), program) : ProbComp (Proof U δ schedule.toProtocol ×
        PermutationProgram U)) = (viewSimulator stmt >>= g) >>= k := by
    simp only [g, k, bind_assoc, LawfulMonad.pure_bind]
  rw [hM]
  refine (discreteTVDist.bind_le _ _ _).trans ?_
  let draw := fun c => $ᵗ (challengeSpec plainRoles schedule.toProtocol c)
  refine (discreteTVDist.triangle _
    (simulatedSponge impl p schedule codec sampler (R.prover stmt wit) draw sponge) _).trans ?_
  rw [add_comm]
  refine add_le_add ?_ ?_
  · rw [discreteTVDist.congr_evalDistEq (simulatedSponge_evalDistEq impl p schedule codec sampler
      (R.prover stmt wit) draw sponge) EvalDistEq.rfl, honestVerifierView_ofStateless]
    have hview : (do
        let tr ← interact impl schedule.toProtocol (R.prover stmt wit) draw
        let program ← compileFixed p schedule.toProtocol codec sampler tr sponge
        pure (tr.path, program)) =
        ((fun tr => (⟨tr.path, toPlainView schedule.toProtocol tr⟩ :
          HonestVerifierView schedule.toProtocol)) <$>
          interact impl schedule.toProtocol (R.prover stmt wit) draw) >>= g := by
      rw [bind_map_left]
      rfl
    rw [hview]
    exact discreteTVDist.bind_le _ _ _
  · have hB := hybridSponge_tv_simulatedSponge_le impl p schedule codec sampler
      (R.prover stmt wit) draw sponge bias.bound hsampler
      (fun node => decode_tv_uniform_le bias node)
      (challengesSeparated_of_alternating schedule hrounds.alternates)
      hrounds.messagePositive
      (fun _ => absorb_squeezePos p _ sponge0
        (Or.inr (start_squeezePos hash stmt sponge0 hsponge0)) sponge hsponge)
    refine hB.trans (le_of_eq ?_)
    simp [Codec.PositionBias.total]

end Bound

end Interactive.DuplexSponge.SecondHybridStatement
