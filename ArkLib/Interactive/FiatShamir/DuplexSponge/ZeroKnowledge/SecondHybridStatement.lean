/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.HybridProver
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

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open HybridHandler HybridProver SimulatedGame
  Interactive.NARG PermutationProgramming ProgrammedHonestSponge HonestInteraction
open scoped NNReal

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

/-- The honest prover against fixed oracles, recording its programmed edges. -/
noncomputable def hybridCore (ambImpl : QueryImpl ambient ProbComp)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) {δ : Nat} (protocol : ProtocolSpec)
    (codec : Codec protocol U) (stmt : StmtIn) {Out : Type}
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) :
    ProbComp (Proof U δ protocol × PermutationProgram U) := do
  let sponge0 ← simulateQ (hashImpl hash) (DuplexSponge.start stmt)
  let salt ← uniformSalt (U := U) δ
  let sponge ← simulateQ (fixedForward p) (sponge0.absorb salt.toList)
  let r ← hybridSponge (QueryImpl.id' unifSpec + ambImpl) p protocol codec prover sponge
  pure ((salt, r.1), r.2)

section Bound

noncomputable local instance : SampleableType U := SampleableType.ofFintype _

omit [SpongeUnit U] [SpongeSize U] [FinEnum U] in
private theorem decode_tv_uniform_le {protocol : ProtocolSpec}
    {codec : Codec protocol U}
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    (bias : Codec.PathBias protocol codec)
    (node : ChallengeNode plainRoles protocol) :
    discreteTVDist (codec.decode node <$> ($ᵗ (Vector U (codec.challengeSize node))))
      ($ᵗ (challengeSpec plainRoles protocol node)) ≤ bias.bound node :=
  (le_of_eq (discreteTVDist.comm _ _)).trans (bias.decode_isBiased node)

omit [VCVCompatible U] in
private theorem simulatedCore_swap {δ : Nat}
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) (protocol : ProtocolSpec)
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    (viewSimulator : HonestVerifierSimulator ambient StmtIn protocol) (stmt : StmtIn) :
    simulatedCore hash p (δ := δ) protocol codec sampler viewSimulator stmt =ᵈ (do
      let salt ← uniformSalt (U := U) δ
      let sponge0 ← simulateQ (hashImpl hash) (DuplexSponge.start stmt)
      let sponge ← simulateQ (fixedForward p) (sponge0.absorb salt.toList)
      let some view ← viewSimulator stmt | return none
      let some program ← compileFixed p protocol codec sampler view.2.1.val sponge | return none
      pure (some ((salt, view.1), program))) := by
  let finish (salt : Vector U δ) (sponge : CanonicalDuplexSponge U)
      (view : Option (HonestVerifierView ambient protocol)) :
      ProbComp (Option (Proof U δ protocol × PermutationProgram U)) := do
    let some view := view | return none
    let some program ← compileFixed p protocol codec sampler view.2.1.val sponge | return none
    pure (some ((salt, view.1), program))
  refine EvalDistEq.trans (my := (viewSimulator stmt >>= fun view => do
    let salt ← uniformSalt (U := U) δ
    let sponge0 ← simulateQ (hashImpl hash) (DuplexSponge.start stmt)
    let sponge ← simulateQ (fixedForward p) (sponge0.absorb salt.toList)
    finish salt sponge view)) ?_ ?_
  · unfold simulatedCore
    refine EvalDistEq.bind_right _ fun view => ?_
    cases view with
    | none =>
      apply EvalDistEq.symm
      refine (EvalDistEq.bind_right (uniformSalt (U := U) δ)
        (g := fun _ => pure none) fun salt => ?_).trans (OracleComp.EvalDistEq.bind_const _ _)
      refine (EvalDistEq.bind_right (simulateQ (hashImpl hash) (DuplexSponge.start stmt))
        (g := fun _ => pure none) fun sponge0 => ?_).trans (OracleComp.EvalDistEq.bind_const _ _)
      exact OracleComp.EvalDistEq.bind_const (simulateQ (fixedForward p)
        (sponge0.absorb salt.toList)) (pure none)
    | some => exact EvalDistEq.rfl
  · refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine EvalDistEq.bind_right _ fun salt => ?_
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine EvalDistEq.bind_right _ fun sponge0 => ?_
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ (fun view sponge => finish salt sponge view)

private theorem leadingSponge_tv_le (ambImpl : QueryImpl ambient ProbComp)
    (p : Equiv.Perm (CanonicalSpongeState U)) {δ : Nat} (protocol : ProtocolSpec)
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    {WitIn StmtOut WitOut : Type} (R : Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (viewSimulator : HonestVerifierSimulator ambient StmtIn protocol) (stmt : StmtIn) (wit : WitIn)
    (bias : Codec.PathBias protocol codec) (hsampler : SamplesUniformPreimages codec sampler)
    (hrounds : NondegenerateRounds protocol codec) (salt : Vector U δ)
    (sponge : CanonicalDuplexSponge U)
    (hcursor : sponge.squeezePos = Fin.last (SpongeSize.R U)) :
    discreteTVDist
      (do let r ← hybridSponge (QueryImpl.id' unifSpec + ambImpl) p protocol codec
            (R.prover stmt wit) sponge
          pure (some ((salt, r.1), r.2) : Option (Proof U δ protocol × PermutationProgram U)))
      (do let some view ← viewSimulator stmt | return none
          let some program ← compileFixed p protocol codec sampler view.2.1.val sponge | return none
          pure (some ((salt, view.1), program))) ≤
      discreteTVDist (some <$> R.honestVerifierView (StatefulOracle.ofStateless ambImpl) stmt wit)
        (viewSimulator stmt) + bias.total := by
  let impl := QueryImpl.id' unifSpec + ambImpl
  let draw := fun c => $ᵗ (challengeSpec plainRoles protocol c)
  let wrap := fun (r : Path protocol × PermutationProgram U) =>
    (pure (some ((salt, r.1), r.2)) : ProbComp (Option (Proof U δ protocol × PermutationProgram U)))
  refine (discreteTVDist.triangle _
    (simulatedSponge impl p protocol codec sampler (R.prover stmt wit) draw sponge >>= wrap)
    _).trans ?_
  rw [add_comm (discreteTVDist
    (some <$> R.honestVerifierView (StatefulOracle.ofStateless ambImpl) stmt wit)
    (viewSimulator stmt)) (bias.total : ℝ)]
  refine add_le_add ?_ ?_
  · refine (discreteTVDist.bind_le
      (hybridSponge impl p protocol codec (R.prover stmt wit) sponge)
      (simulatedSponge impl p protocol codec sampler (R.prover stmt wit) draw sponge) wrap).trans ?_
    exact hybridSponge_tv_simulatedSponge_le impl p protocol codec sampler (R.prover stmt wit)
      draw sponge bias.bound bias.allowances hsampler (fun node => decode_tv_uniform_le bias node)
      bias.covers hrounds.alternates hrounds.messagePositive
      (fun _ => hcursor)
  · let kernel (tr : Transcript protocol) :
        ProbComp (Option (Proof U δ protocol × PermutationProgram U)) := do
      let some program ← compileFixed p protocol codec sampler tr sponge | return none
      pure (some ((salt, tr.path), program))
    let finish (view : Option (HonestVerifierView ambient protocol)) :
        ProbComp (Option (Proof U δ protocol × PermutationProgram U)) :=
      match view with
      | none => pure none
      | some v => kernel v.2.1.val
    have hleft : (simulatedSponge impl p protocol codec sampler (R.prover stmt wit) draw
        sponge >>= wrap) =ᵈ
        ((some <$> R.honestVerifierView (StatefulOracle.ofStateless ambImpl) stmt wit) >>=
          finish) := by
      have hs := (simulatedSponge_evalDistEq impl p protocol codec sampler (R.prover stmt wit)
        draw sponge hrounds.alternates hrounds.messagePositive (fun _ => hcursor)).bind_left
        (fun r => (pure (Option.map (fun r => ((salt, r.1), r.2)) r) : ProbComp _))
      have hs' :
          simulatedSponge impl p protocol codec sampler (R.prover stmt wit) draw sponge >>= wrap =ᵈ
            interact impl protocol (R.prover stmt wit) draw >>= kernel := by
        rw [evalDistEq_iff_evalDist_eq]
        refine Eq.trans ?_ (Eq.trans (evalDistEq_iff_evalDist_eq.mp hs) ?_)
        · exact congrArg (fun m => @evalDist _ _ _ ⊤ m) (by simp [wrap])
        · exact congrArg (fun m => @evalDist _ _ _ ⊤ m) (by
            simp only [kernel, bind_assoc]
            refine bind_congr fun tr => bind_congr fun prog => ?_
            cases prog <;> simp)
      refine hs'.trans ?_
      rw [bind_map_left]
      have hproj := (honestTranscript_ofStateless ambImpl R stmt wit).bind_left kernel
      simpa only [kernel, bind_map_left, bind_assoc, LawfulMonad.pure_bind, finish]
        using hproj.symm
    have hright :
        (do let some view ← viewSimulator stmt | return none
            let some program ← compileFixed p protocol codec sampler view.2.1.val sponge
              | return none
            pure (some ((salt, view.1), program))) = viewSimulator stmt >>= finish := by
      apply bind_congr
      intro view
      rcases view with _ | ⟨_, ⟨⟨tr, rfl⟩, log⟩⟩
      all_goals rfl
    rw [discreteTVDist.congr_evalDistEq hleft EvalDistEq.rfl, hright]
    exact discreteTVDist.bind_le _ _ finish

/-- For fixed oracles, changing from the programmed prover to the simulator costs the
native honest-verifier view distance and the codec's decoder-bias allowances. -/
theorem hybridCore_tv_simulatedCore_le (ambImpl : QueryImpl ambient ProbComp)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) {δ : Nat} (protocol : ProtocolSpec)
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    {WitIn StmtOut WitOut : Type} (R : Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (viewSimulator : HonestVerifierSimulator ambient StmtIn protocol) (stmt : StmtIn) (wit : WitIn)
    (bias : Codec.PathBias protocol codec) (hsampler : SamplesUniformPreimages codec sampler)
    (hrounds : NondegenerateRounds protocol codec) :
    discreteTVDist
      (some <$> hybridCore ambImpl hash p (δ := δ) protocol codec stmt (R.prover stmt wit))
      (simulatedCore hash p protocol codec sampler viewSimulator stmt) ≤
      discreteTVDist (some <$> R.honestVerifierView (StatefulOracle.ofStateless ambImpl) stmt wit)
        (viewSimulator stmt) + bias.total := by
  have hreal : hybridCore ambImpl hash p (δ := δ) protocol codec stmt (R.prover stmt wit) =ᵈ
      (do
        let salt ← uniformSalt (U := U) δ
        let sponge0 ← simulateQ (hashImpl hash) (DuplexSponge.start stmt)
        let sponge ← simulateQ (fixedForward p) (sponge0.absorb salt.toList)
        let r ← hybridSponge (QueryImpl.id' unifSpec + ambImpl) p protocol codec
          (R.prover stmt wit) sponge
        pure ((salt, r.1), r.2)) :=
    OracleComp.EvalDistEq.bind_bind_swap _ _ _
  rw [discreteTVDist.congr_evalDistEq (EvalDistEq.map_congr some hreal)
    (simulatedCore_swap hash p protocol codec sampler viewSimulator stmt)]
  simp only [_root_.map_bind, LawfulApplicative.map_pure]
  have hnonneg : (0 : ℝ) ≤ discreteTVDist
      (some <$> R.honestVerifierView (StatefulOracle.ofStateless ambImpl) stmt wit)
      (viewSimulator stmt) + (bias.total : ℝ) :=
    add_nonneg (discreteTVDist.nonneg _ _) (NNReal.coe_nonneg _)
  refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ hnonneg fun salt => ?_
  refine discreteTVDist.bind_bind_le_of_support _ _ _ _ fun sponge0 hsponge0 => ?_
  refine discreteTVDist.bind_bind_le_of_support _ _ _ _ fun sponge hsponge => ?_
  exact leadingSponge_tv_le ambImpl p protocol codec sampler R viewSimulator stmt wit bias
    hsampler hrounds salt sponge (absorb_squeezePos p _ sponge0
      (Or.inr (start_squeezePos hash stmt sponge0 hsponge0)) sponge hsponge)

end Bound

end Interactive.DuplexSponge.SecondHybridStatement
