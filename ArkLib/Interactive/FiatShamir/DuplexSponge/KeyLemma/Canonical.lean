/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KeyLemma.Games
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.NativeProverLog
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.NativeDirect
public import ArkLib.Interactive.FiatShamir.KnowledgeSoundness

/-!
# The canonical Fiat–Shamir endpoint

The final hybrid runs the partial duplex-to-standard prover and the salted Fiat–Shamir
verifier. The same oracle cache serves the two phases. The observation records the verdict
and both public logs, including on verifier rejection.

## Main results

* `hyb4`: the logged canonical Fiat–Shamir experiment.
* `hyb4_evalDistEq_words`: its joint law in the partial wrapper and direct word verifier.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25],
  Figure 4.
-/

@[expose] public section

namespace Interactive.DuplexSponge.KeyLemma

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {ι StmtIn StmtOut U : Type} {ambient : OracleSpec ι} {δ : Nat} {protocol : ProtocolSpec}
variable {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}

local notation "Keyed" => keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)
local notation "FS" => unifSpec + (ambient + Keyed)
local notation "Word" c => challengeWordSpec StmtIn U δ c
local notation "Words" c => unifSpec + (ambient + Word c)
local notation "SourceLog" => QueryLog (ambient + Keyed)
local notation "ProverReply" =>
  (StmtIn × ((proof : Proof U δ protocol) × ProverOut (Sigma.mk proof ())))
local notation "Adversary" => AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
  (ProtocolSpec.narg (Proof U δ protocol)) ProverOut

local notation "Observed" => Output ambient StmtIn StmtOut U δ protocol ProverOut

/-- Run the salted Fiat–Shamir verifier and retain its chronological public query log. -/
def canonicalLoggedDecision
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (stmt : StmtIn) (proof : Proof U δ protocol) :
    OracleComp FS (Option StmtOut × SourceLog) :=
  let tr : Transcript (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) :=
    ⟨saltedPath proof, ()⟩
  liftComp (((prependSaltVerifier (U := U) V δ).fiatShamir.verify stmt tr).run.withQueryLog) FS

private theorem canonicalLoggedDecision_eq
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (stmt : StmtIn) (proof : Proof U δ protocol) :
    canonicalLoggedDecision V stmt proof = (do
      let view ← simulateQ QueryImpl.challengeWithCoins (complete stmt (saltedPath proof))
      let decision ← simulateQ QueryImpl.verifierWithCoins
        ((prependSaltVerifier (U := U) V δ).verify stmt view.val).run.withQueryLog
      pure (decision.1, FiatShamir.verifierLog stmt view decision.2)) := by
  unfold canonicalLoggedDecision
  exact FiatShamir.liftComp_logged_verify (prependSaltVerifier V δ) _ _

private theorem prependUnsaltedView_eq (proof : Proof U δ protocol)
    (view : TranscriptAt plainRoles (saltedProtocol U δ protocol) (saltedPath proof)) :
    TranscriptAt.prepend (a := .message (Vector U δ)) (rest := fun _ => protocol)
      proof.1 (unsaltedView proof view) = view := by
  rcases view with ⟨⟨salt, tr⟩, ht⟩
  have hs : salt = proof.1 := congrArg (fun path => path.1) ht
  subst salt
  rfl

private theorem simulateQ_nativeDirectRoute_canonicalLoggedDecision_eq
    (codec : Codec protocol U)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (stmt : StmtIn) (proof : Proof U δ protocol) :
    simulateQ (nativeDirectRoute codec) (canonicalLoggedDecision V stmt proof) = (do
      let view ← liftComp (wordViewProgram codec stmt proof) (Words codec)
      let z ← liftComp (V.verify stmt view.val).run.withQueryLog (Words codec)
      pure (z.1, FiatShamir.verifierLog stmt
        (TranscriptAt.prepend (a := .message (Vector U δ)) (rest := fun _ => protocol)
          proof.1 view) z.2)) := by
  rw [canonicalLoggedDecision_eq]
  simp only [simulateQ_bind, simulateQ_pure, wordViewProgram, liftComp_map, bind_map_left]
  congr 1
  · simp only [liftComp_def, ← QueryImpl.simulateQ_compose]
    congr 1
    apply QueryImpl.ext
    intro q
    simp only [QueryImpl.apply_compose]
    exact simulateQ_spec_query
      (spec := unifSpec + (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)))
      _ (.inr (.inr q))
  · funext view
    rw [prependUnsaltedView_eq]
    simp only [liftComp_def, ← QueryImpl.simulateQ_compose, prependSaltVerifier]
    congr 1

section CanonicalGame

variable [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] [Fintype U]
  [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ node : ChallengeNode plainRoles protocol,
    SampleableType (Move plainRoles (node.val.position protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]

/-- Run the partial `d2sAlgo` prover, then the salted
Fiat–Shamir verifier on its proof using the same keyed cache. A prover abort skips the
verifier. A completed run retains the verdict and the actual public queries of both phases. -/
def hyb4
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut) (adv : Adversary) :
    ProbComp (Option Observed) := do
  let a ← world.init
  let prover : OracleComp FS (Option ProverReply) :=
    simulateQ (saltedSource (δ := δ)) (d2sAlgo (δ := δ) codec sampler adv.nargProgram).run
  let p ← (simulateQ (fsGameImpl world)
    ((fun z => (z.1, z.2.publicQueries)) <$> prover.withQueryLog)).run (a, ∅)
  match p.1.1 with
  | none => pure none
  | some x => do
    let d ← (simulateQ (fsGameImpl world) (canonicalLoggedDecision V x.1 x.2.1)).run p.2
    pure (some ⟨x.1, x.2.1, x.2.2, d.1.1, p.1.2, d.1.2⟩)

private theorem hyb4_evalDistEq_cachedProver
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    (hsampler : SamplesUniformPreimages codec sampler)
    (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut) (adv : Adversary) :
    hyb4 codec sampler world V adv =ᵈ (do
      let a ← world.init
      let p ← (simulateQ (cachedWordSourceImpl codec world (challengeSampler codec))
        (D2SQuery.transform (δ := δ) codec adv.nargProgram).run.withQueryLog).run (a, ∅)
      match p.1.1 with
      | none => pure none
      | some x => do
        let d ← (simulateQ (fsGameImpl world) (canonicalLoggedDecision V x.1 x.2.1)).run
          (p.2.1, keyedCacheOf p.2.2)
        pure (some ⟨x.1, x.2.1, x.2.2, d.1.1, saltedLog (decodedWordLog codec p.1.2),
          d.1.2⟩)) := by
  unfold hyb4
  refine EvalDistEq.bind_right _ fun a => ?_
  let tail (p : (Option ProverReply × SourceLog) × (world.State × OracleSpec.QueryCache Keyed)) :
      ProbComp (Option Observed) := match p.1.1 with
    | none => pure none
    | some x => do
      let d ← (simulateQ (fsGameImpl world) (canonicalLoggedDecision V x.1 x.2.1)).run p.2
      pure (some ⟨x.1, x.2.1, x.2.2, d.1.1, p.1.2, d.1.2⟩)
  exact (d2sAlgo_logged_evalDistEq codec sampler hsampler world adv.nargProgram a).bind_left
    tail |>.trans (by rw [bind_map_left])

private theorem canonicalLoggedDecision_run_evalDistEq_words
    (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (stmt : StmtIn) (proof : Proof U δ protocol) (a : world.State)
    (cache : (Word codec).QueryCache) :
    (simulateQ (fsGameImpl world) (canonicalLoggedDecision V stmt proof)).run
      (a, keyedCacheOf cache) =ᵈ (do
      let v ← (simulateQ (challengeSampler codec).withCaching
        (wordViewProgram codec stmt proof)).run cache
      let z ← (simulateQ world.impl (V.verify stmt v.1.val).run.withQueryLog).run a
      let view := TranscriptAt.prepend (a := .message (Vector U δ)) (rest := fun _ => protocol)
        proof.1 v.1
      pure ((z.1.1, FiatShamir.verifierLog stmt view z.1.2), (z.2, keyedCacheOf v.2))) := by
  refine EvalDistEq.symm ?_
  refine EvalDistEq.trans ?_ (evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq _ _ _
    (nativeDirectRoute_evalDistEq codec world) (canonicalLoggedDecision V stmt proof) (a, cache))
  rw [QueryImpl.simulateQ_compose, simulateQ_nativeDirectRoute_canonicalLoggedDecision_eq]
  simp only [simulateQ_bind, StateT.run_bind, run_cachedWordSource_lift_word,
    run_cachedWordSource_lift_ambient, simulateQ_pure, StateT.run_pure, bind_map_left,
    _root_.map_bind, LawfulApplicative.map_pure, Prod.map, id_eq]
  exact EvalDistEq.rfl

/-- The logged canonical game has the same joint law when both phases read from the
cached challenge-word source. The verifier log contains the path-completion queries and the
ambient decision queries. Repeated source queries keep their place in the prover log. -/
theorem hyb4_evalDistEq_words
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    (hsampler : SamplesUniformPreimages codec sampler)
    (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut) (adv : Adversary) :
    hyb4 codec sampler world V adv =ᵈ (do
      let a ← world.init
      let p ← (simulateQ (cachedWordSourceImpl codec world (challengeSampler codec))
        (D2SQuery.transform (δ := δ) codec adv.nargProgram).run.withQueryLog).run (a, ∅)
      match p.1.1 with
      | none => pure none
      | some x => do
        let v ← (simulateQ (challengeSampler codec).withCaching
          (wordViewProgram codec x.1 x.2.1)).run p.2.2
        let d ← (simulateQ world.impl (V.verify x.1 v.1.val).run.withQueryLog).run p.2.1
        let view := TranscriptAt.prepend (a := .message (Vector U δ)) (rest := fun _ => protocol)
          x.2.1.1 v.1
        pure (some ⟨x.1, x.2.1, x.2.2, d.1.1, saltedLog (decodedWordLog codec p.1.2),
          FiatShamir.verifierLog x.1 view d.1.2⟩)) := by
  refine (hyb4_evalDistEq_cachedProver codec sampler hsampler world V adv).trans ?_
  refine EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun p => ?_
  cases p.1.1 with
  | none => exact EvalDistEq.rfl
  | some x =>
    have h := (canonicalLoggedDecision_run_evalDistEq_words codec world V x.1 x.2.1 p.2.1 p.2.2)
      |>.bind_left (fun d =>
        pure (some (⟨x.1, x.2.1, x.2.2, d.1.1, saltedLog (decodedWordLog codec p.1.2),
          d.1.2⟩ : Observed)))
    simpa only [bind_assoc, LawfulMonad.pure_bind] using h

end CanonicalGame

/-- Erasing the verifier log leaves the usual direct decision over the word source. -/
theorem directWordDecision_map_fst
    (codec : Codec protocol U)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (stmt : StmtIn) (proof : Proof U δ protocol) :
    Prod.fst <$> simulateQ (nativeDirectRoute codec) (canonicalLoggedDecision V stmt proof) =
      nativeDirectDecide V codec stmt proof := by
  rw [← simulateQ_map]
  unfold canonicalLoggedDecision
  rw [← liftComp_map]
  have h (tr : Transcript (ProtocolSpec.narg (Path (saltedProtocol U δ protocol)))) :
      let decision := ((prependSaltVerifier (U := U) V δ).fiatShamir.verify stmt tr).run
      Prod.fst <$> decision.withQueryLog = decision :=
    loggingOracle.fst_map_run_simulateQ _
  rw [h]
  rfl

section DirectWords

variable [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] [∀ n, SampleableType (Vector U n)]

/-- The canonical endpoint in the word-source interface, with a partial D2S prover and a
direct logged verifier. The prover and verifier share the same source cache. -/
def directWordProgram
    (codec : Codec protocol U)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut) (adv : Adversary) :
    OracleComp (Words codec) (Option Observed) := do
  let p ← (D2SQuery.transform (δ := δ) codec adv.nargProgram).run.withQueryLog
  match p.1 with
  | none => pure none
  | some x => do
    let d ← simulateQ (nativeDirectRoute codec) (canonicalLoggedDecision V x.1 x.2.1)
    pure (some ⟨x.1, x.2.1, x.2.2, d.1, saltedLog (decodedWordLog codec p.2), d.2⟩)

/-- In the direct word experiment, hydrate the proof's view from the cached words and then run
the source decision from the prover's ambient state. -/
theorem directWordGameThen_eq_run
    (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (Word codec) ProbComp)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut) (adv : Adversary) :
    nativeWordGameThen codec world sampler (directWordProgram codec V adv)
        (fun x _ _ => pure x) = (do
      let a ← world.init
      let p ← (simulateQ (cachedWordSourceImpl codec world sampler)
        (D2SQuery.transform (δ := δ) codec adv.nargProgram).run.withQueryLog).run (a, ∅)
      match p.1.1 with
      | none => pure none
      | some x => do
        let v ← (simulateQ sampler.withCaching
          (wordViewProgram codec x.1 x.2.1)).run p.2.2
        let d ← (simulateQ world.impl (V.verify x.1 v.1.val).run.withQueryLog).run p.2.1
        let view := TranscriptAt.prepend (a := .message (Vector U δ)) (rest := fun _ => protocol)
          x.2.1.1 v.1
        pure (some ⟨x.1, x.2.1, x.2.2, d.1.1, saltedLog (decodedWordLog codec p.1.2),
          FiatShamir.verifierLog x.1 view d.1.2⟩)) := by
  simp only [nativeWordGameThen, directWordProgram, simulateQ_bind, StateT.run_bind, bind_assoc]
  apply bind_congr
  intro a
  apply bind_congr
  intro p
  cases p.1.1 with
  | none => simp [simulateQ_pure, StateT.run_pure]
  | some x =>
    simp only [bind_map_left,
      simulateQ_nativeDirectRoute_canonicalLoggedDecision_eq, simulateQ_bind, StateT.run_bind,
      run_cachedWordSource_lift_word, run_cachedWordSource_lift_ambient,
      simulateQ_pure, StateT.run_pure, bind_assoc, LawfulMonad.pure_bind]

end DirectWords

section CanonicalWords

variable [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] [Fintype U]
  [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ node : ChallengeNode plainRoles protocol,
    SampleableType (Move plainRoles (node.val.position protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]

/-- Uniform decoded replies in the direct word program give the canonical hybrid. -/
theorem hyb4_evalDistEq_directWord
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    (hsampler : SamplesUniformPreimages codec sampler)
    (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut) (adv : Adversary) :
    hyb4 codec sampler world V adv =ᵈ nativeWordGameThen codec world (challengeSampler codec)
      (directWordProgram codec V adv) (fun x _ _ => pure x) := by
  rw [directWordGameThen_eq_run]
  exact hyb4_evalDistEq_words codec sampler hsampler world V adv

end CanonicalWords

end Interactive.DuplexSponge.KeyLemma
