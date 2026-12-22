/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KeyLemma.Games
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.NativeDirect

/-!
# The word games of the duplex-sponge Fiat–Shamir main lemma

The prover and verifier run the partial D2S wrapper with one shared state and one word cache.
A prover abort stops the game and a verifier abort rejects with the observed logs. Hyb₁ and
Hyb₂ use cached words, while Hyb₃ queries the salted canonical oracle through the codec
bridge. All three games return the same type of observation.

## Main results

* `hyb2_hyb3_evalDistEq` identifies the joint observation of both phases under the two key
  representations.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25],
  Claim 5.23.
-/

@[expose] public section
namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {ι StmtIn StmtOut U : Type} {ambient : OracleSpec ι} {δ : Nat} {protocol : ProtocolSpec}
  [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] [∀ n, SampleableType (Vector U n)]

local notation "Words" c => challengeWordSpec StmtIn U δ c
local notation "Src" c => unifSpec + (ambient + Words c)
local notation "PublicGame" => unifSpec + (ambient + duplexSpongeOracle StmtIn U)

namespace KeyLemma

local notation "Keyed" => keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)
local notation "PublicLog" => QueryLog (ambient + Keyed)
variable {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}

local notation "ProverResult" =>
  (StmtIn × (proof : Proof U δ protocol) × ProverOut (Sigma.mk proof ()))
local notation "Observed" => Output ambient StmtIn StmtOut U δ protocol ProverOut
local notation "ProverPhase" => Option (ProverResult × D2SQuery.State StmtIn U)

/-- Run the prover with the partial wrapper, retaining its state for verifier completion. -/
def proverWordPhase (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    OracleComp (Src codec) ProverPhase :=
  ((simulateQ (D2SQuery.partialHandler codec) adv.nargProgram).run {}).run

/-- Resume the same partial wrapper. A prover abort halts the game. A verifier-side
abort rejects while keeping the preceding public query log. -/
def verifierWordPhase (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U) (x : ProverPhase) :
    OracleComp (Src codec) (Option StmtOut) :=
  match x with
  | none => pure none
  | some (p, state) =>
    let tr : Transcript (ProtocolSpec.narg (Proof U δ protocol)) :=
      ⟨p.2.1, ()⟩
    let runVerifier := liftComp
      (((Verifier.duplexSpongeFiatShamir V codec δ).verify p.1 tr).run)
      PublicGame
    (·.bind Prod.fst) <$> ((simulateQ (D2SQuery.partialHandler codec) runVerifier).run state).run

/-- The public observation keeps the proof and both ordered logs after a verifier rejection. -/
def outputOfLoggedPhases (p : ProverPhase × PublicLog)
    (v : Option StmtOut × PublicLog) : Option Observed :=
  p.1.map fun z => ⟨z.1.1, z.1.2.1, z.1.2.2, v.1, p.2, v.2⟩

/-- Run the logged wrapper against a cached word sampler. Uniform words instantiate Hyb₁;
uniform decoded replies with memoized preimages instantiate Hyb₂. -/
def wordHybrid (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (sampler : QueryImpl (Words codec) ProbComp)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    ProbComp (Option Observed) := do
  let a ← world.init
  (fun z => outputOfLoggedPhases z.1.1 z.1.2) <$>
    wordLoggedPhases codec world sampler (proverWordPhase codec adv)
      (verifierWordPhase V codec) (a, ∅)

/-- The source program of the word hybrids. Each phase logs its actual word queries;
the observation discards private coins and records the corresponding salted replies. -/
def wordHybridProgram
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    OracleComp (Src codec) (Option Observed) := do
  let p ← (proverWordPhase codec adv).withQueryLog
  let v ← (verifierWordPhase V codec p.1).withQueryLog
  pure (outputOfLoggedPhases
    (p.1, saltedLog (decodedWordLog codec p.2)) (v.1, saltedLog (decodedWordLog codec v.2)))

/-- The two phases of the word game run as one source program, with a shared cache. -/
theorem wordHybrid_eq_nativeWordGameThen (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (sampler : QueryImpl (Words codec) ProbComp)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    wordHybrid world V codec sampler adv =
      nativeWordGameThen codec world sampler (wordHybridProgram V codec adv)
        (fun x _ _ => pure x) := by
  simp only [wordHybrid, wordHybridProgram, wordLoggedPhases, nativeWordGameThen,
    simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, _root_.map_bind,
    LawfulApplicative.map_pure, bind_assoc, LawfulMonad.pure_bind]

/-- The partial wrapper programs from uniformly sampled encoded words. -/
def hyb1 (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    ProbComp (Option Observed) :=
  wordHybrid world V codec (wordSampler codec) adv

variable [Fintype U]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]

/-- The partial wrapper, responding via uniform decoded replies and memoized preimages. -/
noncomputable def hyb2 (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    ProbComp (Option Observed) :=
  letI : ∀ node : ChallengeNode plainRoles protocol,
      SampleableType (Move plainRoles (node.val.position protocol)) :=
    ‹∀ q, SampleableType (challengeSpec plainRoles protocol q)›
  wordHybrid world V codec (challengeSampler codec) adv

/-- The same partial wrapper now queries the salted canonical oracle. The verifier still uses
the duplex-sponge completion and the same codec memo as the prover. -/
noncomputable def hyb3 (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    ProbComp (Option Observed) := do
  let a ← world.init
  (fun z => outputOfLoggedPhases z.1.1.1 z.1.1.2) <$>
    (simulateQ (fsGameImpl world)
      (canonicalLoggedPhases codec (proverWordPhase codec adv) (verifierWordPhase V codec)
        [])).run (a, ∅)

/-- Reindexing the word oracle preserves the joint observation of the
two phases, including abort, proof, verdict, and ordered logs. -/
theorem hyb2_hyb3_evalDistEq (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    hyb2 world V codec adv =ᵈ hyb3 world V codec adv := by
  unfold hyb2 wordHybrid hyb3
  letI : ∀ node : ChallengeNode plainRoles protocol,
      SampleableType (Move plainRoles (node.val.position protocol)) :=
    ‹∀ q, SampleableType (challengeSpec plainRoles protocol q)›
  refine EvalDistEq.bind_right _ fun a => ?_
  have hempty : memoWordCache codec ([] : TraceTransform.Memo StmtIn U δ codec) = ∅ := by
    ext key
    rfl
  have h := (canonicalLoggedPhases_evalDistEq codec world (proverWordPhase codec adv)
    (verifierWordPhase V codec) [] a).symm.map
      (fun z => outputOfLoggedPhases z.1.1 z.1.2)
  simpa only [hempty, keyedCacheOf_empty, Functor.map_map] using h

end KeyLemma
end Interactive.DuplexSponge
