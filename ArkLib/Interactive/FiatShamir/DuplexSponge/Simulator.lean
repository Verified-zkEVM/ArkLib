/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Programming
public import ArkLib.Interactive.Security.ZeroKnowledge

/-!
# Duplex-sponge zero-knowledge simulator

An honest-verifier view supplies the prover path and challenge values. The simulator of
[CO25, Construction 7.5] samples encoded preimages of those challenges, programs permutation
edges, and returns the salted proof path. The program installs into the NARG zero-knowledge world.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

namespace Interactive.DuplexSponge

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec Oracle

/-- Executable conditional samplers for the decoder fibers at challenge nodes. -/
structure ChallengeSampler {U : Type} (protocol : Protocol) (codec : Codec protocol U) where
  sample : (node : ChallengeNode plainRoles protocol) →
    (challenge : Move plainRoles (node.val.position protocol)) →
    ProbComp {encoded : Vector U (codec.challengeSize node) //
      codec.decode node encoded = challenge}

/-- Restrict the challenge sampler to the selected subtree. -/
def ChallengeSampler.child {U : Type} {a : PlainPos} {next : PlainPoly.B a → Protocol}
    {codec : Codec (.liftBind a next) U} (sampler : ChallengeSampler (.liftBind a next) codec)
    (branch : PlainPoly.B a) : ChallengeSampler (next branch) (codec.child branch) where
  sample node challenge := sampler.sample ⟨.inr ⟨branch, node.val⟩, node.property⟩ challenge

/-- Uniformly choose an encoded preimage at each challenge node using concrete enumerations. -/
def ChallengeSampler.uniform {U : Type} {protocol : Protocol} (codec : Codec protocol U)
    [∀ node : ChallengeNode plainRoles protocol,
      DecidableEq (Move plainRoles (node.val.position protocol))]
    [∀ node : ChallengeNode plainRoles protocol,
      FinEnum (Vector U (codec.challengeSize node))] :
    ChallengeSampler protocol codec where
  sample node challenge := by
    letI : Nonempty {encoded : Vector U (codec.challengeSize node) //
        codec.decode node encoded = challenge} := by
      obtain ⟨encoded, h⟩ := codec.decode_surjective node challenge
      exact ⟨⟨encoded, h⟩⟩
    letI : DecidablePred (fun encoded : Vector U (codec.challengeSize node) =>
        codec.decode node encoded = challenge) := fun _ => inferInstance
    letI : FinEnum {encoded : Vector U (codec.challengeSize node) //
        codec.decode node encoded = challenge} := inferInstance
    letI : SampleableType {encoded : Vector U (codec.challengeSize node) //
        codec.decode node encoded = challenge} := FinEnum.SampleableType _
    exact uniformSample _

variable {ι StmtIn U : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U] [FinEnum U] [Nonempty U]

/-- Whether a protocol still contains a prover message. -/
def protocolHasMessage : Protocol → Bool
  | .pure _ => false
  | .liftBind (.message _) _ => true
  | .liftBind (.challenge _) rest => protocolHasMessage (rest ())

/-- Whether the remaining transcript has a verifier challenge followed by a prover message. A
message is absorbed exactly when this holds for the transcript after it. -/
def transcriptChallengeBeforeMessage : (protocol : Protocol) →
    Transcript plainRoles protocol → Bool
  | .pure _, _ => false
  | .liftBind (.message _) rest, ⟨message, tail⟩ =>
      transcriptChallengeBeforeMessage (rest message) tail
  | .liftBind (.challenge _) rest, _ => protocolHasMessage (rest ())

/-- Compile a transcript one move at a time, accumulating programmed forward edges. Like
the honest prover, a message is absorbed only when a later challenge precedes another message,
and compilation stops at a challenge with no later message. -/
def compileTranscriptSponge : (protocol : Protocol) → (codec : Codec protocol U) →
    (sampler : ChallengeSampler protocol codec) →
    (tr : Transcript plainRoles protocol) → (sponge : CanonicalDuplexSponge U) →
    OracleComp (unifSpec + forwardPermutationOracle (CanonicalSpongeState U))
      (PermutationProgram U)
  | .pure _, _, _, ⟨⟩, _ => pure []
  | .liftBind (.message X) rest, codec, sampler, ⟨message, tail⟩, sponge => do
    let root : MessageNode (.liftBind (.message X) rest) := ⟨.inl (), rfl⟩
    let next ← if transcriptChallengeBeforeMessage (rest message) tail then
      liftM (sponge.absorb (codec.encode root message).toList)
    else pure sponge
    compileTranscriptSponge (rest message) (codec.child message) (sampler.child message)
      tail next
  | .liftBind (.challenge C) rest, codec, sampler, ⟨challenge, tail⟩, sponge =>
    if protocolHasMessage (rest ()) then do
      let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl (), rfl⟩
      let encoded ← liftM (sampler.sample root challenge)
      let result ← liftM (programBlocks (codec.challengeSize root) sponge encoded.val)
      let following ← compileTranscriptSponge (rest ()) (codec.child ())
        (sampler.child ()) tail result.sponge
      pure (result.program ++ following)
    else pure []

/-- Compile an honest-verifier view into a salted proof and the permutation program that makes
the sponge squeeze the sampled challenge encodings. -/
def compileView (protocol : Protocol) {δ : Nat} (codec : Codec protocol U)
    (sampler : ChallengeSampler protocol codec)
    (sampleSalt : ProbComp (Vector U δ)) (stmt : StmtIn)
    (view : HonestVerifierView protocol) :
    OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (Proof U δ protocol × PermutationProgram U) := do
  let salt ← liftM sampleSalt
  let sponge0 ← simulateQ
    (⟨fun q => query (spec := unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (.inr (.inr (.inl q)))⟩ : QueryImpl _ _)
    (DuplexSponge.start stmt)
  let sponge ← simulateQ
    (⟨fun q => query (spec := unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (.inr (.inr (.inr (.inl q))))⟩ : QueryImpl _ _)
    (sponge0.absorb salt.toList)
  let program ← simulateQ
    (⟨fun
      | .inl q => query (spec := unifSpec + (ambient + duplexSpongeOracle StmtIn U)) (.inl q)
      | .inr q => query (spec := unifSpec + (ambient + duplexSpongeOracle StmtIn U))
          (.inr (.inr (.inr (.inl q))))⟩ : QueryImpl _ _)
    (compileTranscriptSponge protocol codec sampler view.2.1 sponge)
  pure ((salt, view.1), program)

/-- The adaptive-NARG simulator: sample an honest-verifier view, then compile it into a
salted proof and a permutation program. -/
def zkSimulator (protocol : Protocol) {δ : Nat} (codec : Codec protocol U)
    (sampler : ChallengeSampler protocol codec)
    (sampleSalt : ProbComp (Vector U δ))
    [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]
    (world : StatefulOracle unifSpec ambient)
    (viewSimulator : HonestVerifierSimulator StmtIn protocol) :
    NARG.ZKSimulator (idealWorldWith (StmtIn := StmtIn) (U := U) world) StmtIn
      (Proof U δ protocol) :=
  fun stmt => do
    let view ← liftM (viewSimulator stmt)
    let (proof, program) ← compileView (ambient := ambient) protocol codec sampler sampleSalt stmt
      view
    pure (proof, (none, some program))

end Interactive.DuplexSponge
