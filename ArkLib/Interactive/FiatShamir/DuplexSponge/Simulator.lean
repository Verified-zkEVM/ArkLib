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

An honest-verifier view supplies the prover path and challenge values. The simulator, adapted
from [CO25, Construction 7.5], samples encoded preimages of those challenges into an open
partial rate buffer `SpongeBuffer`, emits permutation edges as full rate blocks accumulate,
skips flushing on empty prover messages, flushes with uniform padding before nonempty prover
messages and at termination, and returns the salted proof path with no misalignment abort.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

namespace Interactive.DuplexSponge

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

/-- Executable conditional samplers for the decoder fibers at challenge nodes. -/
structure ChallengeSampler {U : Type} (protocol : ProtocolSpec) (codec : Codec protocol U) where
  sample : (node : ChallengeNode plainRoles protocol) →
    (challenge : Move plainRoles (node.val.position protocol)) →
    ProbComp {encoded : Vector U (codec.challengeSize node) //
      codec.decode node encoded = challenge}

/-- Restrict the challenge sampler to the selected subtree. -/
def ChallengeSampler.child {U : Type} {a : PlainPos} {next : PlainPoly.B a → ProtocolSpec}
    {codec : Codec (.liftBind a next) U} (sampler : ChallengeSampler (.liftBind a next) codec)
    (branch : PlainPoly.B a) : ChallengeSampler (next branch) (codec.child branch) where
  sample node challenge := sampler.sample ⟨.inr ⟨branch, node.val⟩, node.property⟩ challenge

/-- Uniformly choose an encoded preimage at each challenge node using concrete enumerations. -/
def ChallengeSampler.uniform {U : Type} {protocol : ProtocolSpec} (codec : Codec protocol U)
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

/-- Follow the simulated transcript through every move of the full-walk compiler using an open
partial rate buffer. Works for arbitrary `ProtocolSpec` schedules and encoded lengths with no
alignment requirement or abort branch. -/
def compileTranscriptSponge : (protocol : ProtocolSpec) → (codec : Codec protocol U) →
    (sampler : ChallengeSampler protocol codec) →
    (tr : Interactive.Transcript protocol) → (buf : SpongeBuffer U) →
    OracleComp (unifSpec + forwardPermutationOracle (CanonicalSpongeState U))
      (PermutationProgram U)
  | .pure _, _, _, ⟨⟩, buf => do
    let (_, edge) ← liftM (flushBuffer buf)
    pure edge
  | .liftBind (.message X) rest, codec, sampler, ⟨message, tail⟩, buf => do
    let root : MessageNode (.liftBind (.message X) rest) := ⟨.inl (), rfl⟩
    if codec.messageSize root = 0 then
      compileTranscriptSponge (rest message) (codec.child message) (sampler.child message)
        tail buf
    else
      let (sponge, edge) ← liftM (flushBuffer buf)
      let next ← liftM (sponge.absorb (codec.encode root message).toList)
      let following ← compileTranscriptSponge (rest message) (codec.child message)
        (sampler.child message) tail (.closed next)
      pure (edge ++ following)
  | .liftBind (.challenge C) rest, codec, sampler, ⟨challenge, tail⟩, buf => do
    let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl (), rfl⟩
    let encoded ← liftM (sampler.sample root challenge)
    let (buf', edge) ← liftM (pushBuffer buf encoded.val.toList)
    let following ← compileTranscriptSponge (rest ()) (codec.child ())
      (sampler.child ()) tail buf'
    pure (edge ++ following)

/-- Compile an honest-verifier view into a salted proof and the permutation program that makes
the sponge squeeze the sampled challenge encodings. Never aborts; installation into `idealWorld`
preserves the exposed trace distribution under `FreshProgram`. -/
def compileView (protocol : ProtocolSpec) {δ : Nat} (codec : Codec protocol U)
    (sampler : ChallengeSampler protocol codec)
    (sampleSalt : ProbComp (Vector U δ)) (stmt : StmtIn)
    (view : HonestVerifierView ambient protocol) :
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
    (compileTranscriptSponge protocol codec sampler view.2.1.1 (.closed sponge))
  pure ((salt, view.1), program)

/-- The adaptive-NARG simulator: sample an honest-verifier view, then compile it into a
salted proof and a permutation program. Returns `none` only if the source simulator fails.

The simulator does not run the source prover, so it does not reproduce changes that the prover
makes to the state of a stateful `world`. The zero-knowledge theorems therefore assume a stateless
ambient oracle (`StatefulOracle.ofStateless`). -/
def zkSimulator (protocol : ProtocolSpec) {δ : Nat} (codec : Codec protocol U)
    (sampler : ChallengeSampler protocol codec)
    (sampleSalt : ProbComp (Vector U δ))
    [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]
    (world : StatefulOracle unifSpec ambient)
    (viewSimulator : HonestVerifierSimulator ambient StmtIn protocol) :
    NARG.ZKSimulator (idealWorldWith (StmtIn := StmtIn) (U := U) world) StmtIn
      (Proof U δ protocol) :=
  fun stmt => do
    let some view ← liftM (viewSimulator stmt) | return none
    let (proof, program) ← compileView (ambient := ambient) protocol codec sampler sampleSalt
      stmt view
    pure (some (proof, (none, some program)))

end Interactive.DuplexSponge
