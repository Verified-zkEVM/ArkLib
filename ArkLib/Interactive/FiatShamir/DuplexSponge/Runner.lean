/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Devon Tuma
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Codec
public import ArkLib.Interactive.Security.StateRestoration.Completion
public import ArkLib.Security.DuplexSponge.Oracle

/-!
# Duplex-sponge transcript completion

This runner follows the interaction tree. It absorbs each prover move and decodes each
verifier challenge from the sponge in protocol order. Its path can begin or end with either party.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

variable {U : Type} [SpongeUnit U] [SpongeSize U]

/-- Complete a proof path with duplex-sponge challenges, carrying the exact sponge state
and cursors through every interaction node. -/
def completeSponge : (protocol : ProtocolSpec) → (codec : Codec protocol U) →
    (path : Path protocol) → (sponge : CanonicalDuplexSponge U) →
    OracleComp (forwardPermutationOracle (CanonicalSpongeState U))
      (TranscriptAt plainRoles protocol path × CanonicalDuplexSponge U)
  | .pure _, _, ⟨⟩, sponge => pure (⟨⟨⟩, rfl⟩, sponge)
  | .liftBind (.message X) rest, codec, ⟨message, path⟩, sponge => do
    let root : MessageNode (.liftBind (.message X) rest) := ⟨.inl (), rfl⟩
    let next ← sponge.absorb (codec.encode root message).toList
    let (view, final) ← completeSponge (rest message) (codec.child message) path next
    pure (⟨⟨message, view.val⟩, congrArg (Sigma.mk message) view.property⟩, final)
  | .liftBind (.challenge C) rest, codec, ⟨⟨⟩, path⟩, sponge => do
    let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl (), rfl⟩
    let (encoded, next) ← sponge.squeeze (codec.challengeSize root)
    let challenge := codec.decode root encoded
    let (view, final) ← completeSponge (rest ()) (codec.child ()) path next
    pure (⟨⟨challenge, view.val⟩, congrArg (Sigma.mk ()) view.property⟩, final)

/-- Initialize from the statement hash, absorb the proof salt, then complete the path. -/
def completeFromStart {StmtIn : Type} {δ : Nat} (protocol : ProtocolSpec)
    (codec : Codec protocol U) (stmt : StmtIn) (salt : Vector U δ)
    (path : Path protocol) :
    OracleComp (duplexSpongeForwardOracle StmtIn U)
      (TranscriptAt plainRoles protocol path × CanonicalDuplexSponge U) := do
  let sponge0 ← liftM (_root_.DuplexSponge.start stmt)
  let sponge ← liftM (sponge0.absorb salt.toList)
  liftM (completeSponge protocol codec path sponge)

end Interactive.DuplexSponge
