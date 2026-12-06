/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Runner
public import ArkLib.Interactive.FiatShamir.DuplexSponge.StaticProtocol
public import ArkLib.Interactive.NonInteractive.Basic

/-!
# Duplex-sponge Fiat–Shamir compiler

The compiler of [CO25, Construction 4.3] for reductions over static protocols. The proof contains
a public salt and an interaction path. The proof-only prover stops after the last message; the
verifier completes the path with the sponge runner and applies the source verifier to the
resulting view.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

namespace Interactive.DuplexSponge

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

/-- The salt and prover-message path sent as one non-interactive proof. -/
abbrev Proof (U : Type) (δ : Nat) (protocol : Protocol) := Vector U δ × Path protocol

variable {ι StmtIn U : Type} {ambient : OracleSpec ι}
  {protocol : Protocol} [SpongeUnit U] [SpongeSize U]
  {StmtOut : Path protocol → Type}

/-- Embed the source prover's private coins and ambient queries in the first two oracle slots.
The explicit mapping prevents typeclass search from choosing a different nested sum route. -/
def liftAmbient {α : Type}
    (p : OracleComp (unifSpec + ambient) α) :
    OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α :=
  simulateQ (⟨fun
    | .inl q => query (spec := unifSpec + (ambient + duplexSpongeOracle StmtIn U)) (.inl q)
    | .inr q => query (spec := unifSpec + (ambient + duplexSpongeOracle StmtIn U))
        (.inr (.inl q))⟩ : QueryImpl _ _) p

/-- Embed forward permutation calls in the forward slot of the full DSFS oracle. The default
`MonadLift` route for this nested sum selects the inverse slot, so the injection is explicit. -/
def liftForwardPermutation {α : Type}
    (p : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α) :
    OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α :=
  simulateQ (⟨fun q => query (spec := unifSpec + (ambient + duplexSpongeOracle StmtIn U))
    (.inr (.inr (.inr (.inl q))))⟩ : QueryImpl _ _) p

/-- Run the source prover only until its last message. A message is absorbed precisely when
a later challenge precedes another message; trailing challenges and the terminal computation
are omitted from NARG proof generation. -/
def runProverSponge : (schedule : StaticProtocol) →
    (codec : Codec schedule.toProtocol U) →
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type} →
    (prover : Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut) →
    (sponge : CanonicalDuplexSponge U) →
    OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (Path schedule.toProtocol)
  | .done, _, _, _, _ => pure ⟨⟩
  | .message X tail, codec, _, prover, sponge => do
    let ⟨message, nextProver⟩ ← liftAmbient prover
    let root : MessageNode (StaticProtocol.message X tail).toProtocol := ⟨.inl (), rfl⟩
    let next ← if tail.hasChallengeBeforeMessage then
      liftForwardPermutation (sponge.absorb (codec.encode root message).toList)
    else pure sponge
    let path ← runProverSponge tail (codec.child message) nextProver next
    pure ⟨message, path⟩
  | .challenge C tail, codec, _, prover, sponge =>
    if h : tail.hasMessage = false then
      pure ⟨⟨⟩, tail.pathWithoutMessages h⟩
    else do
      let continuations ← liftAmbient prover
      let root : ChallengeNode plainRoles (StaticProtocol.challenge C tail).toProtocol :=
        ⟨.inl (), rfl⟩
      let (encoded, next) ← liftForwardPermutation (sponge.squeeze (codec.challengeSize root))
      let challenge := codec.decode root encoded
      let path ← runProverSponge tail (codec.child ()) (continuations challenge) next
      pure ⟨⟨⟩, path⟩

/-- Initialize the sponge, draw one salt, and run the source prover. -/
def runProverFromStart {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ)) (stmt : StmtIn)
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut) :
    OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (Proof U δ schedule.toProtocol) := do
  let sponge0 ← liftM (DuplexSponge.start stmt)
  let salt ← liftAmbient sampleSalt
  let sponge ← liftForwardPermutation (sponge0.absorb salt.toList)
  let path ← runProverSponge schedule codec prover sponge
  pure (salt, path)

/-- The verifier uses the forward hash/permutation interface and the source verifier's
decision on the reconstructed interaction view. -/
def Verifier.duplexSpongeFiatShamirForward (V : Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U) (δ : Nat) :
    NARG.Verifier (ambient + duplexSpongeForwardOracle StmtIn U)
      StmtIn (Proof U δ protocol) (fun proof => StmtOut proof.2) where
  decide stmt proof _ := OptionT.mk do
    let payload := Protocol.narg.pathEquiv proof
    let route := QueryImpl.id' (ambient + duplexSpongeForwardOracle StmtIn U)
    let (view, _) ← simulateQ route.restrictRight
      (completeFromStart protocol codec stmt payload.1 payload.2)
    simulateQ route.restrictLeft (V.decide stmt payload.2 view).run

/-- Expose the same verifier in the full public hash and forward/inverse permutation
interface used by adversaries. The verifier itself never queries the inverse slot. -/
def Verifier.duplexSpongeFiatShamir (V : Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U) (δ : Nat) :
    NARG.Verifier (ambient + duplexSpongeOracle StmtIn U)
      StmtIn (Proof U δ protocol) (fun proof => StmtOut proof.2) :=
  (Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamirForward V codec δ).liftWorld
    (ambient := ambient + duplexSpongeOracle StmtIn U)
    (OracleQuery.subSpec_right_add_right_add_of_subSpec
      (h := OracleQuery.subSpec_right_add_right_add_of_subSpec
        (h := OracleQuery.subSpec_add_left)))

/-- Compile an interaction reduction into a salted one-message duplex-sponge reduction. -/
def Reduction.duplexSpongeFiatShamir
    {WitIn : StmtIn → Type}
    (schedule : StaticProtocol)
    {StmtOut : Path schedule.toProtocol → Type}
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (R : Reduction ambient schedule.toProtocol StmtIn WitIn StmtOut ProverOut)
    (codec : Codec schedule.toProtocol U) (δ : Nat)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ)) :
    NARG.Reduction (ambient + duplexSpongeOracle StmtIn U) StmtIn WitIn
      (Proof U δ schedule.toProtocol) (fun proof => StmtOut proof.2)
      (fun _ => Unit) where
  prover stmt wit := do
    let proof ← runProverFromStart schedule codec sampleSalt stmt (R.prover stmt wit)
    pure ⟨proof, pure ()⟩
  verifier := Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamir R.verifier codec δ

end Interactive.DuplexSponge
