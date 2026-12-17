/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Devon Tuma
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Runner
public import ArkLib.Interactive.NonInteractive.Basic

/-!
# Duplex-sponge Fiat–Shamir compiler

The compiler turns a reduction over a plain protocol tree into a salted one-message reduction.
The prover follows the branch selected by its messages, then computes the source reduction's
output statement and witness. The verifier reconstructs the transcript from the salt and the
prover-message path.

The prover in [CO25, Construction 4.3] omits the final absorb and squeeze. This compiler absorbs
every prover message and squeezes every verifier message, including the final ones. It runs
trailing verifier-message handlers and the terminal computation so their ambient oracle effects
are visible to the verifier.

## Main definitions

* `Reduction.duplexSpongeFiatShamir` compiles the prover and verifier together.
* `Verifier.duplexSpongeFiatShamirForward` reconstructs the transcript with hash and forward
  permutation queries, then runs the source verifier.
* `randomSpongeOracle` answers the public sponge queries from one random hash and permutation.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

namespace Interactive.DuplexSponge

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

/-- The salt and prover-message path sent as one non-interactive proof. -/
abbrev Proof (U : Type) (δ : Nat) (protocol : ProtocolSpec) := Vector U δ × Path protocol

variable {ι StmtIn U : Type} {ambient : OracleSpec ι}
  {protocol : ProtocolSpec} [SpongeUnit U] [SpongeSize U]
  {StmtOut WitOut : Type}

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

/-- Traverse every move of the source prover's chosen path and compute its terminal output. -/
def runProverSponge {Out : Type} : (protocol : ProtocolSpec) →
    (codec : Codec protocol U) →
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) →
    (sponge : CanonicalDuplexSponge U) →
    OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) (Path protocol × Out)
  | .pure _, _, prover, _ => do
    let out ← liftAmbient prover
    pure (⟨⟩, out)
  | .liftBind (.message X) rest, codec, prover, sponge => do
    let ⟨message, nextProver⟩ ← liftAmbient prover
    let root : MessageNode (.liftBind (.message X) rest) := ⟨.inl (), rfl⟩
    let next ← liftForwardPermutation (sponge.absorb (codec.encode root message).toList)
    let (path, out) ← runProverSponge (rest message) (codec.child message) nextProver next
    pure (⟨message, path⟩, out)
  | .liftBind (.challenge C) rest, codec, prover, sponge => do
    let continuations ← liftAmbient prover
    let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl (), rfl⟩
    let (encoded, next) ← liftForwardPermutation (sponge.squeeze (codec.challengeSize root))
    let message := codec.decode root encoded
    let (path, out) ← runProverSponge (rest ()) (codec.child ()) (continuations message) next
    pure (⟨⟨⟩, path⟩, out)

/-- Initialize the sponge, draw one salt, and run the source prover to its output. -/
def runProverFromStart {δ : Nat} {Out : Type}
    (codec : Codec protocol U)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ)) (stmt : StmtIn)
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) :
    OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (Proof U δ protocol × Out) := do
  let sponge0 ← liftM (_root_.DuplexSponge.start stmt)
  let salt ← liftAmbient sampleSalt
  let sponge ← liftForwardPermutation (sponge0.absorb salt.toList)
  let (path, out) ← runProverSponge protocol codec prover sponge
  pure ((salt, path), out)

/-- The verifier uses the forward hash/permutation interface and the source verifier's
decision on the reconstructed interaction view. -/
def Verifier.duplexSpongeFiatShamirForward (V : Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U) (δ : Nat) :
    NARG.Verifier (ambient + duplexSpongeForwardOracle StmtIn U)
      StmtIn (Proof U δ protocol) StmtOut where
  verify stmt proof := OptionT.mk do
    let payload := ProtocolSpec.narg.pathEquiv proof.path
    let route := QueryImpl.id' (ambient + duplexSpongeForwardOracle StmtIn U)
    let (view, _) ← simulateQ route.restrictRight
      (completeFromStart protocol codec stmt payload.1 payload.2)
    simulateQ route.restrictLeft (V.verify stmt view.val).run

/-- Expose the same verifier in the full public hash and forward/inverse permutation
interface used by adversaries. The verifier itself never queries the inverse slot. -/
def Verifier.duplexSpongeFiatShamir (V : Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U) (δ : Nat) :
    NARG.Verifier (ambient + duplexSpongeOracle StmtIn U)
      StmtIn (Proof U δ protocol) StmtOut :=
  (Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamirForward V codec δ).liftWorld
    (ambient := ambient + duplexSpongeOracle StmtIn U)
    (OracleQuery.subSpec_right_add_right_add_of_subSpec
      (h := OracleQuery.subSpec_right_add_right_add_of_subSpec
        (h := OracleQuery.subSpec_add_left)))

/-- Compile a reduction into a salted one-message argument. The proof carries the salt and
prover messages. The compiled prover also returns the source statement and witness. -/
def Reduction.duplexSpongeFiatShamir {WitIn : Type}
    (R : Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (codec : Codec protocol U) (δ : Nat)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ)) :
    NARG.Reduction (ambient + duplexSpongeOracle StmtIn U) StmtIn WitIn
      (Proof U δ protocol) StmtOut WitOut where
  prover stmt wit := do
    let (proof, out) ← runProverFromStart codec sampleSalt stmt (R.prover stmt wit)
    pure ⟨proof, pure out⟩
  verifier := Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamir R.verifier codec δ

/-- **[CO25, Definition 4.2]** The public hash and permutation oracle with a random realization.
The initial state draws a uniform hash function `h` and a uniform permutation `p` once. Every
query is answered from that draw: hash queries use `h`, forward queries use `p`, and inverse
queries use `p.symm`. A compiled reduction runs against `world.prod (randomSpongeOracle StmtIn U)`
for an ambient world `world`. Noncomputable, because no executable sampler draws a uniform
permutation of the sponge state. Reducible, like the other `StatefulOracle` constructors, so
that its state type unfolds to `DuplexSpongeOracleFamily StmtIn U` in instance arguments. -/
@[reducible] noncomputable def randomSpongeOracle (StmtIn U : Type) [SpongeSize U]
    [VCVCompatible StmtIn] [VCVCompatible U] :
    StatefulOracle unifSpec (duplexSpongeOracle StmtIn U) where
  State := DuplexSpongeOracleFamily StmtIn U
  init := DuplexSpongeOracleFamily.sample StmtIn U
  impl := DuplexSpongeOracleFamily.answer

end Interactive.DuplexSponge
