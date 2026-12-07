/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Devon Tuma
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Construction

/-!
# Optimized duplex-sponge Fiat–Shamir prover

The prover follows [CO25, Construction 4.3]: it stops after the last prover message and
absorbs a message only when a later verifier message can affect a subsequent prover message.
The verifier and proof representation are shared with the full-walk construction.
Completeness under terminal-state preservation is exposed by `DuplexSponge/Optimized.lean`.

## Main definitions

* `InteractiveProtocol.Core.duplexSpongeFiatShamirOptimized` compiles the optimized prover.
* `InteractiveProtocol.duplexSpongeFiatShamirUniformOptimized` samples a uniform private salt.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped DuplexSpongeFS

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn : Type} {U : Type} [SpongeUnit U] [SpongeSize U] [Codec pSpec U]

namespace DuplexSpongeFS

/-- Absorb a prover message only if a later verifier message precedes another prover message. -/
def needsNARGAbsorption (pSpec : ProtocolSpec n) (j : Fin n) : Prop :=
  ∃ k : Fin n, j < k ∧ pSpec.dir k = .V_to_P ∧
    ∃ l : pSpec.MessageIdx, k < l.1

instance (pSpec : ProtocolSpec n) (j : Fin n) :
    Decidable (needsNARGAbsorption pSpec j) :=
  inferInstanceAs (Decidable (∃ k : Fin n, j < k ∧ pSpec.dir k = .V_to_P ∧
    ∃ l : pSpec.MessageIdx, k < l.1))

end DuplexSpongeFS

open DuplexSpongeFS in
/-- Execute one step of the prefix needed to produce the NARG string. Absorption is immediate
and occurs only when a later verifier message can affect a subsequent prover message. -/
def Prover.processRoundDSFSOptimized (P : Prover oSpec StmtIn WitIn Bool Unit pSpec) (j : Fin n)
    (previousRound : OracleComp (oSpec + duplexSpongeOracle StmtIn U)
      (pSpec.MessagesUpTo j.castSucc × CanonicalDuplexSponge U × P.PrvState j.castSucc)) :
    OracleComp (oSpec + duplexSpongeOracle StmtIn U)
      (pSpec.MessagesUpTo j.succ × CanonicalDuplexSponge U × P.PrvState j.succ) := do
  let (messages, sponge, prvState) ← previousRound
  match hd : pSpec.dir j with
  | .P_to_V => do
    let (message, nextPrvState) ← P.sendMessage ⟨j, hd⟩ prvState
    let sponge ← if needsNARGAbsorption pSpec j then do
        sponge.absorb ((Codec.instSerializeMessage ⟨j, hd⟩).serialize message).toList
      else pure sponge
    return (messages.concat hd message, sponge, nextPrvState)
  | .V_to_P => do
    let receiveChallenge ← P.receiveChallenge ⟨j, hd⟩ prvState
    let (verifierMessage, sponge) ← sponge.squeeze (verifierMessageSize ⟨j, hd⟩)
    return (messages.extend hd, sponge,
      receiveChallenge ((Codec.instDeserializeChallenge ⟨j, hd⟩).deserialize verifierMessage))

/-- Execute a prover prefix in increasing round order, starting from an initialized sponge.
The prefix must end at or before the last prover message. Beyond that point, the optimized
sponge state can omit absorbed messages needed to reconstruct the verifier's transcript. -/
def Prover.runToRoundDSFSOptimized (P : Prover oSpec StmtIn WitIn Bool Unit pSpec)
    (i : Fin (n + 1)) (_hi : i ≤ proverMessageEnd pSpec)
    (sponge : CanonicalDuplexSponge U) (initialPrvState : P.PrvState 0) :
    OracleComp (oSpec + duplexSpongeOracle StmtIn U)
      (pSpec.MessagesUpTo i × CanonicalDuplexSponge U × P.PrvState i) :=
  Fin.induction
    (zero := pure (default, sponge, initialPrvState))
    (succ := P.processRoundDSFSOptimized) i

/-- Generate all NARG messages from an initialized sponge. The stopping boundary and
conversion from a complete prefix are internal; no terminal verifier steps are executed. -/
def Prover.runDSFSOptimized (P : Prover oSpec StmtIn WitIn Bool Unit pSpec)
    (sponge : CanonicalDuplexSponge U) (initialPrvState : P.PrvState 0) :
    OracleComp (oSpec + duplexSpongeOracle StmtIn U) pSpec.Messages := do
  let (messages, _sponge, _lastPrvState) ←
    P.runToRoundDSFSOptimized (proverMessageEnd pSpec) le_rfl sponge initialPrvState
  pure (MessagesUpTo.completeMessages (i := proverMessageEnd pSpec) messages
    (message_lt_proverMessageEnd pSpec))

/-- Initialize the sponge, sample and absorb one salt, and produce the prover's NARG payload.
A pure result conversion packages the payload for the application or proof-reduction interface. -/
def Prover.generateDSFSPayloadOptimized (P : Prover oSpec StmtIn WitIn Bool Unit pSpec) {δ : ℕ}
    (sampleSalt : OracleComp oSpec (Vector U δ)) (stmt : StmtIn)
    (initialPrvState : P.PrvState 0) {α : Type}
    (finish : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ → α) :
    OracleComp (oSpec + duplexSpongeOracle StmtIn U) α := do
  let initialSponge : CanonicalDuplexSponge U ← liftM (DuplexSponge.start stmt)
  let salt ← sampleSalt
  let sponge ← initialSponge.absorb salt.toList
  let messages ← P.runDSFSOptimized sponge initialPrvState
  pure (finish (salt, messages))

/-- **[CO25, Construction 4.3]** — Argument prover for an interactive proof. The final output is an
accepting claim; only the verifier decides whether the NARG string is accepted. -/
def Prover.duplexSpongeFiatShamirOptimized (δ : ℕ)
    (P : Prover oSpec StmtIn WitIn Bool Unit pSpec)
    (sampleSalt : OracleComp oSpec (Vector U δ)) :
    NonInteractiveProver (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
      (oSpec + duplexSpongeOracle StmtIn U) StmtIn WitIn Bool Unit where
  PrvState
    | 0 => StmtIn × P.PrvState 0
    | 1 => Unit
  input := fun ctx => (ctx.1, P.input ctx)
  sendMessage
    | ⟨0, _⟩ => fun (stmt, initialPrvState) =>
      P.generateDSFSPayloadOptimized sampleSalt stmt initialPrvState fun payload => (payload, ())
  receiveChallenge
    | ⟨0, h⟩ => nomatch h
  output := fun _lastPrvState => pure (true, ())

/-- Generate only the salted NARG string, using the optimized CO25 execution schedule.
The shared payload routine runs the rounds needed to produce prover messages and omits
terminal reduction output. -/
def InteractiveProver.duplexSpongeFiatShamirOptimized (δ : ℕ)
    (P : InteractiveProver oSpec StmtIn WitIn pSpec)
    (sampleSalt : OracleComp oSpec (Vector U δ)) (stmt : StmtIn) (wit : WitIn) :
    OracleComp (oSpec + duplexSpongeOracle StmtIn U)
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) :=
  P.toReductionProver.generateDSFSPayloadOptimized sampleSalt stmt (P.input (stmt, wit)) id

/-- Compile an interactive protocol to a non-interactive argument with one public salt. -/
def InteractiveProtocol.Core.duplexSpongeFiatShamirOptimized (δ : ℕ)
    (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec)
    (sampleSalt : OracleComp oSpec (Vector U δ)) :
    NonInteractiveArgument (oSpec + duplexSpongeOracle StmtIn U)
      StmtIn WitIn (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) where
  prover := IP.prover.duplexSpongeFiatShamirOptimized δ sampleSalt
  verifier := IP.verifier.duplexSpongeFiatShamir δ

/-- The optimized reduction compiler sends exactly the protocol-facing NARG string
and a trivial local state. -/
theorem InteractiveProver.duplexSpongeFiatShamirOptimized_sendMessage (δ : ℕ)
    (P : InteractiveProver oSpec StmtIn WitIn pSpec)
    (sampleSalt : OracleComp oSpec (Vector U δ)) (stmt : StmtIn) (wit : WitIn) :
    (P.toReductionProver.duplexSpongeFiatShamirOptimized δ sampleSalt).sendMessage
      ⟨0, rfl⟩ (stmt, P.input (stmt, wit)) =
      (fun nargString => (nargString, ())) <$>
        P.duplexSpongeFiatShamirOptimized δ sampleSalt stmt wit := by
  simp [InteractiveProver.duplexSpongeFiatShamirOptimized, Prover.duplexSpongeFiatShamirOptimized,
    Prover.generateDSFSPayloadOptimized, map_bind]

/-- Compile DSFS with a serialized proof using the supplied serializer. -/
def InteractiveProtocol.Core.duplexSpongeFiatShamirBytesOptimized (δ : ℕ)
    (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec)
    (serializer : Serializer (DSFSTypedNARGString pSpec U δ))
    (sampleSalt : OracleComp oSpec (Vector U δ)) :
    NonInteractiveArgument (oSpec + duplexSpongeOracle StmtIn U)
      StmtIn WitIn DSFSNARGString :=
  (IP.duplexSpongeFiatShamirOptimized δ sampleSalt).serialize serializer

/-- Compile an interactive protocol with a uniform private salt.
The compiled interface places private coins before the ambient and public sponge oracles. -/
def InteractiveProtocol.duplexSpongeFiatShamirUniformOptimized (saltLength : ℕ)
    (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    [SampleableType (Vector U saltLength)] :
    NonInteractiveArgument.Randomized (oSpec + duplexSpongeOracle StmtIn U)
      StmtIn WitIn (DSFSTypedNARGString pSpec U saltLength) :=
  let argument := IP.duplexSpongeFiatShamirOptimized saltLength
    (samplePrivateUniform (Vector U saltLength))
  { prover := fun stmt wit => (argument.prover stmt wit).assocRight
    verifier := fun stmt proof => (argument.verifier stmt proof).assocRight }

/-- Serialize the uniform-salt DSFS argument. -/
def InteractiveProtocol.duplexSpongeFiatShamirBytesUniformOptimized (saltLength : ℕ)
    (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    [SampleableType (Vector U saltLength)]
    (serializer : Serializer (DSFSTypedNARGString pSpec U saltLength)) :
    NonInteractiveArgument.Randomized (oSpec + duplexSpongeOracle StmtIn U)
      StmtIn WitIn DSFSNARGString :=
  (IP.duplexSpongeFiatShamirUniformOptimized saltLength).serialize serializer
