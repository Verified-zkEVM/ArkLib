/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Devon Tuma
-/
module

public import ArkLib.OracleReduction.InteractiveProof.IP
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Defs
public import ArkLib.NonInteractiveArgument.Serialization
public import ArkLib.Security.PrivateCoins
public import VCVio.OracleComp.Coercions.SubSpec.Routing

/-!
# The duplex-sponge Fiat–Shamir construction

ArkLib's default DSFS prover samples one salt, absorbs it, and runs every protocol round, including
verifier message handlers. This preserves the ambient effects of the honest interactive execution.
The verifier reconstructs the transcript using hash and forward permutation queries.
A salt length of zero requires no separate wire-format marker. The reduction compiler and
the byte-facing argument compiler use the same payload and transcript routines.

## Main definitions

* `InteractiveProtocol.Core.duplexSpongeFiatShamir` compiles a protocol with proof
  `(salt, proverMessages)`.
* `InteractiveProtocol.Core.duplexSpongeFiatShamirBytes` compiles it with byte proofs.
* `InteractiveProtocol.duplexSpongeFiatShamirUniform` and
  `InteractiveProtocol.duplexSpongeFiatShamirBytesUniform` draw salt from the leading private slot.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn StmtOut WitOut : Type}
  {U : Type} [SpongeUnit U] [SpongeSize U]
  [Codec pSpec U]

/-! ## Shared transcript reconstruction -/

namespace ProtocolSpec.Messages

/-- **[CO25, Construction 4.3]** Auxiliary function for deriving the transcript up to round `k` from
  the (full) prover messages, via querying the permutation oracle for the verifier messages.

  This is used to define `deriveTranscriptDSFS`. The body uses only permutation queries
  (`squeeze`, `absorb`); the return type is the narrow `duplexSpongeForwardOracle`, encoding
  the oracle access of `𝒱^{h,p}` at the type level. -/
def deriveTranscriptDSFSAux {ι : Type} {oSpec : OracleSpec ι} {StmtIn : Type}
    (sponge : CanonicalDuplexSponge U)
    (messages : pSpec.Messages) (i : Fin (n + 1)) :
      OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U)
        (CanonicalDuplexSponge U × pSpec.Transcript i) :=
  Fin.induction
    (pure (sponge, fun i => i.elim0))
    (fun i ih => do
      let ⟨curSponge, prevTranscript⟩ ← ih
      match hDir : pSpec.dir i with
      | .V_to_P =>
        let idx : pSpec.ChallengeIdx := ⟨i, hDir⟩
        let inst : Deserialize (pSpec.Challenge idx) (Vector U (verifierMessageSize idx)) :=
          Codec.instDeserializeChallenge idx
        let ⟨verifierMessage, newSponge⟩ ← liftM (curSponge.squeeze (verifierMessageSize idx))
        let decodedVerifierMessage : pSpec.Challenge idx :=
          inst.deserialize verifierMessage
        return (newSponge, prevTranscript.concat decodedVerifierMessage)
      | .P_to_V =>
        let idx : pSpec.MessageIdx := ⟨i, hDir⟩
        let inst : Serialize (pSpec.Message idx) (Vector U (proverMessageSize idx)) :=
          Codec.instSerializeMessage idx
        let serializedMessage : Vector U (proverMessageSize idx) :=
          inst.serialize (messages idx)
        let newSponge ← liftM (DuplexSponge.absorb curSponge serializedMessage.toList)
        return (newSponge, prevTranscript.concat (messages idx)))
    i

end ProtocolSpec.Messages

section Execution

/-- Route honest sponge operations to the permutation, whose query signature is
identical to the inverse permutation's signature. -/
@[reducible]
def dsfsForwardPermutationLift : MonadLiftT
    (OracleQuery (forwardPermutationOracle (CanonicalSpongeState U)))
    (OracleQuery (oSpec + duplexSpongeOracle StmtIn U)) where
  monadLift query := ⟨Sum.inr (Sum.inr (Sum.inl query.input)), query.cont⟩

namespace DuplexSpongeFS

/-- Infer honest sponge computation lifts to the forward slot, avoiding the identically typed
inverse slot. Enable locally with `open scoped DuplexSpongeFS`. -/
@[reducible] scoped instance forwardPermutationQueryLift : MonadLift
    (OracleQuery (forwardPermutationOracle (CanonicalSpongeState U)))
    (OracleQuery (oSpec + duplexSpongeOracle StmtIn U)) where
  monadLift query := dsfsForwardPermutationLift.monadLift query

end DuplexSpongeFS

open scoped DuplexSpongeFS

/-! ## Full-walk proof execution

The prover runs every round, including trailing verifier message handlers. It absorbs a prover
message whenever a later verifier message exists. The runner takes an initialized sponge and does
not sample salt.
-/

/-- One prover round, given the rule `absorb` for which prover messages enter the sponge.
A prover round sends the message and absorbs its encoding when `absorb j` holds. A verifier round
first runs `receiveChallenge` to obtain a continuation, then squeezes and decodes the verifier
message and applies that continuation. The full walk and the optimized prover differ only in
`absorb` and in where they stop. -/
def Prover.processRoundDSFSWith (absorb : Fin n → Prop) [DecidablePred absorb]
    (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) (j : Fin n)
    (previous : OracleComp (oSpec + duplexSpongeOracle StmtIn U)
      (pSpec.MessagesUpTo j.castSucc × CanonicalDuplexSponge U × P.PrvState j.castSucc)) :
    OracleComp (oSpec + duplexSpongeOracle StmtIn U)
      (pSpec.MessagesUpTo j.succ × CanonicalDuplexSponge U × P.PrvState j.succ) := do
  let ⟨messages, sponge, prvState⟩ ← previous
  match hd : pSpec.dir j with
  | .P_to_V => do
    let ⟨message, nextPrvState⟩ ← P.sendMessage ⟨j, hd⟩ prvState
    if absorb j then
      let sponge ← sponge.absorb ((Codec.instSerializeMessage ⟨j, hd⟩).serialize message).toList
      return (messages.concat hd message, sponge, nextPrvState)
    else return (messages.concat hd message, sponge, nextPrvState)
  | .V_to_P => do
    let receive ← P.receiveChallenge ⟨j, hd⟩ prvState
    let (challenge, sponge) ← sponge.squeeze (verifierMessageSize ⟨j, hd⟩)
    return (messages.extend hd, sponge,
      receive ((Codec.instDeserializeChallenge ⟨j, hd⟩).deserialize challenge))

/-- One round of the full walk: `Prover.processRoundDSFSWith` that absorbs a prover message
whenever a later verifier message exists. -/
def Prover.processRoundDSFS (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) (j : Fin n)
    (previous : OracleComp (oSpec + duplexSpongeOracle StmtIn U)
      (pSpec.MessagesUpTo j.castSucc × CanonicalDuplexSponge U × P.PrvState j.castSucc)) :
    OracleComp (oSpec + duplexSpongeOracle StmtIn U)
      (pSpec.MessagesUpTo j.succ × CanonicalDuplexSponge U × P.PrvState j.succ) :=
  P.processRoundDSFSWith (HasLaterVerifierMessage pSpec) j previous

/-- Run the full walk from an initialized sponge through the first `i` rounds. -/
def Prover.runToRoundDSFS (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (sponge : CanonicalDuplexSponge U) (initialPrvState : P.PrvState 0) (i : Fin (n + 1)) :
    OracleComp (oSpec + duplexSpongeOracle StmtIn U)
      (pSpec.MessagesUpTo i × CanonicalDuplexSponge U × P.PrvState i) :=
  Fin.induction (pure (default, sponge, initialPrvState)) (P.processRoundDSFS) i

/-- Run every protocol round and return all prover messages. Trailing verifier message handlers
are executed even though they add no messages to the proof. -/
def Prover.runDSFS (P : Prover oSpec StmtIn WitIn Bool Unit pSpec)
    (sponge : CanonicalDuplexSponge U) (initialPrvState : P.PrvState 0) :
    OracleComp (oSpec + duplexSpongeOracle StmtIn U) pSpec.Messages := do
  let result ← P.runToRoundDSFS sponge initialPrvState (Fin.last n)
  pure result.1.toMessages

/-! ## Salted construction

The prover initializes the sponge, samples and absorbs the salt, then runs every protocol round.
The NARG string contains the salt and prover messages; the verifier reconstructs the full
transcript.
-/

section SaltedConstruction

/-- **[CO25, Construction 4.3]** Derive the full transcript from prover messages after explicitly
absorbing a public salt `τ`. -/
def ProtocolSpec.Messages.deriveTranscriptDSFS {ι : Type} {oSpec : OracleSpec ι}
    {StmtIn : Type} {δ : Nat}
    (stmtIn : StmtIn) (salt : Vector U δ) (messages : pSpec.Messages) :
    OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U)
      (CanonicalDuplexSponge U × pSpec.FullTranscript) := do
  let sponge0 ← liftM (DuplexSponge.start stmtIn)
  let sponge ← liftM (DuplexSponge.absorb sponge0 salt.toList)
  ProtocolSpec.Messages.deriveTranscriptDSFSAux (pSpec := pSpec) (oSpec := oSpec) (U := U)
    sponge messages (Fin.last n)

namespace DuplexSpongeFS

/-- Reconstruct the payload's transcript before running the supplied verifier.
The caller determines whether its decision can abort. -/
def verifyWithDerivedTranscript {m : Type → Type} [Monad m]
    [MonadLiftT (OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U)) m]
    {α : Type} {δ : ℕ} (stmt : StmtIn)
    (payload : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
    (verify : pSpec.FullTranscript → m α) : m α := do
  let (_, transcript) ← liftM (payload.2.deriveTranscriptDSFS
    (pSpec := pSpec) (oSpec := oSpec) (U := U) stmt payload.1)
  verify transcript

end DuplexSpongeFS

/-- **[CO25, Construction 4.3]** Salted DSFS verifier with forward-only sponge access.

Lives at `oSpec + duplexSpongeForwardOracle StmtIn U`, omitting the inverse permutation slot
`p⁻¹` at the type level. This is the oracle interface of `𝒱^{h,p}` in Hyb₀, line 3 of Figure 4. -/
def Verifier.duplexSpongeFiatShamirForward (δ : Nat)
    (V : Verifier oSpec StmtIn StmtOut pSpec) :
    NonInteractiveVerifier (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
      (oSpec + duplexSpongeForwardOracle StmtIn U) StmtIn StmtOut where
  verify := fun stmtIn nargString =>
    DuplexSpongeFS.verifyWithDerivedTranscript (oSpec := oSpec) stmtIn (nargString 0)
      fun transcript => do
        let result ← (V.verify stmtIn transcript).run
        result.getM

/-- **[CO25, Construction 4.3]** Embed the forward-only verifier in the shared oracle
specification used by the prover and verifier. -/
def Verifier.duplexSpongeFiatShamir (δ : Nat)
    (V : Verifier oSpec StmtIn StmtOut pSpec) :
    NonInteractiveVerifier (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
      (oSpec + duplexSpongeOracle StmtIn U) StmtIn StmtOut :=
  (V.duplexSpongeFiatShamirForward δ).liftOracles

/-- Initialize the sponge, sample and absorb one salt, and produce the prover's NARG payload.
`runMessages` produces the prover messages from the salted sponge: the default prover passes
`Prover.runDSFS`, and the optimized prover passes `Prover.runDSFSOptimized`. A pure result
conversion packages the payload for the application or proof-reduction interface. -/
def Prover.generateDSFSPayload (P : Prover oSpec StmtIn WitIn Bool Unit pSpec) {δ : ℕ}
    (runMessages : CanonicalDuplexSponge U → P.PrvState 0 →
      OracleComp (oSpec + duplexSpongeOracle StmtIn U) pSpec.Messages)
    (sampleSalt : OracleComp oSpec (Vector U δ)) (stmt : StmtIn)
    (initialPrvState : P.PrvState 0) {α : Type}
    (finish : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ → α) :
    OracleComp (oSpec + duplexSpongeOracle StmtIn U) α := do
  let initialSponge : CanonicalDuplexSponge U ← liftM (DuplexSponge.start stmt)
  let salt ← sampleSalt
  let sponge ← initialSponge.absorb salt.toList
  let messages ← runMessages sponge initialPrvState
  pure (finish (salt, messages))

/-- **[CO25, Construction 4.3]** — Default DSFS argument prover, adapted to run every round.
The final output is an accepting claim; only the verifier decides whether the NARG string is
accepted. -/
def Prover.duplexSpongeFiatShamir (δ : ℕ)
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
      P.generateDSFSPayload P.runDSFS sampleSalt stmt initialPrvState fun payload =>
        (payload, ())
  receiveChallenge
    | ⟨0, h⟩ => nomatch h
  output := fun _lastPrvState => pure (true, ())

end SaltedConstruction

end Execution

/-! ## Application-facing construction -/

/-- Generate the salted NARG string after running every protocol round.
The shared payload routine includes trailing verifier message handlers and omits the proof-reduction
output, which is the fixed accepting claim `(true, ())` in this interface. -/
def InteractiveProver.duplexSpongeFiatShamir (δ : ℕ)
    (P : InteractiveProver oSpec StmtIn WitIn pSpec)
    (sampleSalt : OracleComp oSpec (Vector U δ)) (stmt : StmtIn) (wit : WitIn) :
    OracleComp (oSpec + duplexSpongeOracle StmtIn U)
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) :=
  P.toReductionProver.generateDSFSPayload P.toReductionProver.runDSFS sampleSalt stmt
    (P.input (stmt, wit)) id

/-- Reconstruct the salted transcript using only the permutation and instance hash. -/
def InteractiveVerifier.duplexSpongeFiatShamirForward (δ : ℕ)
    (V : InteractiveVerifier oSpec StmtIn pSpec) (stmt : StmtIn)
    (nargString : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) :
    OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U) Bool :=
  DuplexSpongeFS.verifyWithDerivedTranscript (oSpec := oSpec) stmt nargString fun transcript =>
    liftM (V.verify stmt transcript)

/-- Widen the forward-only decision algorithm to the prover's shared oracle interface. -/
def InteractiveVerifier.duplexSpongeFiatShamir (δ : ℕ)
    (V : InteractiveVerifier oSpec StmtIn pSpec) (stmt : StmtIn)
    (nargString : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) :
    OracleComp (oSpec + duplexSpongeOracle StmtIn U) Bool :=
  (V.duplexSpongeFiatShamirForward δ stmt nargString).liftComp _

/-- Compile an interactive protocol to a non-interactive argument with one public salt. -/
def InteractiveProtocol.Core.duplexSpongeFiatShamir (δ : ℕ)
    (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec)
    (sampleSalt : OracleComp oSpec (Vector U δ)) :
    NonInteractiveArgument (oSpec + duplexSpongeOracle StmtIn U)
      StmtIn WitIn (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) where
  prover := IP.prover.duplexSpongeFiatShamir δ sampleSalt
  verifier := IP.verifier.duplexSpongeFiatShamir δ

/-- The reduction compiler sends exactly the protocol-facing NARG string
and a trivial local state. -/
theorem InteractiveProver.duplexSpongeFiatShamir_sendMessage (δ : ℕ)
    (P : InteractiveProver oSpec StmtIn WitIn pSpec)
    (sampleSalt : OracleComp oSpec (Vector U δ)) (stmt : StmtIn) (wit : WitIn) :
    (P.toReductionProver.duplexSpongeFiatShamir δ sampleSalt).sendMessage
      ⟨0, rfl⟩ (stmt, P.input (stmt, wit)) =
      (fun nargString => (nargString, ())) <$>
        P.duplexSpongeFiatShamir δ sampleSalt stmt wit := by
  simp [InteractiveProver.duplexSpongeFiatShamir, Prover.duplexSpongeFiatShamir,
    Prover.generateDSFSPayload, map_bind]

/-- Wrapping the Boolean verifier in the reduction interface adds only `some`, not new queries. -/
theorem InteractiveVerifier.duplexSpongeFiatShamir_verify (δ : ℕ)
    (V : InteractiveVerifier oSpec StmtIn pSpec) (stmt : StmtIn)
    (nargString : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) :
    ((V.toReductionVerifier.duplexSpongeFiatShamir (U := U) δ).verify stmt
      (Fin.cons nargString (fun i => i.elim0))).run =
      some <$> V.duplexSpongeFiatShamir δ stmt nargString := by
  simp [Verifier.duplexSpongeFiatShamir, Verifier.liftOracles,
    Verifier.duplexSpongeFiatShamirForward, duplexSpongeFiatShamir,
    duplexSpongeFiatShamirForward, DuplexSpongeFS.verifyWithDerivedTranscript,
    toReductionVerifier, ← monadLift_liftM_OptionT,
    Option.getM]

/-- Parse before verifying with the forward-only DSFS oracle interface. -/
def InteractiveVerifier.duplexSpongeFiatShamirBytesForward (δ : ℕ)
    (V : InteractiveVerifier oSpec StmtIn pSpec)
    (serializer : Serializer (DSFSTypedNARGString pSpec U δ))
    (stmt : StmtIn) (bytes : DSFSNARGString) :
    OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U) Bool :=
  serializer.verifyBytes (V.duplexSpongeFiatShamirForward δ stmt) bytes

/-- Compile DSFS with a serialized proof using the supplied serializer. -/
def InteractiveProtocol.Core.duplexSpongeFiatShamirBytes (δ : ℕ)
    (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec)
    (serializer : Serializer (DSFSTypedNARGString pSpec U δ))
    (sampleSalt : OracleComp oSpec (Vector U δ)) :
    NonInteractiveArgument (oSpec + duplexSpongeOracle StmtIn U)
      StmtIn WitIn DSFSNARGString :=
  (IP.duplexSpongeFiatShamir δ sampleSalt).serialize serializer

/-- Lifting the forward-only byte verifier gives the verifier of the serialized argument. -/
theorem InteractiveProtocol.Core.duplexSpongeFiatShamirBytesForward_lift (δ : ℕ)
    (IP : InteractiveProtocol.Core oSpec StmtIn WitIn pSpec)
    (serializer : Serializer (DSFSTypedNARGString pSpec U δ))
    (sampleSalt : OracleComp oSpec (Vector U δ)) (stmt : StmtIn) (bytes : DSFSNARGString) :
    (IP.verifier.duplexSpongeFiatShamirBytesForward δ serializer stmt bytes).liftComp
      (oSpec + duplexSpongeOracle StmtIn U) =
        (IP.duplexSpongeFiatShamirBytes δ serializer sampleSalt).verifier stmt bytes := by
  cases h : serializer.deserialize bytes <;>
    simp [InteractiveVerifier.duplexSpongeFiatShamirBytesForward, duplexSpongeFiatShamirBytes,
      NonInteractiveArgument.serialize, Serializer.verifyBytes, duplexSpongeFiatShamir,
      InteractiveVerifier.duplexSpongeFiatShamir, h]

omit [SpongeUnit U] in
/-- Move the private-coin slot of an argument over `(unifSpec + oSpec) + duplexSpongeOracle` to
the front, giving an argument over `unifSpec + (oSpec + duplexSpongeOracle)`. -/
def DuplexSpongeFS.withLeadingPrivateCoins {Proof : Type}
    (argument : NonInteractiveArgument ((unifSpec + oSpec) + duplexSpongeOracle StmtIn U)
      StmtIn WitIn Proof) :
    NonInteractiveArgument.Randomized (oSpec + duplexSpongeOracle StmtIn U) StmtIn WitIn Proof where
  prover stmt wit := (argument.prover stmt wit).assocRight
  verifier stmt proof := (argument.verifier stmt proof).assocRight

/-- Compile an interactive protocol with a uniform private salt.
The compiled interface places private coins before the ambient and public sponge oracles. -/
def InteractiveProtocol.duplexSpongeFiatShamirUniform (saltLength : ℕ)
    (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    [SampleableType (Vector U saltLength)] :
    NonInteractiveArgument.Randomized (oSpec + duplexSpongeOracle StmtIn U)
      StmtIn WitIn (DSFSTypedNARGString pSpec U saltLength) :=
  DuplexSpongeFS.withLeadingPrivateCoins
    (IP.duplexSpongeFiatShamir saltLength (samplePrivateUniform (Vector U saltLength)))

/-- Serialize the uniform-salt DSFS argument. -/
def InteractiveProtocol.duplexSpongeFiatShamirBytesUniform (saltLength : ℕ)
    (IP : InteractiveProtocol oSpec StmtIn WitIn pSpec)
    [SampleableType (Vector U saltLength)]
    (serializer : Serializer (DSFSTypedNARGString pSpec U saltLength)) :
    NonInteractiveArgument.Randomized (oSpec + duplexSpongeOracle StmtIn U)
      StmtIn WitIn DSFSNARGString :=
  (IP.duplexSpongeFiatShamirUniform saltLength).serialize serializer
