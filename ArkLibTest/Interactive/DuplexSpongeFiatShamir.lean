/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/

import ArkLib.Interactive.FiatShamir.DuplexSponge.Compiler
import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge

/-! Execute the duplex-sponge Fiat–Shamir compiler with distinct forward and inverse permutation
answers, and run its zero-knowledge simulator on a prover that masks its witness. -/

namespace Interactive.Tests.DuplexSpongeFiatShamir

open Interactive.DuplexSponge OracleComp OracleSpec

private instance : SpongeSize UInt8 where
  N := 2
  R := 1

private abbrev Word := Vector UInt8 1

private def echoProtocol (len : Nat) : ProtocolSpec :=
  .message (Vector UInt8 len) fun _ =>
    .challenge (Vector UInt8 len) (.message (Vector UInt8 len) fun _ => .done)

private def echoCodec (len : Nat) : DuplexSponge.Codec (echoProtocol len) UInt8 where
  messageSize _ := len
  challengeSize _ := len
  encode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => v
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩ => v
    | .inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩⟩ => nomatch node
  parse := fun ⟨node, h⟩ word =>
    match node with
    | .inl _ => some word
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩ => some word
    | .inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩⟩ => nomatch node
  parse_encode := fun ⟨node, h⟩ _ =>
    match node with
    | .inl _ => rfl
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩ => rfl
    | .inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩⟩ => nomatch node
  encode_of_parse_eq_some := fun ⟨node, h⟩ _ _ hparse =>
    match node with
    | .inl _ => (Option.some.inj hparse).symm
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩ => (Option.some.inj hparse).symm
    | .inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩⟩ => nomatch node
  decode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨_, .inl _⟩ => v
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  decode_surjective := fun ⟨node, h⟩ =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨_, .inl _⟩ => Function.surjective_id
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node

private abbrev protocol := echoProtocol 1
private abbrev codec := echoCodec 1

private abbrev ambient : OracleSpec Unit := Unit →ₒ Vector UInt8 2

private def source : Interactive.Proof ambient protocol Unit Unit where
  prover _ _ := pure ⟨#v[13], pure fun challenge => pure ⟨challenge, pure ((), ())⟩⟩
  verifier.verify _ tr :=
    let challenge : Word := tr.2.1
    if challenge == tr.2.2.1 then pure () else failure

private def compiled := Reduction.duplexSpongeFiatShamir source codec
  2 (liftM (ambient.query ()))

private abbrev Log := Array String

private def publicImpl : QueryImpl (ambient + duplexSpongeOracle Unit UInt8) (StateM Log) where
  toFun
    | .inl _ => fun log => (#v[7, 11], log.push "ambient")
    | .inr (.inl _) => fun log => (#v[0], log.push "hash")
    | .inr (.inr (.inl s)) => fun log => (s.map (· + 1), log.push "forward")
    | .inr (.inr (.inr s)) => fun log => (s.map (· - 1), log.push "inverse")

private def privateImpl : QueryImpl unifSpec (StateM Log) :=
  ⟨fun _ log => (0, log.push "uniform")⟩

private def runProver :=
  (simulateQ (privateImpl + publicImpl) (compiled.prover () ())).run #[]

private def runVerifier (proof : DuplexSponge.Proof UInt8 2 protocol) :=
  let tr : Transcript (ProtocolSpec.narg _) := ⟨proof, ()⟩
  (simulateQ publicImpl (compiled.verifier.verify () tr).run).run #[]

-- The compiler's explicit source lift keeps private and ambient queries out of all public
-- hash and permutation slots.
run_cmd do
  let sourceQueries : OracleComp (unifSpec + ambient) Unit := do
    let _ ← query (spec := unifSpec + ambient) (.inl 0)
    let _ ← query (spec := unifSpec + ambient) (.inr ())
    pure ()
  let (_, trace) := (simulateQ (privateImpl + publicImpl)
    (liftAmbient (StmtIn := Unit) (U := UInt8) sourceQueries)).run #[]
  unless trace == #["uniform", "ambient"] do
    throwError "source queries reached wrong oracle slots: {trace}"

-- Rate one forces three prover calls: the second salt byte, the first message, and the squeeze.
run_cmd do
  let (out, trace) := runProver
  let proof := out.1
  unless trace == #["hash", "ambient", "forward", "forward", "forward"] do
    throwError "unexpected prover queries: {trace}"
  let response : Word := proof.2.2.2.1
  unless proof.1 == #v[7, 11] && response == #v[14] do
    throwError "unexpected salted proof or challenge response"
  let (accepted, verifierTrace) := runVerifier proof
  unless accepted.isSome && verifierTrace == #["hash", "forward", "forward", "forward"] do
    throwError "unexpected verifier result or queries: {verifierTrace}"
  let forged := (proof.1, ⟨#v[13], (), #v[12], ()⟩)
  unless (runVerifier forged).1.isNone do
    throwError "the verifier accepted the inverse-permutation response"

/-! The prover and verifier both process a trailing verifier message. -/

private def trailingProtocol : ProtocolSpec := .message Word fun _ => .challenge Word .done

private def trailingCodec : DuplexSponge.Codec trailingProtocol UInt8 where
  messageSize _ := 1
  challengeSize _ := 1
  encode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => v
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  parse := fun ⟨node, h⟩ word =>
    match node with
    | .inl _ => some word
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  parse_encode := fun ⟨node, h⟩ _ =>
    match node with
    | .inl _ => rfl
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  encode_of_parse_eq_some := fun ⟨node, h⟩ _ _ hparse =>
    match node with
    | .inl _ => (Option.some.inj hparse).symm
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  decode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨_, .inl _⟩ => v
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  decode_surjective := fun ⟨node, h⟩ =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨_, .inl _⟩ => Function.surjective_id
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node

private def trailingSource :
    Interactive.Proof ambient trailingProtocol Unit Unit where
  prover _ _ := pure ⟨#v[13], pure fun _ => pure ((), ())⟩
  verifier.verify _ tr :=
    let challenge : Word := tr.2.1
    if challenge == #v[14] then pure () else failure

private def trailingCompiled :=
  Reduction.duplexSpongeFiatShamir trailingSource trailingCodec
    2 (liftM (ambient.query ()))

private def runTrailingVerifier (proof : DuplexSponge.Proof UInt8 2 trailingProtocol) :=
  let tr : Transcript (ProtocolSpec.narg _) := ⟨proof, ()⟩
  (simulateQ publicImpl
    (trailingCompiled.verifier.verify () tr).run).run #[]

run_cmd do
  let (out, trace) :=
    (simulateQ (privateImpl + publicImpl) (trailingCompiled.prover () ())).run #[]
  let proof := out.1
  unless trace == #["hash", "ambient", "forward", "forward", "forward"] do
    throwError "unexpected trailing verifier-message queries: {trace}"
  let (accepted, verifierTrace) := runTrailingVerifier proof
  unless accepted.isSome && verifierTrace == #["hash", "forward", "forward", "forward"] do
    throwError "unexpected verifier result or queries: {verifierTrace}"
  let forged := (proof.1, ⟨#v[12], ⟨⟩, ()⟩)
  unless (runTrailingVerifier forged).1.isNone do
    throwError "the trailing challenge does not depend on the absorbed message"

/-! When the first move is a verifier message, the prover squeezes it immediately after salting. -/

private def leadingProtocol : ProtocolSpec := .challenge Word (.message Word fun _ => .done)

private def leadingCodec : DuplexSponge.Codec leadingProtocol UInt8 where
  messageSize _ := 1
  challengeSize _ := 1
  encode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨⟨⟩, .inl _⟩ => v
    | .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩ => nomatch node
  parse := fun ⟨node, h⟩ word =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨⟨⟩, .inl _⟩ => some word
    | .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩ => nomatch node
  parse_encode := fun ⟨node, h⟩ _ =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨⟨⟩, .inl _⟩ => rfl
    | .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩ => nomatch node
  encode_of_parse_eq_some := fun ⟨node, h⟩ _ _ hparse =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨⟨⟩, .inl _⟩ => (Option.some.inj hparse).symm
    | .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩ => nomatch node
  decode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => v
    | .inr ⟨⟨⟩, .inl _⟩ => nomatch h
    | .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩ => nomatch node
  decode_surjective := fun ⟨node, h⟩ =>
    match node with
    | .inl _ => Function.surjective_id
    | .inr ⟨⟨⟩, .inl _⟩ => nomatch h
    | .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩ => nomatch node

private def leadingSource :
    Interactive.Proof ambient leadingProtocol Unit Unit where
  prover _ _ := pure fun challenge => pure ⟨challenge, pure ((), ())⟩
  verifier.verify _ tr :=
    let challenge : Word := tr.1
    if challenge == tr.2.1 then pure () else failure

private def leadingCompiled :=
  Reduction.duplexSpongeFiatShamir leadingSource leadingCodec
    2 (liftM (ambient.query ()))

private def runLeadingVerifier (proof : DuplexSponge.Proof UInt8 2 leadingProtocol) :=
  let tr : Transcript (ProtocolSpec.narg _) := ⟨proof, ()⟩
  (simulateQ publicImpl
    (leadingCompiled.verifier.verify () tr).run).run #[]

run_cmd do
  let (out, trace) :=
    (simulateQ (privateImpl + publicImpl) (leadingCompiled.prover () ())).run #[]
  let proof := out.1
  unless trace == #["hash", "ambient", "forward", "forward"] do
    throwError "unexpected prover queries: {trace}"
  let (accepted, verifierTrace) := runLeadingVerifier proof
  unless accepted.isSome && verifierTrace == #["hash", "forward", "forward"] do
    throwError "unexpected verifier result or queries: {verifierTrace}"
  let forged := (proof.1, ⟨⟨⟩, #v[0], ()⟩)
  unless (runLeadingVerifier forged).1.isNone do
    throwError "the verifier accepted a message that differs from the leading challenge"

/-! The first prover message selects whether the reduction has a final verifier message. -/

private def branchingTail : Bool → ProtocolSpec
  | false => .done
  | true => .challenge Word .done

private def branchingProtocol : ProtocolSpec := .message Bool branchingTail

private def branchWord (b : Bool) : Word := #v[if b then 13 else 12]

private def parseBranchWord (word : Word) : Option Bool :=
  if word = branchWord false then some false
  else if word = branchWord true then some true
  else none

private theorem parseBranchWord_encode (b : Bool) :
    parseBranchWord (branchWord b) = some b := by
  cases b <;> decide

private theorem encode_of_parseBranchWord_eq_some {word : Word} {b : Bool}
    (h : parseBranchWord word = some b) : branchWord b = word := by
  unfold parseBranchWord at h
  split at h
  · rename_i hword
    cases Option.some.inj h
    exact hword.symm
  · split at h
    · rename_i hword
      cases Option.some.inj h
      exact hword.symm
    · contradiction

private def branchingCodec : DuplexSponge.Codec branchingProtocol UInt8 where
  messageSize _ := 1
  challengeSize _ := 1
  encode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => branchWord v
    | .inr ⟨false, node⟩ => nomatch node
    | .inr ⟨true, .inl _⟩ => nomatch h
    | .inr ⟨true, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  parse := fun ⟨node, h⟩ word =>
    match node with
    | .inl _ => parseBranchWord word
    | .inr ⟨false, node⟩ => nomatch node
    | .inr ⟨true, .inl _⟩ => nomatch h
    | .inr ⟨true, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  parse_encode := fun ⟨node, h⟩ message =>
    match node with
    | .inl _ => parseBranchWord_encode message
    | .inr ⟨false, node⟩ => nomatch node
    | .inr ⟨true, .inl _⟩ => nomatch h
    | .inr ⟨true, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  encode_of_parse_eq_some := fun ⟨node, h⟩ _ _ hparse =>
    match node with
    | .inl _ => encode_of_parseBranchWord_eq_some hparse
    | .inr ⟨false, node⟩ => nomatch node
    | .inr ⟨true, .inl _⟩ => nomatch h
    | .inr ⟨true, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  decode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨false, node⟩ => nomatch node
    | .inr ⟨true, .inl _⟩ => v
    | .inr ⟨true, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  decode_surjective := fun ⟨node, h⟩ =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨false, node⟩ => nomatch node
    | .inr ⟨true, .inl _⟩ => Function.surjective_id
    | .inr ⟨true, .inr ⟨⟨⟩, node⟩⟩ => nomatch node

private def branchingSource : Interactive.Reduction ambient branchingProtocol Unit Bool Word
    Word where
  prover _ branch := match branch with
    | false => pure ⟨false, pure (#v[0], #v[0])⟩
    | true => pure ⟨true, pure fun challenge => do
      let challengeWord : Word := challenge
      let _ ← (unifSpec + ambient).query (.inl 0)
      let ambientWord : Vector UInt8 2 ← (unifSpec + ambient).query (.inr ())
      pure (challengeWord, #v[challengeWord[0] + ambientWord[0]])⟩
  verifier.verify _ tr :=
    match tr with
    | ⟨false, _⟩ => pure #v[0]
    | ⟨true, challenge, _⟩ => pure challenge

private def branchingCompiled := Reduction.duplexSpongeFiatShamir branchingSource branchingCodec
  2 (liftM (ambient.query ()))

run_cmd do
  let root : MessageNode branchingProtocol := ⟨.inl (), rfl⟩
  let parse : Word → Option Bool := branchingCodec.parse root
  unless parse #v[12] == some false && parse #v[13] == some true && (parse #v[14]).isNone do
    throwError "the Boolean message parser did not recognize exactly the two codewords"
  for branch in [false, true] do
    let program := do
      let ⟨proof, finish⟩ ← branchingCompiled.prover () branch
      let result ← finish
      pure (proof, result)
    let ((proof, proverOut), proverTrace) := (simulateQ (privateImpl + publicImpl) program).run #[]
    let tr : Transcript (ProtocolSpec.narg _) := ⟨proof, ()⟩
    let (verified, verifierTrace) :=
      (simulateQ publicImpl (branchingCompiled.verifier.verify () tr).run).run #[]
    let word : Word := if branch then #v[14] else #v[0]
    let forwardCalls := Array.replicate (if branch then 3 else 2) "forward"
    let expectedWitness : Word := if branch then #v[21] else #v[0]
    let terminalQueries := if branch then #["uniform", "ambient"] else #[]
    let proofBranch : Bool := proof.2.1
    unless proofBranch == branch && proverOut == (word, expectedWitness) && verified == some word do
      throwError "unexpected prover output or verdict on branch {branch}"
    unless proverTrace == #["hash", "ambient"] ++ forwardCalls ++ terminalQueries &&
        verifierTrace == #["hash"] ++ forwardCalls do
      throwError "unexpected oracle queries on branch {branch}: {proverTrace}, {verifierTrace}"

/-! ## Simulator

`maskedSource` masks a witness byte with a private uniform byte, sends it, and echoes the
challenge. Its honest-verifier view is a uniform first message and a uniform challenge sent
twice, so `maskedViewSimulator` samples it from the statement alone. `zkSimulator` compiles the
simulated view into a proof and a permutation program; the compiled verifier accepts the proof
when the programmed edges answer its forward queries, and rejects it without them. -/

private instance : VCVCompatible UInt8 where
private instance : VCVCompatible Unit where

private instance (c : ChallengeNode plainRoles protocol) :
    DecidableEq (Interaction.TwoParty.Lens.Move plainRoles (c.val.position protocol)) :=
  match c with
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => inferInstanceAs (DecidableEq Word)

private instance (c : ChallengeNode plainRoles protocol) :
    FinEnum (Vector UInt8 (codec.challengeSize c)) :=
  FinEnum.ofEquiv _ (Equiv.rootVectorEquivFin (α := UInt8) (n := _))

private def maskedSource :
    Interactive.Proof ambient protocol Unit UInt8 where
  prover _ w := do
    let r ← samplePrivateUniform UInt8
    pure ⟨#v[r + w], pure fun challenge => pure ⟨challenge, pure ((), ())⟩⟩
  verifier := source.verifier

/-- The honest-verifier view with first message `m` and challenge `c`, echoed. -/
private def maskedView (m c : Word) : HonestVerifierView ambient protocol :=
  let tr : Transcript protocol := ⟨m, c, c, ⟨⟩⟩
  ⟨tr.path, ⟨tr, rfl⟩, []⟩

private def maskedViewSimulator : HonestVerifierSimulator ambient Unit protocol :=
  fun _ => do
    let m ← $ᵗ Word
    let c ← $ᵗ Word
    pure (some (maskedView m c))

private def ambientImpl : QueryImpl ambient ProbComp := ⟨fun _ => $ᵗ (Vector UInt8 2)⟩

private def maskedSimulator :=
  zkSimulator (StmtIn := Unit) (U := UInt8) protocol codec
    (ChallengeSampler.uniform codec) (uniformSalt 2) (.ofStateless ambientImpl)
    maskedViewSimulator

private def maskedCompiled := Reduction.duplexSpongeFiatShamir maskedSource codec
  2 (liftM (uniformSalt 2))

/-- `publicImpl` with the forward permutation overridden on the programmed edges. -/
private def programmedImpl (edges : List (Vector UInt8 2 × Vector UInt8 2)) :
    QueryImpl (ambient + duplexSpongeOracle Unit UInt8) (StateM Log) where
  toFun
    | .inr (.inr (.inl s)) => fun log =>
        match edges.lookup s with
        | some t => (t, log.push "programmed")
        | none => (s.map (· + 1), log.push "forward")
    | q => publicImpl q

private def runMaskedVerifier (edges : List (Vector UInt8 2 × Vector UInt8 2))
    (proof : DuplexSponge.Proof UInt8 2 protocol) :=
  let tr : Transcript (ProtocolSpec.narg _) := ⟨proof, ()⟩
  (simulateQ (programmedImpl edges)
    (maskedCompiled.verifier.verify () tr).run).run #[]

run_cmd do
  let (result, trace) :=
    (simulateQ (privateImpl + publicImpl) (maskedSimulator ())).run #[]
  let some (proof, program) := result
    | throwError "the simulator returned no proof"
  let edges := match program with
    | (_, some edges) => edges
    | _ => []
  unless trace.contains "hash" && !trace.contains "inverse" && !trace.contains "ambient" do
    throwError "unexpected simulator queries: {trace}"
  let [(input, output)] := edges
    | throwError "the simulator should program exactly the challenge squeeze: {edges.length}"
  let realization : DuplexSpongeOracleFamily Unit UInt8 :=
    (⟨fun _ => #v[0]⟩, Equiv.refl _)
  let installed := programmedRealization realization edges
  unless Id.run (installed.realizationAnswer (.inr (.inl input))) == output &&
      Id.run (installed.realizationAnswer (.inr (.inr output))) == input do
    throwError "the installed program returned inconsistent forward or inverse answers"
  let (accepted, verifierTrace) := runMaskedVerifier edges proof
  unless accepted.isSome && verifierTrace.contains "programmed" do
    throwError "the verifier rejected the simulated proof: {verifierTrace}"
  unless (runMaskedVerifier [] proof).1.isNone do
    throwError "the verifier accepted the simulated proof without the programmed edges"

/-- A zero-round simulated view has an empty path and no programmed edges. -/
private def emptyCodec : DuplexSponge.Codec ProtocolSpec.done UInt8 where
  messageSize node := nomatch node.1
  challengeSize node := nomatch node.1
  encode node := nomatch node.1
  parse node := nomatch node.1
  parse_encode node := nomatch node.1
  encode_of_parse_eq_some node := nomatch node.1
  decode node := nomatch node.1
  decode_surjective node := nomatch node.1

private def emptySampler : ChallengeSampler ProtocolSpec.done emptyCodec where
  sample node := nomatch node.1

private def emptyViewSimulator : HonestVerifierSimulator ambient Unit ProtocolSpec.done :=
  fun _ =>
    let tr : Transcript ProtocolSpec.done := ⟨⟩
    pure (some ⟨tr.path, ⟨tr, rfl⟩, []⟩)

run_cmd do
  let simulator := zkSimulator (StmtIn := Unit) (U := UInt8)
    ProtocolSpec.done emptyCodec emptySampler (uniformSalt 1)
    (.ofStateless ambientImpl) emptyViewSimulator
  let (result, trace) := (simulateQ (privateImpl + publicImpl) (simulator ())).run #[]
  let some (proof, program) := result
    | throwError "the zero-round simulator returned no proof"
  unless proof.1 == #v[0] && trace.size == 2 &&
      trace.count "uniform" == 1 && trace.count "hash" == 1 do
    throwError "unexpected zero-round simulator proof or queries: {trace}"
  match program with
  | (none, some []) => pure ()
  | _ => throwError "the zero-round simulator returned a nonempty program"

/-! The simulator programs the terminal verifier message of the branch selected by the view. -/

private def branchingSampler : ChallengeSampler branchingProtocol branchingCodec where
  sample := fun ⟨node, h⟩ value =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨false, node⟩ => nomatch node
    | .inr ⟨true, .inl _⟩ => pure ⟨value, rfl⟩
    | .inr ⟨true, .inr ⟨⟨⟩, node⟩⟩ => nomatch node

private def branchingViewSimulator : HonestVerifierSimulator ambient Unit branchingProtocol :=
  fun _ =>
    let tr : Transcript branchingProtocol := ⟨true, #v[42], ()⟩
    pure (some ⟨tr.path, ⟨tr, rfl⟩, []⟩)

run_cmd do
  let simulator := zkSimulator (StmtIn := Unit) (U := UInt8)
    branchingProtocol branchingCodec branchingSampler (uniformSalt 2)
    (.ofStateless ambientImpl) branchingViewSimulator
  let (result, _) := (simulateQ (privateImpl + publicImpl) (simulator ())).run #[]
  let some (proof, (none, some edges)) := result
    | throwError "the terminal verifier message had no permutation program"
  unless edges.length == 1 do
    throwError "expected one programmed edge for the terminal verifier message: {edges.length}"
  let proofBranch : Bool := proof.2.1
  let tr : Transcript (ProtocolSpec.narg _) := ⟨proof, ()⟩
  let (verified, trace) :=
    (simulateQ (programmedImpl edges) (branchingCompiled.verifier.verify () tr).run).run #[]
  unless proofBranch && verified == some (#v[42] : Word) && trace.contains "programmed" do
    throwError "the verifier did not reconstruct the simulated terminal message: {trace}"

/-! ## First hybrid

The masked prover's compilation makes at most five permutation calls with salt length `2`,
rate `1`, and one-unit encodings. Against a chooser with three public permutation queries,
the real and programmed honest games are within `3/256 + 5 (2·3 + 5)/256 = 29/128`. -/

private abbrev input : Set (Unit × UInt8) := Set.univ

private theorem hasBudget : Codec.HasHonestBudget protocol codec 3 := by
  refine ⟨?_, fun _ => ⟨?_, ?_, fun _ => trivial⟩⟩
  · change 1 ≤ 3
    decide
  · simp only [Codec.child, codec, echoCodec]
    change 1 ≤ 2
    decide
  · simp only [Codec.child, codec, echoCodec]
    change 1 ≤ 1
    decide

private theorem card_UInt8 : Fintype.card UInt8 = 256 := by
  rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8]
  rfl

private theorem firstHybrid_bound {Output : Type}
    (adv : NARG.ZKDistinguisher (ambient + duplexSpongeOracle Unit UInt8) input
      (DuplexSponge.Proof UInt8 2 protocol) Output)
    (hQ : adv.choose.IsQueryBoundP
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := Unit) (U := UInt8) q = true)
      3) :
    discreteTVDist
      (NARG.zkRealExp maskedCompiled (idealWorldWith (.ofStateless ambientImpl)).toStatefulOracle
        adv)
      (FirstHybrid.programmedHonestGame protocol codec (liftM (uniformSalt 2)) maskedSource
        adv (.ofStateless ambientImpl)) ≤ 29 / 128 := by
  have h := FirstHybridBound.zkRealExp_tv_programmedHonestGame_le_bound (δ := 2) protocol codec
    maskedSource adv (.ofStateless ambientImpl) 3
    (rateBlocks UInt8 2 + 3) hQ
    fun stmt wit => HonestBudget.runProverFromStartTagged_bound codec 3 hasBudget _
      stmt (maskedSource.prover stmt wit)
  have hH : rateBlocks UInt8 2 + 3 = 5 := rfl
  have hR : SpongeSize.R UInt8 = 1 := rfl
  have hC : SpongeSize.C UInt8 = 1 := rfl
  rw [hH, hR, hC, card_UInt8] at h
  refine h.trans (le_of_eq ?_)
  norm_num

/-- A two-byte salt at rate one is counted as a two-byte guess in the full-salt bound. -/
private theorem firstHybrid_fullSalt_bound {Output : Type}
    (adv : NARG.ZKDistinguisher (ambient + duplexSpongeOracle Unit UInt8) input
      (DuplexSponge.Proof UInt8 2 protocol) Output)
    (hQ : adv.choose.IsQueryBoundP
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := Unit) (U := UInt8) q = true)
      3) :
    discreteTVDist
      (NARG.zkRealExp maskedCompiled (idealWorldWith (.ofStateless ambientImpl)).toStatefulOracle
        adv)
      (FirstHybrid.programmedHonestGame protocol codec (liftM (uniformSalt 2)) maskedSource
        adv (.ofStateless ambientImpl)) ≤ 16387 / 65536 := by
  have h := FullSaltBound.zkRealExp_tv_programmedHonestGame_le_fullSalt (δ := 2) codec
    maskedSource adv (.ofStateless ambientImpl) 3
    (rateBlocks UInt8 2 + 3) hQ
    fun stmt wit => HonestBudget.runProverFromStartTagged_bound codec 3 hasBudget _
      stmt (maskedSource.prover stmt wit)
  have hH : rateBlocks UInt8 2 + 3 = 5 := rfl
  have hC : SpongeSize.C UInt8 = 1 := rfl
  rw [hH, hC, card_UInt8] at h
  refine h.trans (le_of_eq ?_)
  norm_num

/-! ## Adaptive zero knowledge

`maskedSource` is honest-verifier zero knowledge with error zero: its first message is the
witness plus a uniform byte. The codec decodes by the identity, so the decoder bias is zero.
With `δ = 2`, rate `1` and capacity `1`, the honest budget is `⌈2/1⌉ + 1 + 1 + 1 = 5`, and the
compiled prover is zero knowledge. -/

private instance (c : ChallengeNode plainRoles protocol) :
    SampleableType (challengeSpec plainRoles protocol c) :=
  match c with
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => inferInstanceAs (SampleableType Word)

private theorem samplePrivateUniform_run :
    simulateQ (QueryImpl.id' unifSpec + ambientImpl) (samplePrivateUniform UInt8) =
      $ᵗ UInt8 := by
  unfold samplePrivateUniform
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := QueryImpl.id' unifSpec), simulateQ_id']
  intro q
  change simulateQ _ (liftM ((unifSpec + ambient).query (.inl q))) = _
  rw [simulateQ_spec_query]
  rfl

private theorem mask_bijective (w : UInt8) :
    Function.Bijective (fun r : UInt8 => (#v[r + w] : Word)) := by
  refine ⟨fun a b h => ?_, fun m => ⟨m[0] - w, ?_⟩⟩
  · have hsum : a + w = b + w := by simpa using congrArg (fun v : Word => v[0]) h
    simpa using congrArg (· - w) hsum
  · exact Vector.ext fun i hi => by
      obtain rfl : i = 0 := by omega
      simp

private theorem maskedVerifier_run (stmt : Unit) (tr : Transcript protocol) :
    (maskedSource.verifier.verify stmt tr).run =
      pure (if (show Word from tr.2.1) == tr.2.2.1 then some () else none) := by
  change (if (show Word from tr.2.1) == tr.2.2.1 then pure () else failure :
    OptionT (OracleComp ambient) Unit).run = _
  split <;> rfl

private def viewWithEmptyLog (tr : Transcript protocol) : HonestVerifierView ambient protocol :=
  ⟨tr.path, ⟨tr, rfl⟩, []⟩

/-- The masked source verifier makes no oracle queries when deciding. -/
private theorem maskedSource_viewLaw (stmt : Unit) (w : UInt8) :
    maskedSource.honestVerifierView (.ofStateless ambientImpl) stmt w =ᵈ
      viewWithEmptyLog <$> HonestInteraction.interact (QueryImpl.id' unifSpec + ambientImpl)
        protocol (maskedSource.prover stmt w)
        (fun c => $ᵗ (challengeSpec plainRoles protocol c)) := by
  have h := HonestInteraction.honestTranscript_ofStateless ambientImpl maskedSource stmt w
  refine EvalDistEq.trans ?_ (h.map_congr viewWithEmptyLog)
  let : MeasurableSpace (HonestVerifierView ambient protocol) := ⊤
  apply EvalDistEq.of_evalDist_eq
  apply congrArg evalDist
  unfold Reduction.honestVerifierView
  have hrun :
      ((StatefulOracle.ofStateless ambientImpl).prod
        (.fresh (challengeSpec plainRoles protocol))).experiment (maskedSource.viewProgram stmt w) =
        simulateQ (QueryImpl.id' unifSpec + (ambientImpl + uniformSampleImpl))
          (maskedSource.viewProgram stmt w) :=
    (StatefulOracle.experiment_stateless_withImports (pure PUnit.unit) ambientImpl
      uniformSampleImpl _).trans (LawfulMonad.pure_bind _ _)
  rw [hrun, Reduction.viewProgram_eq_bind, simulateQ_bind]
  simp only [Functor.map_map, _root_.map_bind]
  refine bind_congr fun result => ?_
  rw [maskedVerifier_run]
  simp [viewWithEmptyLog]

/-- The masked prover's view is simulated exactly. -/
private theorem maskedSource_hvzk :
    maskedSource.hvzkWith (.ofStateless ambientImpl) input
      maskedViewSimulator (fun _ => 0) := by
  intro stmt w _
  apply le_of_eq
  rw [discreteTVDist.eq_zero_of_evalDistEq ?_, ENNReal.ofReal_zero]
  refine (EvalDistEq.map_congr some (maskedSource_viewLaw stmt w)).trans ?_
  simp only [protocol, maskedSource]
  let clean : ProbComp (Option (HonestVerifierView ambient protocol)) := do
    let r ← $ᵗ UInt8
    let challenge ← $ᵗ Word
    pure (some (maskedView #v[r + w] challenge))
  let mask : UInt8 → Word := fun r => #v[r + w]
  have hshape : clean = (mask <$> ($ᵗ UInt8)) >>= (fun m => do
      let challenge ← $ᵗ Word
      pure (some (maskedView m challenge))) := by
    rw [bind_map_left]
  refine EvalDistEq.trans (my := clean) (EvalDistEq.refl _) ?_
  rw [hshape]
  exact EvalDistEq.bind_left
    (SampleableType.map_uniformSample_evalDistEq_of_bijective (f := mask) (mask_bijective w)) _

private theorem decode_bijective (node : ChallengeNode plainRoles protocol) :
    Function.Bijective (codec.decode node) :=
  match node with
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => Function.bijective_id
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, node⟩⟩, _⟩ => nomatch node

/-- The identity decoder has no bias. -/
private noncomputable def bias : Codec.PathBias protocol codec where
  bound _ := 0
  allowances := [0]
  covers := fun _ => ⟨le_rfl, fun _ => trivial⟩
  decode_isBiased node := by
    rw [discreteTVDist.eq_zero_of_evalDistEq
      (SampleableType.map_uniformSample_evalDistEq_of_bijective
        (β := challengeSpec plainRoles protocol node) (decode_bijective node)).symm]
    simp

private theorem nondegenerate : NondegenerateRounds protocol codec := by
  refine ⟨?_, fun _ => Nat.one_pos⟩
  change ∀ _ : Word, ¬ False ∧ ¬ False ∧ ∀ _ : Word, ¬ False ∧ True
  simp

/-- The compiled masked prover is zero knowledge against a chooser with `Q` public permutation
queries, with error `min 1 (Q/256 + 5 (2Q + 5)/256)`. -/
private theorem zeroKnowledge_bound (Q : Nat) :
    NARG.zeroKnowledgeWith maskedCompiled (idealWorldWith (.ofStateless ambientImpl)) input
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := Unit) (U := UInt8) q = true)
      Q maskedSimulator
      (ENNReal.ofReal (min 1 ((Q : ℝ) / 256 + ((5 * (2 * Q + 5) : ℕ) : ℝ) / 256))) := by
  have h := Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith (δ := 2) protocol codec
    (ChallengeSampler.uniform codec) maskedSource input ambientImpl
    maskedViewSimulator 0 (by simpa using maskedSource_hvzk) bias
    (ProgrammedHonestSponge.samplesUniformPreimages_uniform codec)
    nondegenerate 3 hasBudget Q
  have hH : rateBlocks UInt8 2 + 3 = 5 := rfl
  have hb : bias.total = 0 := by simp [Codec.PathBias.total, bias]
  have hR : SpongeSize.R UInt8 = 1 := rfl
  have hC : SpongeSize.C UInt8 = 1 := rfl
  have herr : zeroKnowledgeError UInt8 2 Q (rateBlocks UInt8 2 + 3)
      0 bias.total = min 1 ((Q : ℝ) / 256 + ((5 * (2 * Q + 5) : ℕ) : ℝ) / 256) := by
    rw [zeroKnowledgeError, hH, hb, hR, hC, card_UInt8]
    norm_num
  rw [herr] at h
  exact h

-- Three chooser queries cost at most `3/256 + 55/256 = 29/128`.
example :
    NARG.zeroKnowledgeWith maskedCompiled (idealWorldWith (.ofStateless ambientImpl)) input
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := Unit) (U := UInt8) q = true)
      3 maskedSimulator (ENNReal.ofReal (29 / 128)) := by
  have h := zeroKnowledge_bound 3
  have herr : min 1 (((3 : ℕ) : ℝ) / 256 + ((5 * (2 * 3 + 5) : ℕ) : ℝ) / 256) = 29 / 128 := by
    norm_num
  rwa [herr] at h

/-- Instantiation of `duplexSpongeFiatShamir_zeroKnowledgeWith_fullSalt` on `maskedSource`. -/
private theorem zeroKnowledge_fullSalt_bound (Q : Nat) :
    NARG.zeroKnowledgeWith maskedCompiled (idealWorldWith (.ofStateless ambientImpl)) input
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := Unit) (U := UInt8) q = true)
      Q maskedSimulator
      (ENNReal.ofReal (fullSaltZeroKnowledgeError UInt8 2 Q 5 0 0)) := by
  have h := Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith_fullSalt (δ := 2) protocol codec
    (ChallengeSampler.uniform codec) maskedSource input ambientImpl
    maskedViewSimulator 0 (by simpa using maskedSource_hvzk) bias
    (ProgrammedHonestSponge.samplesUniformPreimages_uniform codec)
    nondegenerate 3 hasBudget Q
  have hH : rateBlocks UInt8 2 + 3 = 5 := rfl
  have hb : bias.total = 0 := by simp [Codec.PathBias.total, bias]
  rw [hH, hb] at h
  exact h

private theorem maskedSource_firstMessageBound :
    FirstMessageProbabilityBound maskedSource input ambientImpl (1 / 256) := by
  intro stmt wit _ m
  have hstep :
      ((fun z => z.1) <$> simulateQ (QueryImpl.id' unifSpec + ambientImpl)
        (maskedSource.prover stmt wit)) =
        ((fun r : UInt8 => (#v[r + wit] : Word)) <$> ($ᵗ UInt8)) := by
    unfold maskedSource
    erw [simulateQ_bind, samplePrivateUniform_run, map_bind]
  have hp1 := prEvent_map
    (simulateQ (QueryImpl.id' unifSpec + ambientImpl) (maskedSource.prover stmt wit))
    (fun z => z.1) (fun x => x = m)
  erw [← hp1, hstep]
  have hbij := SampleableType.map_uniformSample_evalDistEq_of_bijective
    (f := fun r : UInt8 => (#v[r + wit] : Word)) (mask_bijective wit)
  erw [hbij.prEvent_eq (fun x => x = m), SampleableType.prEvent_uniformSample]
  have hword : Fintype.card Word = 256 := by
    have hc : Nat.card Word = 256 := by
      rw [Nat.card_arrayVector, Nat.card_eq_fintype_card, card_UInt8, pow_one]
    simpa [Nat.card_eq_fintype_card] using hc
  simp only [hword]
  have hfin : (Finset.univ.filter fun x : Word => x = m).card = 1 := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_unique
  simp [hfin]

/-- Instantiation of `duplexSpongeFiatShamir_zeroKnowledgeWith_firstMessageBound` at empty salt. -/
private theorem zeroKnowledge_firstMessage_bound (Q : Nat) :
    NARG.zeroKnowledgeWith
      (Reduction.duplexSpongeFiatShamir maskedSource codec 0 (liftM (uniformSalt (U := UInt8) 0)))
      (idealWorldWith (StmtIn := Unit) (U := UInt8) (StatefulOracle.ofStateless ambientImpl))
      input
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := Unit) (U := UInt8) q = true)
      Q (zkSimulator protocol codec (ChallengeSampler.uniform codec) (uniformSalt 0)
        (StatefulOracle.ofStateless ambientImpl) maskedViewSimulator)
      (ENNReal.ofReal (firstMessageZeroKnowledgeError UInt8 Q 3 (1 / 256) 0 0)) := by
  let _ : ∀ c : ChallengeNode plainRoles
      (ProtocolSpec.message Word fun _ =>
        ProtocolSpec.challenge Word (ProtocolSpec.message Word fun _ => ProtocolSpec.done)),
      SampleableType (challengeSpec plainRoles
        (ProtocolSpec.message Word fun _ =>
          ProtocolSpec.challenge Word (ProtocolSpec.message Word fun _ => ProtocolSpec.done))
        c) := fun c => match c with
    | ⟨.inr ⟨_, .inl _⟩, _⟩ => inferInstanceAs (SampleableType Word)
  have h := Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith_firstMessageBound (U := UInt8)
    codec (ChallengeSampler.uniform codec) maskedSource input ambientImpl
    maskedViewSimulator 0 (by simpa only [protocol, echoProtocol, ENNReal.coe_zero] using
      maskedSource_hvzk) bias
    (ProgrammedHonestSponge.samplesUniformPreimages_uniform codec)
    nondegenerate 3 hasBudget Q (1 / 256) maskedSource_firstMessageBound
  have hb : bias.total = 0 := by simp [Codec.PathBias.total, bias]
  erw [hb] at h
  simpa only [protocol, echoProtocol] using h

section NonzeroDecoderBias

private abbrev biasedProtocol : ProtocolSpec :=
  .message Word fun _ => .challenge Bool .done

private def biasedDecode (v : Word) : Bool := decide (v[0] = 0)

private theorem biasedDecode_surjective : Function.Surjective biasedDecode
  | false => ⟨#v[1], by decide⟩
  | true => ⟨#v[0], by decide⟩

private def biasedCodec : DuplexSponge.Codec biasedProtocol UInt8 where
  messageSize
    | ⟨.inl _, _⟩ => 1
    | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨(), node⟩⟩, _⟩ => nomatch node
  challengeSize
    | ⟨.inl _, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inl _⟩, _⟩ => 1
    | ⟨.inr ⟨_, .inr ⟨(), node⟩⟩, _⟩ => nomatch node
  encode
    | ⟨.inl _, _⟩ => id
    | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨(), node⟩⟩, _⟩ => nomatch node
  parse
    | ⟨.inl _, _⟩ => some
    | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨(), node⟩⟩, _⟩ => nomatch node
  parse_encode
    | ⟨.inl _, _⟩, _ => rfl
    | ⟨.inr ⟨_, .inl _⟩, h⟩, _ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨(), node⟩⟩, _⟩, _ => nomatch node
  encode_of_parse_eq_some
    | ⟨.inl _, _⟩, _, _, h => by cases h; rfl
    | ⟨.inr ⟨_, .inl _⟩, h⟩, _, _, _ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨(), node⟩⟩, _⟩, _, _, _ => nomatch node
  decode
    | ⟨.inl _, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inl _⟩, _⟩ => biasedDecode
    | ⟨.inr ⟨_, .inr ⟨(), node⟩⟩, _⟩ => nomatch node
  decode_surjective
    | ⟨.inl _, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inl _⟩, _⟩ => biasedDecode_surjective
    | ⟨.inr ⟨_, .inr ⟨(), node⟩⟩, _⟩ => nomatch node

private instance (c : ChallengeNode plainRoles biasedProtocol) :
    DecidableEq (Interaction.TwoParty.Lens.Move plainRoles (c.val.position biasedProtocol)) :=
  match c with
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => inferInstanceAs (DecidableEq Bool)

private instance (c : ChallengeNode plainRoles biasedProtocol) :
    FinEnum (Vector UInt8 (biasedCodec.challengeSize c)) :=
  match c with
  | ⟨.inr ⟨_, .inl _⟩, _⟩ =>
      FinEnum.ofEquiv _ (Equiv.rootVectorEquivFin (α := UInt8) (n := 1))

private instance (c : ChallengeNode plainRoles biasedProtocol) :
    SampleableType (challengeSpec plainRoles biasedProtocol c) :=
  match c with
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => inferInstanceAs (SampleableType Bool)

private theorem biasedDecode_tv :
    discreteTVDist ($ᵗ Bool) (biasedDecode <$> ($ᵗ Word)) ≤ (127 / 256 : ℝ) := by
  have hle : ENNReal.ofReal (discreteTVDist ($ᵗ Bool) (biasedDecode <$> ($ᵗ Word))) ≤
      ENNReal.ofReal (127 / 256 : ℝ) := by
    rw [ofReal_discreteTVDist_eq]
    unfold measureETVDist MeasureTheory.Measure.statEDist
    refine iSup_le fun s => ?_
    let : MeasurableSpace Bool := ⊤
    have hword : Fintype.card Word = 256 := by
      have hc : Nat.card Word = 256 := by
        rw [Nat.card_arrayVector, Nat.card_eq_fintype_card, card_UInt8, pow_one]
      simpa [Nat.card_eq_fintype_card] using hc
    have hcount_t : Fintype.card {v : Word // biasedDecode v = true} = 1 := by
      have huniq : Unique {v : Word // biasedDecode v = true} :=
        { default := ⟨#v[0], by decide⟩
          uniq := fun v => by
            apply Subtype.ext
            ext i hi
            obtain rfl : i = 0 := by omega
            have hv := v.2
            simp only [biasedDecode, decide_eq_true_eq] at hv
            exact congrArg UInt8.toNat hv }
      exact Fintype.card_unique
    have hcount_f : Fintype.card {v : Word // biasedDecode v = false} = 255 := by
      have hsum := Fintype.card_subtype_compl (fun v : Word => biasedDecode v = true)
      have hnf : {v : Word // biasedDecode v = false} ≃ {v : Word // ¬ biasedDecode v = true} :=
        Equiv.subtypeEquivRight fun v => by simp only [Bool.not_eq_true]
      rw [Fintype.card_congr hnf]
      omega
    have htrue1 : 𝒟[$ᵗ Bool] {true} = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [← prEvent_eq_evalDist_singleton, SampleableType.prEvent_uniformSample]
      rw [show (Finset.univ.filter fun x : Bool => x = true).card = 1 from by decide]
      simp only [Fintype.card_bool, Nat.cast_one, Nat.cast_ofNat]
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      simp
    have hfalse1 : 𝒟[$ᵗ Bool] {false} = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [← prEvent_eq_evalDist_singleton, SampleableType.prEvent_uniformSample]
      rw [show (Finset.univ.filter fun x : Bool => x = false).card = 1 from by decide]
      simp only [Fintype.card_bool, Nat.cast_one, Nat.cast_ofNat]
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      simp
    have huniv1 : 𝒟[$ᵗ Bool] Set.univ = 1 := by
      have hu : (Set.univ : Set Bool) = {b : Bool | True} := rfl
      rw [hu, ← prEvent_eq_evalDist_of_discrete, SampleableType.prEvent_uniformSample]
      simp only [Finset.filter_true, Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat]
      exact ENNReal.div_self (by norm_num) (by norm_num)
    have htrue2 : 𝒟[biasedDecode <$> ($ᵗ Word)] {true} = ENNReal.ofReal (1 / 256 : ℝ) := by
      rw [← prEvent_eq_evalDist_singleton, prEvent_map, SampleableType.prEvent_uniformSample]
      rw [← Fintype.card_subtype (fun x : Word => biasedDecode x = true), hcount_t]
      simp only [hword, Nat.cast_one, Nat.cast_ofNat]
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      simp
    have hfalse2 :
        𝒟[biasedDecode <$> ($ᵗ Word)] {false} = ENNReal.ofReal (255 / 256 : ℝ) := by
      rw [← prEvent_eq_evalDist_singleton, prEvent_map, SampleableType.prEvent_uniformSample]
      rw [← Fintype.card_subtype (fun x : Word => biasedDecode x = false), hcount_f]
      simp only [hword, Nat.cast_ofNat]
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      simp
    have huniv2 : 𝒟[biasedDecode <$> ($ᵗ Word)] Set.univ = 1 := by
      have hu : (Set.univ : Set Bool) = {b : Bool | True} := rfl
      rw [hu, ← prEvent_eq_evalDist_of_discrete, prEvent_map]
      rw [SampleableType.prEvent_uniformSample]
      simp only [Finset.filter_true, Finset.card_univ, hword, Nat.cast_ofNat]
      exact ENNReal.div_self (by norm_num) (by norm_num)
    have hdiff1 :
        ENNReal.absDiff (ENNReal.ofReal (1 / 2 : ℝ)) (ENNReal.ofReal (1 / 256 : ℝ)) ≤
          ENNReal.ofReal (127 / 256 : ℝ) := by
      rw [ENNReal.absDiff_eq_max, max_le_iff, tsub_le_iff_right, tsub_le_iff_right]
      constructor
      · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
    have hdiff2 :
        ENNReal.absDiff (ENNReal.ofReal (1 / 2 : ℝ)) (ENNReal.ofReal (255 / 256 : ℝ)) ≤
          ENNReal.ofReal (127 / 256 : ℝ) := by
      rw [ENNReal.absDiff_eq_max, max_le_iff, tsub_le_iff_right, tsub_le_iff_right]
      constructor
      · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
    rcases em (true ∈ s.1) with ht | ht <;> rcases em (false ∈ s.1) with hf | hf
    · have huniv : s.1 = Set.univ := by ext b; cases b <;> simp [ht, hf]
      rw [huniv, huniv1, huniv2]
      simp
    · have hst : s.1 = {true} := by ext b; cases b <;> simp [ht, hf]
      rw [hst, htrue1, htrue2]
      exact hdiff1
    · have hsf : s.1 = {false} := by ext b; cases b <;> simp [ht, hf]
      rw [hsf, hfalse1, hfalse2]
      exact hdiff2
    · have hemp : s.1 = ∅ := by ext b; cases b <;> simp [ht, hf]
      simp [hemp]
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hle

private noncomputable def biasedPathBias : Codec.PathBias biasedProtocol biasedCodec where
  bound _ := 127 / 256
  allowances := [127 / 256]
  covers := fun _ => ⟨le_rfl, trivial⟩
  decode_isBiased node := by
    rcases node with ⟨node, h⟩
    cases node with
    | inl => nomatch h
    | inr x =>
      rcases x with ⟨_, node⟩
      cases node with
      | inl =>
        change discreteTVDist ($ᵗ Bool) (biasedDecode <$> ($ᵗ Word)) ≤ (127 / 256 : ℝ)
        exact biasedDecode_tv
      | inr x => exact nomatch x.2

private def biasedSource : Interactive.Proof ambient biasedProtocol Unit UInt8 where
  prover _ w := do
    let r ← samplePrivateUniform UInt8
    pure ⟨#v[r + w], pure fun _ => pure ((), ())⟩
  verifier := { verify := fun _ _ => pure () }

private def biasedViewSimulator : HonestVerifierSimulator ambient Unit biasedProtocol :=
  fun _ => do
    let m ← $ᵗ Word
    let c ← $ᵗ Bool
    let tr : Transcript biasedProtocol := ⟨m, c, ⟨⟩⟩
    pure (some ⟨tr.path, ⟨tr, rfl⟩, []⟩)

private theorem biasedNonDegenerate : NondegenerateRounds biasedProtocol biasedCodec := by
  refine ⟨?_, ?_⟩
  · change ∀ _ : Word, ¬ False ∧ ¬ False ∧ True
    simp
  · rintro ⟨node, h⟩
    cases node with
    | inl => exact Nat.one_pos
    | inr x =>
      rcases x with ⟨_, n⟩
      cases n with
      | inl => exact nomatch h
      | inr y => exact nomatch y.2

private theorem biasedBudget : Codec.HasHonestBudget biasedProtocol biasedCodec 2 := by
  refine ⟨?_, fun _ => ⟨?_, trivial⟩⟩
  · change 1 ≤ 2; decide
  · simp only [Codec.child, biasedCodec]; change 1 ≤ 1; decide

private theorem emptyVerifier_viewLaw {p : ProtocolSpec}
    [∀ c, SampleableType (challengeSpec plainRoles p c)]
    (src : Interactive.Proof ambient p Unit UInt8)
    (hverify : ∀ stmt tr, (src.verifier.verify stmt tr).run = pure (some ()))
    (stmt : Unit) (w : UInt8) :
    src.honestVerifierView (.ofStateless ambientImpl) stmt w =ᵈ
      (fun tr : Transcript p => (⟨tr.path, ⟨tr, rfl⟩, []⟩ : HonestVerifierView ambient p)) <$>
        HonestInteraction.interact (QueryImpl.id' unifSpec + ambientImpl) p (src.prover stmt w)
          (fun c => $ᵗ (challengeSpec plainRoles p c)) := by
  let : MeasurableSpace (HonestVerifierView ambient p) := ⊤
  refine EvalDistEq.trans ?_ ((HonestInteraction.honestTranscript_ofStateless ambientImpl src stmt
    w).map_congr _)
  apply EvalDistEq.of_evalDist_eq; apply congrArg evalDist
  unfold Reduction.honestVerifierView
  have hrun : ((StatefulOracle.ofStateless ambientImpl).prod
        (.fresh (challengeSpec plainRoles p))).experiment (src.viewProgram stmt w) =
      simulateQ (QueryImpl.id' unifSpec + (ambientImpl + uniformSampleImpl))
        (src.viewProgram stmt w) :=
    (StatefulOracle.experiment_stateless_withImports (pure PUnit.unit) ambientImpl
      uniformSampleImpl _).trans (LawfulMonad.pure_bind _ _)
  rw [hrun, Reduction.viewProgram_eq_bind, simulateQ_bind]
  simp only [Functor.map_map, _root_.map_bind]
  refine bind_congr fun result => ?_
  rw [hverify]; erw [simulateQ_bind, simulateQ_pure]
  simp only [List.empty_eq, simulateQ_pure, LawfulMonad.pure_bind, map_pure]

private theorem biasedSource_hvzk :
    biasedSource.hvzkWith (.ofStateless ambientImpl) input biasedViewSimulator (fun _ => 0) := by
  intro stmt w _
  apply le_of_eq
  rw [discreteTVDist.eq_zero_of_evalDistEq ?_, ENNReal.ofReal_zero]
  refine (EvalDistEq.map_congr some
    (emptyVerifier_viewLaw biasedSource (fun _ _ => rfl) stmt w)).trans ?_
  simp only [biasedProtocol, biasedSource]
  let mask : UInt8 → Word := fun r => #v[r + w]
  let cont : Word → ProbComp (Option (HonestVerifierView ambient biasedProtocol)) := fun m => do
    let c ← $ᵗ Bool; let tr : Transcript biasedProtocol := ⟨m, c, ⟨⟩⟩
    pure (some ⟨tr.path, ⟨tr, rfl⟩, []⟩)
  refine EvalDistEq.trans (my := (mask <$> ($ᵗ UInt8)) >>= cont) ?_
    (EvalDistEq.bind_left (SampleableType.map_uniformSample_evalDistEq_of_bijective
      (f := mask) (mask_bijective w)) cont)
  rw [bind_map_left]; exact EvalDistEq.refl _

private theorem zeroKnowledge_nonzeroBias_bound (Q : Nat) :
    NARG.zeroKnowledgeWith
      (Reduction.duplexSpongeFiatShamir biasedSource biasedCodec 1
        (liftM (uniformSalt (U := UInt8) 1)))
      (idealWorldWith (StmtIn := Unit) (U := UInt8) (StatefulOracle.ofStateless ambientImpl))
      input
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := Unit) (U := UInt8) q = true)
      Q (zkSimulator biasedProtocol biasedCodec (ChallengeSampler.uniform biasedCodec)
        (uniformSalt 1) (StatefulOracle.ofStateless ambientImpl) biasedViewSimulator)
      (ENNReal.ofReal (zeroKnowledgeError UInt8 1 Q 3 0 (127 / 256))) := by
  have h := Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith (δ := 1) biasedProtocol biasedCodec
    (ChallengeSampler.uniform biasedCodec) biasedSource input ambientImpl
    biasedViewSimulator 0 (by simpa using biasedSource_hvzk) biasedPathBias
    (ProgrammedHonestSponge.samplesUniformPreimages_uniform biasedCodec)
    biasedNonDegenerate 2 biasedBudget Q
  have hH : rateBlocks UInt8 1 + 2 = 3 := rfl
  have hb : biasedPathBias.total = 127 / 256 := by simp [Codec.PathBias.total, biasedPathBias]
  rw [hH, hb] at h
  exact h

/-! Two-challenge biased protocol exercising the summed decoder bias (`127/256 + 127/256 = 127/128`)
and the existential `NARG.zeroKnowledge` corollary. -/

private abbrev twoBiasedProtocol : ProtocolSpec :=
  .message Word fun _ => .challenge Bool (.message Word fun _ => .challenge Bool .done)

private def twoBiasedCodec : DuplexSponge.Codec twoBiasedProtocol UInt8 where
  messageSize _ := 1
  challengeSize _ := 1
  encode
    | ⟨.inl _, _⟩ | ⟨.inr ⟨_, .inr ⟨(), .inl _⟩⟩, _⟩ => id
    | ⟨.inr ⟨_, .inl _⟩, h⟩ | ⟨.inr ⟨_, .inr ⟨(), .inr ⟨_, .inl _⟩⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨(), .inr ⟨_, .inr ⟨(), node⟩⟩⟩⟩, _⟩ => nomatch node
  parse
    | ⟨.inl _, _⟩ | ⟨.inr ⟨_, .inr ⟨(), .inl _⟩⟩, _⟩ => some
    | ⟨.inr ⟨_, .inl _⟩, h⟩ | ⟨.inr ⟨_, .inr ⟨(), .inr ⟨_, .inl _⟩⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨(), .inr ⟨_, .inr ⟨(), node⟩⟩⟩⟩, _⟩ => nomatch node
  parse_encode
    | ⟨.inl _, _⟩, _ | ⟨.inr ⟨_, .inr ⟨(), .inl _⟩⟩, _⟩, _ => rfl
    | ⟨.inr ⟨_, .inl _⟩, h⟩, _ | ⟨.inr ⟨_, .inr ⟨(), .inr ⟨_, .inl _⟩⟩⟩, h⟩, _ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨(), .inr ⟨_, .inr ⟨(), node⟩⟩⟩⟩, _⟩, _ => nomatch node
  encode_of_parse_eq_some
    | ⟨.inl _, _⟩, _, _, h | ⟨.inr ⟨_, .inr ⟨(), .inl _⟩⟩, _⟩, _, _, h => by cases h; rfl
    | ⟨.inr ⟨_, .inl _⟩, h⟩, _, _, _ | ⟨.inr ⟨_, .inr ⟨(), .inr ⟨_, .inl _⟩⟩⟩, h⟩, _, _, _ =>
      nomatch h
    | ⟨.inr ⟨_, .inr ⟨(), .inr ⟨_, .inr ⟨(), node⟩⟩⟩⟩, _⟩, _, _, _ => nomatch node
  decode
    | ⟨.inr ⟨_, .inl _⟩, _⟩ | ⟨.inr ⟨_, .inr ⟨(), .inr ⟨_, .inl _⟩⟩⟩, _⟩ => biasedDecode
    | ⟨.inl _, h⟩ | ⟨.inr ⟨_, .inr ⟨(), .inl _⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨(), .inr ⟨_, .inr ⟨(), node⟩⟩⟩⟩, _⟩ => nomatch node
  decode_surjective
    | ⟨.inr ⟨_, .inl _⟩, _⟩ | ⟨.inr ⟨_, .inr ⟨(), .inr ⟨_, .inl _⟩⟩⟩, _⟩ => biasedDecode_surjective
    | ⟨.inl _, h⟩ | ⟨.inr ⟨_, .inr ⟨(), .inl _⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨(), .inr ⟨_, .inr ⟨(), node⟩⟩⟩⟩, _⟩ => nomatch node

private instance (c : ChallengeNode plainRoles twoBiasedProtocol) :
    DecidableEq (Interaction.TwoParty.Lens.Move plainRoles (c.val.position twoBiasedProtocol)) :=
  match c with
  | ⟨.inr ⟨_, .inl _⟩, _⟩ | ⟨.inr ⟨_, .inr ⟨(), .inr ⟨_, .inl _⟩⟩⟩, _⟩ =>
    inferInstanceAs (DecidableEq Bool)

private instance (c : ChallengeNode plainRoles twoBiasedProtocol) :
    FinEnum (Vector UInt8 (twoBiasedCodec.challengeSize c)) :=
  FinEnum.ofEquiv _ (Equiv.rootVectorEquivFin (α := UInt8) (n := 1))

private instance (c : ChallengeNode plainRoles twoBiasedProtocol) :
    SampleableType (challengeSpec plainRoles twoBiasedProtocol c) :=
  match c with
  | ⟨.inr ⟨_, .inl _⟩, _⟩ | ⟨.inr ⟨_, .inr ⟨(), .inr ⟨_, .inl _⟩⟩⟩, _⟩ =>
    inferInstanceAs (SampleableType Bool)

private noncomputable def twoBiasedPathBias :
    Codec.PathBias twoBiasedProtocol twoBiasedCodec where
  bound _ := 127 / 256
  allowances := [127 / 256, 127 / 256]
  covers := fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, trivial⟩⟩
  decode_isBiased
    | ⟨.inr ⟨_, .inl _⟩, _⟩ | ⟨.inr ⟨_, .inr ⟨(), .inr ⟨_, .inl _⟩⟩⟩, _⟩ => biasedDecode_tv
    | ⟨.inl _, h⟩ | ⟨.inr ⟨_, .inr ⟨(), .inl _⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨(), .inr ⟨_, .inr ⟨(), node⟩⟩⟩⟩, _⟩ => nomatch node

private def twoBiasedSource : Interactive.Proof ambient twoBiasedProtocol Unit UInt8 where
  prover _ w := do
    let r ← samplePrivateUniform UInt8
    pure ⟨#v[r + w], pure fun _ => pure ⟨#v[0], pure fun _ => pure ((), ())⟩⟩
  verifier := { verify := fun _ _ => pure () }

private def twoBiasedViewSimulator : HonestVerifierSimulator ambient Unit twoBiasedProtocol :=
  fun _ => do
    let m ← $ᵗ Word; let c₁ ← $ᵗ Bool; let c₂ ← $ᵗ Bool
    let tr : Transcript twoBiasedProtocol := ⟨m, c₁, #v[0], c₂, ⟨⟩⟩
    pure (some ⟨tr.path, ⟨tr, rfl⟩, []⟩)

private theorem twoBiasedNonDegenerate :
    NondegenerateRounds twoBiasedProtocol twoBiasedCodec :=
  ⟨by change ∀ _ : Word, ¬ False ∧ ¬ False ∧ ∀ _ : Word, ¬ False ∧ ¬ False ∧ True; simp,
   fun _ => Nat.one_pos⟩

private theorem twoBiasedBudget : Codec.HasHonestBudget twoBiasedProtocol twoBiasedCodec 4 := by
  refine ⟨by change 1 ≤ 4; decide, fun _ => ⟨?_, ?_, fun _ => ⟨?_, trivial⟩⟩⟩ <;>
    (simp only [Codec.child, twoBiasedCodec]; decide)

private theorem twoBiasedSource_hvzk :
    twoBiasedSource.hvzkWith (.ofStateless ambientImpl) input
      twoBiasedViewSimulator (fun _ => 0) := by
  intro stmt w _
  apply le_of_eq
  rw [discreteTVDist.eq_zero_of_evalDistEq ?_, ENNReal.ofReal_zero]
  refine (EvalDistEq.map_congr some
    (emptyVerifier_viewLaw twoBiasedSource (fun _ _ => rfl) stmt w)).trans ?_
  simp only [twoBiasedProtocol, twoBiasedSource]
  let mask : UInt8 → Word := fun r => #v[r + w]
  let cont : Word → ProbComp (Option (HonestVerifierView ambient twoBiasedProtocol)) := fun m => do
    let c₁ ← $ᵗ Bool; let c₂ ← $ᵗ Bool
    let tr : Transcript twoBiasedProtocol := ⟨m, c₁, #v[0], c₂, ⟨⟩⟩
    pure (some ⟨tr.path, ⟨tr, rfl⟩, []⟩)
  refine EvalDistEq.trans (my := (mask <$> ($ᵗ UInt8)) >>= cont) ?_
    (EvalDistEq.bind_left (SampleableType.map_uniformSample_evalDistEq_of_bijective
      (f := mask) (mask_bijective w)) cont)
  rw [bind_map_left]; exact EvalDistEq.refl _

private theorem zeroKnowledge_twoBiased_sum :
    NARG.zeroKnowledge
      (Reduction.duplexSpongeFiatShamir twoBiasedSource twoBiasedCodec 1
        (liftM (uniformSalt (U := UInt8) 1)))
      (idealWorldWith (StmtIn := Unit) (U := UInt8) (StatefulOracle.ofStateless ambientImpl))
      input
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := Unit) (U := UInt8) q = true)
      (fun Q => ENNReal.ofReal (zeroKnowledgeError UInt8 1 Q 5 0 (127 / 128))) := by
  have h := Reduction.duplexSpongeFiatShamir_zeroKnowledge (δ := 1) twoBiasedProtocol
    twoBiasedCodec (ChallengeSampler.uniform twoBiasedCodec) twoBiasedSource input ambientImpl
    twoBiasedViewSimulator 0 (by simpa using twoBiasedSource_hvzk) twoBiasedPathBias
    (ProgrammedHonestSponge.samplesUniformPreimages_uniform twoBiasedCodec)
    twoBiasedNonDegenerate 4 twoBiasedBudget
  have hH : rateBlocks UInt8 1 + 4 = 5 := rfl
  have hb : twoBiasedPathBias.total = 127 / 128 := by
    simp only [Codec.PathBias.total, twoBiasedPathBias, List.sum_cons, List.sum_nil, add_zero]
    norm_num
  rw [hH, hb] at h; exact h

/-! Exercise `Codec.PathBias.ofCloseToUniform` with a zero-L1-error identity deserializer. -/

section OfCloseToUniform

local instance (α : Type) : MeasurableSpace α := ⊤

private local instance : Deserialize Word Word where
  deserialize := id

private local instance : Deserialize.CloseToUniform Word Word where
  ε := 0
  ε_close := by
    have hmap : MeasureTheory.Measure.map (Deserialize.deserialize : Word → Word)
        (ProbabilityTheory.uniformOn (Set.univ : Set Word)) =
        ProbabilityTheory.uniformOn (Set.univ : Set Word) := MeasureTheory.Measure.map_id
    simp [hmap]

private noncomputable def biasOfCloseToUniform : Codec.PathBias protocol codec :=
  letI : ∀ node : ChallengeNode plainRoles protocol,
      Deserialize (challengeSpec plainRoles protocol node) (Vector UInt8 (codec.challengeSize node))
    | ⟨.inr ⟨_, .inl _⟩, _⟩ => inferInstanceAs (Deserialize Word Word)
  letI : ∀ node : ChallengeNode plainRoles protocol,
      Fintype (challengeSpec plainRoles protocol node)
    | ⟨.inr ⟨_, .inl _⟩, _⟩ => inferInstanceAs (Fintype Word)
  Codec.PathBias.ofCloseToUniform codec
    (fun node => match node with
      | ⟨.inr ⟨_, .inl _⟩, _⟩ => inferInstanceAs (Deserialize.CloseToUniform Word Word))
    (fun node => match node with | ⟨.inr ⟨_, .inl _⟩, _⟩ => rfl)
    [0]
    (fun _ => ⟨by change (0 : NNReal) / 2 ≤ 0; simp, fun _ => trivial⟩)

end OfCloseToUniform

end NonzeroDecoderBias

section WideRate

local instance (priority := high) : SpongeSize UInt8 where
  N := 4
  R := 3

private abbrev WideWord := Vector UInt8 4
private abbrev WideLog := Array (String × List UInt8)

private def wideSource : Interactive.Proof ambient (echoProtocol 4) Bool Unit where
  prover _ _ := pure ⟨#v[21, 22, 23, 24], pure fun challenge =>
    pure ⟨challenge, pure default⟩⟩
  verifier.verify _ tr :=
    let challenge : WideWord := tr.2.1
    guard (challenge == tr.2.2.1)

private def wideCompiled :=
  Reduction.duplexSpongeFiatShamir wideSource (echoCodec 4) 2 (pure #v[7, 11])

private def widePublicImpl :
    QueryImpl (ambient + duplexSpongeOracle Bool UInt8) (StateM WideLog) where
  toFun
    | .inl _ => fun log => (#v[0, 0], log.push ("ambient", []))
    | .inr (.inl stmt) => fun log =>
      let capacity : UInt8 := if stmt then 1 else 0
      (#v[capacity], log.push ("hash", [capacity]))
    | .inr (.inr (.inl state)) => fun log =>
      (state.set 0 (state[0] + state[3]), log.push ("forward", state.toList))
    | .inr (.inr (.inr state)) => fun log =>
      (state.set 0 (state[0] - state[3]), log.push ("inverse", state.toList))

private def widePrivateImpl : QueryImpl unifSpec (StateM WideLog) :=
  ⟨fun _ log => (0, log.push ("uniform", []))⟩

-- Both runners cross the block boundary during absorb and squeeze. The statement hash
-- changes the capacity and therefore changes the verifier message.
run_cmd do
  for stmt in [false, true] do
    let (out, proverTrace) :=
      (simulateQ (widePrivateImpl + widePublicImpl) (wideCompiled.prover stmt ())).run #[]
    let proof := out.1
    let tr : Transcript (ProtocolSpec.narg _) := ⟨proof, ()⟩
    let (accepted, verifierTrace) :=
      (simulateQ widePublicImpl (wideCompiled.verifier.verify stmt tr).run).run #[]
    let capacity : UInt8 := if stmt then 1 else 0
    let expectedTrace : WideLog := #[
      ("hash", [capacity]),
      ("forward", [7, 11, 21, capacity]),
      ("forward", [22, 23, 24, capacity]),
      ("forward", [22 + capacity, 23, 24, capacity]),
      ("forward", [22 + capacity, 23, 24, capacity])]
    let response : WideWord := proof.2.2.2.1
    unless accepted.isSome && response == #v[22 + capacity, 23, 24, 22 + capacity + capacity] do
      throwError "unexpected wide-rate response for statement {stmt}"
    unless proverTrace == expectedTrace && verifierTrace == expectedTrace do
      throwError "unexpected wide-rate oracle trace for statement {stmt}: {proverTrace}"

private def wideSampler : ChallengeSampler (echoProtocol 4) (echoCodec 4) where
  sample := fun ⟨node, h⟩ value =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨_, .inl _⟩ => pure ⟨value, rfl⟩
    | .inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩⟩ => nomatch node

private def wideSimViewSimulator : HonestVerifierSimulator ambient Unit (echoProtocol 4) :=
  fun _ =>
    let msg : WideWord := #v[21, 22, 23, 24]
    let chal : WideWord := #v[9, 10, 11, 12]
    let tr : Transcript (echoProtocol 4) := ⟨msg, chal, chal, ()⟩
    pure (some ⟨tr.path, ⟨tr, rfl⟩, []⟩)

private def wideSimSource : Interactive.Proof ambient (echoProtocol 4) Unit Unit where
  prover _ _ := pure ⟨#v[21, 22, 23, 24], pure fun challenge =>
    pure ⟨challenge, pure default⟩⟩
  verifier.verify _ tr :=
    let challenge : WideWord := tr.2.1
    guard (challenge == tr.2.2.1)

private def wideSimCompiled :=
  Reduction.duplexSpongeFiatShamir wideSimSource (echoCodec 4) 2 (pure #v[7, 11])

private def wideSimPublicImpl :
    QueryImpl (ambient + duplexSpongeOracle Unit UInt8) (StateM WideLog) where
  toFun
    | .inl _ => fun log => (#v[0, 0], log.push ("ambient", []))
    | .inr (.inl _) => fun log => (#v[1], log.push ("hash", [1]))
    | .inr (.inr (.inl state)) => fun log =>
      (state.set 0 (state[0] + state[3]), log.push ("forward", state.toList))
    | .inr (.inr (.inr state)) => fun log =>
      (state.set 0 (state[0] - state[3]), log.push ("inverse", state.toList))

private def wideProgrammedImpl (edges : List (Vector UInt8 4 × Vector UInt8 4)) :
    QueryImpl (ambient + duplexSpongeOracle Unit UInt8) (StateM WideLog) where
  toFun
    | .inl _ => fun log => (#v[0, 0], log.push ("ambient", []))
    | .inr (.inl _) => fun log => (#v[1], log.push ("hash", [1]))
    | .inr (.inr (.inl state)) => fun log =>
      match edges.find? fun edge => edge.1 == state with
      | some (_, out) => (out, log.push ("programmed", state.toList))
      | none => (state.set 0 (state[0] + state[3]), log.push ("forward", state.toList))
    | .inr (.inr (.inr state)) => fun log =>
      (state.set 0 (state[0] - state[3]), log.push ("inverse", state.toList))

-- Aligned `R = 3` simulator run: absorbs a 4-unit message across two blocks and programs a 4-unit
-- challenge across two blocks (one full block plus one padded partial block).
run_cmd do
  let simulator := zkSimulator (StmtIn := Unit) (U := UInt8)
    (echoProtocol 4) (echoCodec 4) wideSampler (pure #v[7, 11])
    (.ofStateless ambientImpl) wideSimViewSimulator
  let (result, _) := (simulateQ (widePrivateImpl + wideSimPublicImpl) (simulator ())).run #[]
  let some (proof, (none, some edges)) := result
    | throwError "aligned wide-rate simulator returned no program"
  unless edges.length == 2 do
    throwError "expected two programmed blocks for a 4-unit challenge at R = 3: {edges.length}"
  let tr : Transcript (ProtocolSpec.narg _) := ⟨proof, ()⟩
  let (accepted, trace) :=
    (simulateQ (wideProgrammedImpl edges) (wideSimCompiled.verifier.verify () tr).run).run #[]
  let (unprogrammed, _) :=
    (simulateQ wideSimPublicImpl (wideSimCompiled.verifier.verify () tr).run).run #[]
  unless accepted.isSome && trace.any (·.1 == "programmed") && unprogrammed.isNone do
    throwError "aligned wide-rate verification failed: accepted={accepted}, trace={trace}"

end WideRate

section MisalignedRateTwo

local instance (priority := high) : SpongeSize UInt8 where
  N := 3
  R := 2

private def backToBackProtocol : ProtocolSpec :=
  .challenge Word (.challenge Word .done)

private def backToBackNoMessage {α : Sort _} (node : MessageNode backToBackProtocol) : α :=
  match node with
  | ⟨.inl (), h⟩ => nomatch h
  | ⟨.inr ⟨⟨⟩, .inl ()⟩, h⟩ => nomatch h
  | ⟨.inr ⟨⟨⟩, .inr ⟨⟨⟩, node⟩⟩, _⟩ => nomatch node

private def backToBackCodec : DuplexSponge.Codec backToBackProtocol UInt8 where
  messageSize _ := 1
  challengeSize _ := 1
  encode := fun node => backToBackNoMessage node
  parse := fun node => backToBackNoMessage node
  parse_encode := fun node => backToBackNoMessage node
  encode_of_parse_eq_some := fun node => backToBackNoMessage node
  decode
    | ⟨.inl (), _⟩, word => word
    | ⟨.inr ⟨⟨⟩, .inl ()⟩, _⟩, word => word
    | ⟨.inr ⟨⟨⟩, .inr ⟨⟨⟩, node⟩⟩, _⟩, _ => nomatch node
  decode_surjective
    | ⟨.inl (), _⟩, word => ⟨word, rfl⟩
    | ⟨.inr ⟨⟨⟩, .inl ()⟩, _⟩, word => ⟨word, rfl⟩
    | ⟨.inr ⟨⟨⟩, .inr ⟨⟨⟩, node⟩⟩, _⟩, _ => nomatch node

private def backToBackSampler : ChallengeSampler backToBackProtocol backToBackCodec where
  sample := fun ⟨node, _⟩ value =>
    match node with
    | .inl () => pure ⟨value, rfl⟩
    | .inr ⟨⟨⟩, .inl ()⟩ => pure ⟨value, rfl⟩
    | .inr ⟨⟨⟩, .inr ⟨⟨⟩, node⟩⟩ => nomatch node

private def backToBackViewSimulator :
    HonestVerifierSimulator ambient Unit backToBackProtocol :=
  fun _ =>
    let tr : Transcript backToBackProtocol := ⟨#v[1], #v[4], ()⟩
    pure (some ⟨tr.path, ⟨tr, rfl⟩, []⟩)

private def rateTwoPublicImpl :
    QueryImpl (ambient + duplexSpongeOracle Unit UInt8) (StateM Log) where
  toFun
    | .inl _ => fun log => (#v[0, 0], log.push "ambient")
    | .inr (.inl _) => fun log => (#v[0], log.push "hash")
    | .inr (.inr (.inl state)) => fun log => (state, log.push "forward")
    | .inr (.inr (.inr state)) => fun log => (state, log.push "inverse")

-- At `R = 2`, two consecutive 1-unit challenges leave a buffered rate unit after the first squeeze,
-- so the second squeeze starts misaligned (`squeezePos = 1 ≠ 2`) and the simulator returns `none`.
run_cmd do
  let simulator := zkSimulator (StmtIn := Unit) (U := UInt8)
    backToBackProtocol backToBackCodec backToBackSampler (pure #v[])
    (.ofStateless ambientImpl) backToBackViewSimulator
  let (result, _) := (simulateQ (privateImpl + rateTwoPublicImpl) (simulator ())).run #[]
  unless result.isNone do
    throwError "expected misaligned back-to-back simulator to return none"

end MisalignedRateTwo

section LargeCapacityFullSalt

/-! When `C > R` and `δ > R`, the full-salt forest bound strictly improves the first-block salt
estimate. With `N = 5, R = 1, C = 4`, `δ = 2`, `Q = 3`, and `H = 5`, the first-block error is
`3/256 + 55/256⁴`, whereas the full-salt error is `3/256² + 64/256⁴`. -/

local instance (priority := high) : SpongeSize UInt8 where
  N := 5
  R := 1

private theorem largeCapHasBudget : Codec.HasHonestBudget protocol codec 3 := by
  refine ⟨by change 1 ≤ 3; decide, fun _ => ⟨?_, ?_, fun _ => trivial⟩⟩ <;>
    (simp only [Codec.child, codec, echoCodec]; decide)

private theorem fullSalt_strictly_better_when_capacity_exceeds_rate :
    fullSaltZeroKnowledgeError UInt8 2 3 5 0 0 < zeroKnowledgeError UInt8 2 3 5 0 0 := by
  have hR : SpongeSize.R UInt8 = 1 := rfl
  have hC : SpongeSize.C UInt8 = 4 := rfl
  unfold fullSaltZeroKnowledgeError zeroKnowledgeError
  rw [hR, hC, card_UInt8]; norm_num

private theorem zeroKnowledge_largeCapacity_fullSalt :
    NARG.zeroKnowledge
      (Reduction.duplexSpongeFiatShamir maskedSource codec 2 (liftM (uniformSalt (U := UInt8) 2)))
      (idealWorldWith (StmtIn := Unit) (U := UInt8) (StatefulOracle.ofStateless ambientImpl))
      input
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := Unit) (U := UInt8) q = true)
      (fun Q => ENNReal.ofReal (fullSaltZeroKnowledgeError UInt8 2 Q 5 0 0)) := by
  have h := Reduction.duplexSpongeFiatShamir_zeroKnowledge_fullSalt (δ := 2) protocol codec
    (ChallengeSampler.uniform codec) maskedSource input ambientImpl
    maskedViewSimulator 0 (by simpa using maskedSource_hvzk) bias
    (ProgrammedHonestSponge.samplesUniformPreimages_uniform codec)
    nondegenerate 3 largeCapHasBudget
  have hH : rateBlocks UInt8 2 + 3 = 5 := rfl
  have hb : bias.total = 0 := by simp [Codec.PathBias.total, bias]
  rw [hH, hb] at h; exact h

private theorem zeroKnowledge_chooserOnly_example {Output : Type}
    (adv : NARG.ZKDistinguisher (ambient + duplexSpongeOracle Unit UInt8) input
      (DuplexSponge.Proof UInt8 2 protocol) Output)
    (hchoose : adv.choose.IsQueryBoundP
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := Unit) (U := UInt8) q = true)
      3) :
    discreteTVDist
      (NARG.zkRealExp
        (Reduction.duplexSpongeFiatShamir maskedSource codec 2
          (liftM (uniformSalt (U := UInt8) 2)))
        (idealWorldWith (StmtIn := Unit) (U := UInt8)
          (StatefulOracle.ofStateless ambientImpl)).toStatefulOracle adv)
      (NARG.zkSimExp
        (idealWorldWith (StmtIn := Unit) (U := UInt8) (StatefulOracle.ofStateless ambientImpl))
        (zkSimulator protocol codec (ChallengeSampler.uniform codec) (uniformSalt 2)
          (StatefulOracle.ofStateless ambientImpl) maskedViewSimulator) adv) ≤
      zeroKnowledgeError UInt8 2 3 5 0 0 := by
  have h := Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith_of_chooserBound (δ := 2) protocol
    codec (ChallengeSampler.uniform codec) maskedSource input ambientImpl
    maskedViewSimulator 0 (by simpa using maskedSource_hvzk) bias
    (ProgrammedHonestSponge.samplesUniformPreimages_uniform codec)
    nondegenerate 3 largeCapHasBudget 3 adv hchoose
  have hH : rateBlocks UInt8 2 + 3 = 5 := rfl
  have hb : bias.total = 0 := by simp [Codec.PathBias.total, bias]
  rw [hH, hb] at h; exact h

end LargeCapacityFullSalt

end Interactive.Tests.DuplexSpongeFiatShamir
