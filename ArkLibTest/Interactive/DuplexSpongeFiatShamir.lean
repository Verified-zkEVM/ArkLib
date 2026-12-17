/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/

import ArkLib.Interactive.FiatShamir.DuplexSponge.Compiler

/-! Execute the duplex-sponge Fiat–Shamir compiler with distinct forward and inverse permutation
answers. -/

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

end WideRate

end Interactive.Tests.DuplexSpongeFiatShamir
