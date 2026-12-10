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

private def protocol : Protocol :=
  .message Word fun _ => .challenge Word (.message Word fun _ => .done)

private def codec : DuplexSponge.Codec protocol UInt8 where
  messageSize _ := 1
  challengeSize _ := 1
  encode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => v
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩ => v
    | .inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩⟩ => nomatch node
  encode_injective := fun ⟨node, h⟩ =>
    match node with
    | .inl _ => Function.injective_id
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩ => Function.injective_id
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
  let tr : Transcript (Protocol.narg _) := ⟨proof, ()⟩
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

private def trailingProtocol : Protocol := .message Word fun _ => .challenge Word .done

private def trailingCodec : DuplexSponge.Codec trailingProtocol UInt8 where
  messageSize _ := 1
  challengeSize _ := 1
  encode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => v
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  encode_injective := fun ⟨node, h⟩ =>
    match node with
    | .inl _ => Function.injective_id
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
  let tr : Transcript (Protocol.narg _) := ⟨proof, ()⟩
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

private def leadingProtocol : Protocol := .challenge Word (.message Word fun _ => .done)

private def leadingCodec : DuplexSponge.Codec leadingProtocol UInt8 where
  messageSize _ := 1
  challengeSize _ := 1
  encode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨⟨⟩, .inl _⟩ => v
    | .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩ => nomatch node
  encode_injective := fun ⟨node, h⟩ =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨⟨⟩, .inl _⟩ => Function.injective_id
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
  let tr : Transcript (Protocol.narg _) := ⟨proof, ()⟩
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

private def branchingTail : Bool → Protocol
  | false => .done
  | true => .challenge Word .done

private def branchingProtocol : Protocol := .message Bool branchingTail

private def branchWord (b : Bool) : Word := #v[if b then 13 else 12]

private theorem branchWord_injective : Function.Injective branchWord := by
  intro x y h
  cases x <;> cases y
  · rfl
  · exact False.elim ((by decide : branchWord false ≠ branchWord true) h)
  · exact False.elim ((by decide : branchWord true ≠ branchWord false) h)
  · rfl

private def branchingCodec : DuplexSponge.Codec branchingProtocol UInt8 where
  messageSize _ := 1
  challengeSize _ := 1
  encode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => branchWord v
    | .inr ⟨false, node⟩ => nomatch node
    | .inr ⟨true, .inl _⟩ => nomatch h
    | .inr ⟨true, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  encode_injective := fun ⟨node, h⟩ =>
    match node with
    | .inl _ => branchWord_injective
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
  for branch in [false, true] do
    let program := do
      let ⟨proof, finish⟩ ← branchingCompiled.prover () branch
      let result ← finish
      pure (proof, result)
    let ((proof, proverOut), proverTrace) := (simulateQ (privateImpl + publicImpl) program).run #[]
    let tr : Transcript (Protocol.narg _) := ⟨proof, ()⟩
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

end Interactive.Tests.DuplexSpongeFiatShamir
