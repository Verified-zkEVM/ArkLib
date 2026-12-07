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

private def schedule : StaticProtocol :=
  .message Word (.challenge Word (.message Word .done))

private def codec : DuplexSponge.Codec schedule.toProtocol UInt8 where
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

private def source : Interactive.Proof ambient schedule.toProtocol Unit (fun _ => Unit) where
  prover _ _ := pure ⟨#v[13], pure fun challenge => pure ⟨challenge, pure ()⟩⟩
  verifier.decide _ _ view :=
    let challenge : Word := view.val.2.1
    if challenge == view.val.2.2.1 then pure () else failure

private def compiled := Reduction.duplexSpongeFiatShamir schedule source codec
  2 (liftM (ambient.query ()))

private abbrev Log := Array String

private def publicImpl : QueryImpl (ambient + duplexSpongeOracle Unit UInt8) (StateM Log) where
  toFun
    | .inl _ => fun log => (#v[7, 11], log.push "salt")
    | .inr (.inl _) => fun log => (#v[0], log.push "hash")
    | .inr (.inr (.inl s)) => fun log => (s.map (· + 1), log.push "forward")
    | .inr (.inr (.inr s)) => fun log => (s.map (· - 1), log.push "inverse")

private def privateImpl : QueryImpl unifSpec (StateM Log) :=
  ⟨fun _ log => (0, log.push "uniform")⟩

private def runProver :=
  (simulateQ (privateImpl + publicImpl) (compiled.prover () ())).run #[]

private def runVerifier (proof : DuplexSponge.Proof UInt8 2 schedule.toProtocol) :=
  let tr : Transcript plainRoles (Protocol.narg _) := ⟨proof, ()⟩
  (simulateQ publicImpl (compiled.verifier.decide () tr.path (toPlainView _ tr)).run).run #[]

-- The compiler's explicit source lift keeps private and ambient queries out of all public
-- hash and permutation slots.
run_cmd do
  let sourceQueries : OracleComp (unifSpec + ambient) Unit := do
    let _ ← query (spec := unifSpec + ambient) (.inl 0)
    let _ ← query (spec := unifSpec + ambient) (.inr ())
    pure ()
  let (_, trace) := (simulateQ (privateImpl + publicImpl)
    (liftAmbient (StmtIn := Unit) (U := UInt8) sourceQueries)).run #[]
  unless trace == #["uniform", "salt"] do
    throwError "source queries reached wrong oracle slots: {trace}"

-- Rate one forces three prover calls: the second salt byte, the first message, and the squeeze.
run_cmd do
  let (out, trace) := runProver
  let proof := out.1
  unless trace == #["hash", "salt", "forward", "forward", "forward"] do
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

/-! A schedule that ends with a challenge: the prover stops after its message, without
absorbing it or squeezing the trailing challenge, while the verifier recomputes that challenge. -/

private def trailingSchedule : StaticProtocol := .message Word (.challenge Word .done)

private def trailingCodec : DuplexSponge.Codec trailingSchedule.toProtocol UInt8 where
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
    Interactive.Proof ambient trailingSchedule.toProtocol Unit (fun _ => Unit) where
  prover _ _ := pure ⟨#v[13], pure fun _ => pure ()⟩
  verifier.decide _ _ view :=
    let challenge : Word := view.val.2.1
    if challenge == #v[14] then pure () else failure

private def trailingCompiled :=
  Reduction.duplexSpongeFiatShamir trailingSchedule trailingSource trailingCodec
    2 (liftM (ambient.query ()))

private def runTrailingVerifier (proof : DuplexSponge.Proof UInt8 2 trailingSchedule.toProtocol) :=
  let tr : Transcript plainRoles (Protocol.narg _) := ⟨proof, ()⟩
  (simulateQ publicImpl
    (trailingCompiled.verifier.decide () tr.path (toPlainView _ tr)).run).run #[]

run_cmd do
  let (out, trace) :=
    (simulateQ (privateImpl + publicImpl) (trailingCompiled.prover () ())).run #[]
  let proof := out.1
  unless trace == #["hash", "salt", "forward"] do
    throwError "the prover did not stop after its last message: {trace}"
  let (accepted, verifierTrace) := runTrailingVerifier proof
  unless accepted.isSome && verifierTrace == #["hash", "forward", "forward", "forward"] do
    throwError "unexpected verifier result or queries: {verifierTrace}"
  let forged := (proof.1, ⟨#v[12], ⟨⟩, ()⟩)
  unless (runTrailingVerifier forged).1.isNone do
    throwError "the trailing challenge does not depend on the absorbed message"

/-! A schedule that starts with a challenge: the prover squeezes it right after the salt and
answers with its last message, which it does not absorb. -/

private def leadingSchedule : StaticProtocol := .challenge Word (.message Word .done)

private def leadingCodec : DuplexSponge.Codec leadingSchedule.toProtocol UInt8 where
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
    Interactive.Proof ambient leadingSchedule.toProtocol Unit (fun _ => Unit) where
  prover _ _ := pure fun challenge => pure ⟨challenge, pure ()⟩
  verifier.decide _ _ view :=
    let challenge : Word := view.val.1
    if challenge == view.val.2.1 then pure () else failure

private def leadingCompiled :=
  Reduction.duplexSpongeFiatShamir leadingSchedule leadingSource leadingCodec
    2 (liftM (ambient.query ()))

private def runLeadingVerifier (proof : DuplexSponge.Proof UInt8 2 leadingSchedule.toProtocol) :=
  let tr : Transcript plainRoles (Protocol.narg _) := ⟨proof, ()⟩
  (simulateQ publicImpl
    (leadingCompiled.verifier.decide () tr.path (toPlainView _ tr)).run).run #[]

run_cmd do
  let (out, trace) :=
    (simulateQ (privateImpl + publicImpl) (leadingCompiled.prover () ())).run #[]
  let proof := out.1
  unless trace == #["hash", "salt", "forward", "forward"] do
    throwError "unexpected prover queries: {trace}"
  let (accepted, verifierTrace) := runLeadingVerifier proof
  unless accepted.isSome && verifierTrace == #["hash", "forward", "forward"] do
    throwError "unexpected verifier result or queries: {verifierTrace}"
  let forged := (proof.1, ⟨⟨⟩, #v[0], ()⟩)
  unless (runLeadingVerifier forged).1.isNone do
    throwError "the verifier accepted a message that differs from the leading challenge"

end Interactive.Tests.DuplexSpongeFiatShamir
