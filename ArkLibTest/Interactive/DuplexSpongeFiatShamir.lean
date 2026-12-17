/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/

import ArkLib.Interactive.FiatShamir.DuplexSponge.Compiler
import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.FirstHybridBound
import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.HonestBudget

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

end Interactive.Tests.DuplexSpongeFiatShamir
