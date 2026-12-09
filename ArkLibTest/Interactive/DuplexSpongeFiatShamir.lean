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

/-! ## Simulator

`maskedSource` masks a witness byte with a private uniform byte, sends it, and echoes the
challenge. Its honest-verifier view is a uniform first message and a uniform challenge sent
twice, so `maskedViewSimulator` samples it from the statement alone. `zkSimulator` compiles the
simulated view into a proof and a permutation program; the compiled verifier accepts the proof
when the programmed edges answer its forward queries, and rejects it without them. -/

private instance : VCVCompatible UInt8 where
private instance : VCVCompatible Unit where

private instance (c : ChallengeNode plainRoles schedule.toProtocol) :
    DecidableEq (Interaction.TwoParty.Lens.Move plainRoles (c.val.position schedule.toProtocol)) :=
  match c with
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => inferInstanceAs (DecidableEq Word)

private instance (c : ChallengeNode plainRoles schedule.toProtocol) :
    FinEnum (Vector UInt8 (codec.challengeSize c)) := vectorFinEnum UInt8 _

private def maskedSource :
    Interactive.Proof ambient schedule.toProtocol Unit (fun _ => UInt8) where
  prover _ w := do
    let r ← samplePrivateUniform UInt8
    pure ⟨#v[r + w], pure fun challenge => pure ⟨challenge, pure ()⟩⟩
  verifier := source.verifier

/-- The honest-verifier view with first message `m` and challenge `c`, echoed. -/
private def maskedView (m c : Word) : HonestVerifierView schedule.toProtocol :=
  let tr : Transcript plainRoles schedule.toProtocol := ⟨m, c, c, ⟨⟩⟩
  ⟨tr.path, toPlainView schedule.toProtocol tr⟩

private def maskedViewSimulator : HonestVerifierSimulator Unit schedule.toProtocol :=
  fun _ => do
    let m ← $ᵗ Word
    let c ← $ᵗ Word
    pure (maskedView m c)

private def ambientImpl : QueryImpl ambient ProbComp := ⟨fun _ => $ᵗ (Vector UInt8 2)⟩

private def maskedSimulator :=
  zkSimulator (StmtIn := Unit) (U := UInt8) schedule.toProtocol codec
    (ChallengeSampler.uniform codec) (uniformSalt 2) (.ofStateless ambientImpl)
    maskedViewSimulator

private def maskedCompiled := Reduction.duplexSpongeFiatShamir schedule maskedSource codec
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
    (proof : DuplexSponge.Proof UInt8 2 schedule.toProtocol) :=
  let tr : Transcript plainRoles (Protocol.narg _) := ⟨proof, ()⟩
  (simulateQ (programmedImpl edges)
    (maskedCompiled.verifier.decide () tr.path (toPlainView _ tr)).run).run #[]

run_cmd do
  let ((proof, program), trace) :=
    (simulateQ (privateImpl + publicImpl) (maskedSimulator ())).run #[]
  let edges := match program with
    | (_, some edges) => edges
    | _ => []
  unless trace.contains "hash" && !trace.contains "inverse" && !trace.contains "salt" do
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
private def emptyCodec : DuplexSponge.Codec StaticProtocol.done.toProtocol UInt8 where
  messageSize node := nomatch node.1
  challengeSize node := nomatch node.1
  encode node := nomatch node.1
  encode_injective node := nomatch node.1
  decode node := nomatch node.1
  decode_surjective node := nomatch node.1

private def emptySampler : ChallengeSampler StaticProtocol.done.toProtocol emptyCodec where
  sample node := nomatch node.1

private def emptyViewSimulator : HonestVerifierSimulator Unit StaticProtocol.done.toProtocol :=
  fun _ => pure ⟨⟨⟩, toPlainView StaticProtocol.done.toProtocol ⟨⟩⟩

run_cmd do
  let simulator := zkSimulator (StmtIn := Unit) (U := UInt8)
    StaticProtocol.done.toProtocol emptyCodec emptySampler (uniformSalt 1)
    (.ofStateless ambientImpl) emptyViewSimulator
  let ((proof, program), trace) := (simulateQ (privateImpl + publicImpl) (simulator ())).run #[]
  unless proof.1 == #v[0] && trace == #["uniform", "hash"] do
    throwError "unexpected zero-round simulator proof or queries: {trace}"
  match program with
  | (none, some []) => pure ()
  | _ => throwError "the zero-round simulator returned a nonempty program"

/-! ## First hybrid

The masked prover's compilation makes `⌈2/1⌉ + 1 + 1 + 1 = 5` permutation calls with salt length
`2`, rate `1`, and one-unit encodings. Against a chooser with three public permutation queries,
the real game and the programmed honest game are within `3/256 + 5 (2·3 + 5)/256 = 29/128`. -/

private abbrev input := Oracle.PromiseRelation.ofRel (fun (_ : Unit) (_ : UInt8) => True)

private def sizes : schedule.Sizes := (1, (1, (1, ())))

private theorem hasSizes : Codec.HasSizes schedule codec sizes :=
  ⟨rfl, fun _ => ⟨rfl, ⟨rfl, fun _ => trivial⟩⟩⟩

private theorem card_UInt8 : Fintype.card UInt8 = 256 := by
  rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8]
  rfl

private theorem firstHybrid_bound {Output : Type}
    (adv : NARG.ZKDistinguisher (ambient + duplexSpongeOracle Unit UInt8) input
      (DuplexSponge.Proof UInt8 2 schedule.toProtocol) Output)
    (hQ : adv.choose.IsQueryBoundP
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := Unit) (U := UInt8) q = true)
      3) :
    discreteTVDist
      (NARG.zkRealExp maskedCompiled (idealWorldWith (.ofStateless ambientImpl)).toStatefulOracle
        (fun _ w => w) adv)
      (FirstHybrid.programmedHonestGame schedule codec (liftM (uniformSalt 2)) maskedSource
        (fun _ w => w) adv (.ofStateless ambientImpl)) ≤ 29 / 128 := by
  have h := FirstHybridBound.zkRealExp_tv_programmedHonestGame_le_bound (δ := 2) schedule codec
    maskedSource (fun _ w => w) adv (.ofStateless ambientImpl) 3
    (rateBlocks UInt8 2 + honestBudget UInt8 schedule sizes) hQ
    fun stmt wit => HonestBudget.runProverFromStartTagged_bound schedule codec sizes hasSizes _
      stmt (maskedSource.prover stmt wit)
  have hH : rateBlocks UInt8 2 + honestBudget UInt8 schedule sizes = 5 := rfl
  have hR : SpongeSize.R UInt8 = 1 := rfl
  have hC : SpongeSize.C UInt8 = 1 := rfl
  rw [hH, hR, hC, card_UInt8] at h
  refine h.trans (le_of_eq ?_)
  norm_num

end Interactive.Tests.DuplexSpongeFiatShamir
