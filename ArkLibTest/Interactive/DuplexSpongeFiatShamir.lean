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

/-- A two-byte salt at rate one is counted as a two-byte guess in the full-salt bound. -/
private theorem firstHybrid_fullSalt_bound {Output : Type}
    (adv : NARG.ZKDistinguisher (ambient + duplexSpongeOracle Unit UInt8) input
      (DuplexSponge.Proof UInt8 2 schedule.toProtocol) Output)
    (hQ : adv.choose.IsQueryBoundP
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := Unit) (U := UInt8) q = true)
      3) :
    discreteTVDist
      (NARG.zkRealExp maskedCompiled (idealWorldWith (.ofStateless ambientImpl)).toStatefulOracle
        (fun _ w => w) adv)
      (FirstHybrid.programmedHonestGame schedule codec (liftM (uniformSalt 2)) maskedSource
        (fun _ w => w) adv (.ofStateless ambientImpl)) ≤ 16387 / 65536 := by
  have h := FullSaltBound.zkRealExp_tv_programmedHonestGame_le_fullSalt (δ := 2) schedule codec
    maskedSource (fun _ w => w) adv (.ofStateless ambientImpl) 3
    (rateBlocks UInt8 2 + honestBudget UInt8 schedule sizes) hQ
    fun stmt wit => HonestBudget.runProverFromStartTagged_bound schedule codec sizes hasSizes _
      stmt (maskedSource.prover stmt wit)
  have hH : rateBlocks UInt8 2 + honestBudget UInt8 schedule sizes = 5 := rfl
  have hC : SpongeSize.C UInt8 = 1 := rfl
  rw [hH, hC, card_UInt8] at h
  refine h.trans (le_of_eq ?_)
  norm_num

/-! ## Adaptive zero knowledge

`maskedSource` is honest-verifier zero knowledge with error zero: its first message is the
witness plus a uniform byte. The codec decodes by the identity, so the decoder bias is zero.
With `δ = 2`, rate `1` and capacity `1`, the honest budget is `⌈2/1⌉ + 1 + 1 + 1 = 5`, and the
compiled prover is zero knowledge. -/

private instance (c : ChallengeNode plainRoles schedule.toProtocol) :
    SampleableType (challengeSpec plainRoles schedule.toProtocol c) :=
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

/-- The masked prover's view is simulated exactly. -/
private theorem maskedSource_hvzk :
    maskedSource.hvzkWith (.ofStateless ambientImpl) input (fun _ w => w)
      maskedViewSimulator (fun _ => 0) := by
  intro stmt w _
  apply le_of_eq
  rw [discreteTVDist.eq_zero_of_evalDistEq ?_, ENNReal.ofReal_zero]
  rw [HonestInteraction.honestVerifierView_ofStateless]
  simp only [schedule, StaticProtocol.toProtocol, HonestInteraction.interact, maskedSource,
    simulateQ_bind, samplePrivateUniform_run, bind_assoc, LawfulMonad.pure_bind,
    _root_.map_bind]
  let clean : ProbComp (HonestVerifierView schedule.toProtocol) := do
    let r ← $ᵗ UInt8
    let challenge ← $ᵗ Word
    pure (maskedView #v[r + w] challenge)
  let mask : UInt8 → Word := fun r => #v[r + w]
  have hshape : clean = (mask <$> ($ᵗ UInt8)) >>= (fun m => do
      let challenge ← $ᵗ Word
      pure (maskedView m challenge)) := by
    rw [bind_map_left]
  refine EvalDistEq.trans (my := clean) (EvalDistEq.refl _) ?_
  rw [hshape]
  exact EvalDistEq.bind_left
    (SampleableType.map_uniformSample_evalDistEq_of_bijective (f := mask) (mask_bijective w)) _

private theorem decode_bijective (node : ChallengeNode plainRoles schedule.toProtocol) :
    Function.Bijective (codec.decode node) :=
  match node with
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => Function.bijective_id
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, node⟩⟩, _⟩ => nomatch node

/-- The identity decoder has no bias. -/
private noncomputable def bias : Codec.PositionBias schedule codec where
  bound _ := 0
  decode_isBiased node := by
    rw [discreteTVDist.eq_zero_of_evalDistEq
      (SampleableType.map_uniformSample_evalDistEq_of_bijective
        (β := challengeSpec plainRoles schedule.toProtocol node) (decode_bijective node)).symm]
    simp

/-- The compiled masked prover is zero knowledge against a chooser with `Q` public permutation
queries, with error `min 1 (Q/256 + 5 (2Q + 5)/256)`. -/
private theorem zeroKnowledge_bound (Q : Nat) :
    NARG.zeroKnowledgeWith maskedCompiled (idealWorldWith (.ofStateless ambientImpl)) input
      (fun _ w => w)
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := Unit) (U := UInt8) q = true)
      Q maskedSimulator
      (ENNReal.ofReal (min 1 ((Q : ℝ) / 256 + ((5 * (2 * Q + 5) : ℕ) : ℝ) / 256))) := by
  have h := Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith (δ := 2) schedule codec
    (ChallengeSampler.uniform codec) maskedSource input (fun _ w => w) ambientImpl
    maskedViewSimulator 0 (by simpa using maskedSource_hvzk) bias
    (ProgrammedHonestSponge.samplesUniformPreimages_uniform codec)
    ⟨trivial, fun _ => Nat.one_pos⟩ sizes hasSizes Q
  have hH : rateBlocks UInt8 2 + honestBudget UInt8 schedule sizes = 5 := rfl
  have hb : bias.total = 0 := by simp [Codec.PositionBias.total, bias]
  have hR : SpongeSize.R UInt8 = 1 := rfl
  have hC : SpongeSize.C UInt8 = 1 := rfl
  have herr : zeroKnowledgeError UInt8 2 Q (rateBlocks UInt8 2 + honestBudget UInt8 schedule sizes)
      0 bias.total = min 1 ((Q : ℝ) / 256 + ((5 * (2 * Q + 5) : ℕ) : ℝ) / 256) := by
    rw [zeroKnowledgeError, hH, hb, hR, hC, card_UInt8]
    norm_num
  rw [herr] at h
  exact h

-- Three chooser queries cost at most `3/256 + 55/256 = 29/128`.
example :
    NARG.zeroKnowledgeWith maskedCompiled (idealWorldWith (.ofStateless ambientImpl)) input
      (fun _ w => w)
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := Unit) (U := UInt8) q = true)
      3 maskedSimulator (ENNReal.ofReal (29 / 128)) := by
  have h := zeroKnowledge_bound 3
  have herr : min 1 (((3 : ℕ) : ℝ) / 256 + ((5 * (2 * 3 + 5) : ℕ) : ℝ) / 256) = 29 / 128 := by
    norm_num
  rwa [herr] at h

end Interactive.Tests.DuplexSpongeFiatShamir
