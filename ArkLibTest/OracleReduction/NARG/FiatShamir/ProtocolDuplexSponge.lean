/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/

import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Construction
import ArkLib.OracleReduction.NARG.FiatShamir.Canonical.Construction
import VCVio.OracleComp.EvalDist.DiscreteTVDistBind
import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness
import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Optimized

/-!
# Protocol-facing duplex-sponge execution regressions

A salt of seven and a permutation that increments each byte give verifier message eight.
The inverse decrements bytes, so the expected NARG string also checks forward-query routing.
The last section discharges every hypothesis of the DSFS completeness-error bound for this
protocol, with an identity decoder of bias zero, and evaluates the bound to `9 / 65536`.
A variant whose verifier accepts on a fair private coin has source error `1 / 2` and is not
perfectly complete. The default and optimized DSFS bounds then evaluate to `1 / 2 + 9 / 65536`.
Two small schedules check that `NondegenerateRounds` rejects adjacent verifier messages and an
empty prover message just before a verifier message.
-/

open OracleComp OracleSpec ProtocolSpec

namespace ProtocolDuplexSpongeRegression

local instance : SampleableType UInt8 :=
  SampleableType.ofEquiv
    (⟨UInt8.ofFin, UInt8.toFin, by intro i; simp, by intro u; simp⟩ : Fin 256 ≃ UInt8)

instance : SpongeSize UInt8 where
  N := 4
  R := 2

abbrev spec : ProtocolSpec 2 :=
  ⟨fun i => if i.val = 0 then .V_to_P else .P_to_V, fun _ => Vector UInt8 1⟩

section

local instance (i : spec.MessageIdx) : Serialize (spec.Message i) (Vector UInt8 1) where
  serialize := id

local instance (i : spec.MessageIdx) : Serialize.IsInjective (spec.Message i) (Vector UInt8 1) where
  serialize_inj := Function.injective_id

local instance (i : spec.ChallengeIdx) : Deserialize (spec.Challenge i) (Vector UInt8 1) where
  deserialize := id

instance : Codec spec UInt8 :=
  Codec.mk' spec UInt8 (fun _ => 1) (fun _ => 1) (fun _ => Function.surjective_id)

end

abbrev ambient : OracleSpec Unit := Unit →ₒ Vector UInt8 1

/-- A valid witness echoes the verifier message; an invalid witness sends zero. -/
def protocol : InteractiveProtocol.Core ambient Unit Bool spec where
  prover :=
    { PrvState := fun _ => Bool × Vector UInt8 1
      input := fun (_, invalid) => (invalid, #v[0])
      sendMessage := fun _ state => pure (state.2, state)
      receiveChallenge := fun _ state =>
        pure (fun message => (state.1, if state.1 then #v[0] else message)) }
  verifier := ⟨fun _ transcript => pure (transcript 0 == transcript 1)⟩

/-- The wire format is exactly two bytes: salt followed by the only prover message. -/
def payloadEquiv : DSFSTypedNARGString spec UInt8 1 ≃ Vector UInt8 2 where
  toFun p := #v[p.1[0], (p.2 ⟨1, rfl⟩)[0]]
  invFun v := (#v[v[0]], fun _ => #v[v[1]])
  left_inv p := by
    apply Prod.ext
    · ext i h
      have : i = 0 := by omega
      subst i
      rfl
    · funext i
      have hi : i = ⟨1, rfl⟩ := by
        apply Subtype.ext
        rcases i with ⟨i, hi⟩
        fin_cases i
        · cases hi
        · rfl
      subst i
      ext j h
      have : j = 0 := by omega
      subst j
      rfl
  right_inv v := by
    ext i h
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> rfl

def serializer := (Serializer.vector 2).ofEquiv payloadEquiv

/-- Basic FS uses exactly the same canonical byte format as DSFS. -/
def basicArgument := protocol.compileFiatShamirBytes (U := UInt8) 1 serializer
  (query (spec := ambient) ())

def basicImpl : QueryImpl (ambient + canonicalFSOracle Unit spec UInt8 1) Id where
  toFun
  | .inl _ => pure #v[7]
  | .inr _ => pure #v[8]

-- The public basic-FS generator returns bytes; verification parses before any oracle query.
run_cmd do
  let bytes := Id.run (simulateQ basicImpl (basicArgument.prover () false))
  unless bytes == ByteArray.mk #[7, 8] do
    throwError "Basic FS returned the wrong byte encoding"
  unless Id.run (simulateQ basicImpl (basicArgument.verifier () bytes)) do
    throwError "Basic FS rejected its honest serialized NARG string"
  if Id.run (simulateQ basicImpl (basicArgument.verifier () (ByteArray.mk #[7, 0]))) then
    throwError "Basic FS accepted a forged response"
  for malformed in [ByteArray.empty, ByteArray.mk #[7], ByteArray.mk #[7, 8, 0]] do
    let counter : QueryImpl (ambient + canonicalFSOracle Unit spec UInt8 1)
        (StateT Nat Id) := ⟨fun q count => pure (Id.run (basicImpl q), count + 1)⟩
    let result := Id.run ((simulateQ counter (basicArgument.verifier () malformed)).run 0)
    unless result == (false, 0) do
      throwError "Malformed basic-FS bytes must reject before querying any oracle"

def argument := protocol.duplexSpongeFiatShamirBytes 1 serializer (ambient.query ())

/-- The two permutation directions deliberately differ and are mutual inverses. -/
def oracleImpl : QueryImpl (ambient + duplexSpongeOracle Unit UInt8) Id where
  toFun
    | .inl _ => pure #v[7]
    | .inr (.inl _) => pure (Vector.replicate (SpongeSize.C UInt8) 0)
    | .inr (.inr (.inl state)) => pure (state.map (· + 1))
    | .inr (.inr (.inr state)) => pure (state.map (· - 1))

def run {α : Type} (comp : OracleComp
    (ambient + duplexSpongeOracle Unit UInt8) α) : α :=
  Id.run (simulateQ oracleImpl comp)

-- The NARG string contains the public salt and verifier-message-dependent prover message only.
run_cmd do
  let actual := run (argument.prover () false)
  unless actual == ByteArray.mk #[7, 8] do
    throwError "DSFS must retain the salt and use the forward permutation for its response"
  unless run (argument.run () false) do
    throwError "DSFS rejected the honest response"
  if run (argument.run () true) then
    throwError "DSFS accepted the invalid witness"
  if run (argument.verifier () (ByteArray.mk #[7, 0])) then
    throwError "DSFS accepted the forged NARG string"

section UniformSalt

open scoped QueryImpl

-- Route salt, prover coins, and verifier coins to the leading slot.
run_cmd do
  let IP : InteractiveProtocol ambient Unit Bool spec := protocol
  let randomized : InteractiveProtocol ambient Unit Bool spec :=
    { IP with
      prover.sendMessage := fun i state => do
        let coin ← samplePrivateUniform (Fin 3)
        let (message, nextState) ← IP.prover.sendMessage i state
        return (if coin == 2 then message else #v[0], nextState)
      verifier.verify := fun stmt transcript => do
        let coin ← samplePrivateUniform (Fin 2)
        return coin == 1 && (← IP.verifier.verify stmt transcript) }
  let coins : QueryImpl unifSpec Id := ⟨fun q =>
    if hq : q = 255 then
      pure ⟨7, by change 7 < q + 1; rw [hq]; decide⟩
    else pure (if q = 1 ∨ q = 2 then ⟨q, Nat.lt_succ_self q⟩ else ⟨0, Nat.zero_lt_succ _⟩)⟩
  let canonical := randomized.compileFiatShamirBytesUniform 1 serializer
  let dsfs := randomized.duplexSpongeFiatShamirBytesUniform 1 serializer
  let canonicalBytes := Id.run (simulateQ (coins + basicImpl) (canonical.prover () false))
  let dsfsBytes := Id.run (simulateQ (coins + oracleImpl) (dsfs.prover () false))
  unless canonicalBytes == ByteArray.mk #[7, 8] && dsfsBytes == ByteArray.mk #[7, 8] do
    throwError "Both provers must draw salt and private coins from the leading slot"
  unless Id.run (simulateQ (coins + basicImpl) (canonical.verifier () canonicalBytes)) &&
      Id.run (simulateQ (coins + oracleImpl) (dsfs.verifier () dsfsBytes)) do
    throwError "The uniform compilers must route both public queries and private verifier coins"
  let proverZero : QueryImpl unifSpec Id := ⟨fun q =>
    if q = 2 then pure ⟨0, Nat.zero_lt_succ _⟩ else coins q⟩
  unless Id.run (simulateQ (proverZero + basicImpl) (canonical.prover () false)) ==
        ByteArray.mk #[7, 0] &&
      Id.run (simulateQ (proverZero + oracleImpl) (dsfs.prover () false)) ==
        ByteArray.mk #[7, 0] do
    throwError "Both provers must observe their private coin without changing the salt"
  let zeroCoins : QueryImpl unifSpec Id := ⟨fun _ => pure ⟨0, Nat.zero_lt_succ _⟩⟩
  let canonicalZero := Id.run (simulateQ (zeroCoins + basicImpl) (canonical.prover () false))
  let dsfsZero := Id.run (simulateQ (zeroCoins + oracleImpl) (dsfs.prover () false))
  unless canonicalZero == ByteArray.mk #[0, 0] && dsfsZero == ByteArray.mk #[0, 0] do
    throwError "Both provers must observe the salt draw"
  if Id.run (simulateQ (zeroCoins + basicImpl) (canonical.verifier () canonicalBytes)) ||
      Id.run (simulateQ (zeroCoins + oracleImpl) (dsfs.verifier () dsfsBytes)) then
    throwError "Both verifiers must observe the private coin answer"

/-- The honest witness echoes every verifier message, so the compiled verifier accepts for every
fixed sponge realization. -/
example (impl : QueryImpl ambient (StateT Bool ProbComp))
    (f : QueryImpl (duplexSpongeOracle Unit UInt8) Id) :
    (protocol.duplexSpongeFiatShamir 1 (pure #v[7])).completeness (pure false)
      (DuplexSpongeFS.ScheduledExecution.interp impl f) {p | p.2 = false} 0 := by
  apply DuplexSpongeFS.payload_perfectCompleteness_fixed protocol (pure false) impl f #v[7] _
  rintro ⟨⟩ wit (rfl : wit = false)
  have hRun : protocol.run () false = (do
      let _ ← spec.getChallenge ⟨0, rfl⟩
      pure true) := by
    change (do
      let c ← liftM (spec.getChallenge ⟨0, rfl⟩)
      pure (c == c) : OracleComp (ambient + [spec.Challenge]ₒ'challengeOracleInterface) Bool) = _
    simp
  simp [hRun, StateT.run'_eq]

end UniformSalt

section QuantitativeCompleteness

open scoped QueryImpl NNReal

local instance : VCVCompatible Unit where

local instance : VCVCompatible UInt8 where

/-- Finite message types carry the discrete measurable space, as in `DecoderBias.lean`. -/
local instance (α : Type) : MeasurableSpace α := ⊤

/-- The codec's identity decoder maps a uniform word to a uniform verifier message. -/
noncomputable instance closeToUniform (i : spec.ChallengeIdx) :
    @Deserialize.CloseToUniform (spec.Challenge i) (Vector UInt8 (verifierMessageSize i))
      _ _ _ _ _ _ _ _ (Codec.instDeserializeChallenge i) :=
  @Deserialize.CloseToUniform.mk _ _ _ _ _ _ _ _ _ _ (Codec.instDeserializeChallenge i) 0 (by
    change (∑ x : Vector UInt8 1, |((ProbabilityTheory.uniformOn Set.univ :
        MeasureTheory.Measure (Vector UInt8 1)) {x}).toReal -
      (((ProbabilityTheory.uniformOn Set.univ :
        MeasureTheory.Measure (Vector UInt8 1)).map id) {x}).toReal|) ≤ ((0 : NNReal) : ℝ)
    simp)

/-- The identity decoder has zero bias in every round. -/
noncomputable def bias : Codec.DecoderBias (inferInstance : Codec spec UInt8) :=
  Codec.DecoderBias.ofCloseToUniform

theorem bias_bound (i : spec.ChallengeIdx) : bias.bound i = 0 := zero_div 2

/-- The prover message is one byte, and the schedule has only one verifier message. -/
theorem nondegenerate : DuplexSpongeFS.NondegenerateRounds spec where
  proverMessagePos _ := Nat.one_pos
  noAdjacentVerifierMessages := by decide

/-- Two verifier messages in a row. -/
abbrev adjacentChallenges : ProtocolSpec 2 := ⟨fun _ => .V_to_P, fun _ => Unit⟩

instance : HasProverMessageSize adjacentChallenges := ⟨fun _ => 1⟩

/-- `NondegenerateRounds` rejects two adjacent verifier messages. -/
theorem adjacentChallenges_not_nondegenerate :
    ¬ DuplexSpongeFS.NondegenerateRounds adjacentChallenges :=
  fun h => h.noAdjacentVerifierMessages 1 0 rfl rfl rfl

/-- An empty prover message followed by a verifier message. -/
abbrev emptyMessageThenChallenge : ProtocolSpec 2 :=
  ⟨fun i => if i.val = 0 then .P_to_V else .V_to_P, fun _ => Unit⟩

instance : HasProverMessageSize emptyMessageThenChallenge := ⟨fun _ => 0⟩

/-- `NondegenerateRounds` rejects an empty prover message just before a verifier message. -/
theorem emptyMessageThenChallenge_not_nondegenerate :
    ¬ DuplexSpongeFS.NondegenerateRounds emptyMessageThenChallenge :=
  fun h => Nat.lt_irrefl 0 (h.proverMessagePos ⟨0, rfl⟩)

/-- One salt block and one block per message give `L = 3`; the capacity is two bytes. -/
theorem spongeLoss_eq :
    DuplexSpongeFS.CompletenessError.spongeLoss (pSpec := spec) (U := UInt8) 1 = 9 / 65536 := by
  have hL : DuplexSpongeFS.CompletenessError.blockBudget (pSpec := spec) (U := UInt8) 1 = 3 := by
    decide
  have hU : Fintype.card UInt8 = 256 := FinEnum.card_eq_fintypeCard.symm.trans FinEnum.card_UInt8
  rw [DuplexSpongeFS.CompletenessError.spongeLoss, hL, hU]
  change min (1 : NNReal) ((3 : ℕ) ^ 2 / 256 ^ 2) = 9 / 65536
  rw [min_eq_right (by rw [div_le_one (by positivity)]; norm_num)]
  norm_num

/-- The honest protocol is perfectly complete for every ambient oracle handler. -/
theorem protocol_completeness (impl : QueryImpl ambient (StateT Bool ProbComp)) :
    (protocol : InteractiveProtocol ambient Unit Bool spec).completeness (pure false) impl
      {p | p.2 = false} 0 := by
  rintro ⟨⟩ wit (rfl : wit = false)
  have hRun : (protocol : InteractiveProtocol ambient Unit Bool spec).run () false = (do
      let _ ← spec.getChallenge ⟨0, rfl⟩
      pure true) := by
    change (do
      let c ← liftM (spec.getChallenge ⟨0, rfl⟩)
      pure (c == c) : OracleComp ((unifSpec + ambient) + [spec.Challenge]ₒ'challengeOracleInterface)
        Bool) = _
    simp
  simp [hRun, StateT.run'_eq]

/-- The DSFS argument using a payload fails with probability at most `9 / 65536`. -/
example (impl : QueryImpl ambient (StateT Bool ProbComp)) :
    ((protocol : InteractiveProtocol ambient Unit Bool spec).duplexSpongeFiatShamirUniform
      (U := UInt8) 1).completeness (DuplexSpongeOracleFamily.sampleWithState (pure false))
      (DuplexSpongeOracleFamily.withStatefulOracle impl) {p | p.2 = false} (9 / 65536) := by
  have h := DuplexSpongeFS.duplex_sponge_fiat_shamir_payload_completeness _ (pure false) impl bias
    1 nondegenerate
    (protocol_completeness impl)
  simpa only [spongeLoss_eq, bias_bound, Finset.sum_const_zero, add_zero, zero_add] using h

/-- The same protocol, except that the verifier accepts on a fair private coin. -/
def coinProtocol : InteractiveProtocol ambient Unit Bool spec :=
  { (protocol : InteractiveProtocol ambient Unit Bool spec) with
    verifier := ⟨fun _ _ => return (← samplePrivateUniform (Fin 2)) == 0⟩ }

/-- An ambient handler that answers every query with zero. -/
def zeroImpl : QueryImpl ambient (StateT Bool ProbComp) := ⟨fun _ => pure #v[0]⟩

theorem coinProtocol_run : coinProtocol.run () false = (do
    let _ ← spec.getChallenge ⟨0, rfl⟩
    liftM (do return (← samplePrivateUniform (Fin 2)) == 0 :
      OracleComp (unifSpec + ambient) Bool)) := by
  simp [coinProtocol, InteractiveProtocol.Core.run, Prover.runToRound, Prover.processRound,
    InteractiveProver.toReductionProver, InteractiveProtocol.Core.withPrivateCoins,
    ProverRound.mapOracles, protocol, spec]

/-- The coin verifier accepts the honest run with probability `1 / 2`. -/
theorem coinProtocol_completeness :
    coinProtocol.completeness (pure false) zeroImpl {p | p.2 = false} (1 / 2) := by
  rintro ⟨⟩ wit (rfl : wit = false)
  rw [coinProtocol_run]
  simp only [simulateQ_bind, QueryImpl.simulateQ_addLift_liftM_left,
    QueryImpl.simulateQ_addLift_liftM_right, simulateQ_map, simulateQ_samplePrivateUniform,
    StateT.run'_eq, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_pure_comp,
    bind_map_left, map_bind, pure_bind, Functor.map_map]
  simp only [prEvent_norm, OracleComp.prEvent_bind_const]
  rw [StateT.run_map, StateT.run_monadLift]
  simp only [monadLift_self, prEvent_norm, beq_iff_eq]
  rw [SampleableType.prEvent_uniformSample_eq_singleton]
  norm_num

/-- The coin verifier is not perfectly complete, so the clients below need a nonzero source
error. -/
theorem coinProtocol_not_perfect :
    ¬ coinProtocol.completeness (pure false) zeroImpl {p | p.2 = false} 0 := by
  intro h
  have hp := h () false rfl
  rw [coinProtocol_run] at hp
  simp only [simulateQ_bind, QueryImpl.simulateQ_addLift_liftM_left,
    QueryImpl.simulateQ_addLift_liftM_right, simulateQ_map, simulateQ_samplePrivateUniform,
    StateT.run'_eq, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_pure_comp,
    bind_map_left, map_bind, pure_bind, Functor.map_map] at hp
  simp only [prEvent_norm, OracleComp.prEvent_bind_const] at hp
  rw [StateT.run_map, StateT.run_monadLift] at hp
  simp only [monadLift_self, prEvent_norm, beq_iff_eq] at hp
  rw [SampleableType.prEvent_uniformSample_eq_singleton] at hp
  norm_num at hp

/-- The serialized default DSFS argument of the coin protocol fails with probability at most
`1 / 2 + 9 / 65536`. -/
example : (coinProtocol.duplexSpongeFiatShamirBytesUniform 1 serializer).completeness
    (DuplexSpongeOracleFamily.sampleWithState (pure false))
    (DuplexSpongeOracleFamily.withStatefulOracle zeroImpl) {p | p.2 = false}
    (1 / 2 + 9 / 65536) := by
  have h := DuplexSpongeFS.duplex_sponge_fiat_shamir_completeness coinProtocol (pure false)
    zeroImpl bias serializer nondegenerate coinProtocol_completeness
  simpa only [spongeLoss_eq, bias_bound, Finset.sum_const_zero, add_zero] using h

/-- The serialized optimized DSFS argument of the coin protocol has the same bound. The final
round is a prover message, so the optimized prover skips no verifier message handler. -/
example : (coinProtocol.duplexSpongeFiatShamirBytesUniformOptimized 1 serializer).completeness
    (DuplexSpongeOracleFamily.sampleWithState (pure false))
    (DuplexSpongeOracleFamily.withStatefulOracle zeroImpl) {p | p.2 = false}
    (1 / 2 + 9 / 65536) := by
  have ht : coinProtocol.PreservesTerminalState zeroImpl :=
    ProverRound.PreservesTerminalState.of_lastIsProverMessage _ _ rfl
  have h := DuplexSpongeFS.Optimized.duplex_sponge_fiat_shamir_completeness coinProtocol
    (pure false) zeroImpl bias serializer nondegenerate ht coinProtocol_completeness
  simpa only [spongeLoss_eq, bias_bound, Finset.sum_const_zero, add_zero] using h

/-- The bound is below one, so both arguments accept with positive probability. -/
example : (1 / 2 + 9 / 65536 : NNReal) < 1 := by norm_num

end QuantitativeCompleteness

/-- The forward interface has no inverse-permutation slot. -/
def forwardImpl : QueryImpl (ambient + duplexSpongeForwardOracle Unit UInt8) Id where
  toFun
    | .inl _ => pure #v[7]
    | .inr (.inl _) => pure (Vector.replicate (SpongeSize.C UInt8) 0)
    | .inr (.inr state) => pure (state.map (· + 1))

-- Narrow verification agrees with the wide verifier on accepting and rejecting NARG strings.
run_cmd do
  let narrowAccept := Id.run (simulateQ forwardImpl
    (protocol.verifier.duplexSpongeFiatShamirBytesForward 1 serializer () (ByteArray.mk #[7, 8])))
  unless narrowAccept == run (argument.verifier () (ByteArray.mk #[7, 8])) do
    throwError "Forward-only and wide DSFS verification disagree on the honest NARG string"
  let narrowReject := Id.run (simulateQ forwardImpl
    (protocol.verifier.duplexSpongeFiatShamirBytesForward 1 serializer () (ByteArray.mk #[7, 0])))
  unless narrowReject == run (argument.verifier () (ByteArray.mk #[7, 0])) do
    throwError "Forward-only and wide DSFS verification disagree on the forged NARG string"

-- Reject empty, truncated, and extended inputs, including an honest encoding plus garbage.
run_cmd do
  for bytes in [ByteArray.empty, ByteArray.mk #[7], ByteArray.mk #[7, 8, 0]] do
    let counter : QueryImpl (ambient + duplexSpongeOracle Unit UInt8) (StateT Nat Id) :=
      ⟨fun q n => pure (Id.run (oracleImpl q), n + 1)⟩
    let rejectedBeforeQuery := Id.run ((simulateQ counter
      (argument.verifier () bytes)).run 0)
    unless rejectedBeforeQuery == (false, 0) do
      throwError "Malformed DSFS inputs must reject before querying any oracle"

-- Transcript instrumentation executes both directions and retains the same private state.
run_cmd do
  let result : spec.Transcript (Fin.last 2) ×
      (spec.Transcript (Fin.last 2) × (Bool × Vector UInt8 1)) :=
    Id.run (simulateQ ⟨fun q => match q with
      | .inl _ => pure #v[7]
      | .inr _ => pure #v[8]⟩
    (protocol.prover.toReductionProver.withTranscript.runToRound (Fin.last 2) () false))
  let sent : Vector UInt8 1 := result.1 ⟨1, by decide⟩
  let received : Vector UInt8 1 := result.1 ⟨0, by decide⟩
  let recordedSent : Vector UInt8 1 := result.2.1 ⟨1, by decide⟩
  let recordedReceived : Vector UInt8 1 := result.2.1 ⟨0, by decide⟩
  unless sent == #v[8] && received == #v[8] && recordedSent == #v[8] &&
      recordedReceived == #v[8] && result.2.2 == (false, #v[8]) do
    throwError "Transcript instrumentation changed the messages or final private state"

end ProtocolDuplexSpongeRegression
