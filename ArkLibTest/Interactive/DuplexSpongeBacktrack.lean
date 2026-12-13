/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/

import ArkLib.Interactive.FiatShamir.DuplexSponge.KeyLemma.WordGames
import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.Extractor
import ArkLib.Security.DuplexSponge.Lookahead
import ArkLib.Security.DuplexSponge.RateOnlyCache
import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.StaticProtocol

/-! Concrete trace recovery with a partial salt block, malformed inputs, duplicate entries,
inverse-query decoys and a verifier message spanning several rate blocks. -/

namespace Interactive.Tests.DuplexSpongeBacktrack

open Interactive.DuplexSponge OracleComp OracleSpec Interaction PFunctor FreeM
open Interaction.TwoParty.Lens
open DuplexSpongeFS DSTraceStorage

private instance : SpongeSize UInt8 where
  N := 3
  R := 2

private abbrev Message := Vector UInt8 2
private abbrev Reply := Vector UInt8 5
private def schedule : StaticProtocol := .message Message (.challenge Reply .done)

private def codec : Codec schedule.toProtocol UInt8 where
  messageSize _ := 2
  challengeSize _ := 5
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
  parse_encode := by
    rintro ⟨node, h⟩ message
    rcases node with _ | ⟨_, _ | ⟨⟨⟩, node⟩⟩
    · rfl
    · contradiction
    · nomatch node
  encode_of_parse_eq_some := by
    rintro ⟨node, h⟩ word message hp
    rcases node with _ | ⟨_, _ | ⟨⟨⟩, node⟩⟩
    · exact (Option.some.inj hp).symm
    · exact nomatch h
    · exact nomatch node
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

private def key (block : Nat) : SqueezeKey UInt8 UInt8 1 schedule.toProtocol :=
  ⟨9, #v[7], ⟨.inr ⟨#v[11, 12], .inl ()⟩, rfl⟩, block⟩

-- The first salt byte and first message byte share a rate block. The second message byte
-- overwrites rate position zero after the first permutation; position one must remain 22.
private def initialTable : SpongeTable UInt8 UInt8 :=
  [.forward #v[7, 11, 10] #v[21, 22, 30], .hash 9 #v[10]]

private def recovered (table : SpongeTable UInt8 UInt8) (input : CanonicalSpongeState UInt8) :=
  (recoverSqueezeKey (δ := 1) codec table input).map fun k =>
    (k.stmt, k.salt.toList, k.block, honestSqueezeInput codec table k)

run_cmd do
  let actual := recovered initialTable #v[12, 22, 30]
  unless actual == some (9, [7], 0, some #v[12, 22, 30]) do
    throwError "BackTrack lost the shared salt/message block: {repr actual}"
  unless (recovered initialTable #v[12, 23, 30]).isNone do
    throwError "BackTrack accepted a changed unabsorbed rate position"
  let duplicate := .forward #v[7, 11, 10] #v[21, 22, 30] :: initialTable
  unless recovered duplicate #v[12, 22, 30] == actual do
    throwError "an identical repeated edge changed recovery"
  let inverseDecoy := .inverse #v[81, 82, 70] #v[91, 92, 30] :: initialTable
  unless recovered inverseDecoy #v[12, 22, 30] == actual do
    throwError "an inverse-created capacity predecessor interfered with forward recovery"
  let conflict := .forward #v[51, 52, 40] #v[61, 62, 30] :: initialTable
  unless (recovered conflict #v[12, 22, 30]).isNone do
    throwError "BackTrack accepted conflicting forward capacity predecessors"

run_cmd do
  let table := .forward #v[12, 22, 30] #v[41, 42, 50] :: initialTable
  unless recovered table #v[41, 42, 50] == some (9, [7], 1, some #v[41, 42, 50]) do
    throwError "BackTrack failed to recover the second squeeze block"
  unless honestSqueezeInput codec table (key 0) == some #v[12, 22, 30] do
    throwError "the fixture's first squeeze input is incorrect"

private def zeroUnits : QueryImpl (Unit →ₒ UInt8) (StateM Nat) :=
  ⟨fun _ count => (0, count + 1)⟩

run_cmd do
  let table : SpongeTable UInt8 UInt8 :=
    [.forward #v[41, 42, 50] #v[61, 62, 70],
     .forward #v[12, 22, 30] #v[41, 42, 50]]
  let index := ListBacked.DefaultTraceDelta.ofQueryLog table.toQueryLog
  let (answer, calls) := (simulateQ zeroUnits
    (Lookahead.lookAhead index.p #v[12, 22, 30] 5)).run 0
  match answer with
  | .some word =>
    unless word == #v[41, 42, 61, 62, 0] && calls == 2 do
      throwError "LookAhead changed known rates or sampled the wrong suffix: {repr word}, {calls}"
  | _ => throwError "LookAhead failed on a unique recorded chain"

/-! The concrete query wrapper must reuse rate tails, postpone capacity draws, and still issue
the source verifier-message query when a previously answered squeeze input is repeated. -/

private structure Calls where
  words : Nat := 0
  coins : Nat := 0

private def sourceWords : QueryImpl (challengeWordSpec UInt8 UInt8 1 codec + unifSpec)
    (StateM Calls) where
  toFun
  | .inl k => fun calls =>
    ((codec.decode k.2.2 #v[41, 42, 61, 62, 81], #v[41, 42, 61, 62, 81]),
      { calls with words := calls.words + 1 })
  | .inr n => fun calls =>
    (⟨calls.coins % (n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
      { calls with coins := calls.coins + 1 })

private def threeBlocks : D2SQuery.Run UInt8 UInt8 1 codec (List (CanonicalSpongeState UInt8)) := do
  let first ← D2SQuery.forward codec #v[12, 22, 30]
  let second ← D2SQuery.forward codec first
  let third ← D2SQuery.forward codec second
  let repeated ← D2SQuery.forward codec #v[12, 22, 30]
  pure [first, second, third, repeated]

run_cmd do
  let (result, calls) := (simulateQ sourceWords
    ((threeBlocks.run { table := initialTable }).run)).run {}
  match result with
  | none => throwError "D2SQuery aborted on the honest three-block squeeze"
  | some (outputs, state) =>
    unless outputs == [#v[41, 42, 1], #v[61, 62, 2], #v[81, 0, 3], #v[41, 42, 1]] do
      throwError "wrong programmed rates or capacity schedule: {repr outputs}"
    unless calls.words == 2 && calls.coins == 4 && state.pending.isEmpty do
      throwError "D2SQuery resampled a rate tail or omitted the repeated source query"
    unless state.table.length == 6 do
      throwError "D2SQuery dropped a repeated public-query occurrence"

-- Conflicting predecessors are an actual abort, not an arbitrary recovered transcript.
run_cmd do
  let state : D2SQuery.State UInt8 UInt8 :=
    { table := .forward #v[51, 52, 40] #v[61, 62, 30] :: initialTable }
  let (result, calls) := (simulateQ sourceWords
    (((D2SQuery.forward codec #v[12, 22, 30]).run state).run)).run {}
  unless result.isNone && calls.words == 0 && calls.coins == 0 do
    throwError "D2SQuery did not abort before making source queries on a fork"

-- A conflicting table lookup is a miss, as in the private trace-table implementation.
-- It must not silently choose either of two different recorded answers.
run_cmd do
  let state : D2SQuery.State UInt8 UInt8 := { table := [.hash 9 #v[10], .hash 9 #v[11]] }
  let (result, calls) := (simulateQ sourceWords
    (((D2SQuery.hash codec 9).run state).run)).run {}
  unless (result.map Prod.fst) == some #v[0] && calls.coins == 1 do
    throwError "D2SQuery selected an arbitrary conflicting cached hash answer"

-- A total source adversary must return its own result even when BackTrack aborts.
-- After that abort the adapter uses private randomness, without re-entering the wrapper.
run_cmd do
  let fork : D2SQuery.State UInt8 UInt8 :=
    { table := .forward #v[51, 52, 40] #v[61, 62, 30] :: initialTable }
  let program : OracleComp (duplexSpongeOracle UInt8 UInt8)
      (List (CanonicalSpongeState UInt8)) := do
    let first ← query (spec := duplexSpongeOracle UInt8 UInt8) (.inr (.inl #v[12, 22, 30]))
    let second ← query (spec := duplexSpongeOracle UInt8 UInt8) (.inr (.inl #v[12, 22, 30]))
    pure [first, second]
  let ((outputs, final), calls) := (simulateQ sourceWords
    ((simulateQ (D2SQuery.totalImpl codec) program).run { wrapper := fork })).run {}
  unless outputs == [#v[0, 1, 2], #v[3, 4, 5]] && final.aborted do
    throwError "the total adapter failed to continue the original adversary after abort"
  unless calls.words == 0 && calls.coins == 6 do
    throwError "the total adapter made a source query or skipped the concrete fallback draws"

/-! The complete trace transform retains source tags and ambient replies. Repeated first-squeeze
queries emit repeated FS entries, but LookAhead's missing suffix is sampled only once. -/

private def messageOfNode (node : ChallengeNode plainRoles schedule.toProtocol) : Message :=
  match node with
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨message, .inl _⟩, _⟩ => message
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, node⟩⟩, _⟩ => nomatch node

private theorem messageOfNode_injective : Function.Injective messageOfNode := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  rcases a with _ | ⟨_, _ | ⟨⟨⟩, a⟩⟩
  · contradiction
  · rcases b with _ | ⟨_, _ | ⟨⟨⟩, b⟩⟩
    · contradiction
    · cases h; rfl
    · nomatch b
  · nomatch a

private instance : DecidableEq (ChallengeNode plainRoles schedule.toProtocol) := fun a b =>
  if h : messageOfNode a = messageOfNode b then isTrue (messageOfNode_injective h)
  else isFalse fun hab => h (congrArg messageOfNode hab)

private abbrev Ambient : OracleSpec Unit := Unit →ₒ Nat

private def taggedTrace :
    TraceTransform.TaggedLog Bool (Ambient + duplexSpongeOracle UInt8 UInt8) :=
  [(false, ⟨.inl (), (17 : Nat)⟩),
   (false, ⟨.inr (.inl 9), #v[10]⟩),
   (false, ⟨.inr (.inr (.inl #v[7, 11, 10])), #v[21, 22, 30]⟩),
   (false, ⟨.inr (.inr (.inl #v[12, 22, 30])), #v[41, 42, 50]⟩),
   (true, ⟨.inr (.inr (.inl #v[41, 42, 50])), #v[61, 62, 70]⟩),
   (true, ⟨.inr (.inr (.inl #v[12, 22, 30])), #v[41, 42, 50]⟩),
   (true, ⟨.inl (), (23 : Nat)⟩)]

private def wordOfReply (node : ChallengeNode plainRoles schedule.toProtocol)
    (reply : Move plainRoles (node.val.position schedule.toProtocol)) : List UInt8 :=
  match node with
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => reply.toList
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, node⟩⟩, _⟩ => nomatch node

private def traceSummary (result : Option (TraceTransform.TaggedLog Bool
    (Ambient + TraceTransform.targetSpec UInt8 UInt8 1 schedule.toProtocol))) :
    Option (List (Bool × (Nat ⊕ (UInt8 × List UInt8 × List UInt8 × List UInt8)))) :=
  result.map fun log => log.map fun (tag, entry) => match entry with
    | ⟨.inl _, n⟩ => (tag, Sum.inl n)
    | ⟨.inr k, answer⟩ =>
      (tag, Sum.inr (k.1, k.2.1.toList, messageOfNode k.2.2 |>.toList,
        wordOfReply k.2.2 answer))

run_cmd do
  let (out, calls) := (simulateQ zeroUnits
    ((TraceTransform.d2sTrace (δ := 1) codec taggedTrace).run)).run 0
  let projected := traceSummary out
  let word := (9, [7], [11, 12], [41, 42, 61, 62, 0])
  unless projected == some [(false, .inl 17), (false, .inr word),
      (true, .inr word), (true, .inl 23)] && calls == 2 do
    throwError "D2STrace changed tags, log multiplicity or memoized sampling: {repr projected}"

-- Keep inverse-first provenance while scanning backwards. Dropping the inverse occurrence
-- would let the later forward cache hit replace the hash anchor with a false predecessor.
run_cmd do
  let decoys : TraceTransform.TaggedLog Bool (Ambient + duplexSpongeOracle UInt8 UInt8) :=
    [(false, ⟨.inr (.inr (.inr #v[91, 92, 10])), #v[81, 82, 90]⟩),
     (false, ⟨.inr (.inr (.inl #v[81, 82, 90])), #v[91, 92, 10]⟩)]
  let log := taggedTrace.take 2 ++ decoys ++ taggedTrace.drop 2
  let baseline := (simulateQ zeroUnits
    ((TraceTransform.d2sTrace (δ := 1) codec taggedTrace).run)).run 0
  let actual := (simulateQ zeroUnits
    ((TraceTransform.d2sTrace (δ := 1) codec log).run)).run 0
  unless traceSummary actual.1 == traceSummary baseline.1 && actual.2 == baseline.2 do
    throwError "D2STrace discarded inverse-first provenance before BackTrack"

/-! Exercise the complete extractor adapter, including the trace translator, log split,
cache seeding and private sampling at a previously unseen source key. -/

private abbrev Salted := saltedProtocol UInt8 1 schedule.toProtocol

private def saltedKeyData (node : ChallengeNode plainRoles Salted) : Vector UInt8 1 × Message :=
  match node with
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨salt, .inr ⟨message, .inl _⟩⟩, _⟩ => (salt, message)
  | ⟨.inr ⟨_, .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩⟩, _⟩ => nomatch node

private theorem saltedKeyData_injective : Function.Injective saltedKeyData := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  rcases a with _ | ⟨salt, _ | ⟨message, _ | ⟨⟨⟩, a⟩⟩⟩
  · contradiction
  · contradiction
  · rcases b with _ | ⟨salt', _ | ⟨message', _ | ⟨⟨⟩, b⟩⟩⟩
    · contradiction
    · contradiction
    · cases h; rfl
    · nomatch b
  · nomatch a

private instance : DecidableEq (ChallengeNode plainRoles Salted) := fun a b =>
  if h : saltedKeyData a = saltedKeyData b then isTrue (saltedKeyData_injective h)
  else isFalse fun hab => h (congrArg saltedKeyData hab)

private instance (node : ChallengeNode plainRoles Salted) :
    SampleableType (challengeSpec plainRoles Salted node) :=
  match node with
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, _⟩ => inferInstanceAs (SampleableType Reply)
  | ⟨.inr ⟨_, .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩⟩, _⟩ => nomatch node

private abbrev Extracted := Nat × Nat × Reply × Bool × Nat

private def sourceExtractor :
    Extractor.StraightLine (Ambient + keyedChallengeSpec UInt8 Salted)
      (ProtocolSpec.narg (Path Salted)) UInt8 Extracted (fun _ => Unit) :=
  fun _ _ _ proveLog verifyLog => do
    let cached : Reply ← query (spec := unifSpec + (Ambient + keyedChallengeSpec UInt8 Salted))
      (.inr (.inr (9, saltedNode #v[7] (key 0).node)))
    let fresh : Reply ← query (spec := unifSpec + (Ambient + keyedChallengeSpec UInt8 Salted))
      (.inr (.inr (8, saltedNode #v[7] (key 0).node)))
    let repeated : Reply ← query (spec := unifSpec + (Ambient + keyedChallengeSpec UInt8 Salted))
      (.inr (.inr (8, saltedNode #v[7] (key 0).node)))
    let ambient ← query (spec := unifSpec + (Ambient + keyedChallengeSpec UInt8 Salted))
      (.inr (.inl ()))
    pure (proveLog.length, verifyLog.length, cached, fresh == repeated, ambient)

private def extractorWorld :
    QueryImpl (unifSpec + (Ambient + duplexSpongeOracle UInt8 UInt8)) (StateM (Nat × Nat)) where
  toFun
  | .inl n => fun count => ((⟨0, Nat.succ_pos n⟩ : Fin (n + 1)),
      (count.1 + 1, count.2))
  | .inr (.inl _) => fun count => ((99 : Nat), count)
  | .inr (.inr (.inl _)) => fun count => (#v[0], (count.1, count.2 + 1))
  | .inr (.inr (.inr (.inl _))) => fun count => (#v[0, 0, 0], (count.1, count.2 + 1))
  | .inr (.inr (.inr (.inr _))) => fun count => (#v[0, 0, 0], (count.1, count.2 + 1))

run_cmd do
  let tr : Transcript (ProtocolSpec.narg (DuplexSponge.Proof UInt8 1 schedule.toProtocol)) :=
    ⟨(#v[7], ⟨#v[11, 12], (), ()⟩), ()⟩
  let proveLog := taggedTrace.filterMap fun (tag, entry) => if tag then none else some entry
  let verifyLog := taggedTrace.filterMap fun (tag, entry) => if tag then some entry else none
  let (result, calls) := (simulateQ extractorWorld
    ((d2sExtractor (WitOut := fun _ => Unit) codec sourceExtractor
      9 tr () proveLog verifyLog).run)).run (0, 0)
  unless result == some (2, 2, #v[41, 42, 61, 62, 0], true, 99) && calls == (7, 0) do
    throwError "D2S extractor log/cache mismatch or sponge query: {repr result}, {calls}"

/-! A failed prover run must stop the hybrid. A completed proof followed by rejection must
retain both sides' actual queries, including the repeated source lookup and ambient decisions. -/

private abbrev HybridPublic := unifSpec + (Ambient + duplexSpongeOracle UInt8 UInt8)
private abbrev HybridSource := unifSpec + (Ambient + challengeWordSpec UInt8 UInt8 1 codec)
private abbrev FixtureProof := DuplexSponge.Proof UInt8 1 schedule.toProtocol

private def hybridAdversary (abortProver : Bool) :
    AdaptiveProver (Ambient + duplexSpongeOracle UInt8 UInt8) UInt8
      (ProtocolSpec.narg FixtureProof) (fun _ => Nat) where
  State := Unit
  choose := pure (9, ())
  prover _ _ := do
    let _ ← query (spec := HybridPublic) (.inr (.inl ()))
    let _ ← query (spec := HybridPublic) (.inr (.inr (.inl 9)))
    let _ ← query (spec := HybridPublic) (.inr (.inr (.inr (.inl #v[7, 11, 10]))))
    let _ ← query (spec := HybridPublic) (.inr (.inr (.inr (.inl #v[12, 22, 30]))))
    if abortProver then
      let _ ← query (spec := HybridPublic) (.inr (.inr (.inr (.inl #v[51, 52, 40]))))
      let _ ← query (spec := HybridPublic) (.inr (.inr (.inr (.inl #v[12, 22, 30]))))
      pure ()
    pure ⟨(#v[7], ⟨#v[11, 12], (), ()⟩), pure 37⟩

private def rejectingVerifier :
    Verifier Ambient schedule.toProtocol UInt8 Unit where
  verify _ _ := OptionT.mk do
    let _ ← query (spec := Ambient) ()
    let _ ← query (spec := Ambient) ()
    pure none

private def hybridSource : QueryImpl HybridSource (StateM (List Nat × Nat)) where
  toFun
  | .inl n => fun s =>
    (⟨s.1.headD 0 % (n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩, s.1.drop 1, s.2)
  | .inr (.inl ()) => fun s => (s.2, s.1, s.2 + 1)
  | .inr (.inr key) => fun s =>
    let word : Vector UInt8 (codec.challengeSize key.2.2) := #v[41, 42, 61, 62, 81]
    ((codec.decode key.2.2 word, word), s)

private def hybridLogSummary (log : QueryLog (Ambient + keyedChallengeSpec UInt8 Salted)) :
    List (Nat ⊕ (UInt8 × List UInt8 × List UInt8)) :=
  log.map fun
  | ⟨.inl (), n⟩ => .inl n
  | ⟨.inr (stmt, node), reply⟩ =>
    .inr (stmt, (saltedKeyData node).1.toList, saltedReplyWord node reply)
where
  saltedReplyWord (node : ChallengeNode plainRoles Salted) :
      challengeSpec plainRoles Salted node → List UInt8 :=
    match node with
    | ⟨.inl _, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, _⟩ => Vector.toList
    | ⟨.inr ⟨_, .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩⟩, _⟩ => nomatch node

run_cmd do
  let run abortProver :=
    simulateQ hybridSource (KeyLemma.wordHybridProgram rejectingVerifier codec
      (hybridAdversary abortProver))
  -- Sample the hash anchor, the absorbed edge, one padding byte, then the first squeeze capacity.
  let initialDraws := [10, 21, 22, 30, 0, 50]
  -- Fork the predecessor with another forward output of capacity 30.
  let (aborted, abortState) := (run true).run (initialDraws ++ [70, 90, 30], 17)
  unless aborted.isNone && abortState == ([], 18) do
    throwError "the prover's BackTrack abort did not stop the logged experiment"
  -- Reuse the programmed first squeeze block and sample two pending tail capacities.
  let (rejected, _) := (run false).run (initialDraws ++ [70, 90], 17)
  match rejected with
  | none => throwError "the verifier's rejection discarded the completed proof"
  | some out =>
    let message : Message := out.proof.2.1
    unless out.statement == 9 && out.proof.1 == #v[7] && message == #v[11, 12] &&
        out.proverOut == 37 do
      throwError "the verifier's rejection changed the prover's result"
    let word : UInt8 × List UInt8 × List UInt8 := (9, [7], [41, 42, 61, 62, 81])
    let actual := (hybridLogSummary out.proverLog, hybridLogSummary out.verifierLog)
    unless out.verdict.isNone && actual == ([.inl 17, .inr word], [.inr word, .inl 18, .inl 19]) do
      throwError "the verifier's rejection changed the chronological tagged logs: {repr actual}"

end Interactive.Tests.DuplexSpongeBacktrack
