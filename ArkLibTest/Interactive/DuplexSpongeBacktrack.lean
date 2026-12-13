/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/

import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.TraceTransform
import ArkLib.Security.DuplexSponge.Lookahead
import ArkLib.Security.DuplexSponge.RateOnlyCache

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
private def protocol : ProtocolSpec := .message Message fun _ => .challenge Reply .done

private def codec : Codec protocol UInt8 where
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

private def key (block : Nat) : SqueezeKey UInt8 UInt8 1 protocol :=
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

/-! The complete trace transform retains source tags and ambient replies. Repeated first-squeeze
queries emit repeated FS entries, but LookAhead's missing suffix is sampled only once. -/

private def messageOfNode (node : ChallengeNode plainRoles protocol) : Message :=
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

private instance : DecidableEq (ChallengeNode plainRoles protocol) := fun a b =>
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

private def wordOfReply (node : ChallengeNode plainRoles protocol)
    (reply : Move plainRoles (node.val.position protocol)) : List UInt8 :=
  match node with
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => reply.toList
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, node⟩⟩, _⟩ => nomatch node

run_cmd do
  let (out, calls) := (simulateQ zeroUnits
    ((TraceTransform.d2sTrace (δ := 1) codec taggedTrace).run)).run 0
  let projected := out.map fun entries => entries.map fun (tag, entry) => match entry with
    | ⟨.inl _, n⟩ => (tag, Sum.inl n)
    | ⟨.inr k, answer⟩ =>
      (tag, Sum.inr (k.1, k.2.1.toList, messageOfNode k.2.2 |>.toList,
        wordOfReply k.2.2 answer))
  let word := (9, [7], [11, 12], [41, 42, 61, 62, 0])
  unless projected == some [(false, .inl 17), (false, .inr word),
      (true, .inr word), (true, .inl 23)] && calls == 2 do
    throwError "D2STrace changed tags, log multiplicity or memoized sampling: {repr projected}"

end Interactive.Tests.DuplexSpongeBacktrack
