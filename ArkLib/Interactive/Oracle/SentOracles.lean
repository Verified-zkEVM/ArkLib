/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.QueriesByMoveLemmas
public import ArkLib.Interactive.Oracle.Routing

/-!
# Sent oracle messages at a partial transcript

A verifier or extractor that acts partway through a run may query only the oracle messages sent
so far. This file names those messages at a partial transcript and shows how they relate to the
oracle messages of the completed run.

Logged runs use the coin, world and challenge slots in that order. The verifier's world
embedding routes its declared ambient queries. The log of each move keeps only public queries.

A prover oracle can be queried only after the prover has sent its oracle message. At a partial
transcript, the sent oracle messages are the oracle messages that the moves already made contain.
Each sent oracle message has a node name: the node of the protocol where it was sent. The node
name does not depend on later moves. When a longer partial transcript continues a shorter one, it
includes the shorter one's sent oracle messages, and it keeps their node names and their query
behavior.

`OracleMessageIndex`, `OracleMessage`, `oracleMessageBundle` and `oracleMessages` describe the
oracle messages of a completed path. A partial transcript has the same data for the messages
sent so far: `SentOracleMessageIndex`, `SentOracleMessage`,
`sentOracleMessageBundle` and `sentOracleMessages`. They depend on a partial transcript instead
of a path. As for a path, the bundle adds each sent oracle message on the left of the bundle of
the later ones. `SentOracleMessageIndex.ofQuery` names the sent oracle message that a bundle
query asks. `oracleMessagesToSent` identifies the `oracleMessageBundle` of a completed transcript
with the sent oracle messages of the same transcript.

## Main definitions

* `PartialTranscript.SentOracleMessageIndex`, `PartialTranscript.sentOracleMessageBundle`,
  `PartialTranscript.sentOracleMessages`: the oracle messages sent in a partial transcript, as
  indices, as an oracle bundle and as data.
* `PartialTranscript.SentOracleMessageIndex.node`: the node where a sent oracle message was sent.
* `PartialTranscript.IsSent h n`: the oracle message at the node `n` has been sent in `h`.
* `PartialTranscript.availableBundle`: the input oracles and the sent oracle messages.
* `PartialTranscript.Le h k`: the partial transcript `h` is a prefix of `k`.
* `PartialTranscript.SentOracleMessageIndex.lift`, `PartialTranscript.liftQuery`,
  `PartialTranscript.sentOracleMessageMap`, `PartialTranscript.availableMap`: the inclusion of the
  oracle messages sent in a prefix among those sent in a longer partial transcript.
* `PartialTranscript.oracleMessagesToSent`, `PartialTranscript.toPathBundle`: the oracle messages
  on the path of a completed transcript are its sent oracle messages.
* `PartialTranscript.firstMoves`: the moves of the first part of an appended run.

## Main statements

* `PartialTranscript.SentOracleMessageIndex.node_lift`, `PartialTranscript.liftQuery_node`: the
  inclusion keeps the node of each sent oracle message.
* `PartialTranscript.IsSent.mono`: an extension of a partial transcript keeps its sent oracle
  messages.
* `PartialTranscript.oracleMessagesToSent_data`: the identification maps the oracle messages of a
  completed transcript to its sent oracle messages.
* `OracleVerifier.runWithQueriesByMove_before_le`: the partial transcript of every entry of a run
  is a prefix of the whole transcript.
* `OracleVerifier.isSent_at_decision`: an oracle message sent before an entry of a run is still
  sent at the decision.

## Implementation notes

The verifier queries oracles only in its final decision. The routing and inclusion lemmas also
describe the oracles available to a participant that queries a partial transcript before the
decision.
-/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle OracleSpec

namespace PartialTranscript

/-! ### Sent oracle messages -/

/-- The oracle messages already sent in a partial transcript, one index for each oracle node that
the moves made so far have passed. -/
def SentOracleMessageIndex :
    {protocol : OracleProtocol} → PartialTranscript oracleRoles protocol → Type
  | .pure _, _ => PEmpty
  | .liftBind _ _, none => PEmpty
  | .liftBind (.message _) _, some ⟨_, tail⟩ => SentOracleMessageIndex tail
  | .liftBind (.challenge _) _, some ⟨_, tail⟩ => SentOracleMessageIndex tail
  | .liftBind (.oracle _ _) _, some ⟨_, tail⟩ => PUnit ⊕ SentOracleMessageIndex tail

/-- The type of the oracle message at a sent index. -/
def SentOracleMessage : {protocol : OracleProtocol} → (h : PartialTranscript oracleRoles protocol) →
    SentOracleMessageIndex h → Type
  | .pure _, _, i => i.elim
  | .liftBind _ _, none, i => i.elim
  | .liftBind (.message _) _, some ⟨_, tail⟩, i => SentOracleMessage tail i
  | .liftBind (.challenge _) _, some ⟨_, tail⟩, i => SentOracleMessage tail i
  | .liftBind (.oracle X _) _, some ⟨_, tail⟩, i =>
    Sum.elim (fun _ => X) (SentOracleMessage tail) i

/-- The oracle messages already sent, as an oracle bundle. Each sent oracle message, with its query
interface, is on the left of the bundle of the later ones. -/
def sentOracleMessageBundle :
    {protocol : OracleProtocol} → PartialTranscript oracleRoles protocol → OracleBundle
  | .pure _, _ => OracleBundle.empty
  | .liftBind _ _, none => OracleBundle.empty
  | .liftBind (.message _) _, some ⟨_, tail⟩ => sentOracleMessageBundle tail
  | .liftBind (.challenge _) _, some ⟨_, tail⟩ => sentOracleMessageBundle tail
  | .liftBind (.oracle X I) _, some ⟨_, tail⟩ =>
    (OracleBundle.of X I).sum (sentOracleMessageBundle tail)

/-- The oracle messages that were sent, as a nested pair in the order they were sent. -/
def sentOracleMessages : {protocol : OracleProtocol} → (h : PartialTranscript oracleRoles protocol)
    →
    (sentOracleMessageBundle h).Data
  | .pure _, _ => ()
  | .liftBind _ _, none => ()
  | .liftBind (.message _) _, some ⟨_, tail⟩ => sentOracleMessages tail
  | .liftBind (.challenge _) _, some ⟨_, tail⟩ => sentOracleMessages tail
  | .liftBind (.oracle _ _) _, some ⟨x, tail⟩ => (x, sentOracleMessages tail)

namespace SentOracleMessageIndex

/-- The node of the protocol where a sent oracle message was sent. It does not depend on later
moves. -/
def node : {protocol : OracleProtocol} → (h : PartialTranscript oracleRoles protocol) →
    SentOracleMessageIndex h → Node protocol
  | .pure _, _, i => i.elim
  | .liftBind _ _, none, i => i.elim
  | .liftBind (.message _) _, some ⟨x, tail⟩, i => .inr ⟨x, node tail i⟩
  | .liftBind (.challenge _) _, some ⟨_, tail⟩, i => .inr ⟨⟨⟩, node tail i⟩
  | .liftBind (.oracle _ _) _, some ⟨_, _⟩, .inl _ => .inl ⟨⟩
  | .liftBind (.oracle _ _) _, some ⟨_, tail⟩, .inr i => .inr ⟨⟨⟩, node tail i⟩

/-- The sent oracle message that a query to the sent oracle message bundle asks. -/
def ofQuery : {protocol : OracleProtocol} → (h : PartialTranscript oracleRoles protocol) →
    (sentOracleMessageBundle h).Query → SentOracleMessageIndex h
  | .pure _, _, q => q.elim
  | .liftBind _ _, none, q => q.elim
  | .liftBind (.message _) _, some ⟨_, tail⟩, q => ofQuery tail q
  | .liftBind (.challenge _) _, some ⟨_, tail⟩, q => ofQuery tail q
  | .liftBind (.oracle _ _) _, some ⟨_, _⟩, .inl _ => .inl ⟨⟩
  | .liftBind (.oracle _ _) _, some ⟨_, tail⟩, .inr q => .inr (ofQuery tail q)

end SentOracleMessageIndex

/-- The oracle message at the node `n` has been sent in `h`: `n` is the node of a sent oracle
message. -/
def IsSent {protocol : OracleProtocol} (h : PartialTranscript oracleRoles protocol)
    (n : Node protocol) : Prop :=
  ∃ i, SentOracleMessageIndex.node h i = n

/-- The oracle bundle available at a partial transcript: the inputs, and exactly the oracle messages
already sent. -/
def availableBundle (inputOracles : OracleBundle) {protocol : OracleProtocol}
    (h : PartialTranscript oracleRoles protocol) :=
  inputOracles.sum h.sentOracleMessageBundle

/-- What a query to the available bundle asks: an input query, or the node of the sent oracle
message that it asks. -/
def queryNode (inputOracles : OracleBundle) {protocol : OracleProtocol}
    (h : PartialTranscript oracleRoles protocol) :
    (h.availableBundle inputOracles).Query → inputOracles.Query ⊕ Node protocol
  | .inl i => .inl i
  | .inr q => .inr (SentOracleMessageIndex.node h (SentOracleMessageIndex.ofQuery h q))

/-! ### Extensions of a partial transcript -/

/-- `Le h k`: the partial transcript `h` is a prefix of `k`, that is, `k` makes every move of `h`
and possibly more. -/
inductive Le : {protocol : OracleProtocol} → PartialTranscript oracleRoles protocol →
    PartialTranscript oracleRoles protocol → Type 1 where
  /-- The empty partial transcript is a prefix of every partial transcript. -/
  | empty {protocol} (h : PartialTranscript oracleRoles protocol) : Le (.empty : PartialTranscript
    oracleRoles protocol)
    h
  /-- Two partial transcripts that start with the same move `x` are in order when their rests
  are. -/
  | cons {a : OraclePos} {next : OraclePoly.B a → OracleProtocol}
      (x : Move oracleRoles a) {h k : PartialTranscript oracleRoles (next (oracleRoles.toFunB a x))}
      (tail : Le h k) : Le (.cons x h) (.cons x k)

/-- Every partial transcript is a prefix of itself. -/
def Le.refl : {protocol : OracleProtocol} → (h : PartialTranscript oracleRoles protocol) → Le h h
  | .pure _, none => .empty _
  | .pure _, some impossible => impossible.elim
  | .liftBind _ _, none => .empty _
  | .liftBind _ _, some ⟨x, tail⟩ => .cons x (Le.refl tail)

/-! ### Oracle messages sent in a prefix -/

namespace SentOracleMessageIndex

/-- Include the oracle messages sent in the shorter partial transcript among those sent in the
longer one. -/
def lift : {protocol : OracleProtocol} → {h k : PartialTranscript oracleRoles protocol} →
    Le h k → SentOracleMessageIndex h → SentOracleMessageIndex k
  | protocol, _, _, .empty _, i => by cases protocol <;> exact PEmpty.elim i
  | _, _, _, @Le.cons (.message _) next x h k tail, i =>
    lift (protocol := next x) (h := h) (k := k) tail i
  | _, _, _, @Le.cons (.challenge _) next _ h k tail, i =>
    lift (protocol := next ⟨⟩) (h := h) (k := k) tail i
  | _, _, _, @Le.cons (.oracle _ _) _ _ h k tail, .inl i => .inl i
  | _, _, _, @Le.cons (.oracle _ _) _ _ h k tail, .inr i =>
    .inr (lift (h := h) (k := k) tail i)

/-- Including a sent oracle message keeps its node name. -/
theorem node_lift : {protocol : OracleProtocol} → {h k : PartialTranscript oracleRoles protocol} →
    (e : Le h k) → (i : SentOracleMessageIndex h) → node k (lift e i) = node h i
  | protocol, _, _, .empty _, i => by cases protocol <;> exact PEmpty.elim i
  | _, _, _, @Le.cons (.message X) next x h k tail, i =>
    congrArg (fun n : Node (next x) =>
      (Sum.inr ⟨x, n⟩ : Node (P := OraclePoly) (.liftBind (.message X) next)))
      (node_lift tail i)
  | _, _, _, @Le.cons (.challenge C) next _ h k tail, i =>
    congrArg (fun n : Node (next ⟨⟩) =>
      (Sum.inr ⟨⟨⟩, n⟩ : Node (P := OraclePoly) (.liftBind (.challenge C) next)))
      (node_lift tail i)
  | _, _, _, @Le.cons (.oracle _ _) _ _ _ _ _, .inl _ => rfl
  | _, _, _, @Le.cons (.oracle X I) next _ h k tail, .inr i =>
    congrArg (fun n : Node (next ⟨⟩) =>
      (Sum.inr ⟨⟨⟩, n⟩ : Node (P := OraclePoly) (.liftBind (.oracle X I) next)))
      (node_lift tail i)

end SentOracleMessageIndex

/-- Extending a partial transcript does not remove a sent oracle message. -/
theorem IsSent.mono {protocol : OracleProtocol} {h k : PartialTranscript oracleRoles protocol}
    (e : Le h k)
    {n : Node protocol} (sent : h.IsSent n) : k.IsSent n := by
  obtain ⟨i, rfl⟩ := sent
  exact ⟨SentOracleMessageIndex.lift e i, SentOracleMessageIndex.node_lift e i⟩

/-- Include a query to an earlier sent oracle message in the longer partial transcript, keeping its
query argument. -/
def liftQuery : {protocol : OracleProtocol} → {h k : PartialTranscript oracleRoles protocol} →
    Le h k → (sentOracleMessageBundle h).Query → (sentOracleMessageBundle k).Query
  | protocol, _, _, .empty _, r => by cases protocol <;> exact Empty.elim r
  | _, _, _, @Le.cons (.message _) next x h k tail, r =>
    liftQuery (protocol := next x) (h := h) (k := k) tail r
  | _, _, _, @Le.cons (.challenge _) next _ h k tail, r =>
    liftQuery (protocol := next ⟨⟩) (h := h) (k := k) tail r
  | _, _, _, @Le.cons (.oracle _ _) _ _ _ _ _, .inl r => .inl r
  | _, _, _, @Le.cons (.oracle _ _) _ _ h k tail, .inr r =>
    .inr (liftQuery (h := h) (k := k) tail r)

/-- The included query asks the included oracle message: `liftQuery` agrees with
`SentOracleMessageIndex.lift`. -/
theorem liftQuery_index : {protocol : OracleProtocol} → {h k : PartialTranscript oracleRoles
    protocol} →
    (e : Le h k) → (r : (sentOracleMessageBundle h).Query) →
    SentOracleMessageIndex.ofQuery k (liftQuery e r) =
      SentOracleMessageIndex.lift e (SentOracleMessageIndex.ofQuery h r)
  | protocol, _, _, .empty _, r => by cases protocol <;> exact Empty.elim r
  | _, _, _, @Le.cons (.message _) _ _ _ _ tail, r => liftQuery_index tail r
  | _, _, _, @Le.cons (.challenge _) _ _ _ _ tail, r => liftQuery_index tail r
  | _, _, _, @Le.cons (.oracle _ _) _ _ _ _ _, .inl _ => rfl
  | _, _, _, @Le.cons (.oracle _ _) _ _ _ _ tail, .inr r =>
    congrArg Sum.inr (liftQuery_index tail r)

/-- An included query names exactly the node of the earlier sent oracle message. -/
theorem liftQuery_node {protocol : OracleProtocol} {h k : PartialTranscript oracleRoles protocol}
    (e : Le h k) (r : (sentOracleMessageBundle h).Query) :
    SentOracleMessageIndex.node k (SentOracleMessageIndex.ofQuery k (liftQuery e r)) =
      SentOracleMessageIndex.node h (SentOracleMessageIndex.ofQuery h r) := by
  rw [liftQuery_index, SentOracleMessageIndex.node_lift]

/-- Including a query keeps the response type as well as the query argument. -/
theorem liftQuery_response :
    {protocol : OracleProtocol} → {h k : PartialTranscript oracleRoles protocol} →
    (e : Le h k) → (r : (sentOracleMessageBundle h).Query) →
    (sentOracleMessageBundle h).spec r = (sentOracleMessageBundle k).spec (liftQuery e r)
  | protocol, _, _, .empty _, r => by cases protocol <;> exact Empty.elim r
  | _, _, _, @Le.cons (.message _) _ _ _ _ tail, r => liftQuery_response tail r
  | _, _, _, @Le.cons (.challenge _) _ _ _ _ tail, r => liftQuery_response tail r
  | _, _, _, @Le.cons (.oracle _ _) _ _ _ _ _, .inl _ => rfl
  | _, _, _, @Le.cons (.oracle _ _) _ _ _ _ tail, .inr r => liftQuery_response tail r

/-- The oracle map from the sent oracle messages of the longer partial transcript to those of the
shorter one: its data keeps the messages sent in the prefix, and it answers each query by the
same query to the longer partial transcript. -/
def sentOracleMessageMap : {protocol : OracleProtocol} → {h k : PartialTranscript oracleRoles
    protocol} →
    Le h k → OracleMap (sentOracleMessageBundle k) (sentOracleMessageBundle h)
  | protocol, _, _, .empty _ => by
    cases protocol <;> exact
      { f := fun _ => ()
        impl := ⟨fun r => Empty.elim r⟩
        law := fun _ r => Empty.elim r }
  | _, _, _, @Le.cons (.message _) next x h k tail =>
    sentOracleMessageMap (protocol := next x) (h := h) (k := k) tail
  | _, _, _, @Le.cons (.challenge _) next _ h k tail =>
    sentOracleMessageMap (protocol := next ⟨⟩) (h := h) (k := k) tail
  | _, _, _, @Le.cons (.oracle X I) _ _ h k tail =>
    (OracleMap.id (OracleBundle.of X I)).par (sentOracleMessageMap (h := h) (k := k) tail)

/-- The restriction answers each query by querying the included sent oracle message with the same
argument. -/
theorem sentOracleMessageMap_query :
    {protocol : OracleProtocol} → {h k : PartialTranscript oracleRoles protocol} →
    (e : Le h k) → (r : (sentOracleMessageBundle h).Query) →
    HEq ((sentOracleMessageMap e).impl r)
      (liftM ((sentOracleMessageBundle k).spec.query (liftQuery e r)) :
        OracleComp (sentOracleMessageBundle k).spec _)
  | protocol, _, _, .empty _, r => by cases protocol <;> exact Empty.elim r
  | _, _, _, @Le.cons (.message _) _ _ _ _ tail, r => sentOracleMessageMap_query tail r
  | _, _, _, @Le.cons (.challenge _) _ _ _ _ tail, r => sentOracleMessageMap_query tail r
  | _, _, _, @Le.cons (.oracle _ _) _ _ _ _ _, .inl _ => by
    rfl
  | _, _, _, @Le.cons (.oracle X I) _ _ h k tail, .inr r => by
    have ih := sentOracleMessageMap_query tail r
    let handler : QueryImpl (sentOracleMessageBundle k).spec
        (OracleComp ((OracleBundle.of X I).sum (sentOracleMessageBundle k)).spec) :=
      (OracleMap.snd (OracleBundle.of X I) (sentOracleMessageBundle k)).impl
    have lift_heq {α β : Type} (eq : α = β)
        {p : OracleComp (sentOracleMessageBundle k).spec α}
        {p' : OracleComp (sentOracleMessageBundle k).spec β}
        (same : HEq p p') : HEq (simulateQ handler p) (simulateQ handler p') := by
      subst β
      cases same
      rfl
    have lifted := lift_heq (liftQuery_response tail r) ih
    simp only [handler, OracleMap.snd, simulateQ_spec_query] at lifted
    exact lifted

/-- The oracle map from the bundle available at the longer partial transcript to the bundle
available at the shorter one: the inputs pass through, and the sent oracle messages go through
`sentOracleMessageMap`. -/
def availableMap (inputOracles : OracleBundle) {protocol : OracleProtocol}
    {h k : PartialTranscript oracleRoles protocol} (e : Le h k) :
    OracleMap (k.availableBundle inputOracles) (h.availableBundle inputOracles) :=
  (OracleMap.id inputOracles).par (sentOracleMessageMap e)

/-- Include an input or a sent oracle message of the shorter partial transcript among those of the
longer one. -/
def liftNode (inputOracles : OracleBundle) {protocol' : OracleProtocol}
    {h k : PartialTranscript oracleRoles protocol'} (e : Le h k) :
    inputOracles.Query ⊕ SentOracleMessageIndex h → inputOracles.Query ⊕ SentOracleMessageIndex k :=
  Sum.map id (SentOracleMessageIndex.lift e)

/-- Including an input or a sent oracle message keeps what it names: the input query, or the node
of the protocol where the message was sent. -/
theorem availableMap_node (inputOracles : OracleBundle) {protocol : OracleProtocol}
    {h k : PartialTranscript oracleRoles protocol} (e : Le h k)
    (i : inputOracles.Query ⊕ SentOracleMessageIndex h) :
    Sum.map id (SentOracleMessageIndex.node k) (liftNode inputOracles e i) =
      Sum.map id (SentOracleMessageIndex.node h) i := by
  cases i with
  | inl i => rfl
  | inr i => exact congrArg Sum.inr (SentOracleMessageIndex.node_lift e i)

/-! ### Completed transcripts -/

/-- Identify the oracle messages on the path of a completed transcript, which the verifier queries,
with the sent oracle messages of that transcript, as an oracle map. -/
def oracleMessagesToSent : (protocol : OracleProtocol) → (tr : Generic.Transcript oracleRoles
    protocol) →
    OracleMap (oracleMessageBundle protocol tr.path) (sentOracleMessageBundle (ofTranscript
      protocol tr))
  | .pure _, _ => OracleMap.id _
  | .liftBind (.message _) next, ⟨x, tr⟩ => oracleMessagesToSent (next x) tr
  | .liftBind (.challenge _) next, ⟨_, tr⟩ => oracleMessagesToSent (next ⟨⟩) tr
  | .liftBind (.oracle X I) next, ⟨_, tr⟩ =>
    (OracleMap.id (OracleBundle.of X I)).par (oracleMessagesToSent (next ⟨⟩) tr)

/-- `oracleMessagesToSent` maps the oracle messages of a completed transcript to its sent oracle
messages. -/
theorem oracleMessagesToSent_data :
    (protocol : OracleProtocol) → (tr : Generic.Transcript oracleRoles protocol) →
    (oracleMessagesToSent protocol tr).f (oracleMessages protocol tr) = sentOracleMessages
      (ofTranscript protocol tr)
  | .pure _, _ => rfl
  | .liftBind (.message _) next, ⟨x, tr⟩ => oracleMessagesToSent_data (next x) tr
  | .liftBind (.challenge _) next, ⟨_, tr⟩ => oracleMessagesToSent_data (next ⟨⟩) tr
  | .liftBind (.oracle _ _) next, ⟨_, tr⟩ =>
    congrArg (Prod.mk _) (oracleMessagesToSent_data (next ⟨⟩) tr)

/-- The oracle map from the bundle that a decision queries (`pathBundle`) to the bundle available
at the end of the transcript: the inputs pass through, and the oracle messages on the path go
through `oracleMessagesToSent`. -/
def toPathBundle (inputOracles : OracleBundle)
    (protocol : OracleProtocol) (tr : Generic.Transcript oracleRoles protocol) :
    OracleMap (pathBundle inputOracles protocol tr.path)
      ((ofTranscript protocol tr).availableBundle inputOracles) :=
  (OracleMap.id inputOracles).par (oracleMessagesToSent protocol tr)

/-- `toPathBundle` maps the input data and the oracle messages of a completed transcript to the
input data and its sent oracle messages. -/
theorem toPathBundle_data (inputOracles : OracleBundle) (input : inputOracles.Data)
    (protocol' : OracleProtocol) (tr : Generic.Transcript oracleRoles protocol') :
    (toPathBundle inputOracles protocol' tr).f (input, oracleMessages protocol' tr) =
      (input, sentOracleMessages (ofTranscript protocol' tr)) := by
  exact congrArg (input, ·) (oracleMessagesToSent_data protocol' tr)

/-! ### Appended runs -/

/-- The partial transcript of the appended protocol `protocol₁.append protocol₂` at the end of the
first part: it holds every move of `tr₁` and no move of the second protocol. -/
def firstMoves : (protocol₁ : OracleProtocol) →
    (protocol₂ : Path protocol₁ → OracleProtocol) → (tr₁ : Generic.Transcript oracleRoles protocol₁)
      →
    PartialTranscript oracleRoles (protocol₁.append protocol₂)
  | .pure _, _, _ => .empty
  | .liftBind a next, protocol₂, ⟨x, tr⟩ =>
    .cons x (firstMoves (next (oracleRoles.toFunB a x))
      (fun path => protocol₂ ⟨oracleRoles.toFunB a x, path⟩) tr)

/-- The moves of the first part of an appended run are a prefix of its whole transcript. -/
def firstMovesLe : (protocol₁ : OracleProtocol) →
    (protocol₂ : Path protocol₁ → OracleProtocol) → (tr₁ : Generic.Transcript oracleRoles protocol₁)
      →
    (tr₂ : Generic.Transcript oracleRoles (protocol₂ tr₁.path)) →
    Le (firstMoves protocol₁ protocol₂ tr₁)
      (ofTranscript (protocol₁.append protocol₂) (Generic.Transcript.append protocol₁ protocol₂ tr₁
        tr₂))
  | .pure _, _, _, _ => .empty _
  | .liftBind a next, protocol₂, ⟨x, tr₁⟩, tr₂ =>
    .cons x (firstMovesLe (next (oracleRoles.toFunB a x))
      (fun path => protocol₂ ⟨oracleRoles.toFunB a x, path⟩) tr₁ tr₂)

/-- An oracle message sent in the first part of an appended run keeps its node at the end of the
run. -/
theorem firstMovesLe_node (protocol₁ : OracleProtocol)
    (protocol₂ : Path protocol₁ → OracleProtocol) (tr₁ : Generic.Transcript oracleRoles protocol₁)
    (tr₂ : Generic.Transcript oracleRoles (protocol₂ tr₁.path))
    (i : SentOracleMessageIndex (firstMoves protocol₁ protocol₂ tr₁)) :
    SentOracleMessageIndex.node (ofTranscript _ (Generic.Transcript.append protocol₁ protocol₂ tr₁
      tr₂))
        (SentOracleMessageIndex.lift (firstMovesLe protocol₁ protocol₂ tr₁ tr₂) i) =
      SentOracleMessageIndex.node (firstMoves protocol₁ protocol₂ tr₁) i :=
  SentOracleMessageIndex.node_lift _ _

/-! ### Partial transcripts of the logged entries -/

/-- Every outcome of PolyFun's exchange `step` on two logged actions starts with one logged entry
for each action (the prover's, then the sampler's), followed by the entries of the continuation.
The entries are collected in a writer monad. -/
theorem mem_support_logMove {ι : Type} {spec : OracleSpec ι}
    {root protocol' : OracleProtocol} {X R : Type} {A B : X → Type}
    (env : PartialTranscript oracleRoles protocol' → PartialTranscript oracleRoles root)
    (role : Interaction.TwoParty.Role)
    (p : OracleComp spec (Choice .focal role X A))
    (c : OracleComp spec (Choice .counterpart role X B))
    (k : ∀ x, A x → B x → WriterT (List (QueriesAt spec root)) (OracleComp spec) R)
    {r : R × List (QueriesAt spec root)}
    (hr : r ∈ support ((step role .focalFirst
      (logMove env .focal p) (logMove env .counterpart c) k).run)) :
    ∃ x pn cn lp lc child, child ∈ support ((k x pn cn).run) ∧
      r = (child.1, ⟨env .empty, .prover, lp⟩ :: ⟨env .empty, .sampler, lc⟩ :: child.2) := by
  cases role <;>
    simp only [step, Schedule.seq, logMove, WriterT.run_bind, WriterT.run_mk,
      bind_map_left, _root_.map_bind, Functor.map_map, mem_support_bind_iff] at hr
  · obtain ⟨vp, _, vc, _, h⟩ := hr
    obtain ⟨child, hc, heq⟩ := mem_support_map_peel _ _ h
    exact ⟨vp.1.1, vp.1.2, vc.1 vp.1.1, vp.2, vc.2, child, hc, heq⟩
  · obtain ⟨vp, _, vc, _, h⟩ := hr
    obtain ⟨child, hc, heq⟩ := mem_support_map_peel _ _ h
    exact ⟨vc.1.1, vp.1 vc.1.1, vc.1.2, vp.2, vc.2, child, hc, heq⟩

/-- Run two strategies whose actions are wrapped by `logMove`. The partial transcript of every
logged entry is a prefix of the whole transcript of the run, embedded by `env`. The embedding
`env` places the partial transcripts of the rest of the protocol inside the root protocol, and it
must preserve prefixes (`preserves`). -/
theorem mapMovesWith_before_le {ι : Type} {spec : OracleSpec ι}
    {root : OracleProtocol} :
    (protocol : OracleProtocol) → {OutP OutC : Generic.Transcript oracleRoles protocol → Type} →
    (env : PartialTranscript oracleRoles protocol → PartialTranscript oracleRoles root) →
    (preserves : ∀ h k, Le h k → Nonempty (Le (env h) (env k))) →
    (p : Focal oracleRoles (OracleComp spec) protocol OutP) →
    (c : Counterpart oracleRoles (OracleComp spec) protocol OutC) →
    {r : ((tr : Generic.Transcript oracleRoles protocol) × OutP tr × OutC tr) ×
      List (QueriesAt spec root)} →
    r ∈ support ((Interaction.TwoParty.Lens.run protocol
      (MoveInstrumentation.mapMovesWith
        (C := fun t => PartialTranscript oracleRoles t → PartialTranscript oracleRoles root)
        (@logMove ι spec root) (@embedAfterMove root) env .focal p)
      (MoveInstrumentation.mapMovesWith
        (C := fun t => PartialTranscript oracleRoles t → PartialTranscript oracleRoles root)
        (@logMove ι spec root) (@embedAfterMove root) env .counterpart c)).run) →
    (entry : QueriesAt spec root) → entry ∈ r.2 →
      Nonempty (Le entry.before (env (ofTranscript protocol r.1.1)))
  | .pure leaf, _, _, env, preserves, p, c, r, hr, entry, hp => by
    cases leaf
    simp only [MoveInstrumentation.mapMovesWith, FreeM.pure_eq_pure, run_done,
      logMove, WriterT.run_bind, WriterT.run_mk, WriterT.run_pure,
      bind_map_left, _root_.map_bind, Functor.map_map,
      mem_support_bind_iff] at hr
    obtain ⟨vp, _, vc, _, heq⟩ := hr
    simp only [LawfulApplicative.map_pure, mem_support_pure_iff] at heq
    subst r
    simp only [List.empty_eq, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact preserves _ _ (.empty _)
  | .liftBind a next, _, _, env, preserves, p, c, r, hr, entry, hp => by
    rw [run_node] at hr
    simp only [MoveInstrumentation.mapMovesWith, step_map_left, step_map_right] at hr
    obtain ⟨x, pn, cn, lp, lc, child, hc, heq⟩ := mem_support_logMove env _ _ _ _ hr
    simp only [WriterT.run_bind, WriterT.run_pure, LawfulApplicative.map_pure,
      mem_support_bind_iff, mem_support_pure_iff, List.empty_eq, List.append_nil] at hc
    obtain ⟨result, hresult, hchild⟩ := hc
    subst child
    subst r
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · exact preserves _ _ (.empty _)
    · exact preserves _ _ (.empty _)
    · exact mapMovesWith_before_le (next (oracleRoles.toFunB a x))
        (embedAfterMove a next x env) (fun h k e => preserves _ _ (.cons x e))
        pn cn hresult entry hp

/-- The partial transcript of every entry that `runLoggingMoves` logs is a prefix of the whole
transcript of the run. -/
theorem runLoggingMoves_before_le {ι : Type} {spec : OracleSpec ι}
    (protocol : OracleProtocol) {OutP OutC : Generic.Transcript oracleRoles protocol → Type}
    (p : Focal oracleRoles (OracleComp spec) protocol OutP)
    (c : Counterpart oracleRoles (OracleComp spec) protocol OutC)
    {r : ((tr : Generic.Transcript oracleRoles protocol) × OutP tr × OutC tr) × List (QueriesAt spec
      protocol)}
    (hr : r ∈ support (runLoggingMoves protocol p c))
    (entry : QueriesAt spec protocol) (hp : entry ∈ r.2) :
    Nonempty (Le entry.before (ofTranscript protocol r.1.1)) :=
  mapMovesWith_before_le protocol id (fun _ _ e => ⟨e⟩) p c hr entry hp

end PartialTranscript

/-! ### The oracles available at an entry -/

namespace QueriesAt

/-- The bundle available at this entry: the one available at its partial transcript. -/
abbrev availableContext {ι : Type} {spec : OracleSpec ι} {protocol : OracleProtocol}
    (entry : QueriesAt spec protocol) (inputOracles : OracleBundle) :=
  entry.before.availableBundle inputOracles

/-- The input data and the oracle messages already sent give data for this entry's available
bundle. -/
def availableData {ι : Type} {spec : OracleSpec ι} {protocol : OracleProtocol}
    (entry : QueriesAt spec protocol) (inputOracles : OracleBundle) (input : inputOracles.Data) :
    (entry.availableContext inputOracles).Data :=
  (input, PartialTranscript.sentOracleMessages entry.before)

/-- The oracle map from the bundle available at the later entry `later` to the bundle available
at `entry`, when the partial transcript of `later` continues that of `entry`. It is
`PartialTranscript.availableMap` at the two partial transcripts. -/
def availableMap {ι : Type} {spec : OracleSpec ι} {protocol : OracleProtocol}
    (entry later : QueriesAt spec protocol) (inputOracles : OracleBundle)
    (e : PartialTranscript.Le entry.before later.before) :
    OracleMap (later.availableContext inputOracles) (entry.availableContext inputOracles) :=
  PartialTranscript.availableMap inputOracles e

end QueriesAt

/-! ### Entries of a verifier run -/

namespace OracleVerifier

/-- The partial transcript of every entry in the queries by move of a run, including the decision,
is a prefix of the whole transcript of the run. -/
theorem runWithQueriesByMove_before_le {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol : OracleProtocol} {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
    {outputOracles : Path protocol → OracleBundle}
    {ProverOut : Generic.Transcript oracleRoles protocol → Type}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles) (stmt : StmtIn)
      (input : inputOracles.Data)
    (prover : Generic.Prover oracleRoles (unifSpec + ambient) protocol ProverOut) {r : QueriesByMove
      V
      ProverOut}
    (hr : r ∈ support (V.runWithQueriesByMove stmt input prover))
    (entry : QueriesAt ambient protocol) (hp : entry ∈ r.withDecision) :
    Nonempty (PartialTranscript.Le entry.before
      (PartialTranscript.ofTranscript protocol r.outcome.1)) := by
  simp only [runWithQueriesByMove, executeWith, _root_.map_bind, LawfulApplicative.map_pure,
    bind_map_left,
    mem_support_bind_iff, mem_support_pure_iff] at hr
  obtain ⟨entries, hi, decision, _, heq⟩ := hr
  subst r
  simp only [QueriesByMove.withDecision, List.mem_append, List.mem_singleton] at hp
  rcases hp with hp | rfl
  · obtain ⟨raw, hraw, heq⟩ := List.mem_map.mp hp
    subst entry
    obtain ⟨original, hmem, rfl⟩ := List.mem_map.mp hraw
    exact PartialTranscript.runLoggingMoves_before_le protocol _ _ hi original hmem
  · exact ⟨PartialTranscript.Le.refl _⟩

/-- An oracle message sent before an entry of the run is still sent at the decision. -/
theorem isSent_at_decision {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol : OracleProtocol} {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
    {outputOracles : Path protocol → OracleBundle}
    {ProverOut : Generic.Transcript oracleRoles protocol → Type}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles) (stmt : StmtIn)
      (input : inputOracles.Data)
    (prover : Generic.Prover oracleRoles (unifSpec + ambient) protocol ProverOut) {r : QueriesByMove
      V
      ProverOut}
    (hr : r ∈ support (V.runWithQueriesByMove stmt input prover))
    (entry : QueriesAt ambient protocol) (hp : entry ∈ r.withDecision) {n : Node protocol}
    (sent : entry.before.IsSent n) : r.decision.before.IsSent n := by
  obtain ⟨e⟩ := V.runWithQueriesByMove_before_le stmt input prover hr entry hp
  exact sent.mono e

/-- The partial transcript of every entry in the ambient queries by move of a run, including the
decision, is a prefix of the whole transcript of the run. -/
theorem runWithAmbientQueriesByMove_before_le {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι}
    {protocol : OracleProtocol} {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
    {outputOracles : Path protocol → OracleBundle}
    {ProverOut : Generic.Transcript oracleRoles protocol → Type}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles) (stmt : StmtIn)
      (input : inputOracles.Data)
    (prover : Generic.Prover oracleRoles (unifSpec + ambient) protocol ProverOut) {r :
      AmbientQueriesByMove
      V ProverOut}
    (hr : r ∈ support (V.runWithAmbientQueriesByMove stmt input prover))
    (entry : QueriesAt ambient protocol) (hp : entry ∈ r.withDecision) :
    Nonempty (PartialTranscript.Le entry.before
      (PartialTranscript.ofTranscript protocol r.outcome.1)) := by
  simp only [runWithAmbientQueriesByMove, executeWith, _root_.map_bind, LawfulApplicative.map_pure,
    bind_map_left,
    mem_support_bind_iff, mem_support_pure_iff] at hr
  obtain ⟨entries, hi, decision, _, heq⟩ := hr
  subst r
  simp only [AmbientQueriesByMove.withDecision, List.mem_append, List.mem_singleton] at hp
  rcases hp with hp | rfl
  · obtain ⟨raw, hraw, heq⟩ := List.mem_map.mp hp
    subst entry
    obtain ⟨original, hmem, rfl⟩ := List.mem_map.mp hraw
    exact PartialTranscript.runLoggingMoves_before_le protocol _ _ hi original hmem
  · exact ⟨PartialTranscript.Le.refl _⟩

end OracleVerifier
end Interactive
