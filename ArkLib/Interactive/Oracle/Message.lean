/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.ProtocolSpec
public import ArkLib.Relation.OracleBundle
public import VCVio.OracleComp.SimSemantics.QueryImpl.Compose

/-!
# Oracle messages of a run

In an IOP the verifier's decision may query every oracle message the prover sent. Which oracle
messages exist depends on the run, since public messages may change the rest of the protocol.
This file collects them for one path of the protocol spec.

The oracle messages of a run are the values the prover sent at the oracle nodes on its path of the
protocol spec. `oracleMessageBundle protocol path` collects their types and query interfaces into
one oracle bundle, and `oracleMessages protocol tr` reads their values off a full transcript. The
verifier queries this bundle and never reads the values (`ArkLib.Interactive.Oracle.Verifier`).

On an appended protocol `protocol₁.append protocol₂`, the oracle messages of a path are those of
its prefix path followed by those of its suffix path. Two oracle maps convert between the bundle of
the appended path and the bundles of its two parts, and the remaining statements show that the two
maps are inverse and agree with the oracle messages of an appended transcript.

## Main definitions

* `OracleMessageIndex protocol path`, `OracleMessage protocol path`: the oracle nodes on the path
  `path`, and the type of the message sent at each.
* `oracleMessageBundle protocol path`: the oracle messages on `path` as one oracle bundle, with
  query specification `oracleMessageSpec protocol path`.
* `oracleMessages protocol tr`: the oracle messages of the full transcript `tr`.
* `oracleMessageImpl protocol tr`: the answers to queries to the oracle messages, read off `tr`.
* `viewMessages protocol tr`: the oracle messages of `tr`, at the path of its view.
* `viewMessageImpl protocol tr`: the answers to queries to the oracle messages, at the path of the
  view of `tr`.
* `oracleMessageBundle_append`, `oracleMessageBundle_split`: the oracle maps between the bundle
  of an appended path and the bundles of its two parts.
* `PathWithOracleMessages protocol`: a path of `protocol` together with data for its oracle
  messages.

## Main statements

* `oracleMessageBundle_split_append`, `oracleMessageBundle_append_split`: the two oracle maps
  are inverse on data.
* `oracleMessages_append`: the oracle messages of an appended transcript are those of its two
  parts, combined by `oracleMessageBundle_append`.
* `oracleMessageImpl_append`: the same statement for the answers to the oracle-message queries.
* `viewMessages_eq`, `viewMessageImpl_eq`: the oracle messages and their answers at the view's
  path are those of the transcript.
-/

@[expose] public section

universe v v'

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp


/-- The indices of the oracle messages on a completed path of the protocol spec: one index for each
oracle node on the path, in the order of the path. -/
@[implicit_reducible]
def OracleMessageIndex : (protocol : OracleProtocolSpec) → Path protocol → Type
  | .pure _, _ => PEmpty
  | .liftBind (.message _) next, ⟨x, path'⟩ => OracleMessageIndex (next x) path'
  | .liftBind (.challenge _) next, ⟨x, path'⟩ => OracleMessageIndex (next x) path'
  | .liftBind (.oracle _ _) next, ⟨x, path'⟩ => PUnit ⊕ OracleMessageIndex (next x) path'

/-- The type of the oracle message at each oracle node of a completed path: the type `X` of the
node `oracle X I`. -/
@[implicit_reducible]
def OracleMessage : (protocol : OracleProtocolSpec) → (path' : Path protocol) → OracleMessageIndex
    protocol path' → Type
  | .pure _, _ => fun i => i.elim
  | .liftBind (.message _) next, ⟨x, path'⟩ => OracleMessage (next x) path'
  | .liftBind (.challenge _) next, ⟨x, path'⟩ => OracleMessage (next x) path'
  | .liftBind (.oracle X _) next, ⟨x, path'⟩ =>
    Sum.elim (fun _ => X) (OracleMessage (next x) path')

/-- The oracle messages on a completed path as one oracle bundle. Each oracle node adds its
message, with its query interface, on the left of the bundle of the rest of the path. A path with
no oracle node gives the empty bundle. -/
@[implicit_reducible]
def oracleMessageBundle : (protocol : OracleProtocolSpec) → Path protocol → OracleBundle
  | .pure _, _ => OracleBundle.empty
  | .liftBind (.message _) next, ⟨x, path'⟩ => oracleMessageBundle (next x) path'
  | .liftBind (.challenge _) next, ⟨x, path'⟩ => oracleMessageBundle (next x) path'
  | .liftBind (.oracle X I) next, ⟨x, path'⟩ =>
    (OracleBundle.of X I).sum (oracleMessageBundle (next x) path')

/-- The query specification of the oracle messages on a completed path. -/
abbrev oracleMessageSpec (protocol : OracleProtocolSpec) (path : Path protocol) :=
    (oracleMessageBundle
    protocol path).spec

/-- The oracle messages of the full transcript `tr`, in the order of the oracle nodes, as data of
the bundle at `tr.path`. -/
def oracleMessages : (protocol : OracleProtocolSpec) → (tr : OracleTranscript protocol) →
    (oracleMessageBundle protocol tr.path).Data
  | .pure _, _ => ()
  | .liftBind (.message _) next, ⟨x, tr⟩ => oracleMessages (next x) tr
  | .liftBind (.challenge _) next, ⟨_, tr⟩ => oracleMessages (next ⟨⟩) tr
  | .liftBind (.oracle _ _) next, ⟨x, tr⟩ => (x, oracleMessages (next ⟨⟩) tr)

/-- Answer the queries to the oracle messages on the path of `tr` from the messages recorded in
`tr`. A run answers the decision's queries to the oracle messages in this way. -/
def oracleMessageImpl (protocol : OracleProtocolSpec) (tr : OracleTranscript protocol) :
    QueryImpl (oracleMessageSpec protocol tr.path) Id :=
  (oracleMessageBundle protocol tr.path).answer (oracleMessages protocol tr)

/-- The oracle messages of an appended path in terms of those of its two parts, as an oracle map
from the bundles of the two parts to the bundle of the appended path. Its data map puts the
prefix's messages before the suffix's, and it answers each query by the same query to the part
where that message was sent. -/
def oracleMessageBundle_append : (protocol₁ : OracleProtocolSpec) →
    (protocol₂ : Path protocol₁ → OracleProtocolSpec) →
    (path₁ : Path protocol₁) → (path₂ : Path (protocol₂ path₁)) →
    OracleMap ((oracleMessageBundle protocol₁ path₁).sum (oracleMessageBundle (protocol₂ path₁)
      path₂))
      (oracleMessageBundle (protocol₁.append protocol₂) (Path.append protocol₁ protocol₂ path₁
        path₂))
  | .pure _, _, ⟨⟩, _ => OracleMap.snd OracleBundle.empty _
  | .liftBind (.message _) next, protocol₂, ⟨x, path₁⟩, path₂ =>
    oracleMessageBundle_append (next x) (fun path' => protocol₂ ⟨x, path'⟩) path₁ path₂
  | .liftBind (.challenge _) next, protocol₂, ⟨x, path₁⟩, path₂ =>
    oracleMessageBundle_append (next x) (fun path' => protocol₂ ⟨x, path'⟩) path₁ path₂
  | .liftBind (.oracle X I) next, protocol₂, ⟨x, path₁⟩, path₂ =>
    ((OracleMap.id (OracleBundle.of X I)).par
      (oracleMessageBundle_append (next x) (fun path' => protocol₂ ⟨x, path'⟩) path₁ path₂)).comp
      (OracleMap.sumAssoc (OracleBundle.of X I)
        (oracleMessageBundle (next x) path₁) (oracleMessageBundle (protocol₂ ⟨x, path₁⟩) path₂))

/-- The inverse of `oracleMessageBundle_append`: the oracle map from the bundle of an appended path
to the bundles of its two parts. Its data map splits the messages into those of each part, and it
answers a query to either part by the same query to the appended path. -/
def oracleMessageBundle_split : (protocol₁ : OracleProtocolSpec) →
    (protocol₂ : Path protocol₁ → OracleProtocolSpec) →
    (path₁ : Path protocol₁) → (path₂ : Path (protocol₂ path₁)) →
    OracleMap (oracleMessageBundle (protocol₁.append protocol₂) (Path.append protocol₁ protocol₂
      path₁ path₂))
      ((oracleMessageBundle protocol₁ path₁).sum (oracleMessageBundle (protocol₂ path₁) path₂))
  | .pure _, _, ⟨⟩, _ => OracleMap.emptyLeft _
  | .liftBind (.message _) next, protocol₂, ⟨x, path₁⟩, path₂ =>
    oracleMessageBundle_split (next x) (fun path => protocol₂ ⟨x, path⟩) path₁ path₂
  | .liftBind (.challenge _) next, protocol₂, ⟨x, path₁⟩, path₂ =>
    oracleMessageBundle_split (next x) (fun path => protocol₂ ⟨x, path⟩) path₁ path₂
  | .liftBind (.oracle X I) next, protocol₂, ⟨x, path₁⟩, path₂ =>
    (OracleMap.sumAssocSymm (OracleBundle.of X I)
      (oracleMessageBundle (next x) path₁) (oracleMessageBundle (protocol₂ ⟨x, path₁⟩) path₂)).comp
      ((OracleMap.id (OracleBundle.of X I)).par
        (oracleMessageBundle_split (next x) (fun path => protocol₂ ⟨x, path⟩) path₁ path₂))

/-- Combining the oracle messages of the two parts with `oracleMessageBundle_append` and then
splitting them with `oracleMessageBundle_split` gives back the messages of the two parts. -/
theorem oracleMessageBundle_split_append : (protocol₁ : OracleProtocolSpec) →
    (protocol₂ : Path protocol₁ → OracleProtocolSpec) → (path₁ : Path protocol₁) → (path₂ : Path
      (protocol₂ path₁)) →
    (x : ((oracleMessageBundle protocol₁ path₁).sum (oracleMessageBundle (protocol₂ path₁)
      path₂)).Data) →
    (oracleMessageBundle_split protocol₁ protocol₂ path₁ path₂).f ((oracleMessageBundle_append
      protocol₁ protocol₂ path₁ path₂).f x) = x
  | .pure _, _, ⟨⟩, _, ⟨⟨⟩, _⟩ => rfl
  | .liftBind (.message _) next, protocol₂, ⟨x, path₁⟩, path₂, data =>
    oracleMessageBundle_split_append (next x) (fun path' => protocol₂ ⟨x, path'⟩) path₁ path₂ data
  | .liftBind (.challenge _) next, protocol₂, ⟨x, path₁⟩, path₂, data =>
    oracleMessageBundle_split_append (next x) (fun path' => protocol₂ ⟨x, path'⟩) path₁ path₂ data
  | .liftBind (.oracle _ _) next, protocol₂, ⟨x, path₁⟩, path₂, ⟨⟨a, b⟩, c⟩ => by
    have ih := oracleMessageBundle_split_append (next x) (fun path' => protocol₂ ⟨x, path'⟩)
      path₁ path₂ (b, c)
    change ((a, ((oracleMessageBundle_split (next x) (fun path' => protocol₂ ⟨x, path'⟩)
      path₁ path₂).f
        ((oracleMessageBundle_append (next x) (fun path' => protocol₂ ⟨x, path'⟩) path₁ path₂).f
          (b, c))).1),
      ((oracleMessageBundle_split (next x) (fun path' => protocol₂ ⟨x, path'⟩) path₁ path₂).f
        ((oracleMessageBundle_append (next x) (fun path' => protocol₂ ⟨x, path'⟩) path₁ path₂).f
          (b, c))).2) =
      ((a, b), c)
    rw [ih]

/-- Splitting the oracle messages of an appended path with `oracleMessageBundle_split` and then
combining them with `oracleMessageBundle_append` gives back the original messages. -/
theorem oracleMessageBundle_append_split : (protocol₁ : OracleProtocolSpec) →
    (protocol₂ : Path protocol₁ → OracleProtocolSpec) → (path₁ : Path protocol₁) → (path₂ : Path
      (protocol₂ path₁)) →
    (x : (oracleMessageBundle (protocol₁.append protocol₂) (Path.append protocol₁ protocol₂ path₁
      path₂)).Data) →
    (oracleMessageBundle_append protocol₁ protocol₂ path₁ path₂).f ((oracleMessageBundle_split
      protocol₁ protocol₂ path₁ path₂).f x) = x
  | .pure _, _, ⟨⟩, _, _ => rfl
  | .liftBind (.message _) next, protocol₂, ⟨x, path₁⟩, path₂, data =>
    oracleMessageBundle_append_split (next x) (fun path' => protocol₂ ⟨x, path'⟩) path₁ path₂ data
  | .liftBind (.challenge _) next, protocol₂, ⟨x, path₁⟩, path₂, data =>
    oracleMessageBundle_append_split (next x) (fun path' => protocol₂ ⟨x, path'⟩) path₁ path₂ data
  | .liftBind (.oracle _ _) next, protocol₂, ⟨x, path₁⟩, path₂, data =>
    Prod.ext rfl (oracleMessageBundle_append_split (next x) (fun path' => protocol₂ ⟨x, path'⟩)
      path₁ path₂ data.2)

/-- A completed path of the protocol spec paired with data for the oracle messages at its oracle
nodes. -/
abbrev PathWithOracleMessages (protocol : OracleProtocolSpec) :=
  (path' : Path protocol) × (oracleMessageBundle protocol path').Data

/-- Put one move in front of a path with oracle messages. A public message `x` extends the path by
`x`. A challenge and an oracle message extend the path by a marker, and an oracle message `x` is
also put in front of the oracle messages. -/
def PathWithOracleMessages.prepend : (a : OraclePos) →
    (next : OraclePoly.B a → OracleProtocolSpec) →
    (x : Move oracleRoles a) → PathWithOracleMessages (next (oracleRoles.toFunB a x)) →
      PathWithOracleMessages (.liftBind a next)
  | .message _, _, x, ⟨path', data⟩ => ⟨⟨x, path'⟩, data⟩
  | .challenge _, _, _, ⟨path', data⟩ => ⟨⟨⟨⟩, path'⟩, data⟩
  | .oracle _ _, _, x, ⟨path', data⟩ => ⟨⟨⟨⟩, path'⟩, (x, data)⟩

/-- The oracle messages of the full transcript `tr`, as data of the bundle at the path of its view
`toView protocol tr`. A decision on that view queries this bundle. The view has the path of `tr`
only by a proof (`toView_path`), so this definition reads the messages off `tr` by the recursion
of `oracleMessages`, at the view's path. `viewMessages_eq` relates the two. -/
def viewMessages : (protocol : OracleProtocolSpec) → (tr : OracleTranscript protocol) →
    (oracleMessageBundle protocol (toView protocol tr).path).Data
  | .pure _, _ => ()
  | .liftBind (.message _) next, ⟨x, tr⟩ => viewMessages (next x) tr
  | .liftBind (.challenge _) next, ⟨_, tr⟩ => viewMessages (next ⟨⟩) tr
  | .liftBind (.oracle _ _) next, ⟨x, tr⟩ => (x, viewMessages (next ⟨⟩) tr)

/-- The oracle messages at the view's path are the oracle messages of the transcript. The two
sides are paired with their paths because the paths agree only propositionally. -/
theorem viewMessages_eq : (protocol : OracleProtocolSpec) → (tr : OracleTranscript protocol) →
    (⟨(toView protocol tr).path, viewMessages protocol tr⟩ : PathWithOracleMessages protocol) =
      ⟨tr.path, oracleMessages protocol tr⟩
  | .pure _, _ => rfl
  | .liftBind (.message _) next, ⟨x, tr⟩ =>
    congrArg (PathWithOracleMessages.prepend (.message _) next x) (viewMessages_eq (next x) tr)
  | .liftBind (.challenge _) next, ⟨x, tr⟩ =>
    congrArg (PathWithOracleMessages.prepend (.challenge _) next x)
      (viewMessages_eq (next ⟨⟩) tr)
  | .liftBind (.oracle _ I) next, ⟨x, tr⟩ =>
    congrArg (PathWithOracleMessages.prepend (.oracle _ I) next x)
      (viewMessages_eq (next ⟨⟩) tr)

/-- Answer the queries to the oracle messages on the path of the view of `tr` from the messages
recorded in `tr`. A run answers the decision's queries to the oracle messages in this way.
`viewMessageImpl_eq` relates it to `oracleMessageImpl`. -/
def viewMessageImpl (protocol : OracleProtocolSpec) (tr : OracleTranscript protocol) :
    QueryImpl (oracleMessageSpec protocol (toView protocol tr).path) Id :=
  (oracleMessageBundle protocol (toView protocol tr).path).answer (viewMessages protocol tr)

/-- The answers at the view's path are the answers at the transcript's path. The two sides are
paired with their paths because the paths agree only propositionally. -/
theorem viewMessageImpl_eq (protocol : OracleProtocolSpec) (tr : OracleTranscript protocol) :
    (⟨(toView protocol tr).path, viewMessageImpl protocol tr⟩ :
      (path : Path protocol) × QueryImpl (oracleMessageSpec protocol path) Id) =
      ⟨tr.path, oracleMessageImpl protocol tr⟩ :=
  congrArg (fun d : PathWithOracleMessages protocol =>
      (⟨d.1, (oracleMessageBundle protocol d.1).answer d.2⟩ :
        (path : Path protocol) × QueryImpl (oracleMessageSpec protocol path) Id))
    (viewMessages_eq protocol tr)

/-- The path and the oracle messages of an appended transcript are the appended path and the
oracle messages of the two parts, combined by `oracleMessageBundle_append`. The two sides are
paired with their paths because the paths agree only propositionally. -/
theorem oracleMessages_append : (protocol₁ : OracleProtocolSpec) →
    (protocol₂ : Path protocol₁ → OracleProtocolSpec) → (tr₁ : OracleTranscript protocol₁) →
    (tr₂ : OracleTranscript (protocol₂ tr₁.path)) →
    (⟨Generic.Transcript.path (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂),
      oracleMessages (protocol₁.append protocol₂)
        (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)⟩ :
        PathWithOracleMessages (protocol₁.append protocol₂)) =
      ⟨Path.append protocol₁ protocol₂ tr₁.path tr₂.path,
        (oracleMessageBundle_append protocol₁ protocol₂ tr₁.path tr₂.path).f
          (oracleMessages protocol₁ tr₁, oracleMessages _ tr₂)⟩
  | .pure _, _, ⟨⟩, _ => rfl
  | .liftBind (.message _) next, protocol₂, ⟨x, tr₁⟩, tr₂ =>
    congrArg (PathWithOracleMessages.prepend (.message _) (fun b =>
      (next b).append (fun path => protocol₂ ⟨b, path⟩)) x)
      (oracleMessages_append (next x) (fun path => protocol₂ ⟨x, path⟩) tr₁ tr₂)
  | .liftBind (.challenge _) next, protocol₂, ⟨x, tr₁⟩, tr₂ =>
    congrArg (PathWithOracleMessages.prepend (.challenge _) (fun b =>
      (next b).append (fun path => protocol₂ ⟨b, path⟩)) x)
      (oracleMessages_append (next ⟨⟩) (fun path => protocol₂ ⟨⟨⟩, path⟩) tr₁ tr₂)
  | .liftBind (.oracle _ I) next, protocol₂, ⟨x, tr₁⟩, tr₂ =>
    congrArg (PathWithOracleMessages.prepend (.oracle _ I) (fun b =>
      (next b).append (fun path => protocol₂ ⟨b, path⟩)) x)
      (oracleMessages_append (next ⟨⟩) (fun path => protocol₂ ⟨⟨⟩, path⟩) tr₁ tr₂)

/-- On an appended transcript, the oracle-message queries are answered as follows: send each query
through `oracleMessageBundle_append` to the part where the message was sent, and answer it there
from that part's transcript. As in `oracleMessages_append`, both sides are paired with their
paths. -/
theorem oracleMessageImpl_append (protocol₁ : OracleProtocolSpec)
    (protocol₂ : Path protocol₁ → OracleProtocolSpec) (tr₁ : OracleTranscript protocol₁)
    (tr₂ : OracleTranscript (protocol₂ tr₁.path)) :
    (⟨Generic.Transcript.path (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂),
      oracleMessageImpl (protocol₁.append protocol₂)
        (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)⟩ :
      (path : Path (protocol₁.append protocol₂)) × QueryImpl (oracleMessageSpec (protocol₁.append
        protocol₂) path) Id) =
    ⟨Path.append protocol₁ protocol₂ tr₁.path tr₂.path,
      QueryImpl.compose
        (((oracleMessageBundle protocol₁ tr₁.path).sum (oracleMessageBundle _ tr₂.path)).answer
          (oracleMessages protocol₁ tr₁, oracleMessages _ tr₂))
        (oracleMessageBundle_append protocol₁ protocol₂ tr₁.path tr₂.path).impl⟩ := by
  have h := congrArg
    (fun d : PathWithOracleMessages (protocol₁.append protocol₂) =>
      (⟨d.1, (oracleMessageBundle (protocol₁.append protocol₂) d.1).answer d.2⟩ :
        (path : Path (protocol₁.append protocol₂)) × QueryImpl (oracleMessageSpec (protocol₁.append
          protocol₂) path) Id))
    (oracleMessages_append protocol₁ protocol₂ tr₁ tr₂)
  refine h.trans ?_
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact (QueryImpl.ext ((oracleMessageBundle_append protocol₁ protocol₂ _ _).law _)).symm

end Interactive
