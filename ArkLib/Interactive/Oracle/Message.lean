/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.Protocol
public import ArkLib.Relation.OracleBundle
public import VCVio.OracleComp.SimSemantics.QueryImpl.Compose

/-!
# Oracle messages of a run

In an IOP the verifier's decision may query every oracle message the prover sent. Which oracle
messages exist depends on the run, since public messages may change the rest of the protocol.
This file collects them for one shape path.

The oracle messages of a run are the values the prover sent at the oracle nodes on its shape
path. `oracleMessageBundle s p` collects their types and query interfaces into one oracle bundle,
and `oracleMessages s tr` reads their values off a full transcript. The verifier queries this
bundle and never reads the values (`ArkLib.Interactive.Oracle.Verifier`).

On an appended protocol `s₁.append s₂`, the oracle messages of a path are those of its prefix
path followed by those of its suffix path. Two oracle maps convert between the bundle of the
appended path and the bundles of its two parts, and the remaining statements show that the two
maps are inverse and agree with the oracle messages of an appended transcript.

## Main definitions

* `OracleMessageIndex s p`, `OracleMessage s p`: the oracle nodes on the path `p`, and the type of
  the message sent at each.
* `oracleMessageBundle s p`: the oracle messages on `p` as one oracle bundle, with query
  specification `oracleMessageSpec s p`.
* `oracleMessages s tr`: the oracle messages of the full transcript `tr`.
* `oracleMessageImpl s tr`: the answers to queries to the oracle messages, read off `tr`.
* `oracleMessageBundle_append`, `oracleMessageBundle_split`: the oracle maps between the bundle
  of an appended path and the bundles of its two parts.
* `PathWithOracleMessages s`: a path of `s` together with data for its oracle messages.

## Main statements

* `oracleMessageBundle_split_append`, `oracleMessageBundle_append_split`: the two oracle maps
  are inverse on data.
* `oracleMessages_append`: the oracle messages of an appended transcript are those of its two
  parts, combined by `oracleMessageBundle_append`.
* `oracleMessageImpl_append`: the same statement for the answers to the oracle-message queries.
-/

@[expose] public section

universe v v'

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle


/-- The indices of the oracle messages on a completed shape path: one index for each oracle node
on the path, in the order of the path. -/
@[implicit_reducible]
def OracleMessageIndex : (s : OracleProtocol) → Path s → Type
  | .pure _, _ => PEmpty
  | .liftBind (.message _) next, ⟨x, p⟩ => OracleMessageIndex (next x) p
  | .liftBind (.challenge _) next, ⟨x, p⟩ => OracleMessageIndex (next x) p
  | .liftBind (.oracle _ _) next, ⟨x, p⟩ => PUnit ⊕ OracleMessageIndex (next x) p

/-- The type of the oracle message at each oracle node of a completed path: the type `X` of the
node `oracle X I`. -/
@[implicit_reducible]
def OracleMessage : (s : OracleProtocol) → (p : Path s) → OracleMessageIndex s p → Type
  | .pure _, _ => fun i => i.elim
  | .liftBind (.message _) next, ⟨x, p⟩ => OracleMessage (next x) p
  | .liftBind (.challenge _) next, ⟨x, p⟩ => OracleMessage (next x) p
  | .liftBind (.oracle X _) next, ⟨x, p⟩ =>
    Sum.elim (fun _ => X) (OracleMessage (next x) p)

/-- The oracle messages on a completed path as one oracle bundle. Each oracle node adds its
message, with its query interface, on the left of the bundle of the rest of the path. A path with
no oracle node gives the empty bundle. -/
@[implicit_reducible]
def oracleMessageBundle : (s : OracleProtocol) → Path s → OracleBundle
  | .pure _, _ => OracleBundle.empty
  | .liftBind (.message _) next, ⟨x, p⟩ => oracleMessageBundle (next x) p
  | .liftBind (.challenge _) next, ⟨x, p⟩ => oracleMessageBundle (next x) p
  | .liftBind (.oracle X I) next, ⟨x, p⟩ =>
    (OracleBundle.of X I).sum (oracleMessageBundle (next x) p)

/-- The query specification of the oracle messages on a completed path. -/
abbrev oracleMessageSpec (s : OracleProtocol) (p : Path s) := (oracleMessageBundle s p).spec

/-- The oracle messages of the full transcript `tr`, in the order of the oracle nodes, as data of
the bundle at `tr.path`. -/
def oracleMessages : (s : OracleProtocol) → (tr : Transcript oracleRoles s) →
    (oracleMessageBundle s tr.path).Data
  | .pure _, _ => ()
  | .liftBind (.message _) next, ⟨x, tr⟩ => oracleMessages (next x) tr
  | .liftBind (.challenge _) next, ⟨_, tr⟩ => oracleMessages (next ⟨⟩) tr
  | .liftBind (.oracle _ _) next, ⟨x, tr⟩ => (x, oracleMessages (next ⟨⟩) tr)

/-- Answer the queries to the oracle messages on the path of `tr` from the messages recorded in
`tr`. A run answers the decision's queries to the oracle messages in this way. -/
def oracleMessageImpl (s : OracleProtocol) (tr : Transcript oracleRoles s) :
    QueryImpl (oracleMessageSpec s tr.path) Id :=
  (oracleMessageBundle s tr.path).answer (oracleMessages s tr)

/-- The oracle messages of an appended path in terms of those of its two parts, as an oracle map
from the bundles of the two parts to the bundle of the appended path. Its data map puts the
prefix's messages before the suffix's, and it answers each query by the same query to the part
where that message was sent. -/
def oracleMessageBundle_append : (s₁ : OracleProtocol) →
    (s₂ : Path s₁ → OracleProtocol) →
    (p₁ : Path s₁) → (p₂ : Path (s₂ p₁)) →
    OracleMap ((oracleMessageBundle s₁ p₁).sum (oracleMessageBundle (s₂ p₁) p₂))
      (oracleMessageBundle (s₁.append s₂) (Path.append s₁ s₂ p₁ p₂))
  | .pure _, _, ⟨⟩, _ => OracleMap.snd OracleBundle.empty _
  | .liftBind (.message _) next, s₂, ⟨x, p₁⟩, p₂ =>
    oracleMessageBundle_append (next x) (fun p => s₂ ⟨x, p⟩) p₁ p₂
  | .liftBind (.challenge _) next, s₂, ⟨x, p₁⟩, p₂ =>
    oracleMessageBundle_append (next x) (fun p => s₂ ⟨x, p⟩) p₁ p₂
  | .liftBind (.oracle X I) next, s₂, ⟨x, p₁⟩, p₂ =>
    ((OracleMap.id (OracleBundle.of X I)).par
      (oracleMessageBundle_append (next x) (fun p => s₂ ⟨x, p⟩) p₁ p₂)).comp
      (OracleMap.sumAssoc (OracleBundle.of X I)
        (oracleMessageBundle (next x) p₁) (oracleMessageBundle (s₂ ⟨x, p₁⟩) p₂))

/-- The inverse of `oracleMessageBundle_append`: the oracle map from the bundle of an appended path
to the bundles of its two parts. Its data map splits the messages into those of each part, and it
answers a query to either part by the same query to the appended path. -/
def oracleMessageBundle_split : (s₁ : OracleProtocol) →
    (s₂ : Path s₁ → OracleProtocol) →
    (p₁ : Path s₁) → (p₂ : Path (s₂ p₁)) →
    OracleMap (oracleMessageBundle (s₁.append s₂) (Path.append s₁ s₂ p₁ p₂))
      ((oracleMessageBundle s₁ p₁).sum (oracleMessageBundle (s₂ p₁) p₂))
  | .pure _, _, ⟨⟩, _ => OracleMap.emptyLeft _
  | .liftBind (.message _) next, s₂, ⟨x, p₁⟩, p₂ =>
    oracleMessageBundle_split (next x) (fun p => s₂ ⟨x, p⟩) p₁ p₂
  | .liftBind (.challenge _) next, s₂, ⟨x, p₁⟩, p₂ =>
    oracleMessageBundle_split (next x) (fun p => s₂ ⟨x, p⟩) p₁ p₂
  | .liftBind (.oracle X I) next, s₂, ⟨x, p₁⟩, p₂ =>
    (OracleMap.sumAssocSymm (OracleBundle.of X I)
      (oracleMessageBundle (next x) p₁) (oracleMessageBundle (s₂ ⟨x, p₁⟩) p₂)).comp
      ((OracleMap.id (OracleBundle.of X I)).par
        (oracleMessageBundle_split (next x) (fun p => s₂ ⟨x, p⟩) p₁ p₂))

/-- Combining the oracle messages of the two parts with `oracleMessageBundle_append` and then
splitting them with `oracleMessageBundle_split` gives back the messages of the two parts. -/
theorem oracleMessageBundle_split_append : (s₁ : OracleProtocol) →
    (s₂ : Path s₁ → OracleProtocol) → (p₁ : Path s₁) → (p₂ : Path (s₂ p₁)) →
    (x : ((oracleMessageBundle s₁ p₁).sum (oracleMessageBundle (s₂ p₁) p₂)).Data) →
    (oracleMessageBundle_split s₁ s₂ p₁ p₂).f ((oracleMessageBundle_append s₁ s₂ p₁ p₂).f x) = x
  | .pure _, _, ⟨⟩, _, ⟨⟨⟩, _⟩ => rfl
  | .liftBind (.message _) next, s₂, ⟨x, p₁⟩, p₂, data =>
    oracleMessageBundle_split_append (next x) (fun p => s₂ ⟨x, p⟩) p₁ p₂ data
  | .liftBind (.challenge _) next, s₂, ⟨x, p₁⟩, p₂, data =>
    oracleMessageBundle_split_append (next x) (fun p => s₂ ⟨x, p⟩) p₁ p₂ data
  | .liftBind (.oracle _ _) next, s₂, ⟨x, p₁⟩, p₂, ⟨⟨a, b⟩, c⟩ => by
    have ih := oracleMessageBundle_split_append (next x) (fun p => s₂ ⟨x, p⟩) p₁ p₂ (b, c)
    change ((a, ((oracleMessageBundle_split (next x) (fun p => s₂ ⟨x, p⟩) p₁ p₂).f
        ((oracleMessageBundle_append (next x) (fun p => s₂ ⟨x, p⟩) p₁ p₂).f (b, c))).1),
      ((oracleMessageBundle_split (next x) (fun p => s₂ ⟨x, p⟩) p₁ p₂).f
        ((oracleMessageBundle_append (next x) (fun p => s₂ ⟨x, p⟩) p₁ p₂).f (b, c))).2) =
      ((a, b), c)
    rw [ih]

/-- Splitting the oracle messages of an appended path with `oracleMessageBundle_split` and then
combining them with `oracleMessageBundle_append` gives back the original messages. -/
theorem oracleMessageBundle_append_split : (s₁ : OracleProtocol) →
    (s₂ : Path s₁ → OracleProtocol) → (p₁ : Path s₁) → (p₂ : Path (s₂ p₁)) →
    (x : (oracleMessageBundle (s₁.append s₂) (Path.append s₁ s₂ p₁ p₂)).Data) →
    (oracleMessageBundle_append s₁ s₂ p₁ p₂).f ((oracleMessageBundle_split s₁ s₂ p₁ p₂).f x) = x
  | .pure _, _, ⟨⟩, _, _ => rfl
  | .liftBind (.message _) next, s₂, ⟨x, p₁⟩, p₂, data =>
    oracleMessageBundle_append_split (next x) (fun p => s₂ ⟨x, p⟩) p₁ p₂ data
  | .liftBind (.challenge _) next, s₂, ⟨x, p₁⟩, p₂, data =>
    oracleMessageBundle_append_split (next x) (fun p => s₂ ⟨x, p⟩) p₁ p₂ data
  | .liftBind (.oracle _ _) next, s₂, ⟨x, p₁⟩, p₂, data =>
    Prod.ext rfl (oracleMessageBundle_append_split (next x) (fun p => s₂ ⟨x, p⟩) p₁ p₂ data.2)

/-- A completed shape path paired with data for the oracle messages at its oracle nodes. -/
abbrev PathWithOracleMessages (s : OracleProtocol) :=
  (p : Path s) × (oracleMessageBundle s p).Data

/-- Put one move in front of a path with oracle messages. A public message `x` extends the path by
`x`. A challenge and an oracle message extend the path by a marker, and an oracle message `x` is
also put in front of the oracle messages. -/
def PathWithOracleMessages.prepend : (a : OraclePos) →
    (next : OraclePoly.B a → OracleProtocol) →
    (x : Move oracleRoles a) → PathWithOracleMessages (next (oracleRoles.toFunB a x)) →
      PathWithOracleMessages (.liftBind a next)
  | .message _, _, x, ⟨p, data⟩ => ⟨⟨x, p⟩, data⟩
  | .challenge _, _, _, ⟨p, data⟩ => ⟨⟨⟨⟩, p⟩, data⟩
  | .oracle _ _, _, x, ⟨p, data⟩ => ⟨⟨⟨⟩, p⟩, (x, data)⟩

/-- The path and the oracle messages of an appended transcript are the appended path and the
oracle messages of the two parts, combined by `oracleMessageBundle_append`. The two sides are
paired with their paths because the paths agree only propositionally. -/
theorem oracleMessages_append : (s₁ : OracleProtocol) →
    (s₂ : Path s₁ → OracleProtocol) → (tr₁ : Transcript oracleRoles s₁) →
    (tr₂ : Transcript oracleRoles (s₂ tr₁.path)) →
    (⟨Transcript.path (Transcript.append s₁ s₂ tr₁ tr₂),
      oracleMessages (s₁.append s₂) (Transcript.append s₁ s₂ tr₁ tr₂)⟩ :
        PathWithOracleMessages (s₁.append s₂)) =
      ⟨Path.append s₁ s₂ tr₁.path tr₂.path,
        (oracleMessageBundle_append s₁ s₂ tr₁.path tr₂.path).f
          (oracleMessages s₁ tr₁, oracleMessages _ tr₂)⟩
  | .pure _, _, ⟨⟩, _ => rfl
  | .liftBind (.message _) next, s₂, ⟨x, tr₁⟩, tr₂ =>
    congrArg (PathWithOracleMessages.prepend (.message _) (fun b =>
      (next b).append (fun p => s₂ ⟨b, p⟩)) x)
      (oracleMessages_append (next x) (fun p => s₂ ⟨x, p⟩) tr₁ tr₂)
  | .liftBind (.challenge _) next, s₂, ⟨x, tr₁⟩, tr₂ =>
    congrArg (PathWithOracleMessages.prepend (.challenge _) (fun b =>
      (next b).append (fun p => s₂ ⟨b, p⟩)) x)
      (oracleMessages_append (next ⟨⟩) (fun p => s₂ ⟨⟨⟩, p⟩) tr₁ tr₂)
  | .liftBind (.oracle _ I) next, s₂, ⟨x, tr₁⟩, tr₂ =>
    congrArg (PathWithOracleMessages.prepend (.oracle _ I) (fun b =>
      (next b).append (fun p => s₂ ⟨b, p⟩)) x)
      (oracleMessages_append (next ⟨⟩) (fun p => s₂ ⟨⟨⟩, p⟩) tr₁ tr₂)

/-- On an appended transcript, the oracle-message queries are answered as follows: send each query
through `oracleMessageBundle_append` to the part where the message was sent, and answer it there
from that part's transcript. As in `oracleMessages_append`, both sides are paired with their
paths. -/
theorem oracleMessageImpl_append (s₁ : OracleProtocol)
    (s₂ : Path s₁ → OracleProtocol) (tr₁ : Transcript oracleRoles s₁)
    (tr₂ : Transcript oracleRoles (s₂ tr₁.path)) :
    (⟨Transcript.path (Transcript.append s₁ s₂ tr₁ tr₂),
      oracleMessageImpl (s₁.append s₂) (Transcript.append s₁ s₂ tr₁ tr₂)⟩ :
      (p : Path (s₁.append s₂)) × QueryImpl (oracleMessageSpec (s₁.append s₂) p) Id) =
    ⟨Path.append s₁ s₂ tr₁.path tr₂.path,
      QueryImpl.compose
        (((oracleMessageBundle s₁ tr₁.path).sum (oracleMessageBundle _ tr₂.path)).answer
          (oracleMessages s₁ tr₁, oracleMessages _ tr₂))
        (oracleMessageBundle_append s₁ s₂ tr₁.path tr₂.path).impl⟩ := by
  have h := congrArg
    (fun d : PathWithOracleMessages (s₁.append s₂) =>
      (⟨d.1, (oracleMessageBundle (s₁.append s₂) d.1).answer d.2⟩ :
        (p : Path (s₁.append s₂)) × QueryImpl (oracleMessageSpec (s₁.append s₂) p) Id))
    (oracleMessages_append s₁ s₂ tr₁ tr₂)
  refine h.trans ?_
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact (QueryImpl.ext ((oracleMessageBundle_append s₁ s₂ _ _).law _)).symm

end Interactive
