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

The `append` and `split` lemmas relate the bundle of an appended protocol to the bundles of its
two parts.
-/

@[expose] public section

universe v v'

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle


/-- The indices of the oracle messages on a completed shape path, one per oracle node. -/
@[implicit_reducible]
def OracleMessageIndex : (s : OracleProtocol) → Path s → Type
  | .pure _, _ => PEmpty
  | .liftBind (.message _) next, ⟨x, p⟩ => OracleMessageIndex (next x) p
  | .liftBind (.challenge _) next, ⟨x, p⟩ => OracleMessageIndex (next x) p
  | .liftBind (.oracle _ _) next, ⟨x, p⟩ => PUnit ⊕ OracleMessageIndex (next x) p

/-- The type of the oracle message at each oracle node of a completed path. -/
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
def oracleMessages : (s : OracleProtocol) → (tr : Transcript oracleSig s) →
    (oracleMessageBundle s tr.path).Data
  | .pure _, _ => ()
  | .liftBind (.message _) next, ⟨x, tr⟩ => oracleMessages (next x) tr
  | .liftBind (.challenge _) next, ⟨_, tr⟩ => oracleMessages (next ⟨⟩) tr
  | .liftBind (.oracle _ _) next, ⟨x, tr⟩ => (x, oracleMessages (next ⟨⟩) tr)

/-- Answer queries to the oracle messages from the messages in the transcript `tr`. This is how
a run answers the decision's queries. -/
def oracleMessageImpl (s : OracleProtocol) (tr : Transcript oracleSig s) :
    QueryImpl (oracleMessageSpec s tr.path) Id :=
  (oracleMessageBundle s tr.path).answer (oracleMessages s tr)

/-- Route the oracle messages of an appended path into its two completed component paths. -/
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

/-- Route either component's oracle queries into the completed appended path. -/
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

/-- Materializing the append route and then splitting it recovers both component bundles. -/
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

/-- Splitting and recombining an appended bundle preserves every concrete oracle message. -/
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

/-- A completed shape paired with the oracle messages at its oracle nodes. -/
abbrev PathWithOracleMessages (s : OracleProtocol) :=
  (p : Path s) × (oracleMessageBundle s p).Data

/-- Prepend one full move to a materialized path. -/
def PathWithOracleMessages.prepend : (a : OraclePos) →
    (next : OraclePoly.B a → OracleProtocol) →
    (x : Move oracleSig a) → PathWithOracleMessages (next (oracleSig.toFunB a x)) →
      PathWithOracleMessages (.liftBind a next)
  | .message _, _, x, ⟨p, data⟩ => ⟨⟨x, p⟩, data⟩
  | .challenge _, _, _, ⟨p, data⟩ => ⟨⟨⟨⟩, p⟩, data⟩
  | .oracle _ _, _, x, ⟨p, data⟩ => ⟨⟨⟨⟩, p⟩, (x, data)⟩

/-- Appending full transcripts materializes exactly the two routed oracle message bundles. -/
theorem oracleMessages_append : (s₁ : OracleProtocol) →
    (s₂ : Path s₁ → OracleProtocol) → (tr₁ : Transcript oracleSig s₁) →
    (tr₂ : Transcript oracleSig (s₂ tr₁.path)) →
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

/-- The appended transcript's handler agrees with routing into its component handlers. -/
theorem oracleMessageImpl_append (s₁ : OracleProtocol)
    (s₂ : Path s₁ → OracleProtocol) (tr₁ : Transcript oracleSig s₁)
    (tr₂ : Transcript oracleSig (s₂ tr₁.path)) :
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
