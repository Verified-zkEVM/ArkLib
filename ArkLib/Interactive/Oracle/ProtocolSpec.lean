/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.ProtocolSpec

/-!
# Oracle protocol specs

An oracle protocol spec is the protocol spec of an IOP, an interactive oracle proof or reduction. In
an IOP the verifier gets oracle access to some prover messages instead of reading them. An oracle
protocol spec is a plain protocol spec with one more kind of move. In an oracle message the prover
sends a value that the verifier never reads. The verifier may only query it through the value's
`OracleInterface`. An oracle protocol spec is built from four cases:

* `OracleProtocolSpec.done` ends the interaction;
* `OracleProtocolSpec.message X rest`: the prover sends a public message `x : X`, and the
  interaction continues as `rest x`;
* `OracleProtocolSpec.oracle X I rest`: the prover sends an oracle message of type `X` with query
  interface `I`, and the interaction continues as `rest`;
* `OracleProtocolSpec.challenge C rest`: the verifier sends a challenge `c : C`, and the interaction
  continues as `rest`.

Only a public message may decide the rest of the protocol spec.

The full transcript of a run records every move, including the oracle messages
(`OracleTranscript`). The verifier's view (`ViewTranscript`) records a marker `()` in place of each
oracle message. The `*_eq` theorems below unfold both case by case, and all of them are `rfl`.

## Main definitions

* `OracleProtocolSpec`: an oracle protocol spec, built with `OracleProtocolSpec.done`,
  `OracleProtocolSpec.message`, `OracleProtocolSpec.oracle` and `OracleProtocolSpec.challenge`.
* `OracleTranscript protocol`: the full transcripts of a run of `protocol`, with every move.
* `ViewTranscript protocol`: the verifier's views of a run, with the marker `()` in place of each
  oracle message.
* `toView protocol tr`: the verifier's view of the full transcript `tr`.
* `Readable.OracleTranscript`, `Readable.ViewTranscript`: the full transcript and the verifier's
  view, written by recursion on the protocol spec.

## Main statements

* `OracleProtocolSpec.transcript_done_eq`, `OracleProtocolSpec.transcript_message_eq`,
  `OracleProtocolSpec.transcript_oracle_eq`, `OracleProtocolSpec.transcript_challenge_eq`: the full
  transcript at each kind of move.
* `OracleProtocolSpec.viewTranscript_done_eq`, `OracleProtocolSpec.viewTranscript_message_eq`,
  `OracleProtocolSpec.viewTranscript_oracle_eq`, `OracleProtocolSpec.viewTranscript_challenge_eq`:
  the verifier's view at each kind of move.
* `Readable.OracleTranscript.equiv`, `Readable.ViewTranscript.equiv`: the readable forms are
  equivalent to the library's transcripts.
* `oracle_payload_shape`: the value of an oracle message does not change the path of the protocol
  spec.
-/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens

/-- An oracle protocol spec: a plain protocol spec that may also contain oracle messages, whose
values the verifier can only query. The constructors `OracleProtocolSpec.done`,
`OracleProtocolSpec.message`, `OracleProtocolSpec.oracle` and `OracleProtocolSpec.challenge` build
one.

In Lean it is PolyFun's free monad over `OraclePoly`. The parameter `Result` gives the type of
the leaves. Protocol specs use the default `Unit`. A tree with another result type keeps a value at
each leaf. -/
abbrev OracleProtocolSpec (Result : Type := Unit) := FreeM OraclePoly Result

/-- The full transcript of a run of the oracle protocol `protocol`: every public message, oracle
message and challenge in order. It is `Generic.Transcript` at the role assignment `oracleRoles`. -/
abbrev OracleTranscript (protocol : OracleProtocolSpec) : Type :=
  Generic.Transcript oracleRoles protocol

/-- The verifier's view of a run of the oracle protocol `protocol`: the full transcript with the
marker `()` in place of each oracle message. It is `Generic.Transcript` at the role assignment
`viewRoles`. -/
abbrev ViewTranscript (protocol : OracleProtocolSpec) : Type :=
  Generic.Transcript viewRoles protocol

namespace OracleProtocolSpec

/-- The oracle protocol with no moves. -/
@[match_pattern, reducible]
def done : OracleProtocolSpec := .pure ()

/-- The prover sends a public message of type `X`, and the protocol continues as `rest x`. -/
@[match_pattern, reducible]
def message (X : Type) (rest : X → OracleProtocolSpec) : OracleProtocolSpec :=
  .liftBind (.message X) rest

/-- The prover sends an oracle message of type `X` with query interface `I`, and the protocol
continues as `rest`. Like `challenge`, this abbreviation is not a `match` pattern. -/
@[reducible]
def oracle (X : Type) (I : OracleInterface X) (rest : OracleProtocolSpec) : OracleProtocolSpec :=
  .liftBind (.oracle X I) fun _ => rest

/-- The verifier sends a challenge of type `C`, and the protocol continues as `rest`. As for
`ProtocolSpec.challenge`, this abbreviation is not a `match` pattern. -/
@[reducible]
def challenge (C : Type) (rest : OracleProtocolSpec) : OracleProtocolSpec :=
  .liftBind (.challenge C) fun _ => rest

/-! ### Full transcripts -/

/-- The transcript of `done` is empty. -/
theorem transcript_done_eq : OracleTranscript done = Unit := rfl

/-- A transcript of `message X rest` is a message `x : X` followed by a transcript of `rest x`. -/
theorem transcript_message_eq (X : Type) (rest : X → OracleProtocolSpec) :
    OracleTranscript (message X rest) = ((x : X) × OracleTranscript (rest x)) := rfl

/-- A transcript of `oracle X I rest` is the oracle message `x : X` followed by a transcript of
`rest`. -/
theorem transcript_oracle_eq (X : Type) (I : OracleInterface X) (rest : OracleProtocolSpec) :
    OracleTranscript (oracle X I rest) = ((_ : X) × OracleTranscript rest) := rfl

/-- A transcript of `challenge C rest` is a challenge `c : C` followed by a transcript of
`rest`. -/
theorem transcript_challenge_eq (C : Type) (rest : OracleProtocolSpec) :
    OracleTranscript (challenge C rest) = ((_ : C) × OracleTranscript rest) := rfl

/-! ### The verifier's view

A view transcript (`ViewTranscript protocol`) is a full transcript with `()` in place of each
oracle message. -/

/-- The view of `done` is empty. -/
theorem viewTranscript_done_eq : ViewTranscript done = Unit := rfl

/-- The view of `message X rest` records the message `x : X`, then the view of `rest x`. -/
theorem viewTranscript_message_eq (X : Type) (rest : X → OracleProtocolSpec) :
    ViewTranscript (message X rest) = ((x : X) × ViewTranscript (rest x)) := rfl

/-- The view of `oracle X I rest` records only the marker `()`, then the view of `rest`. -/
theorem viewTranscript_oracle_eq (X : Type) (I : OracleInterface X) (rest : OracleProtocolSpec) :
    ViewTranscript (oracle X I rest) = ((_ : Unit) × ViewTranscript rest) := rfl

/-- The view of `challenge C rest` records the challenge `c : C`, then the view of `rest`. -/
theorem viewTranscript_challenge_eq (C : Type) (rest : OracleProtocolSpec) :
    ViewTranscript (challenge C rest) = ((_ : C) × ViewTranscript rest) := rfl

end OracleProtocolSpec

/-! ### Readable transcripts

`Readable.OracleTranscript protocol` and `Readable.ViewTranscript protocol` write the full
transcript and the verifier's view by recursion on the protocol. They store each move as a value of
its own type, as `Readable.Transcript` does for plain protocols. The view leaves an oracle message
out entirely, where the library's view records the marker `()`. -/

namespace Readable

/-- The full transcript of a run of an oracle protocol, by recursion on the protocol.
`OracleTranscript.equiv` identifies it with the library's full transcript
`Interactive.OracleTranscript`.

* At `done` the transcript is empty.
* At `message X rest` it is a message `x : X` followed by a transcript of `rest x`.
* At `oracle X I rest` it is the oracle message `x : X` followed by a transcript of `rest`.
* At `challenge C rest` it is a challenge `c : C` followed by a transcript of `rest`.

The oracle and challenge cases are written with PolyFun's constructors, since
`OracleProtocolSpec.oracle` and `OracleProtocolSpec.challenge` are not `match` patterns. -/
def OracleTranscript : OracleProtocolSpec → Type
  | OracleProtocolSpec.done => Unit
  | OracleProtocolSpec.message X rest => (x : X) × OracleTranscript (rest x)
  | .liftBind (.oracle X _) rest => (_ : X) × OracleTranscript (rest ())
  | .liftBind (.challenge C) rest => (_ : C) × OracleTranscript (rest ())

/-- The verifier's view of a run of an oracle protocol, by recursion on the protocol. It is the
full transcript without the oracle messages, which the verifier can only query.
`ViewTranscript.equiv` identifies it with the library's view `Interactive.ViewTranscript`,
which records the marker `()` at each oracle message.

* At `done` the view is empty.
* At `message X rest` it is a message `x : X` followed by a view of `rest x`.
* At `oracle X I rest` it is a view of `rest`.
* At `challenge C rest` it is a challenge `c : C` followed by a view of `rest`. -/
def ViewTranscript : OracleProtocolSpec → Type
  | OracleProtocolSpec.done => Unit
  | OracleProtocolSpec.message X rest => (x : X) × ViewTranscript (rest x)
  | .liftBind (.oracle _ _) rest => ViewTranscript (rest ())
  | .liftBind (.challenge C) rest => (_ : C) × ViewTranscript (rest ())

namespace OracleTranscript

/-- The library form of a readable full transcript. -/
def toTranscript : {protocol : OracleProtocolSpec} → OracleTranscript protocol →
    Interactive.OracleTranscript protocol
  | OracleProtocolSpec.done, _ => ⟨⟩
  | OracleProtocolSpec.message _ _, ⟨x, tr⟩ => ⟨x, toTranscript tr⟩
  | .liftBind (.oracle _ _) _, ⟨x, tr⟩ => ⟨x, toTranscript tr⟩
  | .liftBind (.challenge _) _, ⟨c, tr⟩ => ⟨c, toTranscript tr⟩

/-- The readable form of a library full transcript. -/
def ofTranscript : {protocol : OracleProtocolSpec} → Interactive.OracleTranscript protocol →
    OracleTranscript protocol
  | OracleProtocolSpec.done, _ => ⟨⟩
  | OracleProtocolSpec.message _ _, ⟨x, tr⟩ => ⟨x, ofTranscript tr⟩
  | .liftBind (.oracle _ _) _, ⟨x, tr⟩ => ⟨x, ofTranscript tr⟩
  | .liftBind (.challenge _) _, ⟨c, tr⟩ => ⟨c, ofTranscript tr⟩

/-- Converting a readable full transcript to the library form and back gives the same
transcript. -/
@[simp]
theorem ofTranscript_toTranscript :
    {protocol : OracleProtocolSpec} → (tr : OracleTranscript protocol) →
    ofTranscript (toTranscript tr) = tr
  | OracleProtocolSpec.done, ⟨⟩ => rfl
  | OracleProtocolSpec.message _ _, ⟨x, tr⟩ => congrArg (Sigma.mk x) (ofTranscript_toTranscript tr)
  | .liftBind (.oracle _ _) _, ⟨x, tr⟩ => congrArg (Sigma.mk x) (ofTranscript_toTranscript tr)
  | .liftBind (.challenge _) _, ⟨c, tr⟩ => congrArg (Sigma.mk c) (ofTranscript_toTranscript tr)

/-- Converting a library full transcript to the readable form and back gives the same
transcript. -/
@[simp]
theorem toTranscript_ofTranscript : {protocol : OracleProtocolSpec} →
    (tr : Interactive.OracleTranscript protocol) → toTranscript (ofTranscript tr) = tr
  | OracleProtocolSpec.done, ⟨⟩ => rfl
  | OracleProtocolSpec.message _ _, ⟨x, tr⟩ => congrArg (Sigma.mk x) (toTranscript_ofTranscript tr)
  | .liftBind (.oracle _ _) _, ⟨x, tr⟩ => congrArg (Sigma.mk x) (toTranscript_ofTranscript tr)
  | .liftBind (.challenge _) _, ⟨c, tr⟩ => congrArg (Sigma.mk c) (toTranscript_ofTranscript tr)

/-- The readable full transcripts are the library's full transcripts. -/
def equiv {protocol : OracleProtocolSpec} : OracleTranscript protocol ≃ Interactive.OracleTranscript
    protocol where
  toFun := toTranscript
  invFun := ofTranscript
  left_inv := ofTranscript_toTranscript
  right_inv := toTranscript_ofTranscript

/-- The path of the protocol spec of a readable full transcript: the prover's public messages. -/
@[reducible]
def path {protocol : OracleProtocolSpec} (tr : OracleTranscript protocol) : Path protocol :=
    (toTranscript tr).path

end OracleTranscript

namespace ViewTranscript

/-- The library form of a readable view, with the marker `()` at each oracle message. -/
def toTranscript : {protocol : OracleProtocolSpec} → ViewTranscript protocol →
    Interactive.ViewTranscript protocol
  | OracleProtocolSpec.done, _ => ⟨⟩
  | OracleProtocolSpec.message _ _, ⟨x, tr⟩ => ⟨x, toTranscript tr⟩
  | .liftBind (.oracle _ _) rest, tr => ⟨(), toTranscript (protocol := rest ()) tr⟩
  | .liftBind (.challenge _) _, ⟨c, tr⟩ => ⟨c, toTranscript tr⟩

/-- The readable form of a library view, without the oracle markers. -/
def ofTranscript : {protocol : OracleProtocolSpec} → Interactive.ViewTranscript protocol →
    ViewTranscript protocol
  | OracleProtocolSpec.done, _ => ⟨⟩
  | OracleProtocolSpec.message _ _, ⟨x, tr⟩ => ⟨x, ofTranscript tr⟩
  | .liftBind (.oracle _ _) rest, ⟨_, tr⟩ => ofTranscript (protocol := rest ()) tr
  | .liftBind (.challenge _) _, ⟨c, tr⟩ => ⟨c, ofTranscript tr⟩

/-- Converting a readable view to the library form and back gives the same view. -/
@[simp]
theorem ofTranscript_toTranscript :
    {protocol : OracleProtocolSpec} → (tr : ViewTranscript protocol) →
    ofTranscript (toTranscript tr) = tr
  | OracleProtocolSpec.done, ⟨⟩ => rfl
  | OracleProtocolSpec.message _ _, ⟨x, tr⟩ => congrArg (Sigma.mk x) (ofTranscript_toTranscript tr)
  | .liftBind (.oracle _ _) rest, tr => ofTranscript_toTranscript (protocol := rest ()) tr
  | .liftBind (.challenge _) _, ⟨c, tr⟩ => congrArg (Sigma.mk c) (ofTranscript_toTranscript tr)

/-- Converting a library view to the readable form and back gives the same view. -/
@[simp]
theorem toTranscript_ofTranscript : {protocol : OracleProtocolSpec} →
    (tr : Interactive.ViewTranscript protocol) → toTranscript (ofTranscript tr) = tr
  | OracleProtocolSpec.done, ⟨⟩ => rfl
  | OracleProtocolSpec.message _ _, ⟨x, tr⟩ => congrArg (Sigma.mk x) (toTranscript_ofTranscript tr)
  | .liftBind (.oracle _ _) _, ⟨_, tr⟩ => congrArg (Sigma.mk ()) (toTranscript_ofTranscript tr)
  | .liftBind (.challenge _) _, ⟨c, tr⟩ => congrArg (Sigma.mk c) (toTranscript_ofTranscript tr)

/-- The readable views are the library's views. -/
def equiv {protocol : OracleProtocolSpec} : ViewTranscript protocol ≃ Interactive.ViewTranscript
    protocol where
  toFun := toTranscript
  invFun := ofTranscript
  left_inv := ofTranscript_toTranscript
  right_inv := toTranscript_ofTranscript

/-- The path of the protocol spec of a readable view: the prover's public messages. -/
@[reducible]
def path {protocol : OracleProtocolSpec} (tr : ViewTranscript protocol) : Path protocol :=
    (toTranscript tr).path

/-- Converting a library view to the readable form keeps its path of the protocol spec. -/
@[simp]
theorem path_ofTranscript {protocol : OracleProtocolSpec} (tr : Interactive.ViewTranscript
    protocol) :
    (ofTranscript tr).path = tr.path :=
  congrArg Interactive.Generic.Transcript.path (toTranscript_ofTranscript tr)

end ViewTranscript

end Readable

/-- The verifier's view of the full transcript `tr`: `tr` with each oracle message replaced by the
marker `()`. Its path of the protocol spec is the path of the protocol spec of `tr` (`toView_path`).
-/
def toView (protocol : OracleProtocolSpec) (tr : OracleTranscript protocol) :
    ViewTranscript protocol :=
  Generic.Transcript.mapMoves eraseOracle tr

/-- The view of a full transcript has the path of the protocol spec of the transcript. -/
@[simp]
theorem toView_path (protocol : OracleProtocolSpec) (tr : OracleTranscript protocol) :
    (toView protocol tr).path = tr.path :=
  Generic.Transcript.path_mapMoves eraseOracle tr

universe u in
/-- A function of view transcripts, read at the path of a full transcript `tr`. Its value is
`g (toView protocol tr)` (`atView_eq`), but its type is indexed by `tr.path` instead of by the
path of the view. It is defined by recursion on the protocol, so the two paths never need to be
identified. -/
def atView : (protocol : OracleProtocolSpec) → {F : Path protocol → Sort u} →
    ((v : ViewTranscript protocol) → F v.path) → (tr : OracleTranscript protocol) → F tr.path
  | .pure _, _, g, ⟨⟩ => g ⟨⟩
  | .liftBind (.message _) next, F, g, ⟨x, tr⟩ =>
    atView (next x) (F := fun path => F ⟨x, path⟩) (fun v => g ⟨x, v⟩) tr
  | .liftBind (.challenge _) next, F, g, ⟨x, tr⟩ =>
    atView (next ⟨⟩) (F := fun path => F ⟨⟨⟩, path⟩) (fun v => g ⟨x, v⟩) tr
  | .liftBind (.oracle _ _) next, F, g, ⟨_, tr⟩ =>
    atView (next ⟨⟩) (F := fun path => F ⟨⟨⟩, path⟩) (fun v => g ⟨⟨⟩, v⟩) tr

universe u in
/-- `atView protocol g tr` is `g` at the view of `tr`. The two sides are paired with their paths
because the paths agree only propositionally (`toView_path`). -/
theorem atView_eq : (protocol : OracleProtocolSpec) → {F : Path protocol → Sort u} →
    (g : (v : ViewTranscript protocol) → F v.path) → (tr : OracleTranscript protocol) →
    (⟨tr.path, atView protocol g tr⟩ : PSigma F) =
      ⟨(toView protocol tr).path, g (toView protocol tr)⟩
  | .pure _, _, _, ⟨⟩ => rfl
  | .liftBind (.message _) next, F, g, ⟨x, tr⟩ =>
    congrArg (fun z : PSigma fun path => F ⟨x, path⟩ => (⟨⟨x, z.1⟩, z.2⟩ : PSigma F))
      (atView_eq (next x) (F := fun path => F ⟨x, path⟩) (fun v => g ⟨x, v⟩) tr)
  | .liftBind (.challenge _) next, F, g, ⟨x, tr⟩ =>
    congrArg (fun z : PSigma fun path => F ⟨⟨⟩, path⟩ => (⟨⟨⟨⟩, z.1⟩, z.2⟩ : PSigma F))
      (atView_eq (next ⟨⟩) (F := fun path => F ⟨⟨⟩, path⟩) (fun v => g ⟨x, v⟩) tr)
  | .liftBind (.oracle _ _) next, F, g, ⟨_, tr⟩ =>
    congrArg (fun z : PSigma fun path => F ⟨⟨⟩, path⟩ => (⟨⟨⟨⟩, z.1⟩, z.2⟩ : PSigma F))
      (atView_eq (next ⟨⟩) (F := fun path => F ⟨⟨⟩, path⟩) (fun v => g ⟨⟨⟩, v⟩) tr)

/-- The value of an oracle message does not change the path of the protocol spec: two transcripts
that differ only in the oracle message at the first node have the same path. -/
theorem oracle_payload_shape (X : Type) (I : OracleInterface X)
    (protocol : OracleProtocolSpec) (x y : X) (tr : OracleTranscript protocol) :
    Generic.Transcript.path (roles := oracleRoles)
      (s := (.liftBind (.oracle X I) (fun _ => protocol))) ⟨x, tr⟩ =
      Generic.Transcript.path (roles := oracleRoles)
        (s := (.liftBind (.oracle X I) (fun _ => protocol)))
        ⟨y,
        tr⟩ := rfl

end Interactive
