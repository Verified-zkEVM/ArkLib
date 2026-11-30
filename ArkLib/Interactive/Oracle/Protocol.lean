/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Protocol

/-!
# Oracle protocols

An oracle protocol is a plain protocol with one more kind of move. In an oracle message the
prover sends a value that the verifier never reads. The verifier may only query it through the
value's `OracleInterface`. An oracle protocol is built from four cases:

* `OracleProtocol.done` ends the interaction;
* `OracleProtocol.message X rest`: the prover sends a public message `x : X`, and the
  interaction continues as `rest x`;
* `OracleProtocol.oracle X I rest`: the prover sends an oracle message of type `X` with query
  interface `I`, and the interaction continues as `rest`;
* `OracleProtocol.challenge C rest`: the verifier sends a challenge `c : C`, and the interaction
  continues as `rest`.

Only a public message may decide the rest of the protocol.

The full transcript of a run records every move, including the oracle messages
(`Transcript oracleSig`). The verifier's view (`View`) records a marker `()` in place of each
oracle message. The `*_eq` theorems below unfold both case by case, and all of them are `rfl`.
-/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens

/-- An oracle protocol: a plain protocol that may also contain oracle messages, whose values the
verifier can only query. The constructors `OracleProtocol.done`, `OracleProtocol.message`,
`OracleProtocol.oracle` and `OracleProtocol.challenge` build one.

In Lean it is PolyFun's free monad over `OraclePoly`. The parameter `Result` gives the type of
the leaves. Protocols use the default `Unit`. A tree with another result type keeps a value at
each leaf. -/
abbrev OracleProtocol (Result : Type := Unit) := FreeM OraclePoly Result

namespace OracleProtocol

/-- The oracle protocol with no moves. -/
@[match_pattern, reducible]
def done : OracleProtocol := .pure ()

/-- The prover sends a public message of type `X`, and the protocol continues as `rest x`. -/
@[match_pattern, reducible]
def message (X : Type) (rest : X → OracleProtocol) : OracleProtocol :=
  .liftBind (.message X) rest

/-- The prover sends an oracle message of type `X` with query interface `I`, and the protocol
continues as `rest`. Like `challenge`, this abbreviation is not a `match` pattern. -/
@[reducible]
def oracle (X : Type) (I : OracleInterface X) (rest : OracleProtocol) : OracleProtocol :=
  .liftBind (.oracle X I) fun _ => rest

/-- The verifier sends a challenge of type `C`, and the protocol continues as `rest`. As for
`Protocol.challenge`, this abbreviation is not a `match` pattern. -/
@[reducible]
def challenge (C : Type) (rest : OracleProtocol) : OracleProtocol :=
  .liftBind (.challenge C) fun _ => rest

/-! ### Full transcripts -/

/-- The transcript of `done` is empty. -/
theorem transcript_done_eq : Transcript oracleSig done = Unit := rfl

/-- A transcript of `message X rest` is a message `x : X` followed by a transcript of `rest x`. -/
theorem transcript_message_eq (X : Type) (rest : X → OracleProtocol) :
    Transcript oracleSig (message X rest) = ((x : X) × Transcript oracleSig (rest x)) := rfl

/-- A transcript of `oracle X I rest` is the oracle message `x : X` followed by a transcript of
`rest`. -/
theorem transcript_oracle_eq (X : Type) (I : OracleInterface X) (rest : OracleProtocol) :
    Transcript oracleSig (oracle X I rest) = ((_ : X) × Transcript oracleSig rest) := rfl

/-- A transcript of `challenge C rest` is a challenge `c : C` followed by a transcript of
`rest`. -/
theorem transcript_challenge_eq (C : Type) (rest : OracleProtocol) :
    Transcript oracleSig (challenge C rest) = ((_ : C) × Transcript oracleSig rest) := rfl

/-! ### The verifier's view

`View s p` below is the set of view transcripts (`Transcript viewSig s`) that follow the shape
path `p`. A view transcript is a full transcript with `()` in place of each oracle message. -/

/-- The view of `done` is empty. -/
theorem viewTranscript_done_eq : Transcript viewSig done = Unit := rfl

/-- The view of `message X rest` records the message `x : X`, then the view of `rest x`. -/
theorem viewTranscript_message_eq (X : Type) (rest : X → OracleProtocol) :
    Transcript viewSig (message X rest) = ((x : X) × Transcript viewSig (rest x)) := rfl

/-- The view of `oracle X I rest` records only the marker `()`, then the view of `rest`. -/
theorem viewTranscript_oracle_eq (X : Type) (I : OracleInterface X) (rest : OracleProtocol) :
    Transcript viewSig (oracle X I rest) = ((_ : Unit) × Transcript viewSig rest) := rfl

/-- The view of `challenge C rest` records the challenge `c : C`, then the view of `rest`. -/
theorem viewTranscript_challenge_eq (C : Type) (rest : OracleProtocol) :
    Transcript viewSig (challenge C rest) = ((_ : C) × Transcript viewSig rest) := rfl

end OracleProtocol

/-- The oracle verifier's view of a run: the transcripts at `viewSig` that follow the shape
path `p`. -/
@[reducible]
def View (s : OracleProtocol) (p : Path s) : Type :=
  TranscriptAt viewSig s p

/-- Erase oracle payloads from a completed run, retaining its exact shape path. -/
def toView (s : OracleProtocol) (tr : Transcript oracleSig s) :
    View s tr.path :=
  ⟨Transcript.mapMoves eraseOracle tr, Transcript.path_mapMoves eraseOracle tr⟩

/-- An oracle payload changes no branch of the source path. -/
theorem oracle_payload_shape (X : Type) (I : OracleInterface X)
    (s : OracleProtocol) (x y : X) (tr : Transcript oracleSig s) :
    Transcript.path (l := oracleSig) (s := (.liftBind (.oracle X I) (fun _ => s))) ⟨x, tr⟩ =
      Transcript.path (l := oracleSig) (s := (.liftBind (.oracle X I) (fun _ => s))) ⟨y, tr⟩ := rfl

end Interactive
