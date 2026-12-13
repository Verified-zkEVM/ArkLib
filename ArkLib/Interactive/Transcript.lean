/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Signature

/-!
# Transcripts

The transcript of a run lists every move in order: prover messages, verifier challenges and, for
oracle protocols, oracle messages. The role assignment decides how each move is recorded. With
`plainRoles` the transcript has every message and challenge. With `oracleRoles` it also has every
oracle
message. With `viewRoles` it is the verifier's view, which keeps a marker in place of each oracle
message.

A transcript determines the *path of the protocol spec* of the run: the branch of the protocol tree
that the run followed. Only prover messages choose a branch, so the path omits challenges and oracle
messages.

The transcript of an appended protocol `s₁.append s₂` is a transcript of `s₁` followed by a
transcript of the suffix `s₂ path` that its path `path` selects (`Generic.Transcript.append`,
`Generic.Transcript.split`).

A `PartialTranscript` records the moves of a run up to some point. The point may be the leaf:
`PartialTranscript.ofTranscript` embeds the completed transcripts.

## Main definitions

* `Generic.Transcript roles s`: the transcripts of the protocol `s`, recorded by the role
  assignment `roles`.
* `Generic.Transcript.path`: the path of the protocol spec of a transcript.
* `TranscriptAt roles s path`: the transcripts whose path of the protocol spec is `path`.
* `Generic.Transcript.append`, `Generic.Transcript.split`: join and split the transcripts of an
  appended protocol.
* `Generic.Transcript.mapMoves`: record the same moves through another role assignment.
* `PartialTranscript`: the moves of a run up to some point.

## Main statements

* `Generic.Transcript.split_append`, `Generic.Transcript.append_split`: `append` and `split` are
  inverse.
* `Generic.Transcript.path_append`: the path of a joined transcript is the joined path.
* `Generic.Transcript.path_mapMoves`: changing the role assignment keeps the path.

## Implementation notes

`Generic.Transcript roles s` is PolyFun's `PathAlong roles s`, kept reducible as VCVio does for
`OracleComp` over `FreeM`. Protocol authors use the short names at a fixed role assignment:
`Transcript protocol` (`plainRoles`), `OracleTranscript protocol` (`oracleRoles`) and
`ViewTranscript protocol` (`viewRoles`). They are reducible abbreviations of `Generic.Transcript` in
`ArkLib.Interactive.ProtocolSpec` and `ArkLib.Interactive.Oracle.ProtocolSpec`. Statements in the
core use the names in this file. `ofPathAlong` and `toPathAlong` are the boundary for generic
PolyFun constructions, which should use them instead of unfolding. -/

@[expose] public section

universe u v w uA

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens

variable {P : PFunctor.{uA, u}} {α : Type v} {β : Type w}

namespace Generic

/-- The transcript of a run of the protocol `s`: every move in order, presented by the
role assignment `roles`. -/
@[reducible]
def Transcript (roles : PFunctor.Lens P rolePoly.{u}) (s : FreeM P α) : Type u :=
  PathAlong roles s

namespace Transcript

variable {roles : PFunctor.Lens P rolePoly.{u}}

/-- A PolyFun `PathAlong` as a transcript. -/
@[reducible]
def ofPathAlong {s : FreeM P α} (tr : PathAlong roles s) : Transcript roles s := tr

/-- A transcript as a PolyFun `PathAlong`. -/
@[reducible]
def toPathAlong {s : FreeM P α} (tr : Transcript roles s) : PathAlong roles s := tr

/-- The path of the protocol spec of a transcript: the branch of the protocol tree that the run
followed. It keeps the prover messages and drops the challenges and oracle messages. -/
@[reducible]
def path {s : FreeM P α} (tr : Transcript roles s) : Path s :=
  projectPathAlong roles s tr

/-- Join a transcript of `s₁` with a transcript of the continuation that its path selects. -/
@[reducible]
def append (s₁ : FreeM P α) (s₂ : Path s₁ → FreeM P β) (tr₁ : Transcript roles s₁)
    (tr₂ : Transcript roles (s₂ tr₁.path)) : Transcript roles (s₁.append s₂) :=
  PathAlong.append roles s₁ s₂ tr₁ tr₂

/-- Split a transcript of an appended protocol into the prefix transcript and the transcript of
the continuation that the prefix path selects. -/
@[reducible]
def split (s₁ : FreeM P α) (s₂ : Path s₁ → FreeM P β) (tr : Transcript roles (s₁.append s₂)) :
    (tr₁ : Transcript roles s₁) × Transcript roles (s₂ tr₁.path) :=
  PathAlong.split roles s₁ s₂ tr

/-- Record every move of a transcript through another role assignment, with a map of the moves. The
path of the protocol spec stays the same (`path_mapMoves`). -/
@[reducible]
def mapMoves {roles' : PFunctor.Lens P rolePoly.{u}} (g : PathAlong.MoveMap roles roles')
    {s : FreeM P α}
    (tr : Transcript roles s) : Transcript roles' s :=
  PathAlong.mapMoves g s tr

/-- The path of the protocol spec of a joined transcript is the join of the two paths of the
protocol spec. -/
@[simp]
theorem path_append (s₁ : FreeM P α) (s₂ : Path s₁ → FreeM P β) (tr₁ : Transcript roles s₁)
    (tr₂ : Transcript roles (s₂ tr₁.path)) :
    (append s₁ s₂ tr₁ tr₂).path = Path.append s₁ s₂ tr₁.path tr₂.path :=
  PathAlong.projectPathAlong_append roles s₁ s₂ tr₁ tr₂

/-- Splitting a joined transcript gives back its two parts. -/
@[simp]
theorem split_append (s₁ : FreeM P α) (s₂ : Path s₁ → FreeM P β) (tr₁ : Transcript roles s₁)
    (tr₂ : Transcript roles (s₂ tr₁.path)) :
    split s₁ s₂ (append s₁ s₂ tr₁ tr₂) = ⟨tr₁, tr₂⟩ :=
  PathAlong.split_append roles s₁ s₂ tr₁ tr₂

/-- Joining the two parts of a split transcript gives it back. -/
@[simp]
theorem append_split (s₁ : FreeM P α) (s₂ : Path s₁ → FreeM P β)
    (tr : Transcript roles (s₁.append s₂)) :
    append s₁ s₂ (split s₁ s₂ tr).1 (split s₁ s₂ tr).2 = tr :=
  PathAlong.append_split roles s₁ s₂ tr

/-- Recording a transcript through another role assignment keeps its path of the protocol spec. -/
@[simp]
theorem path_mapMoves {roles' : PFunctor.Lens P rolePoly.{u}} (g : PathAlong.MoveMap roles roles')
    {s : FreeM P α} (tr : Transcript roles s) : (tr.mapMoves g).path = tr.path :=
  projectPathAlong_mapMoves g s tr

end Transcript

end Generic

/-- The transcripts of `s` whose path of the protocol spec is `path`. -/
abbrev TranscriptAt (roles : PFunctor.Lens P rolePoly.{u}) (s : FreeM P α) (path : Path s) :=
  {tr : Generic.Transcript roles s // tr.path = path}

/-- A transcript that may stop before the leaf: the moves already made along the protocol `s`,
presented by the role assignment `roles`. The value itself chooses where it stops. In contrast,
`PartialTranscriptAt` in `Security/RoundByRound/Prefix.lean` stores the moves along a fixed cursor
given in its type. -/
def PartialTranscript (roles : PFunctor.Lens P rolePoly.{u}) : (s : FreeM P α) → Type u
  | .pure _ => Option PEmpty
  | .liftBind a next => Option ((x : Move roles a) × PartialTranscript roles (next (roles.toFunB a
    x)))

namespace PartialTranscript

variable {roles : PFunctor.Lens P rolePoly.{u}}

/-- The empty partial transcript, with no moves made yet. -/
def empty {s : FreeM P α} : PartialTranscript roles s := by cases s <;> exact none

/-- The partial transcript that starts with move `x` and continues with the partial transcript
`tail` of the rest of the protocol. -/
def cons {a : P.A} {next : P.B a → FreeM P α} (x : Move roles a)
    (tail : PartialTranscript roles (next (roles.toFunB a x))) :
    PartialTranscript roles (.liftBind a next) := some ⟨x, tail⟩

/-- The number of moves already made. -/
def length : {s : FreeM P α} → PartialTranscript roles s → Nat
  | .pure _, _ => 0
  | .liftBind _ _, none => 0
  | .liftBind _ _, some ⟨_, tail⟩ => tail.length + 1

/-- A completed transcript as a partial transcript. It keeps every move. -/
def ofTranscript : (s : FreeM P α) → Generic.Transcript roles s → PartialTranscript roles s
  | .pure _, _ => none
  | .liftBind _ next, ⟨x, tr⟩ => .cons x (ofTranscript (next (roles.toFunB _ x)) tr)

end PartialTranscript

end Interactive
