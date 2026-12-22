/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Relation.Basic
public import PolyFun.Interaction.TwoParty.Lens.PublicCoin
public import PolyFun.PFunctor.Free.Path.MapMoves

/-!
# Interaction role assignments

A protocol in ArkLib is a tree of moves (`ProtocolSpec`, `OracleProtocolSpec`). This file fixes the
kinds of move, and for each kind it says three things: which party makes the move, what type its
value has, and whether that value selects the rest of the protocol.

A plain protocol has two kinds of move: a prover message and a verifier challenge. An oracle
protocol adds an oracle message, which the prover sends and the verifier may only query, through an
`OracleInterface`.

The kinds of move are the positions of a polynomial functor, and the directions at a position are
the branches after that move. A prover message of type `X` has one branch for each `x : X`, so the
rest of the protocol may depend on the message. A challenge and an oracle message have a single
branch, so the rest of the protocol depends on neither. The branches taken by a run form its *path
of the protocol spec*.

A *role assignment* is a lens from that polynomial functor into PolyFun's `rolePoly`, whose
positions are
pairs of a role and a type. At each move it gives the role that makes the move (`owner`): the prover
is the sender, and the sampler that draws the challenges is the receiver. It also gives the type of
the value that a transcript records, and the map from that value to the branch. Two role
assignments on
the same functor present the same run in two ways: `oracleRoles` records every move, and `viewRoles`
records what the verifier sees.

## Main definitions

* `PlainPos`, `PlainPoly`: the moves of a plain protocol and their branches.
* `OraclePos`, `OraclePoly`: the moves of an oracle protocol and their branches.
* `plainRoles`: the role assignment for plain protocols, which records every message and challenge.
* `oracleRoles`: the role assignment for oracle protocols, which records every move.
* `viewRoles`: the verifier's view of an oracle protocol, with a marker for each oracle message.
* `eraseOracle`: the map from a full oracle transcript to the verifier's view of it.

## Implementation notes

The functor fixes the tree and its paths of the protocol spec, and the role assignment fixes what a
transcript records. Keeping them apart lets `oracleRoles` and `viewRoles` share one tree, so a full
transcript and the verifier's view of the same run have the same path of the protocol spec.
-/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor
open Interaction.TwoParty.Lens

/-- The kinds of move in a plain protocol: a prover message of type `X` and a verifier challenge of
type `C`. -/
inductive PlainPos : Type 1 where
  | message (X : Type)
  | challenge (C : Type)

/-- The polynomial functor of plain protocols. Its positions are the moves (`PlainPos`). The
branches after a prover message are its values, and a challenge has a single branch, so the rest of
a protocol may depend on a prover message but not on a challenge. -/
@[implicit_reducible]
def PlainPoly : PFunctor.{1, 0} :=
  ⟨PlainPos, fun | .message X => X | .challenge _ => Unit⟩

/-- PolyFun's `rolePoly` in `Type`, with no universe parameter. A lens `PFunctor.Lens P Q` has
separate universes for `P` and `Q`, so nothing in the type of a role assignment fixes the universe
of
`rolePoly`. This alias fixes it. -/
abbrev rolePoly0 : PFunctor.{1, 0} := rolePoly.{0}

/-- The role assignment for plain protocols. The prover sends each message, and its value selects
the
branch. The sampler sends each challenge, and its value selects nothing. A transcript records the
values of both. -/
@[implicit_reducible]
def plainRoles : PFunctor.Lens PlainPoly rolePoly0 where
  toFunA | .message X => (.sender, X) | .challenge C => (.receiver, C)
  toFunB | .message _ => id | .challenge _ => fun _ => ⟨⟩

/-- The kinds of move in an oracle protocol: a prover message, a verifier challenge, and an oracle
message of type `X` that the verifier may query through `interface`. -/
inductive OraclePos : Type 1 where
  | message (X : Type)
  | challenge (C : Type)
  | oracle (X : Type) (interface : OracleInterface X)

/-- The polynomial functor of oracle protocols. As in `PlainPoly`, the branches after a prover
message are its values. A challenge and an oracle message have a single branch, so the rest of the
protocol depends on neither. -/
@[implicit_reducible]
def OraclePoly : PFunctor.{1, 0} :=
  ⟨OraclePos, fun | .message X => X | .challenge _ | .oracle _ _ => Unit⟩

/-- The full-transcript role assignment of oracle protocols. The prover sends messages and oracle
messages, the sampler sends challenges, and a transcript records the value of every move. Only a
prover message selects the branch. -/
@[implicit_reducible]
def oracleRoles : PFunctor.Lens OraclePoly rolePoly0 where
  toFunA
    | .message X | .oracle X _ => (.sender, X)
    | .challenge C => (.receiver, C)
  toFunB
    | .message _ => id
    | .challenge _ | .oracle _ _ => fun _ => ⟨⟩

/-- The verifier's view of an oracle protocol. It records prover messages and challenges as
`oracleRoles` does. In place of each oracle message, which the verifier may query but not read, it
records a marker of type `Unit`. -/
@[implicit_reducible]
def viewRoles : PFunctor.Lens OraclePoly rolePoly0 where
  toFunA
    | .message X => (.sender, X)
    | .challenge C => (.receiver, C)
    | .oracle _ _ => (.sender, Unit)
  toFunB
    | .message _ => id
    | .challenge _ | .oracle _ _ => fun _ => ⟨⟩

/-- The map from a full oracle transcript (`oracleRoles`) to the verifier's view of the same run
(`viewRoles`). It replaces each oracle message by the marker and keeps every other move. The
protocol
tree and the path of the protocol spec stay the same. -/
def eraseOracle : FreeM.PathAlong.MoveMap oracleRoles viewRoles where
  map
    | .message _, x => x
    | .challenge _, x => x
    | .oracle _ _, _ => ⟨⟩
  branch a _ := by cases a <;> rfl

/-- In a plain protocol the prover sends each message. -/
@[simp] theorem owner_plain_message (X : Type) :
    owner plainRoles (.message X) = .sender := rfl

/-- In a plain protocol the receiver sends each challenge. -/
@[simp] theorem owner_plain_challenge (C : Type) :
    owner plainRoles (.challenge C) = .receiver := rfl

/-- In an oracle protocol the prover sends each ordinary message. -/
@[simp] theorem owner_oracle_message (X : Type) :
    owner oracleRoles (.message X) = .sender := rfl

/-- In an oracle protocol the receiver sends each challenge. -/
@[simp] theorem owner_oracle_challenge (C : Type) :
    owner oracleRoles (.challenge C) = .receiver := rfl

/-- In an oracle protocol the prover sends each oracle message. -/
@[simp] theorem owner_oracle_payload (X : Type) (I : OracleInterface X) :
    owner oracleRoles (.oracle X I) = .sender := rfl

end Interactive
