/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Verifier

/-!
# Inserting a prover message before each challenge

`p.insertMessages S Ch` is the protocol spec `p` with one more prover message before each
challenge node `c`: the prover first sends a value of type `S c`, and the verifier then sends a
challenge of type `Ch c`. Every other move of `p` is unchanged. Salting
(`ArkLib.Interactive.ProtocolSpec.Salt`) and grinding (`ArkLib.Interactive.ProtocolSpec.Grind`) are
the two instances:

* a salted protocol inserts the salt `S c` and keeps the challenge type, `Ch c = C`;
* a protocol with grinding inserts a nonce and extends the challenge by a proof-of-work word,
  `Ch c = (g c).Word × C`, where `g c` is the proof-of-work check at `c`.

Setting `S c = PUnit` inserts a message with one value, which carries no information.

The inserted message is a prover message. It enters the path of the protocol spec and every
challenge node after it. In the Fiat–Shamir transform a challenge is keyed by the input statement
and its challenge node (`keyedChallengeSpec`). The key of a challenge therefore records the
inserted messages before it, including the one right before it.

A run of the new protocol gives a run of `p` by dropping the inserted messages and reading each
challenge `x : Ch c` as `π c x` for a map `π c : Ch c → C`. The maps below do this for the nodes,
paths and transcripts. A gate `gate c x` is a condition on the new challenge, such as "the
proof-of-work word is zero". `Transcript.Gates` asks that every challenge of a transcript passes its
gate.

## Main definitions

* `ProtocolSpec.insertMessages p S Ch`: the protocol spec with the message `S c` inserted before
  each challenge node `c` and the challenge type `Ch c` at `c`.
* `ChallengeNode.original`: the challenge node of `p` that a challenge node of the new protocol
  comes from.
* `ChallengeNode.inserted`: the message inserted right before a challenge node.
* `ChallengeNode.replaceInserted`: the challenge node reached with another value of that message.
* `Path.original`, `Transcript.original π`: drop the inserted messages, and map each challenge
  with `π`.
* `Transcript.Gates gate`, `Transcript.checkGates check`: every challenge passes its gate, as a
  proposition and as a Boolean check.
* `Verifier.ofInserted V π check`: the verifier of the new protocol that checks the gates and runs
  `V` on the original transcript.
* `ProtocolSpec.insertMessages.sampleableType`: a sampler for the challenges of the new protocol,
  from samplers of the types `Ch c`.

## Main statements

* `challengeSpec_insertMessages`: the challenge at a node `c` of the new protocol has type
  `Ch c.original`.
* `ChallengeNode.ne_of_inserted_ne`: two challenge nodes with the same original node and different
  inserted messages are different.
* `ChallengeNode.original_replaceInserted`, `ChallengeNode.inserted_replaceInserted`,
  `ChallengeNode.replaceInserted_injective`: replacing the inserted message keeps the original
  node, and different messages give different nodes.
* `Transcript.checkGates_iff`: the Boolean check holds exactly when every gate passes.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens

/-- The restriction of a family `F` over the challenge nodes of `.liftBind a next` to the challenge
nodes after the move `b`. -/
abbrev ChallengeNode.restrictChild {α : Type 1} {a : PlainPos} {next : PlainPoly.B a → ProtocolSpec}
    (F : ChallengeNode plainRoles (.liftBind a next) → α) (b : PlainPoly.B a) :
    ChallengeNode plainRoles (next b) → α :=
  fun c => F (ChallengeNode.child b c)

/-- `ChallengeNode.child` for plain protocols: the challenge node `c` after the move `b`, as a
challenge node of `.liftBind a next`. -/
abbrev ChallengeNode.plainChild {a : PlainPos} {next : PlainPoly.B a → ProtocolSpec}
    (b : PlainPoly.B a) (c : ChallengeNode plainRoles (next b)) :
    ChallengeNode plainRoles (.liftBind a next) :=
  ChallengeNode.child b c

/-- The restriction of a dependent function `f` on the challenge nodes of `.liftBind a next` to
the challenge nodes after the move `b`. -/
abbrev ChallengeNode.restrictChildFun {a : PlainPos} {next : PlainPoly.B a → ProtocolSpec}
    {β : ChallengeNode plainRoles (.liftBind a next) → Sort*} (f : ∀ c, β c) (b : PlainPoly.B a)
    (c : ChallengeNode plainRoles (next b)) : β (ChallengeNode.child b c) :=
  f (ChallengeNode.child b c)

/-- The root of `.liftBind (.challenge C) next`, which is a challenge node. -/
abbrev ChallengeNode.plainRoot (C : Type) (next : Unit → ProtocolSpec) :
    ChallengeNode plainRoles (.liftBind (.challenge C) next) :=
  ⟨.inl ⟨⟩, rfl⟩

/-! ### The protocol spec -/

namespace ProtocolSpec

/-- Insert a prover message before each challenge node, and change the challenge types.

Before each challenge node `c` of `p`, the prover sends a message of type `S c`. The verifier then
sends a challenge of type `Ch c` in place of the original one. Every prover message of `p` stays
where it is. With `S c = PUnit` the inserted message carries no information. -/
def insertMessages : (p : ProtocolSpec) → (S Ch : ChallengeNode plainRoles p → Type) →
    ProtocolSpec
  | .pure _, _, _ => done
  | .liftBind (.message X) next, S, Ch =>
    message X fun x => insertMessages (next x) (ChallengeNode.restrictChild S x)
      (ChallengeNode.restrictChild Ch x)
  | .liftBind (.challenge _) next, S, Ch =>
    message (S ⟨.inl ⟨⟩, rfl⟩) fun _ => challenge (Ch ⟨.inl ⟨⟩, rfl⟩)
      (insertMessages (next ()) (ChallengeNode.restrictChild S ())
        (ChallengeNode.restrictChild Ch ()))

end ProtocolSpec

/-! ### Nodes -/

namespace ChallengeNode

/-- The challenge node of `p` that a challenge node of `p.insertMessages S Ch` comes from. An
inserted message is never a challenge. Every challenge node of the new protocol therefore comes
from one of `p`. -/
def original : {p : ProtocolSpec} → {S Ch : ChallengeNode plainRoles p → Type} →
    ChallengeNode plainRoles (p.insertMessages S Ch) → ChallengeNode plainRoles p
  | .pure _, _, _, c => c.val.elim
  | .liftBind (.message _) _, _, _, ⟨.inl _, h⟩ => nomatch h
  | .liftBind (.message _) next, S, Ch, ⟨.inr ⟨x, n⟩, h⟩ =>
    ChallengeNode.child x (original (p := next x) (S := ChallengeNode.restrictChild S x)
      (Ch := ChallengeNode.restrictChild Ch x) ⟨n, h⟩)
  | .liftBind (.challenge _) _, _, _, ⟨.inl _, h⟩ => nomatch h
  | .liftBind (.challenge _) _, _, _, ⟨.inr ⟨_, .inl _⟩, _⟩ => ⟨.inl ⟨⟩, rfl⟩
  | .liftBind (.challenge _) next, S, Ch, ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, h⟩ =>
    ChallengeNode.child () (original (p := next ()) (S := ChallengeNode.restrictChild S ())
      (Ch := ChallengeNode.restrictChild Ch ()) ⟨n, h⟩)

/-- The message inserted right before the challenge node `c`. -/
def inserted : {p : ProtocolSpec} → {S Ch : ChallengeNode plainRoles p → Type} →
    (c : ChallengeNode plainRoles (p.insertMessages S Ch)) → S c.original
  | .pure _, _, _, c => c.val.elim
  | .liftBind (.message _) _, _, _, ⟨.inl _, h⟩ => nomatch h
  | .liftBind (.message _) next, S, Ch, ⟨.inr ⟨x, n⟩, h⟩ =>
    inserted (p := next x) (S := ChallengeNode.restrictChild S x)
      (Ch := ChallengeNode.restrictChild Ch x) ⟨n, h⟩
  | .liftBind (.challenge _) _, _, _, ⟨.inl _, h⟩ => nomatch h
  | .liftBind (.challenge _) _, _, _, ⟨.inr ⟨s, .inl _⟩, _⟩ => s
  | .liftBind (.challenge _) next, S, Ch, ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, h⟩ =>
    inserted (p := next ()) (S := ChallengeNode.restrictChild S ())
      (Ch := ChallengeNode.restrictChild Ch ()) ⟨n, h⟩

/-- The challenge node reached along the same moves as `c`, except that the message inserted
right before it is `s`. -/
def replaceInserted : {p : ProtocolSpec} → {S Ch : ChallengeNode plainRoles p → Type} →
    (c : ChallengeNode plainRoles (p.insertMessages S Ch)) → S c.original →
      ChallengeNode plainRoles (p.insertMessages S Ch)
  | .pure _, _, _, c, _ => c.val.elim
  | .liftBind (.message _) _, _, _, ⟨.inl _, h⟩, _ => nomatch h
  | .liftBind (.message _) next, S, Ch, ⟨.inr ⟨x, n⟩, h⟩, s =>
    ChallengeNode.child x (replaceInserted (p := next x) (S := ChallengeNode.restrictChild S x)
      (Ch := ChallengeNode.restrictChild Ch x) ⟨n, h⟩ s)
  | .liftBind (.challenge _) _, _, _, ⟨.inl _, h⟩, _ => nomatch h
  | .liftBind (.challenge _) _, _, _, ⟨.inr ⟨_, .inl u⟩, h⟩, s => ⟨.inr ⟨s, .inl u⟩, h⟩
  | .liftBind (.challenge _) next, S, Ch, ⟨.inr ⟨s', .inr ⟨_, n⟩⟩, h⟩, s =>
    ChallengeNode.child s' (ChallengeNode.child () (replaceInserted (p := next ())
      (S := ChallengeNode.restrictChild S ())
      (Ch := ChallengeNode.restrictChild Ch ()) ⟨n, h⟩ s))

/-- Two challenge nodes with the same original node and different inserted messages are
different. In the Fiat–Shamir transform, two such nodes are two different keys of the random
oracle. -/
theorem ne_of_inserted_ne {p : ProtocolSpec} {S Ch : ChallengeNode plainRoles p → Type}
    {c₁ c₂ : ChallengeNode plainRoles (p.insertMessages S Ch)} (h : c₁.original = c₂.original)
    (hs : cast (congrArg S h) c₁.inserted ≠ c₂.inserted) : c₁ ≠ c₂ := by
  rintro rfl
  exact hs rfl

/-- Replacing the inserted message keeps the original node. -/
@[simp]
theorem original_replaceInserted : {p : ProtocolSpec} → {S Ch : ChallengeNode plainRoles p → Type} →
    (c : ChallengeNode plainRoles (p.insertMessages S Ch)) → (s : S c.original) →
      (c.replaceInserted s).original = c.original
  | .pure _, _, _, c, _ => c.val.elim
  | .liftBind (.message _) _, _, _, ⟨.inl _, h⟩, _ => nomatch h
  | .liftBind (.message _) next, S, Ch, ⟨.inr ⟨x, n⟩, h⟩, s =>
    congrArg (ChallengeNode.child (next := next) x) (original_replaceInserted (p := next x)
      (S := ChallengeNode.restrictChild S x)
      (Ch := ChallengeNode.restrictChild Ch x) ⟨n, h⟩ s)
  | .liftBind (.challenge _) _, _, _, ⟨.inl _, h⟩, _ => nomatch h
  | .liftBind (.challenge _) _, _, _, ⟨.inr ⟨_, .inl _⟩, _⟩, _ => rfl
  | .liftBind (.challenge _) next, S, Ch, ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, h⟩, s =>
    congrArg (ChallengeNode.child (next := next) ()) (original_replaceInserted (p := next ())
      (S := ChallengeNode.restrictChild S ())
      (Ch := ChallengeNode.restrictChild Ch ()) ⟨n, h⟩ s)

/-- Replacing the inserted message by `s` makes `s` the inserted message. -/
theorem inserted_replaceInserted : {p : ProtocolSpec} →
    {S Ch : ChallengeNode plainRoles p → Type} →
    (c : ChallengeNode plainRoles (p.insertMessages S Ch)) → (s : S c.original) →
      (c.replaceInserted s).inserted =
        cast (congrArg S (original_replaceInserted c s).symm) s
  | .pure _, _, _, c, _ => c.val.elim
  | .liftBind (.message _) _, _, _, ⟨.inl _, h⟩, _ => nomatch h
  | .liftBind (.message _) next, S, Ch, ⟨.inr ⟨x, n⟩, h⟩, s =>
    (inserted_replaceInserted (p := next x) (S := ChallengeNode.restrictChild S x)
      (Ch := ChallengeNode.restrictChild Ch x) ⟨n, h⟩ s).trans
      (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _).symm))
  | .liftBind (.challenge _) _, _, _, ⟨.inl _, h⟩, _ => nomatch h
  | .liftBind (.challenge _) _, _, _, ⟨.inr ⟨_, .inl _⟩, _⟩, _ => rfl
  | .liftBind (.challenge _) next, S, Ch, ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, h⟩, s =>
    (inserted_replaceInserted (p := next ()) (S := ChallengeNode.restrictChild S ())
      (Ch := ChallengeNode.restrictChild Ch ()) ⟨n, h⟩ s).trans
      (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _).symm))

/-- Different inserted messages give different challenge nodes. -/
theorem replaceInserted_injective {p : ProtocolSpec} {S Ch : ChallengeNode plainRoles p → Type}
    (c : ChallengeNode plainRoles (p.insertMessages S Ch)) :
    Function.Injective c.replaceInserted := by
  intro s₁ s₂ h
  have hh : HEq (c.replaceInserted s₁).inserted (c.replaceInserted s₂).inserted := h ▸ HEq.rfl
  rw [inserted_replaceInserted, inserted_replaceInserted] at hh
  exact eq_of_heq ((cast_heq _ _).symm.trans (hh.trans (cast_heq _ _)))

end ChallengeNode

/-- The challenge at a node `c` of `p.insertMessages S Ch` has type `Ch c.original`. -/
theorem challengeSpec_insertMessages : {p : ProtocolSpec} →
    {S Ch : ChallengeNode plainRoles p → Type} →
    (c : ChallengeNode plainRoles (p.insertMessages S Ch)) →
      challengeSpec plainRoles (p.insertMessages S Ch) c = Ch c.original
  | .pure _, _, _, c => c.val.elim
  | .liftBind (.message _) _, _, _, ⟨.inl _, h⟩ => nomatch h
  | .liftBind (.message _) next, S, Ch, ⟨.inr ⟨x, n⟩, h⟩ =>
    challengeSpec_insertMessages (p := next x) (S := ChallengeNode.restrictChild S x)
      (Ch := ChallengeNode.restrictChild Ch x) ⟨n, h⟩
  | .liftBind (.challenge _) _, _, _, ⟨.inl _, h⟩ => nomatch h
  | .liftBind (.challenge _) _, _, _, ⟨.inr ⟨_, .inl _⟩, _⟩ => rfl
  | .liftBind (.challenge _) next, S, Ch, ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, h⟩ =>
    challengeSpec_insertMessages (p := next ()) (S := ChallengeNode.restrictChild S ())
      (Ch := ChallengeNode.restrictChild Ch ()) ⟨n, h⟩

/-! ### Paths and transcripts -/

/-- The path of `p` that a path of `p.insertMessages S Ch` follows: the same prover messages,
without the inserted ones. -/
def Path.original : {p : ProtocolSpec} → {S Ch : ChallengeNode plainRoles p → Type} →
    Path (p.insertMessages S Ch) → Path p
  | .pure _, _, _, _ => ⟨⟩
  | .liftBind (.message _) next, S, Ch, ⟨x, path⟩ =>
    ⟨x, Path.original (p := next x) (S := ChallengeNode.restrictChild S x)
      (Ch := ChallengeNode.restrictChild Ch x) path⟩
  | .liftBind (.challenge _) next, S, Ch, ⟨_, ⟨_, path⟩⟩ =>
    ⟨⟨⟩, Path.original (p := next ()) (S := ChallengeNode.restrictChild S ())
      (Ch := ChallengeNode.restrictChild Ch ()) path⟩

namespace Transcript

variable {p : ProtocolSpec} {S Ch : ChallengeNode plainRoles p → Type}

/-- The transcript of `p` that a transcript of `p.insertMessages S Ch` gives: drop the inserted
messages, and read each challenge `x : Ch c` as `π c x`. -/
def original : {p : ProtocolSpec} → {S Ch : ChallengeNode plainRoles p → Type} →
    (π : ∀ c, Ch c → challengeSpec plainRoles p c) → Transcript (p.insertMessages S Ch) →
      Transcript p
  | .pure _, _, _, _, _ => ⟨⟩
  | .liftBind (.message _) next, S, Ch, π, ⟨x, tr⟩ =>
    ⟨x, original (p := next x) (S := ChallengeNode.restrictChild S x)
      (Ch := ChallengeNode.restrictChild Ch x)
      (fun c => π (ChallengeNode.child (next := next) x c)) tr⟩
  | .liftBind (.challenge _) next, S, Ch, π, ⟨_, ⟨ch, tr⟩⟩ =>
    ⟨π ⟨.inl ⟨⟩, rfl⟩ ch, original (p := next ()) (S := ChallengeNode.restrictChild S ())
      (Ch := ChallengeNode.restrictChild Ch ())
      (fun c => π (ChallengeNode.child (next := next) () c)) tr⟩

/-- Every challenge of a transcript passes its gate: `gate c x` holds for the challenge `x` at
each challenge node `c`. -/
def Gates : {p : ProtocolSpec} → {S Ch : ChallengeNode plainRoles p → Type} →
    (gate : ∀ c, Ch c → Prop) → Transcript (p.insertMessages S Ch) → Prop
  | .pure _, _, _, _, _ => True
  | .liftBind (.message _) next, S, Ch, gate, ⟨x, tr⟩ =>
    Gates (p := next x) (S := ChallengeNode.restrictChild S x)
      (Ch := ChallengeNode.restrictChild Ch x)
      (fun c => gate (ChallengeNode.child (next := next) x c)) tr
  | .liftBind (.challenge _) next, S, Ch, gate, ⟨_, ⟨ch, tr⟩⟩ =>
    gate ⟨.inl ⟨⟩, rfl⟩ ch ∧ Gates (p := next ()) (S := ChallengeNode.restrictChild S ())
      (Ch := ChallengeNode.restrictChild Ch ())
      (fun c => gate (ChallengeNode.child (next := next) () c)) tr
termination_by structural p => p

/-- Check that every challenge of a transcript passes its gate, with a Boolean test per
challenge node. `checkGates_iff` relates it to `Gates`. -/
def checkGates : {p : ProtocolSpec} → {S Ch : ChallengeNode plainRoles p → Type} →
    (check : ∀ c, Ch c → Bool) → Transcript (p.insertMessages S Ch) → Bool
  | .pure _, _, _, _, _ => true
  | .liftBind (.message _) next, S, Ch, check, ⟨x, tr⟩ =>
    checkGates (p := next x) (S := ChallengeNode.restrictChild S x)
      (Ch := ChallengeNode.restrictChild Ch x)
      (fun c => check (ChallengeNode.child (next := next) x c)) tr
  | .liftBind (.challenge _) next, S, Ch, check, ⟨_, ⟨ch, tr⟩⟩ =>
    check ⟨.inl ⟨⟩, rfl⟩ ch &&
      checkGates (p := next ()) (S := ChallengeNode.restrictChild S ())
      (Ch := ChallengeNode.restrictChild Ch ())
      (fun c => check (ChallengeNode.child (next := next) () c)) tr
termination_by structural p => p

/-- The Boolean check passes exactly when every challenge passes the gate `check c x = true`. -/
theorem checkGates_iff : {p : ProtocolSpec} → {S Ch : ChallengeNode plainRoles p → Type} →
    (check : ∀ c, Ch c → Bool) → (tr : Transcript (p.insertMessages S Ch)) →
      tr.checkGates check = true ↔ tr.Gates fun c x => check c x = true
  | .pure _, _, _, _, _ => ⟨fun _ => trivial, fun _ => rfl⟩
  | .liftBind (.message _) next, S, Ch, check, ⟨x, tr⟩ =>
    checkGates_iff (p := next x) (S := ChallengeNode.restrictChild S x)
      (Ch := ChallengeNode.restrictChild Ch x)
      (fun c => check (ChallengeNode.child (next := next) x c)) tr
  | .liftBind (.challenge _) next, S, Ch, check, ⟨_, ⟨_, tr⟩⟩ =>
    Bool.and_eq_true _ _ ▸
      and_congr Iff.rfl (checkGates_iff (p := next ()) (S := ChallengeNode.restrictChild S ())
      (Ch := ChallengeNode.restrictChild Ch ())
      (fun c => check (ChallengeNode.child (next := next) () c)) tr)

/-- The check that always returns `true` passes on every transcript. -/
theorem checkGates_true : {p : ProtocolSpec} → {S Ch : ChallengeNode plainRoles p → Type} →
    (tr : Transcript (p.insertMessages S Ch)) → tr.checkGates (fun _ _ => true) = true
  | .pure _, _, _, _ => rfl
  | .liftBind (.message _) next, S, Ch, ⟨x, tr⟩ =>
    checkGates_true (p := next x) (S := ChallengeNode.restrictChild S x)
      (Ch := ChallengeNode.restrictChild Ch x) tr
  | .liftBind (.challenge _) next, S, Ch, ⟨_, ⟨_, tr⟩⟩ =>
    checkGates_true (p := next ()) (S := ChallengeNode.restrictChild S ())
      (Ch := ChallengeNode.restrictChild Ch ()) tr

/-- With the gate that always passes, every transcript passes its gates. -/
theorem gates_true : {p : ProtocolSpec} → {S Ch : ChallengeNode plainRoles p → Type} →
    (tr : Transcript (p.insertMessages S Ch)) → tr.Gates (fun _ _ => True)
  | .pure _, _, _, _ => trivial
  | .liftBind (.message _) next, S, Ch, ⟨x, tr⟩ =>
    gates_true (p := next x) (S := ChallengeNode.restrictChild S x)
      (Ch := ChallengeNode.restrictChild Ch x) tr
  | .liftBind (.challenge _) next, S, Ch, ⟨_, ⟨_, tr⟩⟩ =>
    ⟨trivial, gates_true (p := next ()) (S := ChallengeNode.restrictChild S ())
      (Ch := ChallengeNode.restrictChild Ch ()) tr⟩

end Transcript

/-! ### Sampling the challenges -/

/-- A sampler for the challenge at a node `c` of `p.insertMessages S Ch`: the sampler of
`Ch c.original`, read through `challengeSpec_insertMessages`. -/
instance ProtocolSpec.insertMessages.sampleableType {p : ProtocolSpec}
    {S Ch : ChallengeNode plainRoles p → Type} [h : ∀ c, SampleableType (Ch c)]
    (c : ChallengeNode plainRoles (p.insertMessages S Ch)) :
    SampleableType (challengeSpec plainRoles (p.insertMessages S Ch) c) :=
  cast (congrArg SampleableType (challengeSpec_insertMessages c).symm) (h c.original)

/-! ### The verifier -/

/-- The verifier of `p.insertMessages S Ch` built from a verifier `V` of `p`. It rejects unless
every challenge passes its gate (`Transcript.checkGates check`), and otherwise runs `V` on the
original transcript. It ignores the inserted messages. -/
def Verifier.ofInserted {ι : Type} {ambient : OracleSpec.{0, 0} ι} {p : ProtocolSpec}
    {StmtIn StmtOut : Type} {S Ch : ChallengeNode plainRoles p → Type}
    (V : Verifier ambient p StmtIn StmtOut) (π : ∀ c, Ch c → challengeSpec plainRoles p c)
    (check : ∀ c, Ch c → Bool) : Verifier ambient (p.insertMessages S Ch) StmtIn StmtOut where
  verify stmt tr := if tr.checkGates check then V.verify stmt (tr.original π) else failure

end Interactive
