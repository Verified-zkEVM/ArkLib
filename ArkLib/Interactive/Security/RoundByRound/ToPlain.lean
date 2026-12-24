/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.ToPlain
public import ArkLib.Interactive.Security.RoundByRound.Prefix

/-!
# Partial transcripts of an oracle protocol and of its plain protocol

The round-by-round notions quantify over partial transcripts. This file matches the partial
transcripts of an oracle protocol `protocol` with those of `protocol.toPlain`
(`Oracle/ToPlain.lean`), so that a round-by-round statement about one transfers to the other.

* `OracleProtocolSpec.prefixToPlain` sends a cursor of `protocol` and its history to the cursor of
  `protocol.toPlain` with the same moves. At a former oracle message the plain cursor follows the
  message's value, which the history records.
* `OracleProtocolSpec.prefixOfPlain` is its inverse (`prefixOfPlain_prefixToPlain`,
  `prefixToPlain_prefixOfPlain`).
* `prefixToPlain` commutes with adding a move (`prefixToPlain_snoc_message`,
  `prefixToPlain_snoc_oracle`, `prefixToPlain_snoc_challenge`, and their `prefixOfPlain_snoc_*`
  forms) and with completing a transcript
  (`ofPlainTranscript_complete_prefixToPlain`). At a challenge it sends the challenge node to a
  plain node whose erased node is the original one (`erase_spineChallenge_prefixToPlain`), and
  `plainDrawImpl` draws there as the oracle draw does (`sampleAt_prefixToPlain`).
* `OracleProtocolSpec.prefixDrawToPlain` turns a prefix draw of `protocol` into one of
  `protocol.toPlain` that draws at each plain cursor what the oracle draw draws at the matching
  oracle cursor (`prefixDrawToPlain_prefixToPlain`).
-/

@[expose] public section

universe vDraw

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens

namespace OracleProtocolSpec

/-- The plain prefix of `(liftBind a next).toPlain` that starts with the oracle move `x` and
continues with the plain prefix `rest` of `(next b).toPlain`. At an oracle message the plain cursor
follows the value `x`. -/
def prefixStepToPlain {t : OracleProtocolSpec} : (a : OraclePos) →
    (next : OraclePoly.B a → OracleProtocolSpec) → (b : OraclePoly.B a) →
    {x : Move oracleRoles a // oracleRoles.toFunB a x = b} →
    (Σ pathPrefix : Cursor.Spine (next b).toPlain t.toPlain,
      PartialTranscriptAt plainRoles pathPrefix) →
    Σ pathPrefix : Cursor.Spine (toPlain (.liftBind a next)) t.toPlain,
      PartialTranscriptAt plainRoles pathPrefix
  | .message _, _, b, x, rest => ⟨.down b rest.1, ⟨⟨x.val, x.property⟩, rest.2⟩⟩
  | .challenge _, _, _, x, rest => ⟨.down ⟨⟩ rest.1, ⟨⟨x.val, rfl⟩, rest.2⟩⟩
  | .oracle _ _, _, _, x, rest => ⟨.down x.val rest.1, ⟨⟨x.val, rfl⟩, rest.2⟩⟩

/-- The cursor of `protocol.toPlain` and its history with the same moves as the cursor
`pathPrefix` of `protocol` and its history. -/
def prefixToPlain : {protocol t : OracleProtocolSpec} → (pathPrefix : Cursor.Spine protocol t) →
    PartialTranscriptAt oracleRoles pathPrefix →
    Σ pathPrefix' : Cursor.Spine protocol.toPlain t.toPlain,
      PartialTranscriptAt plainRoles pathPrefix'
  | _, _, .root _, _ => ⟨.root _, ⟨⟩⟩
  | _, _, .down (a := a) (next := next) b tail, history =>
    prefixStepToPlain a next b history.1 (prefixToPlain tail history.2)

/-- The cursor of `protocol` and its history with the same moves as the cursor `pathPrefix` of
`protocol.toPlain` and its history. -/
def prefixOfPlain : (protocol : OracleProtocolSpec) → {t : ProtocolSpec} →
    (pathPrefix : Cursor.Spine protocol.toPlain t) → PartialTranscriptAt plainRoles pathPrefix →
    Σ t' : OracleProtocolSpec, Σ pathPrefix' : Cursor.Spine protocol t',
      PartialTranscriptAt oracleRoles pathPrefix'
  | .pure _, _, .root _, _ => ⟨_, .root _, ⟨⟩⟩
  | .liftBind (.message _) _, _, .root _, _ => ⟨_, .root _, ⟨⟩⟩
  | .liftBind (.message _) next, _, .down b tail, history =>
    let rest := prefixOfPlain (next b) tail history.2
    ⟨rest.1, .down b rest.2.1, ⟨⟨history.1.val, history.1.property⟩, rest.2.2⟩⟩
  | .liftBind (.challenge _) _, _, .root _, _ => ⟨_, .root _, ⟨⟩⟩
  | .liftBind (.challenge _) next, _, .down _ tail, history =>
    let rest := prefixOfPlain (next ⟨⟩) tail history.2
    ⟨rest.1, .down ⟨⟩ rest.2.1, ⟨⟨history.1.val, rfl⟩, rest.2.2⟩⟩
  | .liftBind (.oracle _ _) _, _, .root _, _ => ⟨_, .root _, ⟨⟩⟩
  | .liftBind (.oracle _ _) next, _, .down _ tail, history =>
    let rest := prefixOfPlain (next ⟨⟩) tail history.2
    ⟨rest.1, .down ⟨⟩ rest.2.1, ⟨⟨history.1.val, rfl⟩, rest.2.2⟩⟩

/-- Prepend one oracle move to a cursor paired with its end and its history. This is what
`prefixOfPlain` does at each node. -/
private def consPrefix {a : OraclePos} (next : OraclePoly.B a → OracleProtocolSpec)
    (b : OraclePoly.B a) (x : {x : Move oracleRoles a // oracleRoles.toFunB a x = b})
    (rest : Σ t : OracleProtocolSpec, Σ pathPrefix : Cursor.Spine (next b) t,
      PartialTranscriptAt oracleRoles pathPrefix) :
    Σ t : OracleProtocolSpec, Σ pathPrefix : Cursor.Spine (.liftBind a next) t,
      PartialTranscriptAt oracleRoles pathPrefix :=
  ⟨rest.1, .down b rest.2.1, ⟨x, rest.2.2⟩⟩

/-- `prefixOfPlain` undoes `prefixToPlain`. -/
theorem prefixOfPlain_prefixToPlain : {protocol t : OracleProtocolSpec} →
    (pathPrefix : Cursor.Spine protocol t) →
    (history : PartialTranscriptAt oracleRoles pathPrefix) →
    prefixOfPlain protocol (prefixToPlain pathPrefix history).1
        (prefixToPlain pathPrefix history).2 = ⟨t, pathPrefix, history⟩
  | .pure _, _, .root _, _ => rfl
  | .liftBind (.message _) _, _, .root _, _ => rfl
  | .liftBind (.challenge _) _, _, .root _, _ => rfl
  | .liftBind (.oracle _ _) _, _, .root _, _ => rfl
  | .liftBind (.message _) next, _, .down b tail, history => by
    exact congrArg (consPrefix next b history.1) (prefixOfPlain_prefixToPlain tail history.2)
  | .liftBind (.challenge _) next, _, .down ⟨⟩ tail, history => by
    exact congrArg (consPrefix next ⟨⟩ history.1) (prefixOfPlain_prefixToPlain tail history.2)
  | .liftBind (.oracle _ _) next, _, .down ⟨⟩ tail, history => by
    exact congrArg (consPrefix next ⟨⟩ history.1) (prefixOfPlain_prefixToPlain tail history.2)

/-- `prefixToPlain` undoes `prefixOfPlain`. The end of the plain cursor is part of the pair, since
it is the plain protocol of the end of the oracle cursor. -/
theorem prefixToPlain_prefixOfPlain : (protocol : OracleProtocolSpec) → {t : ProtocolSpec} →
    (pathPrefix : Cursor.Spine protocol.toPlain t) →
    (history : PartialTranscriptAt plainRoles pathPrefix) →
    (⟨(prefixOfPlain protocol pathPrefix history).1.toPlain,
      (prefixToPlain (prefixOfPlain protocol pathPrefix history).2.1
        (prefixOfPlain protocol pathPrefix history).2.2).1,
      (prefixToPlain (prefixOfPlain protocol pathPrefix history).2.1
        (prefixOfPlain protocol pathPrefix history).2.2).2⟩ :
      Σ t : ProtocolSpec, Σ pathPrefix : Cursor.Spine protocol.toPlain t,
        PartialTranscriptAt plainRoles pathPrefix) = ⟨t, pathPrefix, history⟩
  | .pure _, _, .root _, _ => rfl
  | .liftBind (.message _) _, _, .root _, _ => rfl
  | .liftBind (.challenge _) _, _, .root _, _ => rfl
  | .liftBind (.oracle _ _) _, _, .root _, _ => rfl
  | .liftBind (.message _) next, _, .down b tail, history =>
    congrArg (fun rest : Σ t : ProtocolSpec, Σ pathPrefix : Cursor.Spine (toPlain (next b)) t,
        PartialTranscriptAt plainRoles pathPrefix =>
      (⟨rest.1, .down b rest.2.1, ⟨history.1, rest.2.2⟩⟩ :
        Σ t : ProtocolSpec, Σ pathPrefix : Cursor.Spine (toPlain (.liftBind (.message _) next)) t,
          PartialTranscriptAt plainRoles pathPrefix))
      (prefixToPlain_prefixOfPlain (next b) tail history.2)
  | .liftBind (.challenge _) next, _, .down ⟨⟩ tail, history =>
    congrArg (fun rest : Σ t : ProtocolSpec, Σ pathPrefix : Cursor.Spine (toPlain (next ⟨⟩)) t,
        PartialTranscriptAt plainRoles pathPrefix =>
      (⟨rest.1, .down ⟨⟩ rest.2.1, ⟨history.1, rest.2.2⟩⟩ :
        Σ t : ProtocolSpec, Σ pathPrefix : Cursor.Spine (toPlain (.liftBind (.challenge _) next)) t,
          PartialTranscriptAt plainRoles pathPrefix))
      (prefixToPlain_prefixOfPlain (next ⟨⟩) tail history.2)
  | .liftBind (.oracle _ _) next, _, .down x tail, history => by
    obtain ⟨⟨y, hy⟩, rest⟩ := history
    obtain rfl : y = x := hy
    exact congrArg (fun rest : Σ t : ProtocolSpec,
      Σ pathPrefix : Cursor.Spine (toPlain (next ⟨⟩)) t,
        PartialTranscriptAt plainRoles pathPrefix =>
      (⟨rest.1, .down y rest.2.1, ⟨⟨y, rfl⟩, rest.2.2⟩⟩ :
        Σ t : ProtocolSpec, Σ pathPrefix : Cursor.Spine (toPlain (.liftBind (.oracle _ _) next)) t,
          PartialTranscriptAt plainRoles pathPrefix))
      (prefixToPlain_prefixOfPlain (next ⟨⟩) tail rest)

/-- Every cursor of `protocol.toPlain` and its history come from a cursor of `protocol`. -/
theorem exists_prefixToPlain (protocol : OracleProtocolSpec) {t : ProtocolSpec}
    (pathPrefix : Cursor.Spine protocol.toPlain t)
    (history : PartialTranscriptAt plainRoles pathPrefix) :
    ∃ (t' : OracleProtocolSpec) (pathPrefix' : Cursor.Spine protocol t')
      (history' : PartialTranscriptAt oracleRoles pathPrefix'),
      (⟨t'.toPlain, (prefixToPlain pathPrefix' history').1,
          (prefixToPlain pathPrefix' history').2⟩ :
        Σ t : ProtocolSpec, Σ pathPrefix : Cursor.Spine protocol.toPlain t,
          PartialTranscriptAt plainRoles pathPrefix) = ⟨t, pathPrefix, history⟩ :=
  ⟨_, _, _, prefixToPlain_prefixOfPlain protocol pathPrefix history⟩

/-- Adding a prover message commutes with `prefixToPlain`. -/
theorem prefixToPlain_snoc_message {X : Type} {next : X → OracleProtocolSpec} :
    {protocol : OracleProtocolSpec} →
    (pathPrefix : Cursor.Spine protocol (.liftBind (.message X) next)) →
    (history : PartialTranscriptAt oracleRoles pathPrefix) → (x : X) →
    prefixToPlain (pathPrefix.comp (.down (oracleRoles.toFunB (.message X) x) (.root _)))
        (PartialTranscriptAt.snoc oracleRoles pathPrefix history x) =
      ⟨(prefixToPlain pathPrefix history).1.comp
          (.down (plainRoles.toFunB (.message X) x) (.root _)),
        PartialTranscriptAt.snoc plainRoles (prefixToPlain pathPrefix history).1
          (prefixToPlain pathPrefix history).2 x⟩
  | _, .root _, _, _ => rfl
  | _, .down (a := a) b tail, history, x => by
    obtain ⟨⟨y, hy⟩, rest⟩ := history
    have ih := prefixToPlain_snoc_message tail rest x
    change prefixStepToPlain a _ b ⟨y, hy⟩
      (prefixToPlain (tail.comp _) (PartialTranscriptAt.snoc oracleRoles tail rest x)) = _
    rw [ih]
    cases a <;> rfl

/-- Adding an oracle message commutes with `prefixToPlain`. The plain cursor follows the
message's value. -/
theorem prefixToPlain_snoc_oracle {X : Type} {I : OracleInterface X}
    {next : Unit → OracleProtocolSpec} : {protocol : OracleProtocolSpec} →
    (pathPrefix : Cursor.Spine protocol (.liftBind (.oracle X I) next)) →
    (history : PartialTranscriptAt oracleRoles pathPrefix) → (x : X) →
    prefixToPlain (pathPrefix.comp (.down (oracleRoles.toFunB (.oracle X I) x) (.root _)))
        (PartialTranscriptAt.snoc oracleRoles pathPrefix history x) =
      ⟨(prefixToPlain pathPrefix history).1.comp
          (.down (plainRoles.toFunB (.message X) x) (.root _)),
        PartialTranscriptAt.snoc plainRoles (prefixToPlain pathPrefix history).1
          (prefixToPlain pathPrefix history).2 x⟩
  | _, .root _, _, _ => rfl
  | _, .down (a := a) b tail, history, x => by
    obtain ⟨⟨y, hy⟩, rest⟩ := history
    have ih := prefixToPlain_snoc_oracle tail rest x
    change prefixStepToPlain a _ b ⟨y, hy⟩
      (prefixToPlain (tail.comp _) (PartialTranscriptAt.snoc oracleRoles tail rest x)) = _
    rw [ih]
    cases a <;> rfl

/-- Adding a challenge commutes with `prefixToPlain`. -/
theorem prefixToPlain_snoc_challenge {C : Type} {next : Unit → OracleProtocolSpec} :
    {protocol : OracleProtocolSpec} →
    (pathPrefix : Cursor.Spine protocol (.liftBind (.challenge C) next)) →
    (history : PartialTranscriptAt oracleRoles pathPrefix) → (c : C) →
    prefixToPlain (pathPrefix.comp (.down (oracleRoles.toFunB (.challenge C) c) (.root _)))
        (PartialTranscriptAt.snoc oracleRoles pathPrefix history c) =
      ⟨(prefixToPlain pathPrefix history).1.comp
          (.down (plainRoles.toFunB (.challenge C) c) (.root _)),
        PartialTranscriptAt.snoc plainRoles (prefixToPlain pathPrefix history).1
          (prefixToPlain pathPrefix history).2 c⟩
  | _, .root _, _, _ => rfl
  | _, .down (a := a) b tail, history, c => by
    obtain ⟨⟨y, hy⟩, rest⟩ := history
    have ih := prefixToPlain_snoc_challenge tail rest c
    change prefixStepToPlain a _ b ⟨y, hy⟩
      (prefixToPlain (tail.comp _) (PartialTranscriptAt.snoc oracleRoles tail rest c)) = _
    rw [ih]
    cases a <;> rfl

/-- `prefixOfPlain` sends the plain prefix of `pathPrefix`, extended by the prover message `x`, to
`pathPrefix` extended by `x`. -/
theorem prefixOfPlain_snoc_message {X : Type} {next : X → OracleProtocolSpec}
    {protocol : OracleProtocolSpec} (pathPrefix : Cursor.Spine protocol
      (.liftBind (.message X) next))
    (history : PartialTranscriptAt oracleRoles pathPrefix) (x : X) :
    prefixOfPlain protocol ((prefixToPlain pathPrefix history).1.comp
        (.down (plainRoles.toFunB (.message X) x) (.root _)))
      (PartialTranscriptAt.snoc plainRoles (prefixToPlain pathPrefix history).1
        (prefixToPlain pathPrefix history).2 x) =
      ⟨_, pathPrefix.comp (.down (oracleRoles.toFunB (.message X) x) (.root _)),
        PartialTranscriptAt.snoc oracleRoles pathPrefix history x⟩ :=
  (congrArg (fun rest => prefixOfPlain protocol rest.1 rest.2)
    (prefixToPlain_snoc_message pathPrefix history x)).symm.trans
    (prefixOfPlain_prefixToPlain _ _)

/-- `prefixOfPlain` sends the plain prefix of `pathPrefix`, extended by the value `x` of the
oracle message, to `pathPrefix` extended by `x`. -/
theorem prefixOfPlain_snoc_oracle {X : Type} {I : OracleInterface X}
    {next : Unit → OracleProtocolSpec} {protocol : OracleProtocolSpec}
    (pathPrefix : Cursor.Spine protocol (.liftBind (.oracle X I) next))
    (history : PartialTranscriptAt oracleRoles pathPrefix) (x : X) :
    prefixOfPlain protocol ((prefixToPlain pathPrefix history).1.comp
        (.down (plainRoles.toFunB (.message X) x) (.root _)))
      (PartialTranscriptAt.snoc plainRoles (prefixToPlain pathPrefix history).1
        (prefixToPlain pathPrefix history).2 x) =
      ⟨_, pathPrefix.comp (.down (oracleRoles.toFunB (.oracle X I) x) (.root _)),
        PartialTranscriptAt.snoc oracleRoles pathPrefix history x⟩ :=
  (congrArg (fun rest => prefixOfPlain protocol rest.1 rest.2)
    (prefixToPlain_snoc_oracle pathPrefix history x)).symm.trans
    (prefixOfPlain_prefixToPlain _ _)

/-- `prefixOfPlain` sends the plain prefix of `pathPrefix`, extended by the challenge `c`, to
`pathPrefix` extended by `c`. -/
theorem prefixOfPlain_snoc_challenge {C : Type} {next : Unit → OracleProtocolSpec}
    {protocol : OracleProtocolSpec}
    (pathPrefix : Cursor.Spine protocol (.liftBind (.challenge C) next))
    (history : PartialTranscriptAt oracleRoles pathPrefix) (c : C) :
    prefixOfPlain protocol ((prefixToPlain pathPrefix history).1.comp
        (.down (plainRoles.toFunB (.challenge C) c) (.root _)))
      (PartialTranscriptAt.snoc plainRoles (prefixToPlain pathPrefix history).1
        (prefixToPlain pathPrefix history).2 c) =
      ⟨_, pathPrefix.comp (.down (oracleRoles.toFunB (.challenge C) c) (.root _)),
        PartialTranscriptAt.snoc oracleRoles pathPrefix history c⟩ :=
  (congrArg (fun rest => prefixOfPlain protocol rest.1 rest.2)
    (prefixToPlain_snoc_challenge pathPrefix history c)).symm.trans
    (prefixOfPlain_prefixToPlain _ _)

/-- Completing the plain prefix gives the plain transcript of the completed oracle prefix. -/
theorem ofPlainTranscript_complete_prefixToPlain : {protocol : OracleProtocolSpec} →
    (pathPrefix : Cursor.Spine protocol (.pure ⟨⟩)) →
    (history : PartialTranscriptAt oracleRoles pathPrefix) →
    ofPlainTranscript protocol (PartialTranscriptAt.complete plainRoles
        (prefixToPlain pathPrefix history).1 (prefixToPlain pathPrefix history).2) =
      PartialTranscriptAt.complete oracleRoles pathPrefix history
  | _, .root _, _ => rfl
  | .liftBind (.message _) next, .down b tail, history => by
    obtain ⟨⟨x, hx⟩, rest⟩ := history
    obtain rfl : x = b := hx
    exact congrArg (Sigma.mk x) (ofPlainTranscript_complete_prefixToPlain tail rest)
  | .liftBind (.challenge _) next, .down ⟨⟩ tail, history =>
    congrArg (Sigma.mk history.1.val) (ofPlainTranscript_complete_prefixToPlain tail history.2)
  | .liftBind (.oracle _ _) next, .down ⟨⟩ tail, history =>
    congrArg (Sigma.mk history.1.val) (ofPlainTranscript_complete_prefixToPlain tail history.2)

/-- At a challenge, the node of the plain cursor erases to the node of the oracle cursor. -/
theorem eraseNode_spineNode_prefixToPlain {C : Type} {next : Unit → OracleProtocolSpec} :
    {protocol : OracleProtocolSpec} →
    (pathPrefix : Cursor.Spine protocol (.liftBind (.challenge C) next)) →
    (history : PartialTranscriptAt oracleRoles pathPrefix) →
    eraseNode protocol (spineNode (prefixToPlain pathPrefix history).1) = spineNode pathPrefix
  | _, .root _, _ => rfl
  | .liftBind (.message _) next, .down b tail, history =>
    congrArg (fun n : Node (next b) => (Sum.inr ⟨b, n⟩ : Node (FreeM.liftBind _ next)))
      (eraseNode_spineNode_prefixToPlain tail history.2)
  | .liftBind (.challenge _) next, .down ⟨⟩ tail, history =>
    congrArg (fun n : Node (next ⟨⟩) => (Sum.inr ⟨⟨⟩, n⟩ : Node (FreeM.liftBind _ next)))
      (eraseNode_spineNode_prefixToPlain tail history.2)
  | .liftBind (.oracle _ _) next, .down ⟨⟩ tail, history =>
    congrArg (fun n : Node (next ⟨⟩) => (Sum.inr ⟨⟨⟩, n⟩ : Node (FreeM.liftBind _ next)))
      (eraseNode_spineNode_prefixToPlain tail history.2)

/-- At a challenge, the challenge node of the plain cursor erases to the challenge node of the
oracle cursor. -/
theorem erase_spineChallenge_prefixToPlain {C : Type} {next : Unit → OracleProtocolSpec}
    {protocol : OracleProtocolSpec}
    (pathPrefix : Cursor.Spine protocol (.liftBind (.challenge C) next))
    (history : PartialTranscriptAt oracleRoles pathPrefix)
    (hPlain : owner plainRoles (PlainPos.challenge C) = .receiver)
    (hOracle : owner oracleRoles (OraclePos.challenge C) = .receiver) :
    (spineChallenge plainRoles (prefixToPlain pathPrefix history).1 hPlain).erase =
      spineChallenge oracleRoles pathPrefix hOracle :=
  Subtype.ext (eraseNode_spineNode_prefixToPlain pathPrefix history)

/-- At a challenge, `plainDrawImpl` draws at the plain cursor what `draw` draws at the oracle
cursor. -/
theorem sampleAt_prefixToPlain {C : Type} {next : Unit → OracleProtocolSpec} :
    {protocol : OracleProtocolSpec} →
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp) →
    (pathPrefix : Cursor.Spine protocol (.liftBind (.challenge C) next)) →
    (history : PartialTranscriptAt oracleRoles pathPrefix) →
    (hPlain : owner plainRoles (PlainPos.challenge C) = .receiver) →
    (hOracle : owner oracleRoles (OraclePos.challenge C) = .receiver) →
    sampleAt plainRoles (plainDrawImpl protocol draw) (prefixToPlain pathPrefix history).1
        hPlain = sampleAt oracleRoles draw pathPrefix hOracle
  | _, _, .root _, _, _, _ => rfl
  | .liftBind (.message _) _, draw, .down b tail, history, hPlain, hOracle =>
    sampleAt_prefixToPlain ⟨fun c => draw ⟨.inr ⟨b, c.val⟩, c.property⟩⟩ tail history.2
      hPlain hOracle
  | .liftBind (.challenge _) _, draw, .down ⟨⟩ tail, history, hPlain, hOracle =>
    sampleAt_prefixToPlain ⟨fun c => draw ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩⟩ tail history.2
      hPlain hOracle
  | .liftBind (.oracle _ _) _, draw, .down ⟨⟩ tail, history, hPlain, hOracle =>
    sampleAt_prefixToPlain ⟨fun c => draw ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩⟩ tail history.2
      hPlain hOracle

/-- A prefix draw of `protocol` as a prefix draw of `protocol.toPlain`: at a plain challenge cursor
it draws what `draw` draws at the oracle cursor with the same moves
(`prefixDrawToPlain_prefixToPlain`). A prefix error is the case `m := fun _ => ℝ≥0∞`. -/
def prefixDrawToPlain {m : Type → Type vDraw} : (protocol : OracleProtocolSpec) →
    PrefixDraw oracleRoles m protocol → PrefixDraw plainRoles m protocol.toPlain
  | .pure _, _, _, _, pathPrefix, _, _ => nomatch pathPrefix
  | .liftBind (.message _) _, _, _, _, .root _, h, _ => nomatch h
  | .liftBind (.message _) next, draw, _, _, .down b tail, h, history =>
    prefixDrawToPlain (next b)
      (fun pathPrefix h' history' =>
        draw (.down b pathPrefix) h' ⟨⟨history.1.val, history.1.property⟩, history'⟩)
      tail h history.2
  | .liftBind (.challenge _) _, draw, _, _, .root _, _, _ => draw (.root _) rfl ⟨⟩
  | .liftBind (.challenge _) next, draw, _, _, .down _ tail, h, history =>
    prefixDrawToPlain (next ⟨⟩)
      (fun pathPrefix h' history' =>
        draw (.down ⟨⟩ pathPrefix) h' ⟨⟨history.1.val, rfl⟩, history'⟩)
      tail h history.2
  | .liftBind (.oracle _ _) _, _, _, _, .root _, h, _ => nomatch h
  | .liftBind (.oracle _ _) next, draw, _, _, .down _ tail, h, history =>
    prefixDrawToPlain (next ⟨⟩)
      (fun pathPrefix h' history' =>
        draw (.down ⟨⟩ pathPrefix) h' ⟨⟨history.1.val, rfl⟩, history'⟩)
      tail h history.2

/-- At a challenge, `prefixDrawToPlain draw` draws at the plain cursor what `draw` draws at the
oracle cursor. -/
theorem prefixDrawToPlain_prefixToPlain {m : Type → Type vDraw} {C : Type}
    {next : Unit → OracleProtocolSpec} : {protocol : OracleProtocolSpec} →
    (draw : PrefixDraw oracleRoles m protocol) →
    (pathPrefix : Cursor.Spine protocol (.liftBind (.challenge C) next)) →
    (history : PartialTranscriptAt oracleRoles pathPrefix) →
    (hPlain : owner plainRoles (PlainPos.challenge C) = .receiver) →
    (hOracle : owner oracleRoles (OraclePos.challenge C) = .receiver) →
    prefixDrawToPlain protocol draw (prefixToPlain pathPrefix history).1 hPlain
        (prefixToPlain pathPrefix history).2 = draw pathPrefix hOracle history
  | _, _, .root _, _, _, _ => rfl
  | .liftBind (.message _) _, draw, .down b tail, history, hPlain, hOracle =>
    prefixDrawToPlain_prefixToPlain
      (fun pathPrefix h' history' => draw (.down b pathPrefix) h' ⟨history.1, history'⟩)
      tail history.2 hPlain hOracle
  | .liftBind (.challenge _) _, draw, .down ⟨⟩ tail, history, hPlain, hOracle =>
    prefixDrawToPlain_prefixToPlain
      (fun pathPrefix h' history' => draw (.down ⟨⟩ pathPrefix) h' ⟨history.1, history'⟩)
      tail history.2 hPlain hOracle
  | .liftBind (.oracle _ _) _, draw, .down ⟨⟩ tail, history, hPlain, hOracle =>
    prefixDrawToPlain_prefixToPlain
      (fun pathPrefix h' history' => draw (.down ⟨⟩ pathPrefix) h' ⟨history.1, history'⟩)
      tail history.2 hPlain hOracle

end OracleProtocolSpec

end Interactive
