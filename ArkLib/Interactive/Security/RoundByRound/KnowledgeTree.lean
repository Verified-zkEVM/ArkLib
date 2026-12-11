/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.KnowledgeSoundness
public import ArkLib.Interactive.Security.RoundByRound.Tree

/-!
# Step-by-step round-by-round knowledge soundness trees (`RBRKnowledgeTree`)

`RBRKnowledgeTree` is the local part of a certificate for round-by-round knowledge soundness
(`Interactive.rbrKnowledgeSoundnessOfNodes`). It is the knowledge counterpart of
`RBRSoundnessTree` (`RoundByRound/Tree.lean`) and works over any move polynomial
`P : PFunctor.{uA, 0}` and role assignment `roles : PFunctor.Lens P rolePoly0`. It therefore
covers both plain protocols (`PlainPoly`, `plainRoles`) and oracle protocols (`OraclePoly`,
`oracleRoles`).

A `KnowledgeStateFunction` asks for a witness type, a state predicate and a backward extraction
map at every cursor `Cursor.Spine` and partial transcript `PartialTranscriptAt`. A tree states the
same data one step at a time. At each prover move or challenge it binds the move `x` as an
ordinary Lean variable and gives

* the witness type `WitNext x` and the predicate `goodNext x` after the move,
* a map `extract x : WitNext x → Wit` back to the witness type before the move, and
* the obligation of that step: a prover move must carry a true state back to a true state
  (`hmove`), and a challenge must make a bad step unlikely (`hbound`).

At a leaf, `done` maps an output witness to the leaf witness type and shows that a valid output
gives a true leaf state. An `RBRKnowledgeCert` adds the root step: a map from the root witness
type to an input witness, which may fail, and the proof that a true root state extracts a valid
input witness.

A tree alone does not prove knowledge soundness. It takes no input relation, and its root
predicate `good` is arbitrary. Trees therefore exist also for protocols that are not knowledge
sound. For
example, a zero-round protocol with a valid output has the tree `.done id` with `good` always
true, even when its input relation is always false. A family of `RBRKnowledgeCert` values, one for
each input statement, adds the root extraction into the input relation and gives
`Interactive.rbrKnowledgeSoundnessOfNodes`.

## Main definitions

* `RBRKnowledgeTree`: the step-by-step tree, with constructors `done`, `proverMove` and
  `challenge`.
* `RBRKnowledgeTree.plainMessage`, `RBRKnowledgeTree.plainMessageKeep`,
  `RBRKnowledgeTree.plainChallenge`: smart constructors for plain protocols.
* `RBRKnowledgeTree.message`, `RBRKnowledgeTree.messageKeep`, `RBRKnowledgeTree.oracle`,
  `RBRKnowledgeTree.oracleKeep`, `RBRKnowledgeTree.oracleChallenge`: smart constructors for oracle
  protocols.
* `RBRKnowledgeTree.weaken`: weaken the root predicate or strengthen the output validity
  predicate.
* `RBRKnowledgeTree.WitnessAt`, `RBRKnowledgeTree.stateAt`, `RBRKnowledgeTree.extractStepAt`,
  `RBRKnowledgeTree.extractLeafAt`: the witness type, state predicate, step map and leaf map of a
  tree at a cursor and partial transcript.
* `RBRKnowledgeCert`: a tree together with its root extraction.
* `RBRKnowledgeCert.ofTree`: the certificate whose root witnesses are the input witnesses.
* `RBRKnowledgeCert.toKnowledgeStateFunction`: the knowledge state function of a family of
  certificates, one for each input statement.

## Main statements

* `RBRKnowledgeCert.toRbrKnowledgeSoundnessOfNodes`: a family of certificates proves
  `Interactive.rbrKnowledgeSoundnessOfNodes`.
* `RBRKnowledgeCert.verifier_rbrKnowledgeSoundnessOfNodes`: the same for a plain verifier,
  `Verifier.rbrKnowledgeSoundnessOfNodes`.
* `RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessOfNodes`: the same for an oracle verifier,
  `OracleVerifier.rbrKnowledgeSoundnessOfNodes`.
* `RBRKnowledgeTree.prEvent_exists_le_add_of_unique`: the bound of a challenge node when, outside
  an event, at most one witness can make the challenge bad.

## Implementation notes

* **Node draws.** The draw and the error are indexed by challenge node, as in `RBRSoundnessTree`,
  and a child subtree receives `drawChild` and `errChild`. The trees therefore prove the `OfNodes`
  forms of round-by-round knowledge soundness, where the draw and the error do not read the
  history. Uniform public-coin challenges, as in Sumcheck, FRI and BaseFold, are of this form.
* **Structural recursion.** `WitnessAt` returns a type. Because of that, `stateAt`,
  `extractStepAt` and `extractLeafAt` typecheck only if `WitnessAt` reduces by definition, also
  when the tree is a variable. `WitnessAt` and `stateAt` therefore recurse structurally on the
  cursor, not on the tree, and `T.WitnessAt (.root _) _` is `Wit` by `rfl`. At a cursor
  `.down b tail` the history holds a move `x` with `roles.toFunB a x = b`. Matching that equation
  against `rfl` substitutes `b`. The recursive call is then on `tail` itself, in the subtree for
  `x`. `extractStepAt` and `extractLeafAt` match the same way but recurse structurally on the
  tree, from `T` to the subtree `k x`. Since their types mention only `WitnessAt`, they need no
  reduction of their own.
* **The root step.** The tree has no root extraction: its root witness type `Wit` is whatever the
  first step maps into. `RBRKnowledgeCert` adds `extractRoot : WitRoot → Option WitIn`, which
  matches `KnowledgeStateFunction.extractRoot` and may fail on a root witness whose state is false.
  `RBRKnowledgeCert.ofTree` covers the common case where the root witnesses are the input
  witnesses and the root predicate is the input relation.
* **Witness changes at prover moves.** As in `KnowledgeStateFunction`, a prover move may change
  the witness through `extract`. The `Keep` smart constructors keep the witness type, the
  predicate and the witness.
-/

@[expose] public section

namespace Interactive

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

universe uA

/-- A step-by-step round-by-round knowledge soundness tree for `p : FreeM P Unit` under the role
assignment `roles`.

The indices are the protocol `p`, the witness type `Wit` before the first move, the predicate
`good` on it, the type `W tr` of output witnesses for each complete transcript `tr`, the output
validity predicate `validOut`, and the node-indexed challenge draw `draw` and error `ε`. A tree
has one constructor for each kind of node: `done` at the end of the protocol, `proverMove` at a
prover move and `challenge` at a verifier challenge. -/
inductive RBRKnowledgeTree {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0) :
    (p : FreeM P Unit) → (Wit : Type) → (good : Wit → Prop) →
    (W : Generic.Transcript roles p → Type) →
    (validOut : (tr : Generic.Transcript roles p) → W tr → Prop) →
    (draw : QueryImpl (challengeSpec roles p) ProbComp) →
    (ε : ChallengeNode roles p → ℝ≥0∞) → Type (max uA 1)
  /-- The end of the protocol: `extract` maps an output witness to `Wit`, and `hfull` shows that a
  valid output witness maps to a `good` one. -/
  | done {Wit : Type} {good : Wit → Prop} {W : Generic.Transcript roles (.pure ()) → Type}
      {validOut : (tr : Generic.Transcript roles (.pure ())) → W tr → Prop}
      {draw : QueryImpl (challengeSpec roles (.pure ())) ProbComp}
      {ε : ChallengeNode roles (.pure ()) → ℝ≥0∞}
      (extract : W ⟨⟩ → Wit) (hfull : ∀ w, validOut ⟨⟩ w → good (extract w)) :
      RBRKnowledgeTree roles (.pure ()) Wit good W validOut draw ε
  /-- A prover move: for each move `x`, `extract x` maps a witness after the move back to `Wit`,
  `hmove` shows that a `goodNext x` witness maps to a `good` one, and `k x` is the tree for the
  rest of the protocol. -/
  | proverMove {a : P.A} {next : P.B a → FreeM P Unit} (hsender : owner roles a = .sender)
      {Wit : Type} {good : Wit → Prop} {W : Generic.Transcript roles (.liftBind a next) → Type}
      {validOut : (tr : Generic.Transcript roles (.liftBind a next)) → W tr → Prop}
      {draw : QueryImpl (challengeSpec roles (.liftBind a next)) ProbComp}
      {ε : ChallengeNode roles (.liftBind a next) → ℝ≥0∞}
      (WitNext : Move roles a → Type) (goodNext : ∀ x, WitNext x → Prop)
      (extract : ∀ x, WitNext x → Wit) (hmove : ∀ x w, goodNext x w → good (extract x w))
      (k : ∀ x : Move roles a,
        RBRKnowledgeTree roles (next (roles.toFunB a x)) (WitNext x) (goodNext x)
          (fun tr => W ⟨x, tr⟩) (fun tr => validOut ⟨x, tr⟩)
          (drawChild roles draw x) (errChild roles ε x)) :
      RBRKnowledgeTree roles (.liftBind a next) Wit good W validOut draw ε
  /-- A verifier challenge: for each challenge `ch`, `extract ch` maps a witness after the challenge
  back to `Wit`, and `k ch` is the tree for the rest of the protocol. A challenge is bad if some
  witness is `goodNext` after it while its extracted witness is not `good`. The bound `hbound`
  says that the drawn challenge is bad with probability at most `ε` at this node. -/
  | challenge {a : P.A} {next : P.B a → FreeM P Unit} (hrec : owner roles a = .receiver)
      {Wit : Type} {good : Wit → Prop} {W : Generic.Transcript roles (.liftBind a next) → Type}
      {validOut : (tr : Generic.Transcript roles (.liftBind a next)) → W tr → Prop}
      {draw : QueryImpl (challengeSpec roles (.liftBind a next)) ProbComp}
      {ε : ChallengeNode roles (.liftBind a next) → ℝ≥0∞}
      (WitNext : Move roles a → Type) (goodNext : ∀ ch, WitNext ch → Prop)
      (extract : ∀ ch, WitNext ch → Wit)
      (hbound : Pr{let ch ← rootDraw roles a next draw hrec}[∃ w,
        ¬ good (extract ch w) ∧ goodNext ch w] ≤ ε ⟨.inl ⟨⟩, hrec⟩)
      (k : ∀ ch : Move roles a,
        RBRKnowledgeTree roles (next (roles.toFunB a ch)) (WitNext ch) (goodNext ch)
          (fun tr => W ⟨ch, tr⟩) (fun tr => validOut ⟨ch, tr⟩)
          (drawChild roles draw ch) (errChild roles ε ch)) :
      RBRKnowledgeTree roles (.liftBind a next) Wit good W validOut draw ε

namespace RBRKnowledgeTree

/-! ### Smart constructors for `PlainPoly` and `OraclePoly` -/

/-- Prover message node for a plain protocol (`PlainPoly`, `plainRoles`). -/
abbrev plainMessage {X : Type} {next : X → Protocol} {Wit : Type} {good : Wit → Prop}
    {W : Transcript (Protocol.message X next) → Type}
    {validOut : (tr : Transcript (Protocol.message X next)) → W tr → Prop}
    {draw : QueryImpl (challengeSpec plainRoles (Protocol.message X next)) ProbComp}
    {ε : ChallengeNode plainRoles (Protocol.message X next) → ℝ≥0∞}
    (WitNext : X → Type) (goodNext : ∀ x, WitNext x → Prop) (extract : ∀ x, WitNext x → Wit)
    (hmove : ∀ x w, goodNext x w → good (extract x w))
    (k : ∀ x : X,
      RBRKnowledgeTree plainRoles (next x) (WitNext x) (goodNext x) (fun tr => W ⟨x, tr⟩)
        (fun tr => validOut ⟨x, tr⟩) (drawChild plainRoles draw x) (errChild plainRoles ε x)) :
    RBRKnowledgeTree plainRoles (Protocol.message X next) Wit good W validOut draw ε :=
  .proverMove rfl WitNext goodNext extract hmove k

/-- Prover message node for a plain protocol that keeps the witness type, the predicate and the
witness. -/
abbrev plainMessageKeep {X : Type} {next : X → Protocol} {Wit : Type} {good : Wit → Prop}
    {W : Transcript (Protocol.message X next) → Type}
    {validOut : (tr : Transcript (Protocol.message X next)) → W tr → Prop}
    {draw : QueryImpl (challengeSpec plainRoles (Protocol.message X next)) ProbComp}
    {ε : ChallengeNode plainRoles (Protocol.message X next) → ℝ≥0∞}
    (k : ∀ x : X,
      RBRKnowledgeTree plainRoles (next x) Wit good (fun tr => W ⟨x, tr⟩)
        (fun tr => validOut ⟨x, tr⟩) (drawChild plainRoles draw x) (errChild plainRoles ε x)) :
    RBRKnowledgeTree plainRoles (Protocol.message X next) Wit good W validOut draw ε :=
  .proverMove rfl (fun _ => Wit) (fun _ => good) (fun _ w => w) (fun _ _ h => h) k

/-- Challenge node for a plain protocol (`PlainPoly`, `plainRoles`). -/
abbrev plainChallenge {C : Type} {rest : Protocol} {Wit : Type} {good : Wit → Prop}
    {W : Transcript (Protocol.challenge C rest) → Type}
    {validOut : (tr : Transcript (Protocol.challenge C rest)) → W tr → Prop}
    {draw : QueryImpl (challengeSpec plainRoles (Protocol.challenge C rest)) ProbComp}
    {ε : ChallengeNode plainRoles (Protocol.challenge C rest) → ℝ≥0∞}
    (WitNext : C → Type) (goodNext : ∀ ch, WitNext ch → Prop) (extract : ∀ ch, WitNext ch → Wit)
    (hbound : Pr{let ch ← @id (ProbComp C) (draw ⟨.inl ⟨⟩, rfl⟩)}[∃ w,
      ¬ good (extract ch w) ∧ goodNext ch w] ≤ ε ⟨.inl ⟨⟩, rfl⟩)
    (k : ∀ ch : C,
      RBRKnowledgeTree plainRoles rest (WitNext ch) (goodNext ch) (fun tr => W ⟨ch, tr⟩)
        (fun tr => validOut ⟨ch, tr⟩) (drawChild plainRoles draw ch)
        (errChild plainRoles ε ch)) :
    RBRKnowledgeTree plainRoles (Protocol.challenge C rest) Wit good W validOut draw ε :=
  .challenge rfl WitNext goodNext extract hbound k

/-- Public prover message node for an oracle protocol (`OraclePoly`, `oracleRoles`). -/
abbrev message {X : Type} {next : X → OracleProtocol} {Wit : Type} {good : Wit → Prop}
    {W : OracleTranscript (OracleProtocol.message X next) → Type}
    {validOut : (tr : OracleTranscript (OracleProtocol.message X next)) → W tr → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocol.message X next)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocol.message X next) → ℝ≥0∞}
    (WitNext : X → Type) (goodNext : ∀ x, WitNext x → Prop) (extract : ∀ x, WitNext x → Wit)
    (hmove : ∀ x w, goodNext x w → good (extract x w))
    (k : ∀ x : X,
      RBRKnowledgeTree oracleRoles (next x) (WitNext x) (goodNext x) (fun tr => W ⟨x, tr⟩)
        (fun tr => validOut ⟨x, tr⟩) (drawChild oracleRoles draw x)
        (errChild oracleRoles ε x)) :
    RBRKnowledgeTree oracleRoles (OracleProtocol.message X next) Wit good W validOut draw ε :=
  .proverMove rfl WitNext goodNext extract hmove k

/-- Public prover message node for an oracle protocol that keeps the witness type, the predicate
and the witness. -/
abbrev messageKeep {X : Type} {next : X → OracleProtocol} {Wit : Type} {good : Wit → Prop}
    {W : OracleTranscript (OracleProtocol.message X next) → Type}
    {validOut : (tr : OracleTranscript (OracleProtocol.message X next)) → W tr → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocol.message X next)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocol.message X next) → ℝ≥0∞}
    (k : ∀ x : X,
      RBRKnowledgeTree oracleRoles (next x) Wit good (fun tr => W ⟨x, tr⟩)
        (fun tr => validOut ⟨x, tr⟩) (drawChild oracleRoles draw x)
        (errChild oracleRoles ε x)) :
    RBRKnowledgeTree oracleRoles (OracleProtocol.message X next) Wit good W validOut draw ε :=
  .proverMove rfl (fun _ => Wit) (fun _ => good) (fun _ w => w) (fun _ _ h => h) k

/-- Oracle message node for an oracle protocol (`OraclePoly`, `oracleRoles`). -/
abbrev oracle {X : Type} {I : OracleInterface X} {rest : OracleProtocol} {Wit : Type}
    {good : Wit → Prop} {W : OracleTranscript (OracleProtocol.oracle X I rest) → Type}
    {validOut : (tr : OracleTranscript (OracleProtocol.oracle X I rest)) → W tr → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocol.oracle X I rest)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocol.oracle X I rest) → ℝ≥0∞}
    (WitNext : X → Type) (goodNext : ∀ x, WitNext x → Prop) (extract : ∀ x, WitNext x → Wit)
    (hmove : ∀ x w, goodNext x w → good (extract x w))
    (k : ∀ x : X,
      RBRKnowledgeTree oracleRoles rest (WitNext x) (goodNext x) (fun tr => W ⟨x, tr⟩)
        (fun tr => validOut ⟨x, tr⟩) (drawChild oracleRoles draw x)
        (errChild oracleRoles ε x)) :
    RBRKnowledgeTree oracleRoles (OracleProtocol.oracle X I rest) Wit good W validOut draw ε :=
  .proverMove rfl WitNext goodNext extract hmove k

/-- Oracle message node for an oracle protocol that keeps the witness type, the predicate and the
witness. -/
abbrev oracleKeep {X : Type} {I : OracleInterface X} {rest : OracleProtocol} {Wit : Type}
    {good : Wit → Prop} {W : OracleTranscript (OracleProtocol.oracle X I rest) → Type}
    {validOut : (tr : OracleTranscript (OracleProtocol.oracle X I rest)) → W tr → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocol.oracle X I rest)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocol.oracle X I rest) → ℝ≥0∞}
    (k : ∀ x : X,
      RBRKnowledgeTree oracleRoles rest Wit good (fun tr => W ⟨x, tr⟩)
        (fun tr => validOut ⟨x, tr⟩) (drawChild oracleRoles draw x)
        (errChild oracleRoles ε x)) :
    RBRKnowledgeTree oracleRoles (OracleProtocol.oracle X I rest) Wit good W validOut draw ε :=
  .proverMove rfl (fun _ => Wit) (fun _ => good) (fun _ w => w) (fun _ _ h => h) k

/-- Challenge node for an oracle protocol (`OraclePoly`, `oracleRoles`). -/
abbrev oracleChallenge {C : Type} {rest : OracleProtocol} {Wit : Type} {good : Wit → Prop}
    {W : OracleTranscript (OracleProtocol.challenge C rest) → Type}
    {validOut : (tr : OracleTranscript (OracleProtocol.challenge C rest)) → W tr → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocol.challenge C rest)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocol.challenge C rest) → ℝ≥0∞}
    (WitNext : C → Type) (goodNext : ∀ ch, WitNext ch → Prop) (extract : ∀ ch, WitNext ch → Wit)
    (hbound : Pr{let ch ← @id (ProbComp C) (draw ⟨.inl ⟨⟩, rfl⟩)}[∃ w,
      ¬ good (extract ch w) ∧ goodNext ch w] ≤ ε ⟨.inl ⟨⟩, rfl⟩)
    (k : ∀ ch : C,
      RBRKnowledgeTree oracleRoles rest (WitNext ch) (goodNext ch) (fun tr => W ⟨ch, tr⟩)
        (fun tr => validOut ⟨ch, tr⟩) (drawChild oracleRoles draw ch)
        (errChild oracleRoles ε ch)) :
    RBRKnowledgeTree oracleRoles (OracleProtocol.challenge C rest) Wit good W validOut draw ε :=
  .challenge rfl WitNext goodNext extract hbound k

/-! ### Weakening and cursor evaluation -/

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}

/-- Weaken the root predicate (`good w → good' w`) and strengthen the output validity predicate
(`validOut' tr w → validOut tr w`). Every witness type and extraction map stays the same. -/
def weaken : {p : FreeM P Unit} → {Wit : Type} → {good good' : Wit → Prop} →
    {W : Generic.Transcript roles p → Type} →
    {validOut validOut' : (tr : Generic.Transcript roles p) → W tr → Prop} →
    {draw : QueryImpl (challengeSpec roles p) ProbComp} → {ε : ChallengeNode roles p → ℝ≥0∞} →
    (∀ w, good w → good' w) → (∀ tr w, validOut' tr w → validOut tr w) →
    RBRKnowledgeTree roles p Wit good W validOut draw ε →
    RBRKnowledgeTree roles p Wit good' W validOut' draw ε
  | _, _, _, _, _, _, _, _, _, hgood, hval, .done extract hfull =>
      .done extract fun w hw => hgood _ (hfull w (hval ⟨⟩ w hw))
  | _, _, _, _, _, _, _, _, _, hgood, hval, .proverMove hsender WitNext goodNext extract hmove k =>
      .proverMove hsender WitNext goodNext extract (fun x w hw => hgood _ (hmove x w hw))
        fun x => (k x).weaken (fun _ h => h) (fun tr w hw => hval ⟨x, tr⟩ w hw)
  | _, _, _, _, _, _, _, _, _, hgood, hval, .challenge hrec WitNext goodNext extract hbound k =>
      .challenge hrec WitNext goodNext extract
        (le_trans (prEvent_mono _ _ _ fun _ ⟨w, hnot, hw⟩ =>
          ⟨w, fun hg => hnot (hgood _ hg), hw⟩) hbound)
        fun ch => (k ch).weaken (fun _ h => h) (fun tr w hw => hval ⟨ch, tr⟩ w hw)

/-- The witness type of a tree at the cursor `pathPrefix` and the partial transcript `history`:
`Wit` at the root, and the witness type of the subtree for the first move of `history` below it.
`T.WitnessAt (.root _) _` is `Wit` by `rfl`. -/
def WitnessAt {p t : FreeM P Unit} {Wit : Type} {good : Wit → Prop}
    {W : Generic.Transcript roles p → Type}
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop}
    {draw : QueryImpl (challengeSpec roles p) ProbComp} {ε : ChallengeNode roles p → ℝ≥0∞}
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε) :
    (pathPrefix : Cursor.Spine p t) → PartialTranscriptAt roles pathPrefix → Type
  | .root _, _ => Wit
  | .down b tail, history =>
      let ⟨⟨x, hx⟩, rest⟩ := history
      match T, b, hx, tail, rest with
      | .proverMove _ _ _ _ _ k, _, rfl, tail, rest => (k x).WitnessAt tail rest
      | .challenge _ _ _ _ _ k, _, rfl, tail, rest => (k x).WitnessAt tail rest
termination_by structural pathPrefix => pathPrefix

/-- The state predicate of a tree at the cursor `pathPrefix` and the partial transcript
`history`, on witnesses of `T.WitnessAt pathPrefix history`: `good` at the root, and the state
predicate of the subtree for the first move of `history` below it. -/
def stateAt {p t : FreeM P Unit} {Wit : Type} {good : Wit → Prop}
    {W : Generic.Transcript roles p → Type}
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop}
    {draw : QueryImpl (challengeSpec roles p) ProbComp} {ε : ChallengeNode roles p → ℝ≥0∞}
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε) :
    (pathPrefix : Cursor.Spine p t) → (history : PartialTranscriptAt roles pathPrefix) →
    T.WitnessAt pathPrefix history → Prop
  | .root _, _, w => good w
  | .down b tail, history, w =>
      match history, w with
      | ⟨⟨x, hx⟩, rest⟩, w =>
          match T, b, hx, tail, rest, w with
          | .proverMove _ _ _ _ _ k, _, rfl, tail, rest, w => (k x).stateAt tail rest w
          | .challenge _ _ _ _ _ k, _, rfl, tail, rest, w => (k x).stateAt tail rest w
termination_by structural pathPrefix => pathPrefix

/-- The step map of a tree: from a witness after the move `x` at the cursor `pathPrefix` to a
witness before it. It is the `extract x` of the node that `pathPrefix` reaches. -/
def extractStepAt : {p : FreeM P Unit} → {Wit : Type} → {good : Wit → Prop} →
    {W : Generic.Transcript roles p → Type} →
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop} →
    {draw : QueryImpl (challengeSpec roles p) ProbComp} → {ε : ChallengeNode roles p → ℝ≥0∞} →
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε) → {a : P.A} →
    {next : P.B a → FreeM P Unit} →
    (pathPrefix : Cursor.Spine p (.liftBind a next)) →
    (history : PartialTranscriptAt roles pathPrefix) → (x : Move roles a) →
    T.WitnessAt (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
      (PartialTranscriptAt.snoc roles pathPrefix history x) →
    T.WitnessAt pathPrefix history
  | _, _, _, _, _, _, _, .proverMove _ _ _ extract _ _, _, _, .root _, _, x, w => extract x w
  | _, _, _, _, _, _, _, .challenge _ _ _ extract _ _, _, _, .root _, _, x, w => extract x w
  | _, _, _, _, _, _, _, T, _, _, .down b tail, history, x, w =>
      match history, w with
      | ⟨⟨y, hy⟩, rest⟩, w =>
          match T, b, hy, tail, rest, w with
          | .proverMove _ _ _ _ _ k, _, rfl, tail, rest, w => (k y).extractStepAt tail rest x w
          | .challenge _ _ _ _ _ k, _, rfl, tail, rest, w => (k y).extractStepAt tail rest x w

/-- The leaf map of a tree: from an output witness for the transcript that `history` completes to
a witness at the leaf cursor `pathPrefix`. It is the `extract` of the `done` node that
`pathPrefix` reaches. -/
def extractLeafAt : {p : FreeM P Unit} → {Wit : Type} → {good : Wit → Prop} →
    {W : Generic.Transcript roles p → Type} →
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop} →
    {draw : QueryImpl (challengeSpec roles p) ProbComp} → {ε : ChallengeNode roles p → ℝ≥0∞} →
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε) →
    (pathPrefix : Cursor.Spine p (.pure ())) → (history : PartialTranscriptAt roles pathPrefix) →
    W (PartialTranscriptAt.complete roles pathPrefix history) → T.WitnessAt pathPrefix history
  | _, _, _, _, _, _, _, .done extract _, .root _, _, w => extract w
  | _, _, _, _, _, _, _, T, .down b tail, history, w =>
      match history, w with
      | ⟨⟨y, hy⟩, rest⟩, w =>
          match T, b, hy, tail, rest, w with
          | .proverMove _ _ _ _ _ k, _, rfl, tail, rest, w => (k y).extractLeafAt tail rest w
          | .challenge _ _ _ _ _ k, _, rfl, tail, rest, w => (k y).extractLeafAt tail rest w

/-! ### Knowledge soundness obligations -/

/-- A true state after a prover move is true before it, at the witness that `extractStepAt`
gives. This is `KnowledgeStateFunction.proverMove` for the tree. -/
theorem stateAt_proverMove : {p : FreeM P Unit} → {Wit : Type} → {good : Wit → Prop} →
    {W : Generic.Transcript roles p → Type} →
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop} →
    {draw : QueryImpl (challengeSpec roles p) ProbComp} → {ε : ChallengeNode roles p → ℝ≥0∞} →
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε) →
    {a : P.A} → {next : P.B a → FreeM P Unit} → (pathPrefix : Cursor.Spine p (.liftBind a next)) →
    (history : PartialTranscriptAt roles pathPrefix) → owner roles a = .sender →
    (x : Move roles a) →
    (w : T.WitnessAt (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
      (PartialTranscriptAt.snoc roles pathPrefix history x)) →
    T.stateAt _ (PartialTranscriptAt.snoc roles pathPrefix history x) w →
    T.stateAt pathPrefix history (T.extractStepAt pathPrefix history x w)
  | _, _, _, _, _, _, _, .proverMove _ _ _ _ hmove k, _, _, pathPrefix, history, hsender, x, w,
      h => by
      cases pathPrefix with
      | root _ => exact hmove x w h
      | down _ tail =>
          rcases history with ⟨⟨y, hy⟩, rest⟩
          cases hy
          exact stateAt_proverMove (k y) tail rest hsender x w h
  | _, _, _, _, _, _, _, .challenge hrec _ _ _ _ k, _, _, pathPrefix, history, hsender, x, w,
      h => by
      cases pathPrefix with
      | root _ => exact absurd (hrec.symm.trans hsender) nofun
      | down _ tail =>
          rcases history with ⟨⟨y, hy⟩, rest⟩
          cases hy
          exact stateAt_proverMove (k y) tail rest hsender x w h

/-- A valid output witness gives a true state at the leaf, at the witness that `extractLeafAt`
gives. This is `KnowledgeStateFunction.fullTranscript` for the tree. -/
theorem stateAt_fullTranscript : {p : FreeM P Unit} → {Wit : Type} → {good : Wit → Prop} →
    {W : Generic.Transcript roles p → Type} →
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop} →
    {draw : QueryImpl (challengeSpec roles p) ProbComp} → {ε : ChallengeNode roles p → ℝ≥0∞} →
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε) →
    (pathPrefix : Cursor.Spine p (.pure ())) → (history : PartialTranscriptAt roles pathPrefix) →
    (w : W (PartialTranscriptAt.complete roles pathPrefix history)) →
    validOut (PartialTranscriptAt.complete roles pathPrefix history) w →
    T.stateAt pathPrefix history (T.extractLeafAt pathPrefix history w)
  | _, _, _, _, _, _, _, .done _ hfull, pathPrefix, _, w, h => by
      cases pathPrefix
      exact hfull w h
  | _, _, _, _, _, _, _, .proverMove _ _ _ _ _ k, pathPrefix, history, w, h => by
      cases pathPrefix with
      | down _ tail =>
          rcases history with ⟨⟨y, hy⟩, rest⟩
          cases hy
          exact stateAt_fullTranscript (k y) tail rest w h
  | _, _, _, _, _, _, _, .challenge _ _ _ _ _ k, pathPrefix, history, w, h => by
      cases pathPrefix with
      | down _ tail =>
          rcases history with ⟨⟨y, hy⟩, rest⟩
          cases hy
          exact stateAt_fullTranscript (k y) tail rest w h

/-- At every challenge cursor, the drawn challenge is bad with probability at most the error of
its node. A challenge is bad if some witness gives a true state after it while the state before
it is false at the extracted witness. This is the bound of `rbrKnowledgeSoundnessOfNodes` for the
tree. -/
theorem stateAt_challengeBound : {p : FreeM P Unit} → {Wit : Type} → {good : Wit → Prop} →
    {W : Generic.Transcript roles p → Type} →
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop} →
    {draw : QueryImpl (challengeSpec roles p) ProbComp} → {ε : ChallengeNode roles p → ℝ≥0∞} →
    (T : RBRKnowledgeTree roles p Wit good W validOut draw ε) →
    {a : P.A} → {next : P.B a → FreeM P Unit} → (pathPrefix : Cursor.Spine p (.liftBind a next)) →
    (h : owner roles a = .receiver) → (history : PartialTranscriptAt roles pathPrefix) →
    Pr{let ch ← sampleAt roles draw pathPrefix h}[∃ w,
      ¬ T.stateAt pathPrefix history (T.extractStepAt pathPrefix history ch w) ∧
        T.stateAt _ (PartialTranscriptAt.snoc roles pathPrefix history ch) w] ≤
      ε (spineChallenge roles pathPrefix h)
  | _, _, _, _, _, _, _, .proverMove hsender _ _ _ _ k, _, _, pathPrefix, h, history => by
      cases pathPrefix with
      | root _ => exact absurd (hsender.symm.trans h) nofun
      | down _ tail =>
          rcases history with ⟨⟨y, hy⟩, rest⟩
          cases hy
          exact stateAt_challengeBound (k y) tail h rest
  | _, _, _, _, _, _, _, .challenge (a := a) (next := next) (draw := draw) hrec _ _ _ hbound k,
      _, _, pathPrefix, h, history => by
      cases pathPrefix with
      | root _ =>
          have hsam : sampleAt roles draw (.root _) h = rootDraw roles a next draw hrec :=
            LawfulFunctor.id_map _
          rw [hsam]
          exact hbound
      | down _ tail =>
          rcases history with ⟨⟨y, hy⟩, rest⟩
          cases hy
          exact stateAt_challengeBound (k y) tail h rest

/-! ### Bounds at challenge nodes -/

/-- **Collapsing the union over witnesses** in the bound of a challenge node. The bound asks for
the probability that *some* witness `w` makes the challenge `a` bad (`P a w`). Suppose that,
outside an event `E` of the challenge, every witness with `P a w` satisfies `U w`, a predicate
that does not read the challenge and holds for at most one witness. Then the probability is at
most that of `E` plus `ε`, a bound on the probability that the one witness with `U` makes the
challenge bad outside `E`.

Uniqueness of the bad witness at each challenge separately would not suffice: each challenge
could then have its own bad witness, and the union could cover every challenge. -/
theorem prEvent_exists_le_add_of_unique {α Wit : Type} (D : ProbComp α) (E : α → Prop)
    (P : α → Wit → Prop) (U : Wit → Prop) (hU : ∀ w w', U w → U w' → w = w')
    (hP : ∀ a w, P a w → ¬ E a → U w) {ε : ℝ≥0∞}
    (hε : ∀ w, U w → Pr{let a ← D}[¬ E a ∧ P a w] ≤ ε) :
    Pr{let a ← D}[∃ w, P a w] ≤ Pr{let a ← D}[E a] + ε := by
  classical
  by_cases hex : ∃ w₀, U w₀
  · obtain ⟨w₀, hw₀⟩ := hex
    refine (prEvent_mono D _ (fun a => E a ∨ (¬ E a ∧ P a w₀)) fun a ⟨w, hw⟩ => ?_).trans
      ((prEvent_or_le D _ _).trans (add_le_add le_rfl (hε w₀ hw₀)))
    by_cases ha : E a
    · exact .inl ha
    · exact .inr ⟨ha, hU w w₀ (hP a w hw ha) hw₀ ▸ hw⟩
  · refine (prEvent_mono D _ E fun a ⟨w, hw⟩ => ?_).trans le_self_add
    by_contra ha
    exact hex ⟨w, hP a w hw ha⟩

end RBRKnowledgeTree

/-! ### Certificates and compilation to round-by-round knowledge soundness -/

/-- A certificate of round-by-round knowledge soundness for one input statement: an
`RBRKnowledgeTree` with root witness type `WitRoot` and root predicate `goodRoot`, and a root map
`extractRoot` from root witnesses to input witnesses. The root map may fail, but on a `goodRoot`
witness it returns an input witness that satisfies `relIn`. -/
structure RBRKnowledgeCert {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    (p : FreeM P Unit) (WitIn : Type) (relIn : WitIn → Prop)
    (W : Generic.Transcript roles p → Type)
    (validOut : (tr : Generic.Transcript roles p) → W tr → Prop)
    (draw : QueryImpl (challengeSpec roles p) ProbComp) (ε : ChallengeNode roles p → ℝ≥0∞) :
    Type (max uA 1) where
  /-- The witness type at the root of the tree. -/
  WitRoot : Type
  /-- The state predicate at the root of the tree. -/
  goodRoot : WitRoot → Prop
  /-- The input witness of a root witness, or `none` if extraction fails. -/
  extractRoot : WitRoot → Option WitIn
  /-- A `goodRoot` witness extracts to an input witness that satisfies `relIn`. -/
  extractRoot_valid : ∀ w, goodRoot w → ∃ wit, extractRoot w = some wit ∧ relIn wit
  /-- The tree for the protocol, from the root witnesses. -/
  tree : RBRKnowledgeTree roles p WitRoot goodRoot W validOut draw ε

namespace RBRKnowledgeCert

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}

/-- The certificate whose root witnesses are the input witnesses, whose root predicate is the
input relation `relIn`, and whose root map always succeeds. -/
abbrev ofTree {p : FreeM P Unit} {WitIn : Type} {relIn : WitIn → Prop}
    {W : Generic.Transcript roles p → Type}
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop}
    {draw : QueryImpl (challengeSpec roles p) ProbComp} {ε : ChallengeNode roles p → ℝ≥0∞}
    (T : RBRKnowledgeTree roles p WitIn relIn W validOut draw ε) :
    RBRKnowledgeCert roles p WitIn relIn W validOut draw ε where
  WitRoot := WitIn
  goodRoot := relIn
  extractRoot := some
  extractRoot_valid w hw := ⟨w, rfl, hw⟩
  tree := T

/-- The knowledge state function of a family of certificates, one for each input statement. Its
witness types, state predicate, step map and leaf map are those of the tree for the statement, and
its root map is the certificate's `extractRoot`. -/
def toKnowledgeStateFunction {StmtIn : Type} {WitIn : StmtIn → Type} {protocol : FreeM P Unit}
    {W : StmtIn → Generic.Transcript roles protocol → Type}
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    {draw : QueryImpl (challengeSpec roles protocol) ProbComp}
    {ε : ChallengeNode roles protocol → ℝ≥0∞}
    (build : ∀ stmt, RBRKnowledgeCert roles protocol (WitIn stmt) (relIn stmt) (W stmt)
      (validOutput stmt) draw ε) :
    KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput where
  Witness stmt _ pathPrefix history := (build stmt).tree.WitnessAt pathPrefix history
  toFun stmt _ pathPrefix history w := (build stmt).tree.stateAt pathPrefix history w
  extractRoot stmt := (build stmt).extractRoot
  extractStep stmt _ _ pathPrefix history x w :=
    (build stmt).tree.extractStepAt pathPrefix history x w
  extractLeaf stmt pathPrefix history w := (build stmt).tree.extractLeafAt pathPrefix history w
  emptyTranscript stmt := (build stmt).extractRoot_valid
  proverMove pathPrefix history stmt hsender x w h :=
    (build stmt).tree.stateAt_proverMove pathPrefix history hsender x w h
  fullTranscript pathPrefix history stmt w h :=
    (build stmt).tree.stateAt_fullTranscript pathPrefix history w h

/-- A family of certificates, one for each input statement, proves round-by-round knowledge
soundness with the node draw `draw` and the node error `ε`. -/
theorem toRbrKnowledgeSoundnessOfNodes {StmtIn : Type} {WitIn : StmtIn → Type}
    {protocol : FreeM P Unit} {W : StmtIn → Generic.Transcript roles protocol → Type}
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    (draw : QueryImpl (challengeSpec roles protocol) ProbComp)
    (ε : ChallengeNode roles protocol → ℝ≥0∞)
    (build : ∀ stmt, RBRKnowledgeCert roles protocol (WitIn stmt) (relIn stmt) (W stmt)
      (validOutput stmt) draw ε) :
    rbrKnowledgeSoundnessOfNodes roles protocol relIn validOutput draw ε :=
  ⟨toKnowledgeStateFunction relIn validOutput build, fun stmt _ _ pathPrefix h history =>
    (build stmt).tree.stateAt_challengeBound pathPrefix h history⟩

/-- A family of certificates for a plain verifier `V`, with output validity
`V.validAcceptance` for the output relation `relOut`, proves
`Verifier.rbrKnowledgeSoundnessOfNodes`. -/
theorem verifier_rbrKnowledgeSoundnessOfNodes {ι σ : Type} [Nonempty σ] {StmtIn : Type}
    {WitIn : StmtIn → Type} {ambient : OracleSpec ι} {protocol : Protocol} {StmtOut : Type}
    {W : StmtIn → Transcript protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut) (impl : QueryImpl ambient (StateT σ ProbComp))
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn) → (tr : Transcript protocol) → StmtOut → W stmt tr → Prop)
    (draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp)
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞)
    (build : ∀ stmt, RBRKnowledgeCert plainRoles protocol (WitIn stmt) (relIn stmt) (W stmt)
      (fun tr w => V.validAcceptance impl stmt tr {stmtOut | relOut stmt tr stmtOut w})
      draw ε) :
    V.rbrKnowledgeSoundnessOfNodes impl relIn relOut draw ε :=
  toRbrKnowledgeSoundnessOfNodes relIn _ draw ε build

/-- A family of certificates for an oracle verifier `V`, with output validity
`V.validAcceptance` for the output relation `relOut`, proves
`OracleVerifier.rbrKnowledgeSoundnessOfNodes`. -/
theorem oracleVerifier_rbrKnowledgeSoundnessOfNodes {protocol : OracleProtocol}
    {StmtIn StmtOut : Type} {In Out : OracleBundle} {WitIn : (StmtIn × In.Data) → Type}
    {W : (StmtIn × In.Data) → OracleTranscript protocol → Type}
    (V : OracleVerifier protocol StmtIn StmtOut In Out)
    (relIn : (stmt : StmtIn × In.Data) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × In.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output StmtOut Out → W stmt tr → Prop)
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞)
    (build : ∀ stmt, RBRKnowledgeCert oracleRoles protocol (WitIn stmt) (relIn stmt) (W stmt)
      (fun tr w => V.validAcceptance stmt tr {stmtOut | relOut stmt tr stmtOut w}) draw ε) :
    V.rbrKnowledgeSoundnessOfNodes relIn relOut draw ε := by
  rw [OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_nodes]
  exact toRbrKnowledgeSoundnessOfNodes relIn _ draw ε build

end RBRKnowledgeCert

end Interactive
