/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.KnowledgeSoundness

/-!
# Backward extraction and local bounds

A knowledge state function (`RoundByRound/KnowledgeSoundness.lean`) has one backward map per
move. This file runs those maps along a transcript, names the challenges where the state flips,
and states the local error bound that `rbrKnowledgeSoundness` asks of the chosen state function.
Measured extraction, state restoration and composition build on these operations.

## Extraction along a transcript

* `completeSpine` and `completeMoves` turn a completed transcript into its leaf cursor and the
  moves along it. `PartialTranscriptAt.completeWith` completes a prefix with the rest of a
  transcript below its cursor.
* `KnowledgeStateFunction.extractAlong` runs the backward maps along a completed transcript:
  the leaf map on the output witness, the step maps back to the root, and the root map to an
  input witness. `extractFrom` starts at a cursor instead, with the output witness at the
  transcript that completes the cursor's prefix (`PartialTranscriptAt.completeWith`).
* Two notions of bad challenge are used. `BadChallengeFrom` and `BadChallengeAlong` are events
  on one completed transcript and one output witness. They hold when, at some challenge, the
  state is true after it and false before it. Both states are taken at the witnesses that
  backward extraction computes from that output witness.
  `extraction_failure_implies_badChallengeAlong` shows that if extraction fails on a valid
  output, some challenge on the transcript was bad in this sense.
* `badChallenge sp history stmt` is a set of challenges at one prefix. It has no completed
  transcript and no output witness. A challenge is in it when some later witness, not
  necessarily the extracted one, makes the state true after the challenge. The state before the
  challenge must be false at the earlier witness that `extractStep` computes from it.
* The second event is larger. A challenge that is bad along an actual transcript lies in it, but
  another witness may also put a challenge in it. The local bounds control this larger event, so
  they cover every completion of the prefix. `BadChallengeOnCompletion.mem_badChallenge` in
  `StateRestoration/KnowledgeSoundness.lean` uses this step.
* Both are the knowledge version of an escape and a flip in `Implications/RoundByRound.lean`.
* `KnowledgeStateFunction.child` is the state function below a first move. The `_child` lemmas
  relate extraction and bad challenges below that move to those of the original function.

## Local bounds

* `BoundedAt` bounds the probability of a bad challenge at every receiver prefix, for one
  statement. `LocallyBounded` asks this for every admissible statement. It is the contract that
  a chosen state function must meet. The `OfNodes` forms take node-indexed draws and errors.
* `rbrKnowledgeSoundness_iff_exists_locallyBounded` shows that `rbrKnowledgeSoundness` is
  exactly the existence of a locally bounded state function.
* `BoundedAt.child` keeps the bound below a first move.
-/

@[expose] public section

universe uA v

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle MeasureTheory
open scoped ENNReal

variable {P : PFunctor.{uA, 0}} (l : PFunctor.Lens P rolePoly0)

/-! ### Transcripts as cursors -/

/-- The leaf cursor reached by a completed transcript. -/
def completeSpine : {s : FreeM P Unit} → Transcript l s → Cursor.Spine s (.pure ⟨⟩)
  | .pure _, _ => .root _
  | .liftBind a _, ⟨x, tr⟩ => .down (l.toFunB a x) (completeSpine tr)

/-- The full moves of a completed transcript, decorating its leaf cursor. -/
def completeMoves : {s : FreeM P Unit} → (tr : Transcript l s) →
    PartialTranscriptAt l (completeSpine l tr)
  | .pure _, _ => ⟨⟩
  | .liftBind _ _, ⟨x, tr⟩ => ⟨⟨x, rfl⟩, completeMoves tr⟩

/-- Completing the full moves of a transcript returns the transcript. -/
@[simp] theorem complete_completeMoves : {s : FreeM P Unit} → (tr : Transcript l s) →
    PartialTranscriptAt.complete l (completeSpine l tr) (completeMoves l tr) = tr
  | .pure _, _ => rfl
  | .liftBind a next, ⟨x, tr⟩ =>
    congrArg (Sigma.mk (β := fun y => Transcript l (next (l.toFunB a y))) x)
      (complete_completeMoves (s := next _) tr)

/-- The leaf cursor of a transcript has one edge per move. -/
@[simp] theorem length_completeSpine_liftBind {a : P.A} {next : P.B a → FreeM P Unit}
    (x : Move l a) (tr : Transcript l (next (l.toFunB a x))) :
    (completeSpine l (s := .liftBind a next) ⟨x, tr⟩).length =
      (completeSpine l tr).length + 1 := rfl

/-- The completed transcript through a full prefix followed by the rest of a transcript below its
cursor. -/
def PartialTranscriptAt.completeWith {s : FreeM P Unit} : {t : FreeM P Unit} →
    (sp : Cursor.Spine s t) → PartialTranscriptAt l sp → Transcript l t → Transcript l s
  | .pure _, sp, history, _ => PartialTranscriptAt.complete l sp history
  | .liftBind _ _, sp, history, ⟨x, tr⟩ =>
    PartialTranscriptAt.completeWith (sp.comp (.down _ (.root _)))
      (PartialTranscriptAt.snoc l sp history x) tr

/-- Below a first move, completing a prefix with a transcript keeps the move. -/
@[simp] theorem PartialTranscriptAt.completeWith_down {a : P.A}
    {next : P.B a → FreeM P Unit}
    (x : Move l a) : {t : FreeM P Unit} → (sp : Cursor.Spine (next (l.toFunB a x)) t) →
    (history : PartialTranscriptAt l sp) → (tr : Transcript l t) →
    PartialTranscriptAt.completeWith l (s := .liftBind a next) (.down _ sp) ⟨⟨x, rfl⟩, history⟩ tr =
      ⟨x, PartialTranscriptAt.completeWith l sp history tr⟩
  | .pure _, _, _, _ => rfl
  | .liftBind _ _, sp, history, ⟨y, tr⟩ =>
    PartialTranscriptAt.completeWith_down x (sp.comp _) (PartialTranscriptAt.snoc l sp history y) tr

/-- Completing the empty prefix with a transcript returns the transcript. -/
@[simp] theorem PartialTranscriptAt.completeWith_root : {s : FreeM P Unit} →
  (tr : Transcript l s) →
    PartialTranscriptAt.completeWith l (.root s) ⟨⟩ tr = tr
  | .pure _, _ => rfl
  | .liftBind a next, ⟨x, tr⟩ =>
    (PartialTranscriptAt.completeWith_down l (next := next) x (.root _) ⟨⟩ tr).trans
      (congrArg (Sigma.mk (β := fun y => Transcript l (next (l.toFunB a y))) x)
        (PartialTranscriptAt.completeWith_root tr))

namespace KnowledgeStateFunction

variable {l} {s : FreeM P Unit} {S : Type} {Win : S → Type}
    {W : S → Transcript l s → Type}
  {admissible : S → Prop} {relIn : (stmt : S) → Win stmt → Prop}
  {validOutput : (stmt : S) → (tr : Transcript l s) → W stmt tr → Prop}
  (F : KnowledgeStateFunction l s S W Win admissible relIn validOutput)

/-! ### Backward extraction along a transcript -/

/-- Backward extraction from an output witness to the witness at a cursor, built only from a
witness family `Witness` and the maps `stepMap` and `leafMap`. -/
def extractFromMaps
    (Witness : ∀ (_stmt : S) {t : FreeM P Unit} (sp : Cursor.Spine s t),
      PartialTranscriptAt l sp → Type)
    (stepMap : ∀ (stmt : S) {a next} (sp : Cursor.Spine s (.liftBind a next))
      (history : PartialTranscriptAt l sp) (x : Move l a),
      Witness stmt (sp.comp (.down (l.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc l sp history x) → Witness stmt sp history)
    (leafMap : ∀ (stmt : S) (sp : Cursor.Spine s (.pure ⟨⟩)) (history : PartialTranscriptAt l sp),
      W stmt (PartialTranscriptAt.complete l sp history) → Witness stmt sp history)
    (stmt : S) : {t : FreeM P Unit} → (sp : Cursor.Spine s t) →
    (history : PartialTranscriptAt l sp) → (tr : Transcript l t) →
    W stmt (PartialTranscriptAt.completeWith l sp history tr) → Witness stmt sp history
  | .pure _, sp, history, _, w => leafMap stmt sp history w
  | .liftBind _ _, sp, history, ⟨x, tr⟩, w =>
    stepMap stmt sp history x
      (extractFromMaps Witness stepMap leafMap stmt _ (PartialTranscriptAt.snoc l sp history x)
        tr w)

/-- Extract backwards to the witness at a cursor, along the remaining transcript below that
cursor, from an output witness at the completed transcript through the cursor's prefix. -/
def extractFrom (stmt : S) : {t : FreeM P Unit} → (sp : Cursor.Spine s t) →
    (history : PartialTranscriptAt l sp) → (tr : Transcript l t) →
    W stmt (PartialTranscriptAt.completeWith l sp history tr) → F.Witness stmt sp history :=
  extractFromMaps F.Witness F.extractStep F.extractLeaf stmt

/-- At a completed cursor, extraction is the leaf map. -/
@[simp] theorem extractFrom_pure (stmt : S) (sp : Cursor.Spine s (.pure ⟨⟩))
    (history : PartialTranscriptAt l sp) (tr : Transcript l (.pure ⟨⟩ : FreeM P Unit))
    (w : W stmt (PartialTranscriptAt.complete l sp history)) :
    F.extractFrom stmt sp history tr w = F.extractLeaf stmt sp history w := rfl

/-- At a node, extraction applies the node's step map to the witness extracted below it. This
covers public messages, oracle messages and challenges alike. -/
@[simp] theorem extractFrom_liftBind (stmt : S) {a : P.A} {next : P.B a → FreeM P Unit}
    (sp : Cursor.Spine s (.liftBind a next)) (history : PartialTranscriptAt l sp) (x : Move l a)
    (tr : Transcript l (next (l.toFunB a x)))
    (w : W stmt (PartialTranscriptAt.completeWith l sp history (t := .liftBind a next) ⟨x, tr⟩)) :
    F.extractFrom stmt sp history (s := s) (t := .liftBind a next) ⟨x, tr⟩ w =
      F.extractStep stmt sp history x
        (F.extractFrom stmt _ (PartialTranscriptAt.snoc l sp history x) tr w) := rfl

/-- Backward extraction along a completed transcript: the leaf map, then the step maps from the
last move to the first, then the root map. -/
def extractAlong (stmt : S) (tr : Transcript l s) (w : W stmt tr) : Win stmt :=
  F.extractRoot stmt (F.extractFrom stmt (.root s) ⟨⟩ tr
    (cast (congrArg (W stmt) (PartialTranscriptAt.completeWith_root l tr).symm) w))

/-- The witness at the leaf cursor of a transcript, given an output witness. -/
def leafWitness (stmt : S) (tr : Transcript l s) (w : W stmt tr) :
    F.Witness stmt (completeSpine l tr) (completeMoves l tr) :=
  F.extractLeaf stmt _ _ (cast (congrArg (W stmt) (complete_completeMoves l tr).symm) w)

/-- Some challenge on the remaining transcript is bad for the extracted witnesses: `state` is
true after it and false before it, both at the witnesses that `extractFromMaps` computes from the
given output witness. -/
def badChallengeFromMaps
    (Witness : ∀ (_stmt : S) {t : FreeM P Unit} (sp : Cursor.Spine s t),
      PartialTranscriptAt l sp → Type)
    (state : ∀ (stmt : S) {t} (sp : Cursor.Spine s t) (history : PartialTranscriptAt l sp),
      Witness stmt sp history → Prop)
    (stepMap : ∀ (stmt : S) {a next} (sp : Cursor.Spine s (.liftBind a next))
      (history : PartialTranscriptAt l sp) (x : Move l a),
      Witness stmt (sp.comp (.down (l.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc l sp history x) → Witness stmt sp history)
    (leafMap : ∀ (stmt : S) (sp : Cursor.Spine s (.pure ⟨⟩)) (history : PartialTranscriptAt l sp),
      W stmt (PartialTranscriptAt.complete l sp history) → Witness stmt sp history)
    (stmt : S) : {t : FreeM P Unit} →
    (sp : Cursor.Spine s t) → (history : PartialTranscriptAt l sp) → (tr : Transcript l t) →
    W stmt (PartialTranscriptAt.completeWith l sp history tr) → Prop
  | .pure _, _, _, _, _ => False
  | .liftBind a _, sp, history, ⟨x, tr⟩, w =>
    (owner l a = .receiver ∧
      ¬ state stmt sp history
        ((extractFromMaps Witness stepMap leafMap) stmt sp history ⟨x, tr⟩ w) ∧
      state stmt (sp.comp (.down (l.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc l sp history x)
        ((extractFromMaps Witness stepMap leafMap) stmt _
          (PartialTranscriptAt.snoc l sp history x) tr w)) ∨
    badChallengeFromMaps Witness state stepMap leafMap stmt _
      (PartialTranscriptAt.snoc l sp history x) tr w

/-- `badChallengeFromMaps` for the state and maps of `F`: some challenge on the remaining
transcript has a true state after it and a false state before it, at the witnesses that
`F.extractFrom` computes from the output witness. -/
def BadChallengeFrom (stmt : S) : {t : FreeM P Unit} →
    (sp : Cursor.Spine s t) → (history : PartialTranscriptAt l sp) → (tr : Transcript l t) →
    W stmt (PartialTranscriptAt.completeWith l sp history tr) → Prop :=
  badChallengeFromMaps F.Witness F.toFun F.extractStep F.extractLeaf stmt

/-- `BadChallengeFrom` at the root: some challenge along the completed transcript `tr` has a true
state after it and a false state before it, at the witnesses extracted backwards from the output
witness `w`. -/
def BadChallengeAlong (stmt : S) (tr : Transcript l s) (w : W stmt tr) : Prop :=
  F.BadChallengeFrom stmt (.root s) ⟨⟩ tr
    (cast (congrArg (W stmt) (PartialTranscriptAt.completeWith_root l tr).symm) w)

/-- A valid output witness either extracts to a true state at a prefix or encounters a bad
receiver transition on the remaining transcript. -/
theorem state_or_badChallengeFrom (stmt : S) : {t : FreeM P Unit} →
    (sp : Cursor.Spine s t) → (history : PartialTranscriptAt l sp) → (tr : Transcript l t) →
    (w : W stmt (PartialTranscriptAt.completeWith l sp history tr)) →
    validOutput stmt (PartialTranscriptAt.completeWith l sp history tr) w →
    F.toFun stmt sp history (F.extractFrom stmt sp history tr w) ∨
      F.BadChallengeFrom stmt sp history tr w
  | .pure _, sp, history, _, w, hv => Or.inl (F.fullTranscript sp history stmt w hv)
  | .liftBind a _, sp, history, ⟨x, tr⟩, w, hv => by
    classical
    obtain good | bad := state_or_badChallengeFrom stmt _
      (PartialTranscriptAt.snoc l sp history x) tr w hv
    · by_cases before : F.toFun stmt sp history (F.extractFrom stmt sp history ⟨x, tr⟩ w)
      · exact Or.inl before
      · cases ho : owner l a with
        | sender => exact Or.inl (F.proverMove sp history stmt ho x _ good)
        | receiver => exact Or.inr (Or.inl ⟨ho, before, good⟩)
    · exact Or.inr (Or.inr bad)

/-- Failure of the root knowledge state on the extracted witness identifies a bad receiver
transition on that same witness, without an admissibility or input-relation premise. -/
theorem extraction_failure_implies_badChallengeAlong_of_root (stmt : S) (tr : Transcript l s)
    (w : W stmt tr) (hv : validOutput stmt tr w)
    (hf : ¬ F.toFun stmt (.root s) ⟨⟩
      (F.extractFrom stmt (.root s) ⟨⟩ tr
        (cast (congrArg (W stmt) (PartialTranscriptAt.completeWith_root l tr).symm) w))) :
    F.BadChallengeAlong stmt tr w := by
  have hv' : validOutput stmt (PartialTranscriptAt.completeWith l (.root s) ⟨⟩ tr)
      (cast (congrArg (W stmt) (PartialTranscriptAt.completeWith_root l tr).symm) w) := by
    have he : (⟨PartialTranscriptAt.completeWith l (.root s) ⟨⟩ tr,
        cast (congrArg (W stmt) (PartialTranscriptAt.completeWith_root l tr).symm) w⟩ :
        (tr : Transcript l s) × W stmt tr) = ⟨tr, w⟩ :=
      Sigma.ext (PartialTranscriptAt.completeWith_root l tr) (cast_heq _ _)
    exact (congrArg (fun z : (tr : Transcript l s) × W stmt tr =>
      validOutput stmt z.1 z.2) he).mpr hv
  obtain good | bad := F.state_or_badChallengeFrom stmt (.root s) ⟨⟩ tr _ hv'
  · exact (hf good).elim
  · exact bad

/-- Failure to extract a valid input witness from a valid output identifies a bad receiver
transition with the witness extracted from that same output, for every protocol tree. -/
theorem extraction_failure_implies_badChallengeAlong (stmt : S) (tr : Transcript l s)
    (w : W stmt tr) (hadm : admissible stmt) (hv : validOutput stmt tr w)
    (hf : ¬ relIn stmt (F.extractAlong stmt tr w)) : F.BadChallengeAlong stmt tr w :=
  F.extraction_failure_implies_badChallengeAlong_of_root stmt tr w hv
    (fun good => hf (F.emptyTranscript stmt hadm _ good))

/-! ### Local errors -/

/-- The bad challenges at a receiver prefix. A challenge is bad when some later witness `wit`
makes the state true after it, while the state before it is false at `extractStep … wit`. The
witness is existential. The set therefore contains the bad challenges along every completion of
the prefix. -/
def badChallenge {a : P.A} {next : P.B a → FreeM P Unit}
    (sp : Cursor.Spine s (.liftBind a next)) (history : PartialTranscriptAt l sp) (stmt : S) :
    Set (Move l a) :=
  {x | ∃ wit, ¬ F.toFun stmt sp history (F.extractStep stmt sp history x wit) ∧
    F.toFun stmt (sp.comp (.down (l.toFunB a x) (.root _)))
      (PartialTranscriptAt.snoc l sp history x) wit}

end KnowledgeStateFunction

namespace KnowledgeStateFunction

variable {l}

variable {S : Type}

/-! ### Restriction below a first move -/

/-- The state function below a first move. Its input witnesses are the witnesses after that
move, and `extractRoot` is the identity. Its admissibility is `False`. Its root obligation is
therefore vacuous. The other fields are the original ones, reindexed below the move. -/
def child {a : P.A} {next : P.B a → FreeM P Unit} {S : Type} {Win : S → Type}
    {W : S → Transcript l (.liftBind a next) → Type} {admissible : S → Prop}
      {relIn : (stmt : S) →
      Win stmt → Prop}
    {validOutput : (stmt : S) → (tr : Transcript l (.liftBind a next)) → W stmt tr → Prop}
    (F : KnowledgeStateFunction l (.liftBind a next) S W Win admissible
      relIn validOutput)
    (x : Move l a) :
    KnowledgeStateFunction l (next (l.toFunB a x)) S (fun stmt tr => W stmt ⟨x, tr⟩)
      (fun stmt => F.Witness stmt (.down (l.toFunB a x) (.root _)) ⟨⟨x, rfl⟩, ⟨⟩⟩) (fun _ => False)
      (fun _ _ => True) (fun stmt tr w => validOutput stmt ⟨x, tr⟩ w) where
  Witness stmt {_} sp history := F.Witness stmt (.down _ sp) ⟨⟨x, rfl⟩, history⟩
  toFun stmt {_} sp history := F.toFun stmt (.down _ sp) ⟨⟨x, rfl⟩, history⟩
  extractRoot _ w := w
  extractStep stmt {_ _} sp history := F.extractStep stmt (.down _ sp) ⟨⟨x, rfl⟩, history⟩
  extractLeaf stmt sp history := F.extractLeaf stmt (.down _ sp) ⟨⟨x, rfl⟩, history⟩
  emptyTranscript _ h := h.elim
  proverMove sp history := F.proverMove (.down _ sp) ⟨⟨x, rfl⟩, history⟩
  fullTranscript sp history := F.fullTranscript (.down _ sp) ⟨⟨x, rfl⟩, history⟩

/-- Backward extraction below a first move is the extraction of the restricted state function.
The output witness is transported to the completed transcript of either side. -/
theorem extractFrom_child {a : P.A} {next : P.B a → FreeM P Unit} {Win : S → Type}
    {W : S → Transcript l (.liftBind a next) → Type} {admissible : S → Prop}
      {relIn : (stmt : S) →
      Win stmt → Prop}
    {validOutput : (stmt : S) → (tr : Transcript l (.liftBind a next)) → W stmt tr → Prop}
    (F : KnowledgeStateFunction l (.liftBind a next) S W Win admissible
      relIn validOutput)
    (stmt : S) (x : Move l a) : ∀ {t : FreeM P Unit}
      (sp : Cursor.Spine (next (l.toFunB a x)) t) (history : PartialTranscriptAt l sp)
      (tr : Transcript l t) {α : Type} (w : α)
      (e : α = W stmt (PartialTranscriptAt.completeWith l (.down _ sp) ⟨⟨x, rfl⟩, history⟩ tr))
      (e' : α = W stmt ⟨x, PartialTranscriptAt.completeWith l sp history tr⟩),
      F.extractFrom stmt (.down _ sp) ⟨⟨x, rfl⟩, history⟩ tr (cast e w) =
        (F.child x).extractFrom stmt sp history tr (cast e' w)
  | .pure _, _, _, _, _, _, _, _ => rfl
  | .liftBind _ _, sp, history, ⟨y, tr⟩, _, w, e, e' =>
    congrArg ((F.child x).extractStep stmt sp history y)
      (extractFrom_child F stmt x (sp.comp _) (PartialTranscriptAt.snoc l sp history y) tr w e e')

/-- `extractFrom_child` with the output witness typed at the restricted state function's
completed transcript. The restricted extraction receives it unchanged, and the left side
transports it along `PartialTranscriptAt.completeWith_down`. -/
theorem extractFrom_child_family {a : P.A}
    {next : P.B a → FreeM P Unit} {Win : S → Type}
    {W : S → Transcript l (.liftBind a next) → Type} {admissible : S → Prop}
      {relIn : (stmt : S) →
      Win stmt → Prop}
    {validOutput : (stmt : S) → (tr : Transcript l (.liftBind a next)) → W stmt tr → Prop}
    (F : KnowledgeStateFunction l (.liftBind a next) S W Win admissible
      relIn validOutput)
    (stmt : S) (x : Move l a) {t : FreeM P Unit}
    (sp : Cursor.Spine (next (l.toFunB a x)) t) (history : PartialTranscriptAt l sp)
    (tr : Transcript l t) (w : W stmt ⟨x, PartialTranscriptAt.completeWith l sp history tr⟩) :
    F.extractFrom stmt (.down _ sp) ⟨⟨x, rfl⟩, history⟩ tr
        (cast (congrArg (W stmt)
          (PartialTranscriptAt.completeWith_down l x sp history tr).symm) w) =
      (F.child x).extractFrom stmt sp history tr w :=
  extractFrom_child F stmt x sp history tr w _ rfl

/-- Restricting below a first move preserves bad transitions and their suffix-extracted witness.
The output witness is transported only along the equation for prefix completion. -/
theorem badChallengeFrom_child {a : P.A} {next : P.B a → FreeM P Unit} {Win : S → Type}
    {W : S → Transcript l (.liftBind a next) → Type} {admissible : S → Prop}
    {relIn : (stmt : S) → Win stmt → Prop}
    {validOutput : (stmt : S) → (tr : Transcript l (.liftBind a next)) → W stmt tr → Prop}
    (F : KnowledgeStateFunction l (.liftBind a next) S W Win admissible
      relIn validOutput)
    (stmt : S) (x : Move l a) : ∀ {t : FreeM P Unit}
      (sp : Cursor.Spine (next (l.toFunB a x)) t) (history : PartialTranscriptAt l sp)
      (tr : Transcript l t) {α : Type} (w : α)
      (e : α = W stmt (PartialTranscriptAt.completeWith l (.down _ sp) ⟨⟨x, rfl⟩, history⟩ tr))
      (e' : α = W stmt ⟨x, PartialTranscriptAt.completeWith l sp history tr⟩),
      F.BadChallengeFrom stmt (.down _ sp) ⟨⟨x, rfl⟩, history⟩ tr (cast e w) ↔
        (F.child x).BadChallengeFrom stmt sp history tr (cast e' w)
  | .pure _, _, _, _, _, _, _, _ => Iff.rfl
  | .liftBind b cont, sp, history, ⟨y, tr⟩, _, w, e, e' => by
    have before := congrArg (F.toFun stmt (.down _ sp) ⟨⟨x, rfl⟩, history⟩)
      (F.extractFrom_child stmt x sp history ⟨y, tr⟩ w e e')
    have after := congrArg
      (F.toFun stmt (.down (l.toFunB a x) (sp.comp (.down (l.toFunB b y) (.root _))))
        ⟨⟨x, rfl⟩, PartialTranscriptAt.snoc l sp history y⟩)
      (F.extractFrom_child stmt x (sp.comp (.down _ (.root _)))
        (PartialTranscriptAt.snoc l sp history y) tr w e e')
    exact or_congr
      (and_congr Iff.rfl (and_congr (not_congr (iff_of_eq before)) (iff_of_eq after)))
      (F.badChallengeFrom_child stmt x (sp.comp (.down _ (.root _)))
        (PartialTranscriptAt.snoc l sp history y) tr w e e')

/-- At a first move, a bad transition is either that move with its actual suffix extraction,
or a bad transition of the restricted state function along the rest of the transcript. -/
theorem badChallengeAlong_liftBind {a : P.A} {next : P.B a → FreeM P Unit}
    {Win : S → Type} {W : S → Transcript l (.liftBind a next) → Type}
    {admissible : S → Prop} {relIn : (stmt : S) → Win stmt → Prop}
    {validOutput : (stmt : S) → (tr : Transcript l (.liftBind a next)) → W stmt tr → Prop}
    (F : KnowledgeStateFunction l (.liftBind a next) S W Win admissible
      relIn validOutput)
    (stmt : S) (x : Move l a) (tr : Transcript l (next (l.toFunB a x))) (w : W stmt ⟨x, tr⟩) :
    F.BadChallengeAlong stmt ⟨x, tr⟩ w ↔
      (let after := (F.child x).extractFrom stmt (.root _) ⟨⟩ tr
        (cast (congrArg (fun tr => W stmt ⟨x, tr⟩)
          (PartialTranscriptAt.completeWith_root l tr).symm) w)
      owner l a = .receiver ∧
        ¬ F.toFun stmt (.root _) ⟨⟩ (F.extractStep stmt (.root _) ⟨⟩ x after) ∧
        (F.child x).toFun stmt (.root _) ⟨⟩ after) ∨
      (F.child x).BadChallengeAlong stmt tr w := by
  let e := congrArg (W stmt)
    (PartialTranscriptAt.completeWith_root l (s := .liftBind a next) ⟨x, tr⟩).symm
  let e' := congrArg (fun tr => W stmt ⟨x, tr⟩) (PartialTranscriptAt.completeWith_root l tr).symm
  have he := F.extractFrom_child stmt x (.root _) ⟨⟩ tr w e e'
  have before := congrArg (fun after => F.toFun stmt (.root _) ⟨⟩
    (F.extractStep stmt (.root _) ⟨⟩ x after)) he
  have after := congrArg (F.toFun stmt (.down (l.toFunB a x) (.root _)) ⟨⟨x, rfl⟩, ⟨⟩⟩) he
  exact or_congr
    (and_congr Iff.rfl (and_congr (not_congr (iff_of_eq before)) (iff_of_eq after)))
    (F.badChallengeFrom_child stmt x (.root _) ⟨⟩ tr w e e')

/-! ### Local bounds -/

variable {P : PFunctor.{uA, 0}} {l : PFunctor.Lens P rolePoly}

variable {s : FreeM P Unit} {Win : S → Type}
  {W : S → Transcript l s → Type} {admissible : S → Prop}
  {relIn : (stmt : S) → Win stmt → Prop}
  {validOutput : (stmt : S) → (tr : Transcript l s) → W stmt tr → Prop}
  (F : KnowledgeStateFunction l s S W Win admissible relIn validOutput)

/-- For one statement, every receiver prefix draws a bad challenge with probability at most the
error at that same full prefix. -/
def BoundedAt (draw : PrefixDraw l ProbComp s) (ε : PrefixError l s)
    (stmt : S) : Prop :=
  ∀ (a : P.A) (next : P.B a → FreeM P Unit) (sp : Cursor.Spine s (.liftBind a next))
    (h : owner l a = .receiver) (history : PartialTranscriptAt l sp),
    letI : MeasurableSpace (Move l a) := ⊤
    𝒟[prefixSampleAt l draw sp h history] (F.badChallenge sp history stmt) ≤ ε sp h history

/-- Every admissible statement has the local error bound at every receiver prefix. -/
def LocallyBounded (draw : PrefixDraw l ProbComp s)
    (ε : PrefixError l s) : Prop :=
  ∀ stmt, admissible stmt → F.BoundedAt draw ε stmt

/-- `BoundedAt` for a node-indexed draw and error, which ignore the history. -/
abbrev BoundedAtOfNodes (draw : QueryImpl (challengeSpec l s) ProbComp)
    (ε : ChallengeNode l s → ℝ≥0∞) (stmt : S) : Prop :=
  F.BoundedAt (PrefixDraw.ofNodes l draw) (PrefixError.ofNodes l ε) stmt

/-- `LocallyBounded` for a node-indexed draw and error, which ignore the history. -/
abbrev LocallyBoundedOfNodes (draw : QueryImpl (challengeSpec l s) ProbComp)
    (ε : ChallengeNode l s → ℝ≥0∞) : Prop :=
  F.LocallyBounded (PrefixDraw.ofNodes l draw) (PrefixError.ofNodes l ε)

end KnowledgeStateFunction

variable {P : PFunctor.{uA, 0}} (l : PFunctor.Lens P rolePoly)

/-- Round-by-round knowledge soundness is the existence of a locally bounded knowledge state
function. -/
theorem rbrKnowledgeSoundness_iff_exists_locallyBounded {s : FreeM P Unit} {S : Type}
    {Win : S → Type}
    {W : S → Transcript l s → Type} {admissible : S → Prop}
      {relIn : (stmt : S) → Win stmt → Prop}
    {validOutput : (stmt : S) → (tr : Transcript l s) → W stmt tr → Prop}
    {draw : PrefixDraw l ProbComp s} {ε : PrefixError l s} :
    rbrKnowledgeSoundness l s admissible relIn validOutput draw ε ↔
      ∃ F : KnowledgeStateFunction l s S W Win admissible relIn validOutput,
        F.LocallyBounded draw ε := Iff.rfl

namespace KnowledgeStateFunction

variable {l} {S : Type}

/-- The restricted state function `F.child x` keeps the bound of `F`, with the move `x`
prepended to the histories that the draw and the error read. -/
theorem BoundedAt.child {a : P.A} {next : P.B a → FreeM P Unit} {Win : S → Type}
    {W : S → Transcript l (.liftBind a next) → Type} {admissible : S → Prop}
      {relIn : (stmt : S) →
      Win stmt → Prop}
    {validOutput : (stmt : S) → (tr : Transcript l (.liftBind a next)) → W stmt tr → Prop}
    {F : KnowledgeStateFunction l (.liftBind a next) S W Win admissible relIn
    validOutput}
    {draw : PrefixDraw l ProbComp (.liftBind a next)}
    {ε : PrefixError l (.liftBind a next)} {stmt : S} (h : F.BoundedAt draw ε stmt)
    (x : Move l a) :
    (F.child x).BoundedAt (fun sp ho history => draw (.down _ sp) ho ⟨⟨x, rfl⟩, history⟩)
      (fun sp ho history => ε (.down _ sp) ho ⟨⟨x, rfl⟩, history⟩) stmt :=
  fun a' next' sp ho history => h a' next' (.down _ sp) ho ⟨⟨x, rfl⟩, history⟩

end KnowledgeStateFunction

end Interactive
