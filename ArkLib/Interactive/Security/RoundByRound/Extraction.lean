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
and states the local error bound that round-by-round knowledge soundness asks of the chosen state
function.
Measured extraction, state restoration and composition build on these operations.

## Extraction along a transcript

* `completeSpine` and `completeMoves` turn a completed transcript into its leaf cursor and the
  moves along it. `PartialTranscriptAt.completeWith` completes a prefix with the rest of a
  transcript below its cursor.
* `KnowledgeStateFunction.extractAlong` runs the backward maps along a completed transcript:
  the leaf map on the output witness, the step maps back to the root, and the root map,
  which returns an input witness or `none`. `extractFrom` starts at a cursor instead, with the
  output witness at the transcript that completes the cursor's prefix
  (`PartialTranscriptAt.completeWith`).
* Two notions of bad challenge are used. `BadChallengeFrom` and `BadChallengeAlong` are events
  on one completed transcript and one output witness. They hold when, at some challenge, the
  state is true after it and false before it. Both states are taken at the witnesses that
  backward extraction computes from that output witness.
  `extraction_failure_implies_badChallengeAlong` shows that if extraction fails on a valid
  output, some challenge on the transcript was bad in this sense.
* `badChallenge pathPrefix history stmt` is a set of challenges at one prefix. It has no completed
  transcript and no output witness. A challenge is in it when some later witness, not
  necessarily the extracted one, makes the state true after the challenge. The state before the
  challenge must be false at the earlier witness that `extractStep` computes from it.
* The second event is larger. A challenge that is bad along an actual transcript lies in it, but
  another witness may also put a challenge in it. The local bounds control this larger event, so
  they cover every completion of the prefix.
* Both are the knowledge version of an escape and a flip in `Implications/RoundByRound.lean`.
* `KnowledgeStateFunction.child` is the state function below a first move. The `_child` lemmas
  relate extraction and bad challenges below that move to those of the original function.

## Local bounds

* `BoundedAtPrefixDraw` bounds the probability of a bad challenge at every receiver prefix, for
  one statement, with a draw and an error that may read the history. `LocallyBoundedPrefixDraw`
  asks this for every statement. It is the contract that a chosen state function must meet.
  `BoundedAt` and `LocallyBounded` take a draw and an error per challenge node.
* `rbrKnowledgeSoundnessPrefixDraw_iff_exists_locallyBoundedPrefixDraw` shows that
  `rbrKnowledgeSoundnessPrefixDraw` is exactly the existence of a locally bounded state function.
* `BoundedAtPrefixDraw.child` keeps the bound below a first move.
* `OracleVerifier.KnowledgeStateFunction` names the state functions of an oracle verifier, and
  `OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded` states round-by-round
  knowledge soundness of an oracle verifier through them.

## References

* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/

@[expose] public section

universe uA v

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

variable {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)

/-! ### Transcripts as cursors -/

/-- The leaf cursor reached by a completed transcript. -/
def completeSpine : {protocol : FreeM P Unit} → Generic.Transcript roles protocol →
    Cursor.Spine protocol
    (.pure ⟨⟩)
  | .pure _, _ => .root _
  | .liftBind a _, ⟨x, tr⟩ => .down (roles.toFunB a x) (completeSpine tr)

/-- The full moves of a completed transcript, decorating its leaf cursor. -/
def completeMoves : {protocol : FreeM P Unit} → (tr : Generic.Transcript roles protocol) →
    PartialTranscriptAt roles (completeSpine roles tr)
  | .pure _, _ => ⟨⟩
  | .liftBind _ _, ⟨x, tr⟩ => ⟨⟨x, rfl⟩, completeMoves tr⟩

/-- Completing the full moves of a transcript returns the transcript. -/
@[simp] theorem complete_completeMoves : {protocol : FreeM P Unit} → (tr : Generic.Transcript roles
    protocol) →
    PartialTranscriptAt.complete roles (completeSpine roles tr) (completeMoves roles tr) = tr
  | .pure _, _ => rfl
  | .liftBind a next, ⟨x, tr⟩ =>
    congrArg (Sigma.mk (β := fun y => Generic.Transcript roles (next (roles.toFunB a y))) x)
      (complete_completeMoves (protocol := next _) tr)

/-- The leaf cursor of a transcript has one edge per move. -/
@[simp] theorem length_completeSpine_liftBind {a : P.A} {next : P.B a → FreeM P Unit}
    (x : Move roles a) (tr : Generic.Transcript roles (next (roles.toFunB a x))) :
    (completeSpine roles (protocol := .liftBind a next) ⟨x, tr⟩).length =
      (completeSpine roles tr).length + 1 := rfl

/-- The completed transcript through a full prefix followed by the rest of a transcript below its
cursor. -/
def PartialTranscriptAt.completeWith {protocol : FreeM P Unit} : {t : FreeM P Unit} →
    (pathPrefix : Cursor.Spine protocol t) → PartialTranscriptAt roles pathPrefix →
      Generic.Transcript
      roles t → Generic.Transcript roles protocol
  | .pure _, pathPrefix, history, _ => PartialTranscriptAt.complete roles pathPrefix history
  | .liftBind _ _, pathPrefix, history, ⟨x, tr⟩ =>
    PartialTranscriptAt.completeWith (pathPrefix.comp (.down _ (.root _)))
      (PartialTranscriptAt.snoc roles pathPrefix history x) tr

/-- Below a first move, completing a prefix with a transcript keeps the move. -/
@[simp] theorem PartialTranscriptAt.completeWith_down {a : P.A}
    {next : P.B a → FreeM P Unit}
    (x : Move roles a) : {t : FreeM P Unit} → (pathPrefix : Cursor.Spine (next (roles.toFunB a x))
      t) →
    (history : PartialTranscriptAt roles pathPrefix) → (tr : Generic.Transcript roles t) →
    PartialTranscriptAt.completeWith roles (protocol := .liftBind a next) (.down _ pathPrefix) ⟨⟨x,
      rfl⟩, history⟩ tr =
      ⟨x, PartialTranscriptAt.completeWith roles pathPrefix history tr⟩
  | .pure _, _, _, _ => rfl
  | .liftBind _ _, pathPrefix, history, ⟨y, tr⟩ =>
    PartialTranscriptAt.completeWith_down x (pathPrefix.comp _) (PartialTranscriptAt.snoc roles
      pathPrefix history y) tr

/-- Completing the empty prefix with a transcript returns the transcript. -/
@[simp] theorem PartialTranscriptAt.completeWith_root : {protocol : FreeM P Unit} →
  (tr : Generic.Transcript roles protocol) →
    PartialTranscriptAt.completeWith roles (.root protocol) ⟨⟩ tr = tr
  | .pure _, _ => rfl
  | .liftBind a next, ⟨x, tr⟩ =>
    (PartialTranscriptAt.completeWith_down roles (next := next) x (.root _) ⟨⟩ tr).trans
      (congrArg (Sigma.mk (β := fun y => Generic.Transcript roles (next (roles.toFunB a y))) x)
        (PartialTranscriptAt.completeWith_root tr))

namespace KnowledgeStateFunction

variable {roles} {protocol : FreeM P Unit} {StmtIn : Type} {WitIn : StmtIn → Type}
    {W : StmtIn → Generic.Transcript roles protocol → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
  (F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput)

/-! ### Backward extraction along a transcript -/

/-- Backward extraction from an output witness to the witness at a cursor, built only from a
witness family `Witness` and the maps `stepMap` and `leafMap`. -/
def extractFromMaps
    (Witness : ∀ (_stmt : StmtIn) {t : FreeM P Unit} (pathPrefix : Cursor.Spine protocol t),
      PartialTranscriptAt roles pathPrefix → Type)
    (stepMap : ∀ (stmt : StmtIn) {a next} (pathPrefix : Cursor.Spine protocol (.liftBind a next))
      (history : PartialTranscriptAt roles pathPrefix) (x : Move roles a),
      Witness stmt (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc roles pathPrefix history x) → Witness stmt pathPrefix history)
    (leafMap : ∀ (stmt : StmtIn) (pathPrefix : Cursor.Spine protocol (.pure ⟨⟩))
      (history : PartialTranscriptAt roles pathPrefix),
      W stmt (PartialTranscriptAt.complete roles pathPrefix history) → Witness stmt pathPrefix
        history)
    (stmt : StmtIn) : {t : FreeM P Unit} → (pathPrefix : Cursor.Spine protocol t) →
    (history : PartialTranscriptAt roles pathPrefix) → (tr : Generic.Transcript roles t) →
    W stmt (PartialTranscriptAt.completeWith roles pathPrefix history tr) → Witness stmt pathPrefix
      history
  | .pure _, pathPrefix, history, _, w => leafMap stmt pathPrefix history w
  | .liftBind _ _, pathPrefix, history, ⟨x, tr⟩, w =>
    stepMap stmt pathPrefix history x
      (extractFromMaps Witness stepMap leafMap stmt _ (PartialTranscriptAt.snoc roles pathPrefix
        history x)
        tr w)

/-- Extract backwards to the witness at a cursor, along the remaining transcript below that
cursor, from an output witness at the completed transcript through the cursor's prefix. -/
def extractFrom (stmt : StmtIn) : {t : FreeM P Unit} → (pathPrefix : Cursor.Spine protocol t) →
    (history : PartialTranscriptAt roles pathPrefix) → (tr : Generic.Transcript roles t) →
    W stmt (PartialTranscriptAt.completeWith roles pathPrefix history tr) → F.Witness stmt
      pathPrefix history :=
  extractFromMaps F.Witness F.extractStep F.extractLeaf stmt

/-- At a completed cursor, extraction is the leaf map. -/
@[simp] theorem extractFrom_pure (stmt : StmtIn) (pathPrefix : Cursor.Spine protocol (.pure ⟨⟩))
    (history : PartialTranscriptAt roles pathPrefix)
    (tr : Generic.Transcript roles (.pure ⟨⟩ : FreeM P Unit))
    (w : W stmt (PartialTranscriptAt.complete roles pathPrefix history)) :
    F.extractFrom stmt pathPrefix history tr w = F.extractLeaf stmt pathPrefix history w := rfl

/-- At a node, extraction applies the node's step map to the witness extracted below it. This
covers public messages, oracle messages and challenges alike. -/
@[simp] theorem extractFrom_liftBind (stmt : StmtIn) {a : P.A} {next : P.B a → FreeM P Unit}
    (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (history : PartialTranscriptAt roles
      pathPrefix) (x : Move roles a)
    (tr : Generic.Transcript roles (next (roles.toFunB a x)))
    (w : W stmt (PartialTranscriptAt.completeWith roles pathPrefix history (t := .liftBind a next)
      ⟨x, tr⟩)) :
    F.extractFrom stmt pathPrefix history (protocol := protocol) (t := .liftBind a next) ⟨x, tr⟩ w =
      F.extractStep stmt pathPrefix history x
        (F.extractFrom stmt _ (PartialTranscriptAt.snoc roles pathPrefix history x) tr w) := rfl

/-- Backward extraction along a completed transcript: the leaf map, then the step maps from the
last move to the first, then the root map. The result is `none` if the root map fails. -/
def extractAlong (stmt : StmtIn) (tr : Generic.Transcript roles protocol) (w : W stmt tr) :
    Option (WitIn stmt) :=
  F.extractRoot stmt (F.extractFrom stmt (.root protocol) ⟨⟩ tr
    (cast (congrArg (W stmt) (PartialTranscriptAt.completeWith_root roles tr).symm) w))

/-- The witness at the leaf cursor of a transcript, given an output witness. -/
def leafWitness (stmt : StmtIn) (tr : Generic.Transcript roles protocol) (w : W stmt tr) :
    F.Witness stmt (completeSpine roles tr) (completeMoves roles tr) :=
  F.extractLeaf stmt _ _ (cast (congrArg (W stmt) (complete_completeMoves roles tr).symm) w)

/-- Some challenge on the remaining transcript is bad for the extracted witnesses: `state` is
true after it and false before it, both at the witnesses that `extractFromMaps` computes from the
given output witness. -/
def badChallengeFromMaps
    (Witness : ∀ (_stmt : StmtIn) {t : FreeM P Unit} (pathPrefix : Cursor.Spine protocol t),
      PartialTranscriptAt roles pathPrefix → Type)
    (state : ∀ (stmt : StmtIn) {t} (pathPrefix : Cursor.Spine protocol t)
      (history : PartialTranscriptAt roles pathPrefix),
      Witness stmt pathPrefix history → Prop)
    (stepMap : ∀ (stmt : StmtIn) {a next} (pathPrefix : Cursor.Spine protocol (.liftBind a next))
      (history : PartialTranscriptAt roles pathPrefix) (x : Move roles a),
      Witness stmt (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc roles pathPrefix history x) → Witness stmt pathPrefix history)
    (leafMap : ∀ (stmt : StmtIn) (pathPrefix : Cursor.Spine protocol (.pure ⟨⟩))
      (history : PartialTranscriptAt roles pathPrefix),
      W stmt (PartialTranscriptAt.complete roles pathPrefix history) → Witness stmt pathPrefix
        history)
    (stmt : StmtIn) : {t : FreeM P Unit} →
    (pathPrefix : Cursor.Spine protocol t) → (history : PartialTranscriptAt roles pathPrefix) →
      (tr : Generic.Transcript roles t) →
    W stmt (PartialTranscriptAt.completeWith roles pathPrefix history tr) → Prop
  | .pure _, _, _, _, _ => False
  | .liftBind a _, pathPrefix, history, ⟨x, tr⟩, w =>
    (owner roles a = .receiver ∧
      ¬ state stmt pathPrefix history
        ((extractFromMaps Witness stepMap leafMap) stmt pathPrefix history ⟨x, tr⟩ w) ∧
      state stmt (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc roles pathPrefix history x)
        ((extractFromMaps Witness stepMap leafMap) stmt _
          (PartialTranscriptAt.snoc roles pathPrefix history x) tr w)) ∨
    badChallengeFromMaps Witness state stepMap leafMap stmt _
      (PartialTranscriptAt.snoc roles pathPrefix history x) tr w

/-- `badChallengeFromMaps` for the state and maps of `F`: some challenge on the remaining
transcript has a true state after it and a false state before it, at the witnesses that
`F.extractFrom` computes from the output witness. -/
def BadChallengeFrom (stmt : StmtIn) : {t : FreeM P Unit} →
    (pathPrefix : Cursor.Spine protocol t) → (history : PartialTranscriptAt roles pathPrefix) →
      (tr : Generic.Transcript roles t) →
    W stmt (PartialTranscriptAt.completeWith roles pathPrefix history tr) → Prop :=
  badChallengeFromMaps F.Witness F.toFun F.extractStep F.extractLeaf stmt

/-- `BadChallengeFrom` at the root: some challenge along the completed transcript `tr` has a true
state after it and a false state before it, at the witnesses extracted backwards from the output
witness `w`. -/
def BadChallengeAlong (stmt : StmtIn) (tr : Generic.Transcript roles protocol)
    (w : W stmt tr) : Prop :=
  F.BadChallengeFrom stmt (.root protocol) ⟨⟩ tr
    (cast (congrArg (W stmt) (PartialTranscriptAt.completeWith_root roles tr).symm) w)

/-- A valid output witness either extracts to a true state at a prefix or encounters a bad
receiver transition on the remaining transcript. -/
theorem state_or_badChallengeFrom (stmt : StmtIn) : {t : FreeM P Unit} →
    (pathPrefix : Cursor.Spine protocol t) → (history : PartialTranscriptAt roles pathPrefix) →
      (tr : Generic.Transcript roles t) →
    (w : W stmt (PartialTranscriptAt.completeWith roles pathPrefix history tr)) →
    validOutput stmt (PartialTranscriptAt.completeWith roles pathPrefix history tr) w →
    F.toFun stmt pathPrefix history (F.extractFrom stmt pathPrefix history tr w) ∨
      F.BadChallengeFrom stmt pathPrefix history tr w
  | .pure _, pathPrefix, history, _, w, hv => Or.inl (F.fullTranscript pathPrefix history stmt w hv)
  | .liftBind a _, pathPrefix, history, ⟨x, tr⟩, w, hv => by
    classical
    obtain good | bad := state_or_badChallengeFrom stmt _
      (PartialTranscriptAt.snoc roles pathPrefix history x) tr w hv
    · by_cases before : F.toFun stmt pathPrefix history (F.extractFrom stmt pathPrefix history ⟨x,
      tr⟩ w)
      · exact Or.inl before
      · cases ho : owner roles a with
        | sender => exact Or.inl (F.proverMove pathPrefix history stmt ho x _ good)
        | receiver => exact Or.inr (Or.inl ⟨ho, before, good⟩)
    · exact Or.inr (Or.inr bad)

/-- Failure of the root knowledge state on the extracted witness identifies a bad receiver
transition on that same witness, without using the input relation. -/
theorem extraction_failure_implies_badChallengeAlong_of_root (stmt : StmtIn)
    (tr : Generic.Transcript roles protocol) (w : W stmt tr) (hv : validOutput stmt tr w)
    (hf : ¬ F.toFun stmt (.root protocol) ⟨⟩
      (F.extractFrom stmt (.root protocol) ⟨⟩ tr
        (cast (congrArg (W stmt) (PartialTranscriptAt.completeWith_root roles tr).symm) w))) :
    F.BadChallengeAlong stmt tr w := by
  have hv' : validOutput stmt (PartialTranscriptAt.completeWith roles (.root protocol) ⟨⟩ tr)
      (cast (congrArg (W stmt) (PartialTranscriptAt.completeWith_root roles tr).symm) w) := by
    have he : (⟨PartialTranscriptAt.completeWith roles (.root protocol) ⟨⟩ tr,
        cast (congrArg (W stmt) (PartialTranscriptAt.completeWith_root roles tr).symm) w⟩ :
        (tr : Generic.Transcript roles protocol) × W stmt tr) = ⟨tr, w⟩ :=
      Sigma.ext (PartialTranscriptAt.completeWith_root roles tr) (cast_heq _ _)
    exact (congrArg (fun z : (tr : Generic.Transcript roles protocol) × W stmt tr =>
      validOutput stmt z.1 z.2) he).mpr hv
  obtain good | bad := F.state_or_badChallengeFrom stmt (.root protocol) ⟨⟩ tr _ hv'
  · exact (hf good).elim
  · exact bad

/-- Failure to extract a valid input witness from a valid output identifies a bad receiver
transition with the witness extracted from that same output, for every protocol tree. Failure
means that extraction returns `none` or an invalid witness. -/
theorem extraction_failure_implies_badChallengeAlong (stmt : StmtIn) (tr : Generic.Transcript roles
    protocol)
    (w : W stmt tr) (hv : validOutput stmt tr w)
    (hf : ∀ wit ∈ F.extractAlong stmt tr w, ¬ relIn stmt wit) : F.BadChallengeAlong stmt tr w :=
  F.extraction_failure_implies_badChallengeAlong_of_root stmt tr w hv fun good => by
    obtain ⟨wit, hwit, hrel⟩ := F.emptyTranscript stmt _ good
    exact hf wit hwit hrel

/-! ### Local errors -/

/-- The bad challenges at a receiver prefix. A challenge is bad when some later witness `wit`
makes the state true after it, while the state before it is false at `extractStep … wit`. The
witness is existential. The set therefore contains the bad challenges along every completion of
the prefix. -/
def badChallenge {a : P.A} {next : P.B a → FreeM P Unit}
    (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (history : PartialTranscriptAt roles
      pathPrefix) (stmt : StmtIn) :
    Set (Move roles a) :=
  {x | ∃ wit, ¬ F.toFun stmt pathPrefix history (F.extractStep stmt pathPrefix history x wit) ∧
    F.toFun stmt (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
      (PartialTranscriptAt.snoc roles pathPrefix history x) wit}

end KnowledgeStateFunction

namespace KnowledgeStateFunction

variable {roles}

variable {StmtIn : Type}

/-! ### Restriction below a first move -/

/-- The state function below a first move. Its input witnesses are the witnesses after that move,
and `extractRoot` always succeeds with the same witness. Its input relation holds for every
witness. The remaining fields reindex the original ones below the move. -/
def child {a : P.A} {next : P.B a → FreeM P Unit} {StmtIn : Type} {WitIn : StmtIn → Type}
    {W : StmtIn → Generic.Transcript roles (.liftBind a next) → Type}
      {relIn : (stmt : StmtIn) →
      WitIn stmt → Prop}
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (.liftBind a next)) →
      W stmt tr → Prop}
    (F : KnowledgeStateFunction roles (.liftBind a next) StmtIn W WitIn relIn validOutput)
    (x : Move roles a) :
    KnowledgeStateFunction roles (next (roles.toFunB a x)) StmtIn (fun stmt tr => W stmt ⟨x, tr⟩)
      (fun stmt => F.Witness stmt (.down (roles.toFunB a x) (.root _)) ⟨⟨x, rfl⟩, ⟨⟩⟩)
      (fun _ _ => True) (fun stmt tr w => validOutput stmt ⟨x, tr⟩ w) where
  Witness stmt {_} pathPrefix history := F.Witness stmt (.down _ pathPrefix) ⟨⟨x, rfl⟩, history⟩
  toFun stmt {_} pathPrefix history := F.toFun stmt (.down _ pathPrefix) ⟨⟨x, rfl⟩, history⟩
  extractRoot _ w := some w
  extractStep stmt {_ _} pathPrefix history := F.extractStep stmt (.down _ pathPrefix) ⟨⟨x, rfl⟩,
    history⟩
  extractLeaf stmt pathPrefix history := F.extractLeaf stmt (.down _ pathPrefix) ⟨⟨x, rfl⟩, history⟩
  emptyTranscript _ w _ := ⟨w, rfl, trivial⟩
  proverMove pathPrefix history := F.proverMove (.down _ pathPrefix) ⟨⟨x, rfl⟩, history⟩
  fullTranscript pathPrefix history := F.fullTranscript (.down _ pathPrefix) ⟨⟨x, rfl⟩, history⟩

/-- Backward extraction below a first move is the extraction of the restricted state function.
The output witness is transported to the completed transcript of either side. -/
theorem extractFrom_child {a : P.A} {next : P.B a → FreeM P Unit} {WitIn : StmtIn → Type}
    {W : StmtIn → Generic.Transcript roles (.liftBind a next) → Type}
      {relIn : (stmt : StmtIn) →
      WitIn stmt → Prop}
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (.liftBind a next)) →
      W stmt tr → Prop}
    (F : KnowledgeStateFunction roles (.liftBind a next) StmtIn W WitIn relIn validOutput)
    (stmt : StmtIn) (x : Move roles a) : ∀ {t : FreeM P Unit}
      (pathPrefix : Cursor.Spine (next (roles.toFunB a x)) t) (history : PartialTranscriptAt roles
        pathPrefix)
      (tr : Generic.Transcript roles t) {α : Type} (w : α)
      (e : α = W stmt (PartialTranscriptAt.completeWith roles (.down _ pathPrefix) ⟨⟨x, rfl⟩,
        history⟩ tr))
      (e' : α = W stmt ⟨x, PartialTranscriptAt.completeWith roles pathPrefix history tr⟩),
      F.extractFrom stmt (.down _ pathPrefix) ⟨⟨x, rfl⟩, history⟩ tr (cast e w) =
        (F.child x).extractFrom stmt pathPrefix history tr (cast e' w)
  | .pure _, _, _, _, _, _, _, _ => rfl
  | .liftBind _ _, pathPrefix, history, ⟨y, tr⟩, _, w, e, e' =>
    congrArg ((F.child x).extractStep stmt pathPrefix history y)
      (extractFrom_child F stmt x (pathPrefix.comp _) (PartialTranscriptAt.snoc roles pathPrefix
        history y) tr w e e')

/-- `extractFrom_child` with the output witness typed at the restricted state function's
completed transcript. The restricted extraction receives it unchanged, and the left side
transports it along `PartialTranscriptAt.completeWith_down`. -/
theorem extractFrom_child_family {a : P.A}
    {next : P.B a → FreeM P Unit} {WitIn : StmtIn → Type}
    {W : StmtIn → Generic.Transcript roles (.liftBind a next) → Type}
      {relIn : (stmt : StmtIn) →
      WitIn stmt → Prop}
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (.liftBind a next)) →
      W stmt tr → Prop}
    (F : KnowledgeStateFunction roles (.liftBind a next) StmtIn W WitIn relIn validOutput)
    (stmt : StmtIn) (x : Move roles a) {t : FreeM P Unit}
    (pathPrefix : Cursor.Spine (next (roles.toFunB a x)) t)
    (history : PartialTranscriptAt roles pathPrefix) (tr : Generic.Transcript roles t)
    (w : W stmt ⟨x, PartialTranscriptAt.completeWith roles pathPrefix history tr⟩) :
    F.extractFrom stmt (.down _ pathPrefix) ⟨⟨x, rfl⟩, history⟩ tr
        (cast (congrArg (W stmt)
          (PartialTranscriptAt.completeWith_down roles x pathPrefix history tr).symm) w) =
      (F.child x).extractFrom stmt pathPrefix history tr w :=
  extractFrom_child F stmt x pathPrefix history tr w _ rfl

/-- Restricting below a first move preserves bad transitions and their suffix-extracted witness.
The output witness is transported only along the equation for prefix completion. -/
theorem badChallengeFrom_child {a : P.A} {next : P.B a → FreeM P Unit} {WitIn : StmtIn → Type}
    {W : StmtIn → Generic.Transcript roles (.liftBind a next) → Type}
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (.liftBind a next)) →
      W stmt tr → Prop}
    (F : KnowledgeStateFunction roles (.liftBind a next) StmtIn W WitIn relIn validOutput)
    (stmt : StmtIn) (x : Move roles a) : ∀ {t : FreeM P Unit}
      (pathPrefix : Cursor.Spine (next (roles.toFunB a x)) t) (history : PartialTranscriptAt roles
        pathPrefix)
      (tr : Generic.Transcript roles t) {α : Type} (w : α)
      (e : α = W stmt (PartialTranscriptAt.completeWith roles (.down _ pathPrefix) ⟨⟨x, rfl⟩,
        history⟩ tr))
      (e' : α = W stmt ⟨x, PartialTranscriptAt.completeWith roles pathPrefix history tr⟩),
      F.BadChallengeFrom stmt (.down _ pathPrefix) ⟨⟨x, rfl⟩, history⟩ tr (cast e w) ↔
        (F.child x).BadChallengeFrom stmt pathPrefix history tr (cast e' w)
  | .pure _, _, _, _, _, _, _, _ => Iff.rfl
  | .liftBind b cont, pathPrefix, history, ⟨y, tr⟩, _, w, e, e' => by
    have before := congrArg (F.toFun stmt (.down _ pathPrefix) ⟨⟨x, rfl⟩, history⟩)
      (F.extractFrom_child stmt x pathPrefix history ⟨y, tr⟩ w e e')
    have after := congrArg
      (F.toFun stmt (.down (roles.toFunB a x) (pathPrefix.comp (.down (roles.toFunB b y)
        (.root _))))
        ⟨⟨x, rfl⟩, PartialTranscriptAt.snoc roles pathPrefix history y⟩)
      (F.extractFrom_child stmt x (pathPrefix.comp (.down _ (.root _)))
        (PartialTranscriptAt.snoc roles pathPrefix history y) tr w e e')
    exact or_congr
      (and_congr Iff.rfl (and_congr (not_congr (iff_of_eq before)) (iff_of_eq after)))
      (F.badChallengeFrom_child stmt x (pathPrefix.comp (.down _ (.root _)))
        (PartialTranscriptAt.snoc roles pathPrefix history y) tr w e e')

/-- At a first move, a bad transition is either that move with its actual suffix extraction,
or a bad transition of the restricted state function along the rest of the transcript. -/
theorem badChallengeAlong_liftBind {a : P.A} {next : P.B a → FreeM P Unit}
    {WitIn : StmtIn → Type} {W : StmtIn → Generic.Transcript roles (.liftBind a next) → Type}
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (.liftBind a next)) →
      W stmt tr → Prop}
    (F : KnowledgeStateFunction roles (.liftBind a next) StmtIn W WitIn relIn validOutput)
    (stmt : StmtIn) (x : Move roles a) (tr : Generic.Transcript roles (next (roles.toFunB a x)))
      (w : W stmt ⟨x, tr⟩) :
    F.BadChallengeAlong stmt ⟨x, tr⟩ w ↔
      (let after := (F.child x).extractFrom stmt (.root _) ⟨⟩ tr
        (cast (congrArg (fun tr => W stmt ⟨x, tr⟩)
          (PartialTranscriptAt.completeWith_root roles tr).symm) w)
      owner roles a = .receiver ∧
        ¬ F.toFun stmt (.root _) ⟨⟩ (F.extractStep stmt (.root _) ⟨⟩ x after) ∧
        (F.child x).toFun stmt (.root _) ⟨⟩ after) ∨
      (F.child x).BadChallengeAlong stmt tr w := by
  let e := congrArg (W stmt)
    (PartialTranscriptAt.completeWith_root roles (protocol := .liftBind a next) ⟨x, tr⟩).symm
  let e' := congrArg (fun tr => W stmt ⟨x, tr⟩) (PartialTranscriptAt.completeWith_root roles
    tr).symm
  have he := F.extractFrom_child stmt x (.root _) ⟨⟩ tr w e e'
  have before := congrArg (fun after => F.toFun stmt (.root _) ⟨⟩
    (F.extractStep stmt (.root _) ⟨⟩ x after)) he
  have after := congrArg (F.toFun stmt (.down (roles.toFunB a x) (.root _)) ⟨⟨x, rfl⟩, ⟨⟩⟩) he
  exact or_congr
    (and_congr Iff.rfl (and_congr (not_congr (iff_of_eq before)) (iff_of_eq after)))
    (F.badChallengeFrom_child stmt x (.root _) ⟨⟩ tr w e e')

/-! ### Local bounds -/

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly}

variable {protocol : FreeM P Unit} {WitIn : StmtIn → Type}
  {W : StmtIn → Generic.Transcript roles protocol → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
  (F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput)

/-- For one statement, every receiver prefix draws a bad challenge with probability at most the
error at that same full prefix. -/
def BoundedAtPrefixDraw (draw : PrefixDraw roles ProbComp protocol) (ε : PrefixError roles protocol)
    (stmt : StmtIn) : Prop :=
  ∀ (a : P.A) (next : P.B a → FreeM P Unit) (pathPrefix : Cursor.Spine protocol (.liftBind a next))
    (h : owner roles a = .receiver) (history : PartialTranscriptAt roles pathPrefix),
    Pr{let challenge ← prefixSampleAt roles draw pathPrefix h history}[
      challenge ∈ F.badChallenge pathPrefix history stmt] ≤
      ε pathPrefix h history

/-- Every statement has the local error bound at every receiver prefix. -/
def LocallyBoundedPrefixDraw (draw : PrefixDraw roles ProbComp protocol)
    (ε : PrefixError roles protocol) : Prop :=
  ∀ stmt, F.BoundedAtPrefixDraw draw ε stmt

/-- `BoundedAtPrefixDraw` for a draw and an error per challenge node, which ignore the
history. -/
abbrev BoundedAt (draw : QueryImpl (challengeSpec roles protocol) ProbComp)
    (ε : ChallengeNode roles protocol → ℝ≥0∞) (stmt : StmtIn) : Prop :=
  F.BoundedAtPrefixDraw (PrefixDraw.ofNodes roles draw) (PrefixError.ofNodes roles ε) stmt

/-- `LocallyBoundedPrefixDraw` for a draw and an error per challenge node, which ignore the
history. -/
abbrev LocallyBounded (draw : QueryImpl (challengeSpec roles protocol) ProbComp)
    (ε : ChallengeNode roles protocol → ℝ≥0∞) : Prop :=
  F.LocallyBoundedPrefixDraw (PrefixDraw.ofNodes roles draw) (PrefixError.ofNodes roles ε)

end KnowledgeStateFunction

variable {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly)

/-- Round-by-round knowledge soundness is the existence of a locally bounded knowledge state
function. -/
theorem rbrKnowledgeSoundnessPrefixDraw_iff_exists_locallyBoundedPrefixDraw
    {protocol : FreeM P Unit} {StmtIn : Type}
    {WitIn : StmtIn → Type}
    {W : StmtIn → Generic.Transcript roles protocol → Type}
      {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
    {draw : PrefixDraw roles ProbComp protocol} {ε : PrefixError roles protocol} :
    rbrKnowledgeSoundnessPrefixDraw roles protocol relIn validOutput draw ε ↔
      ∃ F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput,
        F.LocallyBoundedPrefixDraw draw ε := Iff.rfl

namespace KnowledgeStateFunction

variable {roles} {StmtIn : Type}

/-- The restricted state function `F.child x` keeps the bound of `F`, with the move `x`
prepended to the histories that the draw and the error read. -/
theorem BoundedAtPrefixDraw.child {a : P.A} {next : P.B a → FreeM P Unit} {WitIn : StmtIn → Type}
    {W : StmtIn → Generic.Transcript roles (.liftBind a next) → Type}
      {relIn : (stmt : StmtIn) →
      WitIn stmt → Prop}
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (.liftBind a next)) →
      W stmt tr → Prop}
    {F : KnowledgeStateFunction roles (.liftBind a next) StmtIn W WitIn relIn validOutput}
    {draw : PrefixDraw roles ProbComp (.liftBind a next)}
    {ε : PrefixError roles (.liftBind a next)} {stmt : StmtIn}
    (h : F.BoundedAtPrefixDraw draw ε stmt) (x : Move roles a) :
    (F.child x).BoundedAtPrefixDraw
      (fun pathPrefix ho history => draw (.down _ pathPrefix) ho ⟨⟨x, rfl⟩, history⟩)
      (fun pathPrefix ho history => ε (.down _ pathPrefix) ho ⟨⟨x, rfl⟩, history⟩) stmt :=
  fun a' next' pathPrefix ho history => h a' next' (.down _ pathPrefix) ho ⟨⟨x, rfl⟩, history⟩

end KnowledgeStateFunction

/-! ### Knowledge state functions of oracle verifiers -/

namespace OracleVerifier

variable {StmtIn StmtOut : Type} {protocol : OracleProtocolSpec}
  {inputOracles outputOracles : OracleBundle}

/-- A knowledge state function for the oracle verifier `V` on the oracle protocol: its valid
output witnesses at a transcript `tr` are those `w` for which `V` may accept `tr` with an output
`out` satisfying `relOut stmt tr out w`. This is the state function that
`rbrKnowledgeSoundnessUsing_iff` asks for. -/
abbrev KnowledgeStateFunction {WitIn : (StmtIn × inputOracles.Data) → Type}
    {W : (StmtIn × inputOracles.Data) → OracleTranscript protocol → Type}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (relIn : (stmt : StmtIn × inputOracles.Data) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop) : Type 1 :=
  Interactive.KnowledgeStateFunction oracleRoles protocol (StmtIn × inputOracles.Data) W WitIn
    relIn (fun stmt tr w => V.validAcceptance stmt tr {out | relOut stmt tr out w})

/-- Round-by-round knowledge soundness of an oracle verifier, with a node draw and a node error,
is the existence of a locally bounded knowledge state function for it. -/
theorem rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded
    {WitIn : (StmtIn × inputOracles.Data) → Type}
    {W : (StmtIn × inputOracles.Data) → OracleTranscript protocol → Type}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (relIn : (stmt : StmtIn × inputOracles.Data) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop)
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞) :
    V.rbrKnowledgeSoundnessUsing relIn relOut draw ε ↔
      ∃ F : V.KnowledgeStateFunction relIn relOut, F.LocallyBounded draw ε :=
  V.rbrKnowledgeSoundnessUsing_iff relIn relOut draw ε

end OracleVerifier

end Interactive
