/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.Model
public import PolyFun.PFunctor.Free.Cursor

/-!
# Prefixes and prefix draws

The round-by-round notions (`RoundByRound/Soundness.lean`, `RoundByRound/KnowledgeSoundness.lean`)
state a condition at every point of a run. In the papers that point is a partial transcript
`τ`, the moves so far. This file gives the Lean form.

* **Position.** A protocol may branch on the prover's messages, so a point of the run is a cursor
  `pathPrefix : Cursor.Spine protocol t`, a path from the root of the protocol `protocol` to a
  subtree `t`.
* **Partial transcript.** `PartialTranscriptAt roles pathPrefix` is the list of moves along
  `pathPrefix`, oracle messages included. `snoc` adds one move, and `complete` turns a partial
  transcript at a leaf into a `Transcript`.
* **Challenges.** `sampleAt` draws the challenge at a receiver cursor from a node-indexed draw.
  A `PrefixDraw` may instead read the whole history before the challenge, and a `PrefixError`
  gives an error per cursor and history. `PrefixDraw.ofNodes` and `PrefixError.ofNodes` are the
  history-free special cases.
* **Oracle verifiers.** `PrefixDraw.ofView` turns a draw over `viewRoles` into one that reads
  only the verifier's view of the history, in which each oracle message is a marker.
* **Running.** `runPrefixChallenges` runs a prover against a prefix draw.

## Universes

Moves, statements and witnesses lie in `Type`, as record D2
(`docs/design/interaction-rebuild/D2-ownership-and-universes.md`) requires. Two universes stay
general: the position universe `uA` of the move functor, and the universe `vDraw` of the monad
in which a `PrefixDraw` draws. `sampleAt` and the probability bounds built on it draw in
`ProbComp`.
-/

@[expose] public section

universe uA vDraw

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp MeasureTheory
open scoped ENNReal

variable {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)

/-- The partial transcript at a round position `pathPrefix`: the full moves made so far along the
cursor, including the oracle messages the verifier's view erases. -/
@[implicit_reducible]
def PartialTranscriptAt : {protocol t : FreeM P Unit} → Cursor.Spine protocol t → Type
  | _, _, .root _ => PUnit
  | _, _, .down (a := a) b tail =>
    {x : Move roles a // roles.toFunB a x = b} × PartialTranscriptAt tail

/-- Extend a full prefix by one move using cursor composition. -/
def PartialTranscriptAt.snoc {a : P.A} {next : P.B a → FreeM P Unit} :
    {protocol : FreeM P Unit} → (pathPrefix : Cursor.Spine protocol (.liftBind a next)) →
    PartialTranscriptAt roles pathPrefix → (x : Move roles a) →
    PartialTranscriptAt roles (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
  | _, .root _, _, x => ⟨⟨x, rfl⟩, ⟨⟩⟩
  | _, .down b tail, history, x => by
    rcases history with ⟨⟨y, h⟩, rest⟩
    exact ⟨⟨y, h⟩, PartialTranscriptAt.snoc tail rest x⟩

/-- A full prefix at a leaf is a completed transcript. -/
def PartialTranscriptAt.complete : {protocol : FreeM P Unit} →
    (pathPrefix : Cursor.Spine protocol (.pure PUnit.unit)) → PartialTranscriptAt roles pathPrefix
      → Generic.Transcript roles protocol
  | _, .root _, _ => ⟨⟩
  | _, .down b tail, history => by
    rcases history with ⟨⟨x, h⟩, rest⟩
    exact ⟨x, h.symm ▸ PartialTranscriptAt.complete tail rest⟩

/-- Case analysis of a nonempty full prefix at its first move. -/
def PartialTranscriptAt.downCases {a : P.A} {next : P.B a → FreeM P Unit}
    {t : FreeM P Unit}
    {motive : (b : P.B a) → (tail : Cursor.Spine (next b) t) →
      PartialTranscriptAt roles (.down b tail) → Sort*}
    (h : ∀ x tail history, motive (roles.toFunB a x) tail ⟨⟨x, rfl⟩, history⟩)
    (b : P.B a) (tail : Cursor.Spine (next b) t) (history : PartialTranscriptAt roles
      (.down b tail)) :
    motive b tail history := by
  rcases history with ⟨⟨x, rfl⟩, history⟩
  exact h x tail history

/-- Present every move of a full prefix through a move map into another role assignment, at the
same cursor. Each move keeps its source branch, so the cursor is unchanged.

This is the prefix counterpart of `Generic.Transcript.mapMoves`. It belongs next to PolyFun's cursor
and move-map operations (`PolyFun.PFunctor.Free.Cursor` and `PolyFun.PFunctor.Free.Path.MapMoves`)
and should move there with them. -/
def PartialTranscriptAt.mapMoves {roles' : PFunctor.Lens P rolePoly0}
    (g : PathAlong.MoveMap roles roles') :
    {protocol t : FreeM P Unit} → (pathPrefix : Cursor.Spine protocol t) →
    PartialTranscriptAt roles pathPrefix → PartialTranscriptAt roles' pathPrefix
  | _, _, .root _, _ => ⟨⟩
  | _, _, .down (a := a) _ tail, history =>
    (⟨⟨g.map a history.1.val, (g.branch a history.1.val).trans history.1.property⟩,
      PartialTranscriptAt.mapMoves g tail history.2⟩ :
      {y : Move roles' a // roles'.toFunB a y = _} × PartialTranscriptAt roles' tail)

/-- The structural node reached by a cursor ending at an interaction node. -/
def spineNode {a : P.A} {next : P.B a → FreeM P Unit} :
    {protocol : FreeM P Unit} → Cursor.Spine protocol (.liftBind a next) → Node protocol
  | _, .root _ => .inl ⟨⟩
  | _, .down b tail => .inr ⟨b, spineNode tail⟩

/-- Node lookup preserves the position at the end of the cursor. -/
theorem spineNode_position {a : P.A} {next : P.B a → FreeM P Unit} :
    {protocol : FreeM P Unit} → (pathPrefix : Cursor.Spine protocol (.liftBind a next)) →
    Node.position _ (spineNode pathPrefix) = a
  | _, .root _ => rfl
  | _, .down _ tail => spineNode_position tail

/-- A receiver cursor identifies its challenge without using any full runtime move. -/
def spineChallenge {protocol : FreeM P Unit} {a : P.A} {next : P.B a → FreeM P Unit}
    (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (h : owner roles a = .receiver) :
      ChallengeNode roles protocol :=
  ⟨spineNode pathPrefix, (congrArg (owner roles) (spineNode_position pathPrefix)).trans h⟩

/-- Draw the challenge at the receiver cursor `pathPrefix` from the node-indexed draw `draw`. The
draw does not see the history. -/
def sampleAt {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly)
    {protocol : FreeM P Unit} {a : P.A} {next : P.B a → FreeM P Unit}
    (draw : QueryImpl (challengeSpec roles protocol) ProbComp)
    (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (h : owner roles a = .receiver) :
      ProbComp (Move roles a) :=
  (fun x => Eq.mp (congrArg (Move roles) (spineNode_position pathPrefix)) x) <$>
    draw (spineChallenge roles pathPrefix h)

/-- A challenge action at each receiver prefix, with access to all earlier moves.

The history is the full prefix at the role assignment `roles`. At `oracleRoles` it contains every
oracle message in full, so a draw can read oracle messages that a passive oracle verifier reaches
only through bundle queries in its final decision. State functions, `prefixSampler` and extraction
use this full history. An oracle-verifier API that exposes a prefix draw should index it by the
`viewRoles` prefix, or require it to factor through that view. -/
abbrev PrefixDraw (m : Type → Type vDraw) (protocol : FreeM P Unit) :=
  ∀ {a next}, (pathPrefix : Cursor.Spine protocol (.liftBind a next)) → owner roles a = .receiver →
    PartialTranscriptAt roles pathPrefix → m (Move roles a)

/-- A local error at the same receiver prefix and history as its draw. -/
abbrev PrefixError (protocol : FreeM P Unit) := PrefixDraw roles (fun _ => ℝ≥0∞) protocol

/-- The prefix error that reads only the challenge node of the cursor and ignores the history. -/
def PrefixError.ofNodes {protocol : FreeM P Unit}
    (ε : ChallengeNode roles protocol → ℝ≥0∞) : PrefixError roles protocol :=
  fun pathPrefix h _ => ε (spineChallenge roles pathPrefix h)

/-- Challenge programs that may read the entire full prefix, including the oracle messages that
the verifier's view erases, and may query the oracles of `spec`. -/
abbrev PrefixChallengePrograms {ι : Type} (spec : OracleSpec.{0, 0} ι)
    (protocol : FreeM P Unit) := PrefixDraw roles (OracleComp spec) protocol

/-- Draw at one receiver prefix using its complete history. -/
abbrev prefixSampleAt {m : Type → Type vDraw} {protocol : FreeM P Unit}
    (draw : PrefixDraw roles m protocol) {a next} (pathPrefix : Cursor.Spine protocol
      (.liftBind a next))
    (h : owner roles a = .receiver) (history : PartialTranscriptAt roles pathPrefix) : m
      (Move roles a) :=
  draw pathPrefix h history

/-- A node-indexed draw is the prefix draw that ignores the full history. -/
def PrefixDraw.ofNodes {m : Type → Type vDraw} [Functor m] {protocol : FreeM P Unit}
    (draw : (c : ChallengeNode roles protocol) → m (challengeSpec roles protocol c)) : PrefixDraw
      roles m protocol :=
  fun pathPrefix h _ => (fun x => Eq.mp (congrArg (Move roles) (spineNode_position pathPrefix)) x)
    <$>
    draw (spineChallenge roles pathPrefix h)

/-- Ignoring history recovers node-indexed sampling at the same receiver cursor. -/
theorem prefixSampleAt_ofNodes {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly)
    {protocol : FreeM P Unit} (draw : QueryImpl (challengeSpec roles protocol) ProbComp)
    {a next} (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (h : owner roles a = .receiver)
    (history : PartialTranscriptAt roles pathPrefix) :
    prefixSampleAt roles (PrefixDraw.ofNodes roles draw) pathPrefix h history = sampleAt roles draw
      pathPrefix h := rfl

section View

/-- The view role assignment gives every oracle position the owner it has in the oracle role
assignment. -/
@[simp] theorem owner_viewRoles (a : OraclePos) : owner viewRoles a = owner oracleRoles a := by
  cases a <;> rfl

/-- At a receiver position, the verifier's view records the whole move. -/
theorem move_viewRoles_of_receiver {a : OraclePos} (h : owner oracleRoles a = .receiver) :
    Move viewRoles a = Move oracleRoles a := by
  cases a with
  | challenge => rfl
  | message => nomatch h
  | oracle => nomatch h

/-- An oracle-verifier draw that reads only the verifier's view of the prefix. The full history
passes through `eraseOracle` before the draw receives it, so two histories that differ only in
oracle messages give the same draw. A view draw may still read earlier public messages and
challenges, and an effectful draw may still use its ambient handler; this restriction says nothing
about the challenge distribution. -/
def PrefixDraw.ofView {m : Type → Type vDraw} {protocol : OracleProtocolSpec}
    (draw : PrefixDraw viewRoles m protocol) : PrefixDraw oracleRoles m protocol :=
  fun pathPrefix h history => cast (congrArg m (move_viewRoles_of_receiver h))
    (draw pathPrefix ((owner_viewRoles _).trans h) (PartialTranscriptAt.mapMoves oracleRoles
      eraseOracle pathPrefix
      history))

/-- The draw at an oracle prefix is the view draw at the erased prefix. -/
theorem prefixSampleAt_ofView {m : Type → Type vDraw} {protocol : OracleProtocolSpec}
    (draw : PrefixDraw viewRoles m protocol) {a next} (pathPrefix : Cursor.Spine protocol
      (.liftBind a next))
    (h : owner oracleRoles a = .receiver) (history : PartialTranscriptAt oracleRoles pathPrefix) :
    prefixSampleAt oracleRoles (PrefixDraw.ofView draw) pathPrefix h history =
      cast (congrArg m (move_viewRoles_of_receiver h))
        (draw pathPrefix ((owner_viewRoles _).trans h)
          (PartialTranscriptAt.mapMoves oracleRoles eraseOracle pathPrefix history)) := rfl

/-- A node-indexed oracle draw as a view draw. It ignores the history. -/
def PrefixDraw.ofNodesView {m : Type → Type vDraw} [Functor m] {protocol : OracleProtocolSpec}
    (draw : (c : ChallengeNode oracleRoles protocol) → m (challengeSpec oracleRoles protocol c)) :
    PrefixDraw viewRoles m protocol :=
  fun pathPrefix h _ => cast (congrArg m (move_viewRoles_of_receiver
      ((owner_viewRoles _).symm.trans h)).symm)
    ((fun x => Eq.mp (congrArg (Move oracleRoles) (spineNode_position pathPrefix)) x) <$>
      draw (spineChallenge oracleRoles pathPrefix ((owner_viewRoles _).symm.trans h)))

/-- A node-indexed oracle draw factors through the verifier's view. -/
theorem PrefixDraw.ofView_ofNodesView {m : Type → Type vDraw} [Functor m]
    {protocol : OracleProtocolSpec}
    (draw : (c : ChallengeNode oracleRoles protocol) → m (challengeSpec oracleRoles protocol c)) :
    (PrefixDraw.ofView (PrefixDraw.ofNodesView draw) : PrefixDraw oracleRoles m protocol) =
      (fun {a next} => PrefixDraw.ofNodes oracleRoles draw (a := a) (next := next)) := by
  funext a next pathPrefix h history
  simp only [PrefixDraw.ofView, PrefixDraw.ofNodesView, PrefixDraw.ofNodes, cast_cast, cast_eq]

end View

/-- The passive counterpart whose next draw can depend on the full prefix. It passes each
actual sender move, an oracle message included, to the later draws. -/
def prefixSampler {m : Type → Type} [Monad m] :
    (protocol : FreeM P Unit) → PrefixDraw roles m protocol →
    Counterpart roles m protocol (fun _ => Unit)
  | .pure _, _ => pure ⟨⟩
  | .liftBind a next, d =>
    samplerNode (owner roles a) (fun h => d (.root _) h ⟨⟩) (fun x =>
      prefixSampler (next (roles.toFunB a x))
        (fun pathPrefix h history => d (.down (roles.toFunB a x) pathPrefix) h ⟨⟨x, rfl⟩, history⟩))

private theorem cast_prefixSampler {m : Type → Type} [Monad m]
    {a : P.A} {next : P.B a → FreeM P Unit} {r : Interaction.TwoParty.Role}
    (h : owner roles a = r) (d : PrefixDraw roles m (.liftBind a next)) :
    cast (congrArg (fun r => m (Choice .counterpart r (Move roles a)
      (fun x => Counterpart roles m (next (roles.toFunB a x)) (fun _ => Unit)))) h)
      (prefixSampler roles (.liftBind a next) d) =
    samplerNode r (fun hr => d (.root _) (h.trans hr) ⟨⟩) (fun x =>
      prefixSampler roles (next (roles.toFunB a x))
        (fun pathPrefix h history => d (.down (roles.toFunB a x) pathPrefix) h ⟨⟨x, rfl⟩,
          history⟩)) := by
  cases h
  rfl

/-- Execute a focal strategy with passive challenges selected from its full prefix. -/
def runPrefixChallenges {ι : Type} {spec : OracleSpec.{0, 0} ι}
    (protocol : FreeM P Unit) {ProverOut : Generic.Transcript roles protocol → Type}
    (p : Focal roles (OracleComp spec) protocol ProverOut) (d : PrefixChallengePrograms roles spec
      protocol) :
    OracleComp spec ((tr : Generic.Transcript roles protocol) × ProverOut tr × Unit) :=
  Interaction.TwoParty.Lens.run protocol p (prefixSampler roles protocol d)

/-- `runPrefixChallenges` is `Interaction.TwoParty.Lens.run` against the passive counterpart
`prefixSampler`. It does not restart or replay the focal strategy. -/
theorem runPrefixChallenges_eq_run {ι : Type} {spec : OracleSpec.{0, 0} ι}
    (protocol : FreeM P Unit) :
    ∀ {ProverOut : Generic.Transcript roles protocol → Type} (p : Focal roles (OracleComp spec)
      protocol ProverOut)
      (d : PrefixChallengePrograms roles spec protocol),
      runPrefixChallenges roles protocol p d = Interaction.TwoParty.Lens.run protocol p
        (prefixSampler roles protocol d) :=
  fun _ _ => rfl

/-- At a leaf, the focal strategy's output action runs before the sampler's pure final action. -/
theorem runPrefixChallenges_done {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {ProverOut : Generic.Transcript roles (.pure PUnit.unit) → Type}
    (p : OracleComp spec (ProverOut ⟨⟩))
    (d : PrefixChallengePrograms roles spec (.pure PUnit.unit)) :
    runPrefixChallenges roles (.pure PUnit.unit) p d = (do
      let out ← p
      pure ⟨⟨⟩, out, ⟨⟩⟩) := by
  simp only [runPrefixChallenges, prefixSampler, FreeM.pure_eq_pure, run_done,
    LawfulMonad.pure_bind]

/-- At a sender node, the focal strategy supplies the move before the passive sampler observes
it. -/
theorem runPrefixChallenges_sender {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {a : P.A} {next : P.B a → FreeM P Unit}
    {ProverOut : Generic.Transcript roles (.liftBind a next) → Type} (h : owner roles a = .sender)
    (p : Focal roles (OracleComp spec) (.liftBind a next) ProverOut)
    (d : PrefixChallengePrograms roles spec (.liftBind a next)) :
    runPrefixChallenges roles (.liftBind a next) p d = (do
      let v ← cast (congrArg (fun r => OracleComp spec (Choice .focal r (Move roles a)
        (fun x => Focal roles (OracleComp spec) (next (roles.toFunB a x))
          (fun tr => ProverOut ⟨x, tr⟩)))) h) p
      let r ← runPrefixChallenges roles (next (roles.toFunB a v.1)) v.2
        (fun pathPrefix h history => d (.down (roles.toFunB a v.1) pathPrefix) h ⟨⟨v.1, rfl⟩,
          history⟩)
      pure ⟨⟨v.1, r.1⟩, r.2.1, r.2.2⟩) := by
  rw [runPrefixChallenges, run_node, step_sender (owner roles a) h, cast_prefixSampler roles h]
  simp only [samplerNode, LawfulMonad.pure_bind]
  rfl

/-- At a receiver node, the focal strategy supplies its continuation before the
history-selected challenge is drawn. -/
theorem runPrefixChallenges_receiver {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {a : P.A} {next : P.B a → FreeM P Unit}
    {ProverOut : Generic.Transcript roles (.liftBind a next) → Type} (h : owner roles a = .receiver)
    (p : Focal roles (OracleComp spec) (.liftBind a next) ProverOut)
    (d : PrefixChallengePrograms roles spec (.liftBind a next)) :
    runPrefixChallenges roles (.liftBind a next) p d = (do
      let f ← cast (congrArg (fun r => OracleComp spec (Choice .focal r (Move roles a)
        (fun x => Focal roles (OracleComp spec) (next (roles.toFunB a x))
          (fun tr => ProverOut ⟨x, tr⟩)))) h) p
      let x ← d (.root _) h ⟨⟩
      let r ← runPrefixChallenges roles (next (roles.toFunB a x)) (f x)
        (fun pathPrefix h history => d (.down (roles.toFunB a x) pathPrefix) h ⟨⟨x, rfl⟩, history⟩)
      pure ⟨⟨x, r.1⟩, r.2.1, r.2.2⟩) := by
  rw [runPrefixChallenges, run_node, step_receiver (owner roles a) h, cast_prefixSampler roles h]
  simp only [samplerNode, bind_map_left]
  rfl

end Interactive
