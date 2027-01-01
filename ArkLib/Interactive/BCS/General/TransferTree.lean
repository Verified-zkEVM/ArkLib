/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.General.BindingRegion

/-!
# The compiled knowledge tree through the commit phases

This file builds the compiled verifier's round-by-round knowledge tree from the source verifier's
trees, through every commit phase of the compiled protocol. The tree for the claims and the opening
phase, which follows the commit phases, is a parameter here. `RoundByRoundTransfer.lean` supplies
it and proves the transfer theorem.

A compiled witness is a list of committed messages `π` together with a witness `w` of the source
tree for the source transcript in which the committed oracle messages are `π`. Its state is true if
binding already failed, or if every checkpoint so far commits to its message in `π` and the source
state of `w` is true. Binding makes `π` unique while binding has not failed, so each source
challenge is bad for the compiled tree only if it is bad for the source tree of that unique `π`.

## Main definitions

* `nodeCons root children`: the error profile with the error `root` at the first node and the
  profile `children b` after the branch `b`.
* `commitPhaseError s k εq εB εk`: the error profile of `commitPhase s k`. It is the source error
  `εq` at the source challenges, the binding errors `εB` at the challenges of the commit phases,
  and `εk` after the commit phases.
* `SourceTrees`: source knowledge trees, one for each list of committed messages, together with the
  commitment relation and the failure of binding so far.
* `SourceTrees.state`: the state of a compiled witness.
* `SourceTrees.afterMove`, `SourceTrees.afterCommit`: the source trees after a move that the
  compiled verifier sees, and after the commit phase of a committed oracle message.
* `LeafLink`: how the source trees at the end of the source protocol relate to those at a node.
* `commitTree`: the compiled knowledge tree through the commit phases.

## Main statements

* `SourceTrees.state_extractMove`: a prover move keeps the compiled state.
* `SourceTrees.prEvent_extractMove_le`: a source challenge is bad for the compiled tree with at most
  the source error.
* `SourceTrees.state_extractCommit`: at the end of a commit phase, a true compiled state gives a
  true state before the oracle message or a failure of binding in the commit phase.

## Implementation notes

* The compiled witness type is `Option (Σ π, Wit π)`. The witness `none` has the state "binding
  failed", which no extraction can repair.
* `commitTree` is written in continuation-passing style. The continuation receives the source view,
  the commit transcripts and the source trees at the end of the source protocol.

## References

* [Ben-Sasson, E., Chiesa, A., and Spooner, N., *Interactive Oracle Proofs*][BCS16]
* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
* [Bünz, B., Fenzi, G., Rothblum, R. D., and Wang, W., *TensorSwitch: Nearly Optimal
    Polynomial Commitments from Tensor Codes*][BFRW25], Section 4.

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

namespace BCS.General

/-! ### Error profiles -/

/-- The error profile of `.liftBind a next` with the error `root` at the first node, if it is a
challenge, and the profile `children b` after the branch `b`. -/
def nodeCons {a : OraclePos} {next : OraclePoly.B a → OracleProtocolSpec} (root : ℝ≥0∞)
    (children : (b : OraclePoly.B a) → ChallengeNode oracleRoles (next b) → ℝ≥0∞) :
    ChallengeNode oracleRoles (.liftBind a next) → ℝ≥0∞
  | ⟨.inl _, _⟩ => root
  | ⟨.inr ⟨b, n⟩, h⟩ => children b ⟨n, h⟩

/-- The error profile of `commitPhase s k`. A challenge of the source protocol has the source error
`εq`. A challenge in the commit phase of a committed oracle message has its binding error in `εB`.
A challenge after the commit phases has the error `εk r commitments`. -/
def commitPhaseError : {p : OracleProtocolSpec} → (s : CommitPlan []ₒ p) →
    (k : (r : Path p) → Commitments s r → OracleProtocolSpec) →
    (ChallengeNode oracleRoles p → ℝ≥0∞) → s.BindingErrors →
    ((r : Path p) → (commitments : Commitments s r) → ChallengeNode oracleRoles (k r commitments) →
      ℝ≥0∞) →
    ChallengeNode oracleRoles (commitPhase s k) → ℝ≥0∞
  | .pure _, _, _, _, _, εk => εk ⟨⟩ ⟨⟩
  | .liftBind (.message _) next, s, k, εq, εB, εk =>
    nodeCons 0 fun x => commitPhaseError (p := next x) (s x) (fun r cms => k ⟨x, r⟩ cms)
      (fun c => εq (ChallengeNode.child x c)) (εB x) (fun r cms => εk ⟨x, r⟩ cms)
  | .liftBind (.challenge _) next, s, k, εq, εB, εk =>
    nodeCons (εq ⟨.inl ⟨⟩, rfl⟩) fun _ => commitPhaseError (p := next ()) s
      (fun r cms => k ⟨(), r⟩ cms) (fun c => εq (ChallengeNode.child () c)) εB
      (fun r cms => εk ⟨(), r⟩ cms)
  | .liftBind (.oracle _ _) next, ⟨.keep, s⟩, k, εq, εB, εk =>
    nodeCons 0 fun _ => commitPhaseError (p := next ()) s (fun r cms => k ⟨(), r⟩ (⟨⟩, cms))
      (fun c => εq (ChallengeNode.child () c)) εB.2 (fun r cms => εk ⟨(), r⟩ (⟨⟩, cms))
  | .liftBind (.oracle _ _) next, ⟨.commit F _, s⟩, k, εq, εB, εk =>
    combineDraw (m := fun _ => ℝ≥0∞) oracleRoles F.commitProtocolSpec
      (fun cm => commitPhase (p := next ()) s fun r cms => k ⟨(), r⟩ (cm, cms)) εB.1
      fun cm => commitPhaseError (p := next ()) s (fun r cms => k ⟨(), r⟩ (cm, cms))
        (fun c => εq (ChallengeNode.child () c)) εB.2 (fun r cms => εk ⟨(), r⟩ (cm, cms))

/-! ### Source trees -/

variable {p₀ : OracleProtocolSpec} {WO : Type} {Φ : OracleTranscript p₀ → WO → Prop}

variable (Φ) in
/-- **Source knowledge trees at a node of the source protocol `q`.** There is one source tree for
each list `π : Committed` of messages for the oracle messages committed so far. `commits π` says
that every checkpoint so far commits to its message in `π`, and `broken` says that binding failed
in some commit phase so far. While binding has not failed, at most one `π` commits.

The tree for `π` is a knowledge tree of the rest `q` of the source protocol. Its output witnesses
are valid for the full source transcript `lift π tr`, in which the committed oracle messages are
those of `π`. -/
structure SourceTrees (q : OracleProtocolSpec) (draw : ChallengeDraw q)
    (ε : ChallengeNode oracleRoles q → ℝ≥0∞) where
  /-- Lists of messages for the oracle messages committed so far. -/
  Committed : Type
  /-- Every checkpoint so far commits to its message in the list. -/
  commits : Committed → Prop
  /-- Binding failed in some commit phase so far. -/
  broken : Prop
  /-- While binding has not failed, at most one list commits. -/
  unique : ¬ broken → ∀ π π', commits π → commits π' → π = π'
  /-- The witness type of the source tree for a list. -/
  Wit : Committed → Type
  /-- The state predicate of the source tree for a list. -/
  good : (π : Committed) → Wit π → Prop
  /-- The full source transcript with the given rest and the committed messages of the list. -/
  lift : Committed → OracleTranscript q → OracleTranscript p₀
  /-- The source tree for a list. -/
  tree : (π : Committed) → RBRKnowledgeTree oracleRoles q (Wit π) (good π) (fun _ => WO)
    (fun tr w => Φ (lift π tr) w) draw ε

namespace SourceTrees

variable {q : OracleProtocolSpec} {draw : ChallengeDraw q} {ε : ChallengeNode oracleRoles q → ℝ≥0∞}

/-- A witness of the compiled tree: a list of committed messages and a witness of its source tree,
or `none`. -/
abbrev Witness (T : SourceTrees Φ q draw ε) : Type :=
  Option (Σ π : T.Committed, T.Wit π)

/-- The state of a compiled witness. It is true if binding failed, or if the list commits and the
source state is true. The witness `none` is true only if binding failed. -/
def state (T : SourceTrees Φ q draw ε) : T.Witness → Prop
  | none => T.broken
  | some ⟨π, w⟩ => T.broken ∨ (T.commits π ∧ T.good π w)

section move

variable {a : OraclePos} {next : OraclePoly.B a → OracleProtocolSpec}
  {draw : ChallengeDraw (.liftBind a next)}
  {ε : ChallengeNode oracleRoles (.liftBind a next) → ℝ≥0∞}

/-- The source trees after a move `x` that the compiled verifier also sees: a public message, a
challenge or a kept oracle message. -/
def afterMove (T : SourceTrees Φ (.liftBind a next) draw ε) (x : Move oracleRoles a) :
    SourceTrees Φ (next (oracleRoles.toFunB a x)) (drawChild oracleRoles draw x)
      (errChild oracleRoles ε x) where
  Committed := T.Committed
  commits := T.commits
  broken := T.broken
  unique := T.unique
  Wit π := (T.tree π).step.WitNext x
  good π := (T.tree π).step.goodNext x
  lift π tr := T.lift π ⟨x, tr⟩
  tree π := (T.tree π).step.sub x

/-- The compiled witness before the move `x`, from one after it. -/
def extractMove (T : SourceTrees Φ (.liftBind a next) draw ε) (x : Move oracleRoles a) :
    (T.afterMove x).Witness → T.Witness :=
  Option.map fun z => ⟨z.1, (T.tree z.1).step.extract x z.2⟩

/-- A prover move keeps a true compiled state true. -/
theorem state_extractMove (T : SourceTrees Φ (.liftBind a next) draw ε)
    (hsender : owner oracleRoles a = .sender) (x : Move oracleRoles a) :
    ∀ w, (T.afterMove x).state w → T.state (T.extractMove x w)
  | none, h => h
  | some ⟨π, w⟩, h => h.imp_right fun h => ⟨h.1, (T.tree π).step_hmove hsender x w h.2⟩

/-- **The source challenge bound.** A source challenge turns a false compiled state true with
probability at most the source error. While binding has not failed, at most one list of committed
messages commits, and the event is contained in the bad event of its source tree. Otherwise the
event is empty. -/
theorem prEvent_extractMove_le (T : SourceTrees Φ (.liftBind a next) draw ε)
    (hdraw : draw.IsUniform) (hrec : owner oracleRoles a = .receiver)
    {next' : OraclePoly.B a → OracleProtocolSpec} {draw' : ChallengeDraw (.liftBind a next')}
    (hdraw' : draw'.IsUniform) :
    Pr{let ch ← rootDraw oracleRoles a next' draw' hrec}[∃ w,
      ¬ T.state (T.extractMove ch w) ∧ (T.afterMove ch).state w] ≤ ε ⟨.inl ⟨⟩, hrec⟩ := by
  by_cases hex : ∃ π, ¬ T.broken ∧ T.commits π
  · obtain ⟨π₀, hnb, hπ₀⟩ := hex
    rw [prEvent_eq_of_evalDistEq (ChallengeDraw.rootDraw_evalDistEq hdraw' hdraw hrec)]
    refine le_trans (prEvent_mono _ _ _ ?_) ((T.tree π₀).step_hbound hrec)
    rintro ch ⟨w, hnot, hw⟩
    match w, hnot, hw with
    | none, hnot, hw => exact absurd hw hnot
    | some ⟨π, w⟩, hnot, hw =>
      have hπ : T.commits π ∧ (T.tree π).step.goodNext ch w := hw.resolve_left hnb
      obtain rfl := T.unique hnb π π₀ hπ.1 hπ₀
      exact ⟨w, fun hg => hnot (.inr ⟨hπ.1, hg⟩), hπ.2⟩
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun ch ⟨w, hnot, hw⟩ => ?_) zero_le
    match w, hnot, hw with
    | none, hnot, hw => exact hnot hw
    | some ⟨π, _⟩, hnot, hw =>
      have hnb : ¬ T.broken := fun hb => hnot (.inl hb)
      exact hex ⟨π, hnb, (hw.resolve_left hnb).1⟩

end move

section commit

variable {X : Type} {I : OracleInterface X} {next : PUnit → OracleProtocolSpec}
  {draw : ChallengeDraw (.liftBind (.oracle X I) next)}
  {ε : ChallengeNode oracleRoles (.liftBind (.oracle X I) next) → ℝ≥0∞}

/-- The source trees after the commit phase of a committed oracle message. The list of committed
messages gains the message `x` of this oracle message. It commits if the old list commits and the
checkpoint commits to `x` (`commitsTo x`), and binding failed if it failed before or the binding
state `B` at the end of the commit phase is true. While `B` is false the checkpoint commits to at
most one message. -/
def afterCommit (T : SourceTrees Φ (.liftBind (.oracle X I) next) draw ε) (commitsTo : X → Prop)
    (B : Prop) (hunique : ¬ B → ∀ x x', commitsTo x → commitsTo x' → x = x') :
    SourceTrees Φ (next ()) (draw.child ()) (fun c => ε (ChallengeNode.child () c)) where
  Committed := T.Committed × X
  commits z := T.commits z.1 ∧ commitsTo z.2
  broken := T.broken ∨ B
  unique h _ _ hz hz' := Prod.ext (T.unique (fun hb => h (.inl hb)) _ _ hz.1 hz'.1)
    (hunique (fun hb => h (.inr hb)) _ _ hz.2 hz'.2)
  Wit z := (T.tree z.1).step.WitNext z.2
  good z := (T.tree z.1).step.goodNext z.2
  lift z tr := T.lift z.1 ⟨z.2, tr⟩
  tree z := (T.tree z.1).step.sub z.2

variable (T : SourceTrees Φ (.liftBind (.oracle X I) next) draw ε) {commitsTo : X → Prop}
  {B : Prop} {hunique : ¬ B → ∀ x x', commitsTo x → commitsTo x' → x = x'}

/-- The compiled witness before a committed oracle message, from one after its commit phase. -/
def extractCommit : (T.afterCommit commitsTo B hunique).Witness → T.Witness :=
  Option.map fun z => ⟨z.1.1, (T.tree z.1.1).step.extract z.1.2 z.2⟩

/-- A true compiled state after a commit phase gives a true binding state `B` at its end or a true
compiled state before the oracle message. -/
theorem state_extractCommit :
    ∀ w, (T.afterCommit commitsTo B hunique).state w → B ∨ T.state (T.extractCommit w)
  | none, hw => hw.symm
  | some ⟨⟨π, x⟩, w⟩, hw =>
    match hw with
    | .inl (.inl hb) => .inr (.inl hb)
    | .inl (.inr hB) => .inl hB
    | .inr ⟨⟨hπ, _⟩, hg⟩ => .inr (.inr ⟨hπ, (T.tree π).step_hmove rfl x w hg⟩)

end commit

end SourceTrees

/-! ### Links to the end of the source protocol -/

variable (Φ) in
/-- How the source trees `L` at the end of the source protocol relate to the source trees `T` at a
node, along the rest `v` of the source view and the commit transcripts `trs` on it. A list `π` at
the node and the messages `committed` of the later committed oracle messages give the list
`index π committed` at the end. It commits if `π` commits and every later checkpoint commits to
its message, binding has failed at the end if it failed at the node or at a later checkpoint, and
the full source transcripts agree. -/
structure LeafLink {q : OracleProtocolSpec} {dq : ChallengeDraw q}
    {εq : ChallengeNode oracleRoles q → ℝ≥0∞} (T : SourceTrees Φ q dq εq)
    {dl : ChallengeDraw (.pure ())} {εl : ChallengeNode oracleRoles (.pure ()) → ℝ≥0∞}
    (L : SourceTrees Φ (.pure ()) dl εl) (s : CommitPlan []ₒ q) (R : s.Relations)
    (v : ViewTranscript q) (trs : CommitTranscripts s v.path) where
  /-- The list at the end of the source protocol. -/
  index : T.Committed → CommittedMessages s v.path → L.Committed
  /-- The list at the end commits if the list at the node and every later checkpoint commit. -/
  commits_index : ∀ π committed, T.commits π →
    CommitPlan.AllCommit s R v.path trs.toViews trs.oracles committed →
      L.commits (index π committed)
  /-- Binding failed at the end if it failed at the node or at a later checkpoint. -/
  broken_of : T.broken ∨ CommitPlan.AnyBroken s R v.path trs.toViews trs.oracles → L.broken
  /-- The full source transcripts agree. -/
  lift_index : ∀ π committed,
    L.lift (index π committed) ⟨⟩ = T.lift π (sourceTranscript s v trs committed)

/-! ### The compiled tree through the commit phases -/

/-- **The compiled knowledge tree through the commit phases of `commitPhase s k`.**

* At a public message, a challenge or a kept oracle message, the compiled tree takes the node of
  every source tree (`SourceTrees.afterMove`).
* At a committed oracle message, the compiled tree runs through the commit phase with
  `bindingRegionTree`, and then adds the committed message to the lists
  (`SourceTrees.afterCommit`).
* After the commit phases, it continues with `cont`.

The error profile is `commitPhaseError s k εq εB εk`. -/
def commitTree : {p : OracleProtocolSpec} → (s : CommitPlan []ₒ p) →
    (k : (r : Path p) → Commitments s r → OracleProtocolSpec) →
    (R : s.Relations) → (εB : s.BindingErrors) → s.RbrBinding R εB →
    (εk : (r : Path p) → (cms : Commitments s r) → ChallengeNode oracleRoles (k r cms) → ℝ≥0∞) →
    (valid : OracleTranscript (commitPhase s k) → WO → Prop) →
    {dq : ChallengeDraw p} → {εq : ChallengeNode oracleRoles p → ℝ≥0∞} →
    (T : SourceTrees Φ p dq εq) → dq.IsUniform →
    (cont : (v : ViewTranscript p) → (trs : CommitTranscripts s v.path) →
      (dl : ChallengeDraw (.pure ())) → (εl : ChallengeNode oracleRoles (.pure ()) → ℝ≥0∞) →
      (L : SourceTrees Φ (.pure ()) dl εl) → LeafLink Φ T L s R v trs →
      (draw : ChallengeDraw (k v.path trs.toViews.toCommitments)) → draw.IsUniform →
      RBRKnowledgeTree oracleRoles (k v.path trs.toViews.toCommitments) L.Witness L.state
        (fun _ => WO) (fun tr w => valid (assemble s k v trs tr) w) draw
        (εk v.path trs.toViews.toCommitments)) →
    (draw : ChallengeDraw (commitPhase s k)) → draw.IsUniform →
    RBRKnowledgeTree oracleRoles (commitPhase s k) T.Witness T.state (fun _ => WO) valid draw
      (commitPhaseError s k εq εB εk)
  | .pure _, _, _, _, _, _, _, _, _, _, T, _, cont, draw, hdraw =>
    cont ⟨⟩ ⟨⟩ _ _ T ⟨fun π _ => π, fun _ _ h _ => h, fun h => h.resolve_right id,
      fun _ _ => rfl⟩ draw hdraw
  | .liftBind (.message _) next, s, k, R, εB, hbind, εk, valid, _, _, T, hdq, cont, _, hdraw =>
    .proverMove rfl (fun x => (T.afterMove x).Witness) (fun x => (T.afterMove x).state)
      T.extractMove (T.state_extractMove rfl)
      fun x => commitTree (s x) (fun r cms => k ⟨x, r⟩ cms) (R x) (εB x) (hbind x)
        (fun r cms => εk ⟨x, r⟩ cms) (fun tr w => valid ⟨x, tr⟩ w) (T.afterMove x)
        (hdq.child _)
        (fun v trs _ _ L link => cont ⟨x, v⟩ trs _ _ L
          ⟨link.index, link.commits_index, link.broken_of, link.lift_index⟩)
        _ (hdraw.child _)
  | .liftBind (.challenge _) next, s, k, R, εB, hbind, εk, valid, _, _, T, hdq, cont, _, hdraw =>
    .challenge rfl (fun x => (T.afterMove x).Witness) (fun x => (T.afterMove x).state)
      T.extractMove (T.prEvent_extractMove_le hdq rfl hdraw)
      fun x => commitTree (p := next ()) s (fun r cms => k ⟨(), r⟩ cms) R εB hbind
        (fun r cms => εk ⟨(), r⟩ cms) (fun tr w => valid ⟨x, tr⟩ w) (T.afterMove x)
        (hdq.child _)
        (fun v trs _ _ L link => cont ⟨x, v⟩ trs _ _ L
          ⟨link.index, link.commits_index, link.broken_of, link.lift_index⟩)
        _ (hdraw.child _)
  | .liftBind (.oracle _ _) next, ⟨.keep, s⟩, k, R, εB, hbind, εk, valid, _, _, T, hdq, cont, _,
      hdraw =>
    .proverMove rfl (fun x => (T.afterMove x).Witness) (fun x => (T.afterMove x).state)
      T.extractMove (T.state_extractMove rfl)
      fun x => commitTree s (fun r cms => k ⟨(), r⟩ (⟨⟩, cms)) R.2 εB.2 hbind.2
        (fun r cms => εk ⟨(), r⟩ (⟨⟩, cms)) (fun tr w => valid ⟨x, tr⟩ w) (T.afterMove x)
        (hdq.child _)
        (fun v trs _ _ L link => cont ⟨⟨⟩, v⟩ (x, trs) _ _ L
          ⟨fun π committed => link.index π committed.2,
            fun π committed h hall => link.commits_index π committed.2 h hall.2,
            fun h => link.broken_of (h.imp_right fun h => h.resolve_left id),
            fun π committed => link.lift_index π committed.2⟩)
        _ (hdraw.child _)
  | .liftBind (.oracle X _) next, ⟨.commit F _, s⟩, k, R, εB, hbind, εk, valid, _, εq, T, hdq,
      cont, draw, hdraw =>
    let commitsTo (trq : OracleTranscript F.commitProtocolSpec) (x : X) : Prop :=
      R.1.commitsTo (F.oracleCheckpoint (toView _ trq) (viewMessages _ trq)) x
    (bindingRegionTree (G := T.state) F.commitProtocolSpec
      (fun cm => commitPhase s fun r cms => k ⟨(), r⟩ (cm, cms))
      (fun tr => R.1.bindingBroken (tr, [])) εB.1
      (fun cm => commitPhaseError s (fun r cms => k ⟨(), r⟩ (cm, cms))
        (fun c => εq (ChallengeNode.child () c)) εB.2 (fun r cms => εk ⟨(), r⟩ (cm, cms)))
      valid
      (fun trq B hB d hd =>
        have hunique : ¬ B → ∀ x x', commitsTo trq x → commitsTo trq x' → x = x' :=
          fun hnB x x' hx hx' => hbind.1.1 _ x x'
            (by rw [F.oracleCheckpoint_toView]; exact hB hnB) hx hx'
        RBRKnowledgeTree.mapRoot (T.extractCommit (hunique := hunique))
          (T.state_extractCommit (hunique := hunique))
          (commitTree s (fun r cms => k ⟨(), r⟩ ((toView _ trq).path, cms)) R.2 εB.2 hbind.2
            (fun r cms => εk ⟨(), r⟩ ((toView _ trq).path, cms))
            (fun tr w => valid (appendView _ _ trq tr) w)
            (T.afterCommit (commitsTo trq) B hunique) (hdq.child ())
            (fun v trs _ _ L link => cont ⟨⟨⟩, v⟩ (trq, trs) _ _ L
              ⟨fun π committed => link.index (π, committed.1) committed.2,
                fun π committed h hall =>
                  link.commits_index (π, committed.1) committed.2 ⟨h, hall.1⟩ hall.2,
                fun h => link.broken_of (match h with
                  | .inl hb => .inl (.inl hb)
                  | .inr (.inl hbroken) => .inl (.inr (by
                      by_contra hnB
                      exact hB hnB (F.oracleCheckpoint_toView trq ▸ hbroken)))
                  | .inr (.inr hany) => .inr hany),
                fun π committed => link.lift_index (π, committed.1) committed.2⟩)
            d hd))
      False (BindingState.of_rbrSoundnessUsing hdraw.first (hbind.1.2 _ hdraw.first))
      draw hdraw).weaken (fun _ hw => hw.resolve_left id) (fun _ _ h => h)

end BCS.General

end Interactive
