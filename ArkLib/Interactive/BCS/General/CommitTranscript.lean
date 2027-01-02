/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.General.CommitmentRelation
public import ArkLib.Interactive.Security.RoundByRound.KnowledgeTreeSteps

/-!
# Transcripts of the commit phases

A full transcript of the compiled protocol is determined by three parts: the verifier's view of the
source protocol, one commit transcript for each source oracle message on its path, and a transcript
of what follows the commit phases. This file assembles a compiled transcript from these parts and
shows that the compiled verifier reads the parts back.

## Main definitions

* `appendView q k tr tail`: the transcript of `q.append k` with prefix `tr` and suffix `tail`. The
  suffix is a transcript of `k` at the path of the view of `tr`, as the verifier sees it.
* `CommitChoice.CommitTranscript`: the full transcript of the commit phase of one committed oracle
  message, and the message itself if it is kept.
* `CommitTranscripts s r`: one commit transcript for each oracle message on the source path `r`.
* `assemble s k v trs tail`: the transcript of `commitPhase s k` with the source view `v`, the
  commit transcripts `trs` and the transcript `tail` of the continuation.
* `sourceTranscript s v trs committed`: the source transcript with the view `v`, the kept messages
  of `trs` and the committed messages `committed`.

## Main statements

* `ViewWithMessages.split_appendView`: splitting the view of `appendView q k tr tail` gives the
  views of `tr` and `tail`.
* `parseRun_assemble`: the compiled verifier parses an assembled transcript into its parts.
* `viewWithMessages_sourceTranscript`: the view of a source transcript is `v`, and its oracle
  messages are `sourceMessages`.

## Implementation notes

The continuation `k` of an appended protocol reads the path of its prefix. The compiled verifier
reads the path of the view of the prefix, and for a general prefix protocol the two paths agree only
up to `toView_path`. `appendView` takes the suffix at the path of the view, so the types of the
parsed parts hold by definition.

## References

* [Ben-Sasson, E., Chiesa, A., and Spooner, N., *Interactive Oracle Proofs*][BCS16]
* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp

/-- The transcript of `q.append k` with prefix `tr` and suffix `tail`. The suffix is a transcript of
`k` at the path of the view of `tr`. -/
def appendView : (q : OracleProtocolSpec) → (k : Path q → OracleProtocolSpec) →
    (tr : OracleTranscript q) → OracleTranscript (k (toView q tr).path) →
      OracleTranscript (q.append k)
  | .pure _, _, ⟨⟩, tail => tail
  | .liftBind (.message _) next, k, ⟨x, tr⟩, tail =>
    ⟨x, appendView (next x) (fun r => k ⟨x, r⟩) tr tail⟩
  | .liftBind (.challenge _) next, k, ⟨c, tr⟩, tail =>
    ⟨c, appendView (next ()) (fun r => k ⟨(), r⟩) tr tail⟩
  | .liftBind (.oracle _ _) next, k, ⟨x, tr⟩, tail =>
    ⟨x, appendView (next ()) (fun r => k ⟨(), r⟩) tr tail⟩

/-- Splitting the view and the oracle messages of `appendView q k tr tail` gives those of `tr` and
those of `tail`. -/
theorem ViewWithMessages.split_appendView : (q : OracleProtocolSpec) →
    (k : Path q → OracleProtocolSpec) → (tr : OracleTranscript q) →
    (tail : OracleTranscript (k (toView q tr).path)) →
    ViewWithMessages.split q k (viewWithMessages _ (appendView q k tr tail)) =
      ⟨viewWithMessages q tr, viewWithMessages _ tail⟩
  | .pure _, _, ⟨⟩, _ => rfl
  | .liftBind (.message _) next, k, ⟨x, tr⟩, tail => by
    have ih := split_appendView (next x) (fun r => k ⟨x, r⟩) tr tail
    exact congrArg (fun seen : (first : ViewWithMessages (next x)) ×
        ViewWithMessages (k ⟨x, first.view.path⟩) =>
      (⟨⟨⟨x, seen.1.view⟩, seen.1.messages⟩, seen.2⟩ :
        (first : ViewWithMessages (.liftBind (.message _) next)) ×
          ViewWithMessages (k first.view.path))) ih
  | .liftBind (.challenge _) next, k, ⟨c, tr⟩, tail => by
    have ih := split_appendView (next ()) (fun r => k ⟨(), r⟩) tr tail
    exact congrArg (fun seen : (first : ViewWithMessages (next ())) ×
        ViewWithMessages (k ⟨(), first.view.path⟩) =>
      (⟨⟨⟨c, seen.1.view⟩, seen.1.messages⟩, seen.2⟩ :
        (first : ViewWithMessages (.liftBind (.challenge _) next)) ×
          ViewWithMessages (k first.view.path))) ih
  | .liftBind (.oracle _ _) next, k, ⟨x, tr⟩, tail => by
    have ih := split_appendView (next ()) (fun r => k ⟨(), r⟩) tr tail
    exact congrArg (fun seen : (first : ViewWithMessages (next ())) ×
        ViewWithMessages (k ⟨(), first.view.path⟩) =>
      (⟨⟨⟨⟨⟩, seen.1.view⟩, (x, seen.1.messages)⟩, seen.2⟩ :
        (first : ViewWithMessages (.liftBind (.oracle _ _) next)) ×
          ViewWithMessages (k first.view.path))) ih

namespace BCS.General

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {X : Type} {I : OracleInterface X}
  {p : OracleProtocolSpec}

/-! ### Commit transcripts -/

namespace CommitChoice

/-- The full transcript of the commit phase of one committed oracle message, with its oracle
messages. For a kept oracle message it is the message itself. -/
@[implicit_reducible]
def CommitTranscript : CommitChoice ambient I → Type
  | .keep => X
  | .commit F _ => OracleTranscript F.commitProtocolSpec

/-- What the verifier sees of a commit transcript. -/
def CommitTranscript.toView : {choice : CommitChoice ambient I} → choice.CommitTranscript →
    choice.CommitmentView
  | .keep, _ => ⟨⟩
  | .commit F _, tr => Interactive.toView F.commitProtocolSpec tr

/-- The data of the oracles that stand for the source oracle message in a commit transcript: the
kept message, or the oracle messages of the commit phase. -/
def CommitTranscript.oracles : {choice : CommitChoice ambient I} →
    (tr : choice.CommitTranscript) → (choice.commitmentOracles tr.toView.toCommitment).Data
  | .keep, x => x
  | .commit F _, tr => viewMessages F.commitProtocolSpec tr

/-- The transcript of `choice.commitPhase k` with the commit transcript `tr` and the transcript
`tail` of the continuation. -/
def assembleOne : (choice : CommitChoice ambient I) → (k : choice.Commitment → OracleProtocolSpec) →
    (tr : choice.CommitTranscript) → OracleTranscript (k tr.toView.toCommitment) →
      OracleTranscript (choice.commitPhase k)
  | .keep, _, x, tail => ⟨x, tail⟩
  | .commit F _, k, tr, tail => appendView F.commitProtocolSpec k tr tail

/-- The compiled verifier parses an assembled transcript of one oracle message into its parts. -/
theorem parseRun_assembleOne : (choice : CommitChoice ambient I) →
    (k : choice.Commitment → OracleProtocolSpec) → (tr : choice.CommitTranscript) →
    (tail : OracleTranscript (k tr.toView.toCommitment)) →
    choice.parseRun k (viewWithMessages _ (choice.assembleOne k tr tail)) =
      ⟨tr.toView, tr.oracles, viewWithMessages _ tail⟩
  | .keep, _, _, _ => rfl
  | .commit F _, k, tr, tail => by
    have h := ViewWithMessages.split_appendView F.commitProtocolSpec k tr tail
    exact congrArg (fun seen : (first : ViewWithMessages F.commitProtocolSpec) ×
        ViewWithMessages (k first.view.path) =>
      (⟨seen.1.view, seen.1.messages, seen.2⟩ : (CommitChoice.commit F _).ParsedRun k)) h

end CommitChoice

/-- One commit transcript for each oracle message on the source path `r`. -/
abbrev CommitTranscripts (s : CommitPlan ambient p) (r : Path p) : Type :=
  PerOracle CommitChoice.CommitTranscript s r

/-- What the verifier sees of the commit transcripts. -/
def CommitTranscripts.toViews : {p : OracleProtocolSpec} → {s : CommitPlan ambient p} →
    {r : Path p} → CommitTranscripts s r → CommitmentViews s r
  | .pure _, _, _, _ => ⟨⟩
  | .liftBind (.message _) next, _, ⟨x, _⟩, trs => toViews (p := next x) trs
  | .liftBind (.challenge _) next, _, ⟨_, _⟩, trs => toViews (p := next ()) trs
  | .liftBind (.oracle _ _) next, _, ⟨_, _⟩, trs => (trs.1.toView, toViews (p := next ()) trs.2)

/-- The data of the commitment oracles in the commit transcripts. -/
def CommitTranscripts.oracles : {p : OracleProtocolSpec} → {s : CommitPlan ambient p} →
    {r : Path p} → (trs : CommitTranscripts s r) →
      (commitmentOracles s r trs.toViews.toCommitments).Data
  | .pure _, _, _, _ => ()
  | .liftBind (.message _) next, _, ⟨x, _⟩, trs => oracles (p := next x) trs
  | .liftBind (.challenge _) next, _, ⟨_, _⟩, trs => oracles (p := next ()) trs
  | .liftBind (.oracle _ _) next, _, ⟨_, _⟩, trs => (trs.1.oracles, oracles (p := next ()) trs.2)

/-- The transcript of `commitPhase s k` with the source view `v`, the commit transcripts `trs` and
the transcript `tail` of the continuation. -/
def assemble : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) →
    (k : (r : Path p) → Commitments s r → OracleProtocolSpec) → (v : ViewTranscript p) →
    (trs : CommitTranscripts s v.path) → OracleTranscript (k v.path trs.toViews.toCommitments) →
      OracleTranscript (commitPhase s k)
  | .pure _, _, _, ⟨⟩, ⟨⟩, tail => tail
  | .liftBind (.message _) next, s, k, ⟨x, v⟩, trs, tail =>
    ⟨x, assemble (p := next x) (s x) (fun r commitments => k ⟨x, r⟩ commitments) v trs tail⟩
  | .liftBind (.challenge _) next, s, k, ⟨c, v⟩, trs, tail =>
    ⟨c, assemble (p := next ()) s (fun r commitments => k ⟨(), r⟩ commitments) v trs tail⟩
  | .liftBind (.oracle _ _) next, s, k, ⟨_, v⟩, trs, tail =>
    s.1.assembleOne _ trs.1 (assemble (p := next ()) s.2
      (fun r commitments => k ⟨(), r⟩ (trs.1.toView.toCommitment, commitments)) v trs.2 tail)

/-- The compiled verifier parses an assembled transcript into the source view, the commit views,
the commitment oracles and the transcript of the continuation. -/
theorem parseRun_assemble : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) →
    (k : (r : Path p) → Commitments s r → OracleProtocolSpec) → (v : ViewTranscript p) →
    (trs : CommitTranscripts s v.path) →
    (tail : OracleTranscript (k v.path trs.toViews.toCommitments)) →
    parseRun s k (viewWithMessages _ (assemble s k v trs tail)) =
      ⟨v, trs.toViews, trs.oracles, viewWithMessages _ tail⟩
  | .pure _, _, _, ⟨⟩, ⟨⟩, _ => rfl
  | .liftBind (.message _) next, s, k, ⟨x, v⟩, trs, tail => by
    have ih := parseRun_assemble (p := next x) (s x)
      (fun r commitments => k ⟨x, r⟩ commitments) v trs tail
    exact congrArg (fun run : ParsedRun (s x) (fun r commitments => k ⟨x, r⟩ commitments) =>
      (⟨⟨x, run.source⟩, run.commitmentViews, run.oracles, run.rest⟩ : ParsedRun s k)) ih
  | .liftBind (.challenge _) next, s, k, ⟨c, v⟩, trs, tail => by
    have ih := parseRun_assemble (p := next ()) s
      (fun r commitments => k ⟨(), r⟩ commitments) v trs tail
    exact congrArg (fun run : ParsedRun (p := next ()) s
        (fun r commitments => k ⟨(), r⟩ commitments) =>
      (⟨⟨c, run.source⟩, run.commitmentViews, run.oracles, run.rest⟩ : ParsedRun s k)) ih
  | .liftBind (.oracle _ _) next, s, k, ⟨_, v⟩, trs, tail => by
    have hfirst := s.1.parseRun_assembleOne (fun commitment => commitPhase (p := next ()) s.2
        fun r commitments => k ⟨(), r⟩ (commitment, commitments)) trs.1
      (assemble (p := next ()) s.2
        (fun r commitments => k ⟨(), r⟩ (trs.1.toView.toCommitment, commitments)) v trs.2 tail)
    have ih := parseRun_assemble (p := next ()) s.2
      (fun r commitments => k ⟨(), r⟩ (trs.1.toView.toCommitment, commitments)) v trs.2 tail
    let later := fun first : s.1.ParsedRun (fun commitment => commitPhase (p := next ()) s.2
        fun r commitments => k ⟨(), r⟩ (commitment, commitments)) =>
      let run := parseRun (p := next ()) s.2
        (fun r commitments => k ⟨(), r⟩ (first.view.toCommitment, commitments)) first.rest
      (⟨⟨(), run.source⟩, (first.view, run.commitmentViews), (first.oracles, run.oracles),
        run.rest⟩ : ParsedRun s k)
    refine (congrArg later hfirst).trans ?_
    exact congrArg (fun run : ParsedRun s.2
        (fun r commitments => k ⟨(), r⟩ (trs.1.toView.toCommitment, commitments)) =>
      (⟨⟨(), run.source⟩, (trs.1.toView, run.commitmentViews), (trs.1.oracles, run.oracles),
        run.rest⟩ : ParsedRun s k)) ih

/-! ### Source transcripts -/

/-- The source transcript with the view `v`, the kept oracle messages of `trs` and the committed
messages `committed`. -/
def sourceTranscript : {p : OracleProtocolSpec} → (s : CommitPlan ambient p) →
    (v : ViewTranscript p) → CommitTranscripts s v.path → CommittedMessages s v.path →
      OracleTranscript p
  | .pure _, _, ⟨⟩, _, _ => ⟨⟩
  | .liftBind (.message _) next, s, ⟨x, v⟩, trs, committed =>
    ⟨x, sourceTranscript (p := next x) (s x) v trs committed⟩
  | .liftBind (.challenge _) next, s, ⟨c, v⟩, trs, committed =>
    ⟨c, sourceTranscript (p := next ()) s v trs committed⟩
  | .liftBind (.oracle _ _) next, s, ⟨_, v⟩, trs, committed =>
    ⟨s.1.sourceMessage trs.1.toView.toCommitment trs.1.oracles committed.1,
      sourceTranscript (p := next ()) s.2 v trs.2 committed.2⟩

/-- The verifier's view of a source transcript is `v`, and its oracle messages are the source
messages of the commitment oracles and the committed messages. -/
theorem viewWithMessages_sourceTranscript : {p : OracleProtocolSpec} →
    (s : CommitPlan ambient p) → (v : ViewTranscript p) → (trs : CommitTranscripts s v.path) →
    (committed : CommittedMessages s v.path) →
    viewWithMessages p (sourceTranscript s v trs committed) =
      ⟨v, sourceMessages s v.path trs.toViews.toCommitments trs.oracles committed⟩
  | .pure _, _, ⟨⟩, _, _ => rfl
  | .liftBind (.message _) next, s, ⟨x, v⟩, trs, committed => by
    have ih := viewWithMessages_sourceTranscript (p := next x) (s x) v trs committed
    exact congrArg (fun seen : ViewWithMessages (next x) =>
      (⟨⟨x, seen.view⟩, seen.messages⟩ : ViewWithMessages (.liftBind (.message _) next))) ih
  | .liftBind (.challenge _) next, s, ⟨c, v⟩, trs, committed => by
    have ih := viewWithMessages_sourceTranscript (p := next ()) s v trs committed
    exact congrArg (fun seen : ViewWithMessages (next ()) =>
      (⟨⟨c, seen.view⟩, seen.messages⟩ : ViewWithMessages (.liftBind (.challenge _) next))) ih
  | .liftBind (.oracle _ _) next, s, ⟨_, v⟩, trs, committed => by
    have ih := viewWithMessages_sourceTranscript (p := next ()) s.2 v trs.2 committed.2
    exact congrArg (fun seen : ViewWithMessages (next ()) =>
      (⟨⟨⟨⟩, seen.view⟩, (s.1.sourceMessage trs.1.toView.toCommitment trs.1.oracles committed.1,
        seen.messages)⟩ : ViewWithMessages (.liftBind (.oracle _ _) next))) ih

end BCS.General

end Interactive
