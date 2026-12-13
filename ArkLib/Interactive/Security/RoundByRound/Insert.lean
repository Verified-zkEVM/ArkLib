/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.ProtocolSpec.Insert
public import ArkLib.Interactive.Security.RoundByRound.SoundnessOfKnowledge
public import ArkLib.Interactive.Security.RoundByRound.ToKnowledgeTree
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Round-by-round security after inserting prover messages

`p.insertMessages S Ch` (`ArkLib.Interactive.ProtocolSpec.Insert`) inserts a prover message of
type `S c` before each challenge node `c` of `p`, and changes the challenge type at `c` to
`Ch c`. A run of the new protocol gives a run of `p`: drop the inserted messages and read each
challenge `x` as `π c x`. This file transfers round-by-round soundness and round-by-round
knowledge soundness of `p` to the new protocol, for the accepting condition that every challenge
passes its gate `gate c x` and the original transcript is accepted.

The transfer needs one condition on the draws and errors, `ProtocolSpec.InsertBound`. At each
challenge node `c` of the new protocol, every event `E` on original challenges with probability at
most `ε c.original` under `draw` gives the event "the gate passes and `π` of the challenge lies in
`E`" probability at most `ε' c` under `draw'`. Two instances matter:

* for salting, `π` is the identity, the gate always passes, and the condition holds with
  `ε' c = ε c.original` when both draws are uniform;
* for grinding with `b` bits, `π` drops a uniform proof-of-work word that must be zero, and the
  condition holds with `ε' c = ε c.original * (2 ^ b)⁻¹`.

The new state function at a node of the new protocol is the old one at the original node, together
with the gates of the challenges so far. The extractor forgets the inserted messages and reads each
challenge through `π`. At an inserted message the state and the witness do not change.

## Main definitions

* `ProtocolSpec.InsertBound π gate draw ε draw' ε'`: the condition on the draws and errors.
* `RBRKnowledgeTree.insertMessages`: the round-by-round knowledge tree of the new protocol, from
  a tree of `p`. It is computable.
* `KnowledgeStateFunction.insertMessages`, `KnowledgeStateFunction.ofInserted`: the knowledge
  state function of the new protocol, from a locally bounded knowledge state function `F` of `p`
  or of a verifier `V`. Both take the draws and errors as data. A client cannot compile them
  when its errors have no executable code, such as `1 / 2 : ℝ≥0∞`. Such a client runs the
  extractor of `F` on the original transcript instead
  (`KnowledgeStateFunction.extractAlong_insertMessages`), as
  `KnowledgeStateFunction.srExtractorOfInserted` in `StateRestoration/Insert` does.

## Main statements

* `rbrKnowledgeSoundnessOfNodes_insertMessages`: round-by-round knowledge soundness of `p` gives
  round-by-round knowledge soundness of the new protocol, with the same input relation, output
  witnesses `W stmt (Transcript.original π tr)`, and valid outputs that pass every gate and are
  valid for the original transcript.
* `KnowledgeStateFunction.locallyBoundedOfNodes_insertMessages`,
  `KnowledgeStateFunction.locallyBoundedOfNodes_ofInserted`: the new knowledge state function is
  locally bounded by `ε'`.
* `KnowledgeStateFunction.extractAlong_insertMessages`,
  `KnowledgeStateFunction.extractAlong_ofInserted`: the new extractor on a transcript `tr` is the
  extractor of `F` on `Transcript.original π tr`.
* `rbrSoundness_insertMessages`: the transfer of round-by-round soundness to the new protocol.
* `Verifier.validAcceptance_ofInserted`: the verifier `V.ofInserted π check` accepts a transcript
  exactly when every challenge passes its check and `V` accepts the original transcript.
* `Verifier.rbrSoundness_ofInserted`, `Verifier.rbrKnowledgeSoundnessOfNodes_ofInserted`: the
  transfers for verifiers.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

namespace ProtocolSpec

/-- The condition on the draws and errors under which round-by-round security transfers from `p`
to `p.insertMessages S Ch`. At each challenge node `c` of the new protocol, an event `E` on the
challenges of `p` at `c.original` with probability at most `ε c.original` under `draw` gives the
event "the challenge passes its gate and its image under `π` lies in `E`" probability at most
`ε' c` under `draw'`. The challenge drawn at `c` has type `Ch c.original` up to
`challengeSpec_insertMessages`. -/
def InsertBound {p : ProtocolSpec} {S Ch : ChallengeNode plainRoles p → Type}
    (π : ∀ c, Ch c → challengeSpec plainRoles p c) (gate : ∀ c, Ch c → Prop)
    (draw : QueryImpl (challengeSpec plainRoles p) ProbComp) (ε : ChallengeNode plainRoles p → ℝ≥0∞)
    (draw' : QueryImpl (challengeSpec plainRoles (p.insertMessages S Ch)) ProbComp)
    (ε' : ChallengeNode plainRoles (p.insertMessages S Ch) → ℝ≥0∞) : Prop :=
  ∀ (c : ChallengeNode plainRoles (p.insertMessages S Ch))
    (E : challengeSpec plainRoles p c.original → Prop),
    Pr{let y ← draw c.original}[E y] ≤ ε c.original →
      Pr{let x ← draw' c}[gate c.original (cast (challengeSpec_insertMessages c) x) ∧
        E (π c.original (cast (challengeSpec_insertMessages c) x))] ≤ ε' c

/-- `InsertBound` after a prover message `x` of `p`. -/
theorem InsertBound.message {X : Type} {next : X → ProtocolSpec}
    {S Ch : ChallengeNode plainRoles (.liftBind (.message X) next) → Type}
    {π : ∀ c, Ch c → challengeSpec plainRoles (.liftBind (.message X) next) c}
    {gate : ∀ c, Ch c → Prop}
    {draw : QueryImpl (challengeSpec plainRoles (.liftBind (.message X) next)) ProbComp}
    {ε : ChallengeNode plainRoles (.liftBind (.message X) next) → ℝ≥0∞}
    {draw' : QueryImpl (challengeSpec plainRoles
      (ProtocolSpec.insertMessages (.liftBind (.message X) next) S Ch)) ProbComp}
    {ε' : ChallengeNode plainRoles
      (ProtocolSpec.insertMessages (.liftBind (.message X) next) S Ch) → ℝ≥0∞}
    (H : InsertBound π gate draw ε draw' ε') (x : X) :
    InsertBound (p := next x) (S := ChallengeNode.restrictChild S x)
      (Ch := ChallengeNode.restrictChild Ch x)
      (ChallengeNode.restrictChildFun π x)
      (ChallengeNode.restrictChildFun gate x)
      (drawChild plainRoles draw x) (errChild plainRoles ε x)
      (drawChild plainRoles draw' x) (errChild plainRoles ε' x) :=
  fun c E hE => H (ChallengeNode.plainChild (a := PlainPos.message X)
    (next := fun x => (next x).insertMessages
      (ChallengeNode.restrictChild S x) (ChallengeNode.restrictChild Ch x)) x c) E hE

/-- `InsertBound` after an inserted message `s` and a challenge `ch` at the root of `p`. -/
theorem InsertBound.challenge {C : Type} {next : Unit → ProtocolSpec}
    {S Ch : ChallengeNode plainRoles (.liftBind (.challenge C) next) → Type}
    {π : ∀ c, Ch c → challengeSpec plainRoles (.liftBind (.challenge C) next) c}
    {gate : ∀ c, Ch c → Prop}
    {draw : QueryImpl (challengeSpec plainRoles (.liftBind (.challenge C) next)) ProbComp}
    {ε : ChallengeNode plainRoles (.liftBind (.challenge C) next) → ℝ≥0∞}
    {draw' : QueryImpl (challengeSpec plainRoles
      (ProtocolSpec.insertMessages (.liftBind (.challenge C) next) S Ch)) ProbComp}
    {ε' : ChallengeNode plainRoles
      (ProtocolSpec.insertMessages (.liftBind (.challenge C) next) S Ch) → ℝ≥0∞}
    (H : InsertBound π gate draw ε draw' ε') (s : S (ChallengeNode.plainRoot C next))
    (ch : Ch (ChallengeNode.plainRoot C next)) :
    InsertBound (p := next ()) (S := ChallengeNode.restrictChild S ())
      (Ch := ChallengeNode.restrictChild Ch ())
      (ChallengeNode.restrictChildFun π ())
      (ChallengeNode.restrictChildFun gate ())
      (drawChild plainRoles draw (π (ChallengeNode.plainRoot C next) ch))
      (errChild plainRoles ε (π (ChallengeNode.plainRoot C next) ch))
      (drawChild plainRoles (drawChild plainRoles draw' s) ch)
      (errChild plainRoles (errChild plainRoles ε' s) ch) :=
  fun c E hE => H (ChallengeNode.plainChild
    (a := PlainPos.message (S (ChallengeNode.plainRoot C next)))
    (next := fun _ => ProtocolSpec.challenge (Ch (ChallengeNode.plainRoot C next))
      ((next ()).insertMessages
        (ChallengeNode.restrictChild S ()) (ChallengeNode.restrictChild Ch ()))) s
    (ChallengeNode.plainChild (a := PlainPos.challenge (Ch (ChallengeNode.plainRoot C next)))
      (next := fun _ => (next ()).insertMessages
        (ChallengeNode.restrictChild S ()) (ChallengeNode.restrictChild Ch ())) () c)) E hE

/-- `InsertBound` at the challenge node right after the inserted message `s` at the root. -/
theorem InsertBound.root {C : Type} {next : Unit → ProtocolSpec}
    {S Ch : ChallengeNode plainRoles (.liftBind (.challenge C) next) → Type}
    {π : ∀ c, Ch c → challengeSpec plainRoles (.liftBind (.challenge C) next) c}
    {gate : ∀ c, Ch c → Prop}
    {draw : QueryImpl (challengeSpec plainRoles (.liftBind (.challenge C) next)) ProbComp}
    {ε : ChallengeNode plainRoles (.liftBind (.challenge C) next) → ℝ≥0∞}
    {draw' : QueryImpl (challengeSpec plainRoles
      (ProtocolSpec.insertMessages (.liftBind (.challenge C) next) S Ch)) ProbComp}
    {ε' : ChallengeNode plainRoles
      (ProtocolSpec.insertMessages (.liftBind (.challenge C) next) S Ch) → ℝ≥0∞}
    (H : InsertBound π gate draw ε draw' ε') (s : S (ChallengeNode.plainRoot C next))
    (E : C → Prop)
    (hE : Pr{let y ← draw (ChallengeNode.plainRoot C next)}[E y] ≤
      ε (ChallengeNode.plainRoot C next)) :
    Pr{let x ← rootDraw plainRoles (.challenge (Ch (ChallengeNode.plainRoot C next))) _
        (drawChild plainRoles draw' s) rfl}[gate (ChallengeNode.plainRoot C next) x ∧
        E (π (ChallengeNode.plainRoot C next) x)] ≤
      errChild plainRoles ε' s (ChallengeNode.plainRoot _ _) :=
  H (ChallengeNode.plainChild (a := PlainPos.message (S (ChallengeNode.plainRoot C next)))
    (next := fun _ => ProtocolSpec.challenge (Ch (ChallengeNode.plainRoot C next))
      ((next ()).insertMessages (ChallengeNode.restrictChild S ())
        (ChallengeNode.restrictChild Ch ()))) s (ChallengeNode.plainRoot _ _)) E hE

end ProtocolSpec

namespace RBRKnowledgeTree

/-- The tree of `p.insertMessages S Ch` from a tree of `p`, when the gates `G` of the earlier
challenges are part of the state. The root predicate is `G ∧ good`, and a valid output passes `G`,
the remaining gates and `validOut`. `RBRKnowledgeTree.insertMessages` starts it with `G = True`.

A prover message of `p` keeps its step. An inserted message keeps the witness and the predicate.
A challenge `x` of the new protocol is the challenge `π c x` of `p`, and its gate joins `G`. -/
def insertMessagesAux : {p : ProtocolSpec} → {S Ch : ChallengeNode plainRoles p → Type} →
    {Wit : Type} → {good : Wit → Prop} → {W : Transcript p → Type} →
    {validOut : (tr : Transcript p) → W tr → Prop} →
    {draw : QueryImpl (challengeSpec plainRoles p) ProbComp} →
    {ε : ChallengeNode plainRoles p → ℝ≥0∞} →
    (π : ∀ c, Ch c → challengeSpec plainRoles p c) → (gate : ∀ c, Ch c → Prop) →
    {draw' : QueryImpl (challengeSpec plainRoles (p.insertMessages S Ch)) ProbComp} →
    {ε' : ChallengeNode plainRoles (p.insertMessages S Ch) → ℝ≥0∞} →
    ProtocolSpec.InsertBound π gate draw ε draw' ε' → (G : Prop) →
    RBRKnowledgeTree plainRoles p Wit good W validOut draw ε →
    RBRKnowledgeTree plainRoles (p.insertMessages S Ch) Wit (fun w => G ∧ good w)
      (fun tr => W (Transcript.original π tr))
      (fun tr w => G ∧ Transcript.Gates gate tr ∧ validOut (Transcript.original π tr) w)
      draw' ε'
  | .pure _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .done extract hfull =>
    .done extract fun w ⟨hG, _, hv⟩ => ⟨hG, hfull w hv⟩
  | .liftBind (.message _) _, _, _, _, _, _, _, _, _, π, gate, _, _, H, G,
      .proverMove _ WitNext goodNext extract hmove k =>
    .proverMove rfl WitNext (fun x w => G ∧ goodNext x w) extract
      (fun x w hw => ⟨hw.1, hmove x w hw.2⟩) fun x =>
        insertMessagesAux (ChallengeNode.restrictChildFun π x)
          (ChallengeNode.restrictChildFun gate x)
          (ProtocolSpec.InsertBound.message H x) G (k x)
  | .liftBind (.message _) _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      .challenge hrec _ _ _ _ _ => nomatch hrec
  | .liftBind (.challenge _) _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      .proverMove hsender _ _ _ _ _ => nomatch hsender
  | .liftBind (.challenge C) next, _, _, Wit, good, _, _, _, _, π, gate, _, _, H, G,
      .challenge _ WitNext goodNext extract hbound k =>
    .proverMove rfl (fun _ => Wit) (fun _ w => G ∧ good w) (fun _ w => w) (fun _ _ h => h)
      fun s => .challenge rfl (fun ch => WitNext (π (ChallengeNode.plainRoot C next) ch))
        (fun ch w => (G ∧ gate (ChallengeNode.plainRoot C next) ch) ∧
          goodNext (π (ChallengeNode.plainRoot C next) ch) w)
        (fun ch w => extract (π (ChallengeNode.plainRoot C next) ch) w)
        (le_trans (prEvent_mono _ _ _ fun _ ⟨w, hnot, ⟨hG, hgate⟩, hw⟩ =>
            ⟨hgate, w, fun hg => hnot ⟨hG, hg⟩, hw⟩)
          (ProtocolSpec.InsertBound.root H s _ hbound))
        fun ch => (insertMessagesAux (ChallengeNode.restrictChildFun π ())
            (ChallengeNode.restrictChildFun gate ())
            (ProtocolSpec.InsertBound.challenge H s ch)
            (G ∧ gate (ChallengeNode.plainRoot C next) ch)
            (k (π (ChallengeNode.plainRoot C next) ch))).weaken (fun _ h => h)
          fun _ _ ⟨hG, ⟨hg, hgs⟩, hv⟩ => ⟨⟨hG, hg⟩, hgs, hv⟩

/-- **The tree after inserting prover messages.** From a tree of `p`, the tree of
`p.insertMessages S Ch` with the same root witnesses and predicate. Its output witnesses at `tr`
are those of `p` at `Transcript.original π tr`, and a valid output passes every gate and is valid
for the original transcript. The draws and errors satisfy `ProtocolSpec.InsertBound`. -/
def insertMessages {p : ProtocolSpec} {S Ch : ChallengeNode plainRoles p → Type} {Wit : Type}
    {good : Wit → Prop} {W : Transcript p → Type} {validOut : (tr : Transcript p) → W tr → Prop}
    {draw : QueryImpl (challengeSpec plainRoles p) ProbComp}
    {ε : ChallengeNode plainRoles p → ℝ≥0∞}
    (π : ∀ c, Ch c → challengeSpec plainRoles p c) (gate : ∀ c, Ch c → Prop)
    {draw' : QueryImpl (challengeSpec plainRoles (p.insertMessages S Ch)) ProbComp}
    {ε' : ChallengeNode plainRoles (p.insertMessages S Ch) → ℝ≥0∞}
    (H : ProtocolSpec.InsertBound π gate draw ε draw' ε')
    (T : RBRKnowledgeTree plainRoles p Wit good W validOut draw ε) :
    RBRKnowledgeTree plainRoles (p.insertMessages S Ch) Wit good
      (fun tr => W (Transcript.original π tr))
      (fun tr w => Transcript.Gates gate tr ∧ validOut (Transcript.original π tr) w) draw' ε' :=
  (insertMessagesAux π gate H True T).weaken (fun _ h => h.2) fun _ _ h => ⟨trivial, h⟩

/-- Node-by-node extraction with `insertMessagesAux` along a transcript of the new protocol is
extraction with the tree of `p` along the original transcript. -/
theorem extractAlong_insertMessagesAux : {p : ProtocolSpec} →
    {S Ch : ChallengeNode plainRoles p → Type} → {Wit : Type} → {good : Wit → Prop} →
    {W : Transcript p → Type} → {validOut : (tr : Transcript p) → W tr → Prop} →
    {draw : QueryImpl (challengeSpec plainRoles p) ProbComp} →
    {ε : ChallengeNode plainRoles p → ℝ≥0∞} →
    (π : ∀ c, Ch c → challengeSpec plainRoles p c) → (gate : ∀ c, Ch c → Prop) →
    {draw' : QueryImpl (challengeSpec plainRoles (p.insertMessages S Ch)) ProbComp} →
    {ε' : ChallengeNode plainRoles (p.insertMessages S Ch) → ℝ≥0∞} →
    (H : ProtocolSpec.InsertBound π gate draw ε draw' ε') → (G : Prop) →
    (T : RBRKnowledgeTree plainRoles p Wit good W validOut draw ε) →
    (tr : Transcript (p.insertMessages S Ch)) → (w : W (Transcript.original π tr)) →
    (insertMessagesAux π gate H G T).extractAlong tr w =
      T.extractAlong (Transcript.original π tr) w
  | .pure _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .done _ _, ⟨⟩, _ => rfl
  | .liftBind (.message _) _, _, _, _, _, _, _, _, _, π, gate, _, _, H, G,
      .proverMove _ _ _ extract _ k, ⟨x, tr⟩, w =>
    congrArg (extract x) (extractAlong_insertMessagesAux (ChallengeNode.restrictChildFun π x)
      (ChallengeNode.restrictChildFun gate x) (ProtocolSpec.InsertBound.message H x) G (k x) tr w)
  | .liftBind (.message _) _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      .challenge hrec _ _ _ _ _, _, _ => nomatch hrec
  | .liftBind (.challenge _) _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      .proverMove hsender _ _ _ _ _, _, _ => nomatch hsender
  | .liftBind (.challenge C) next, _, _, _, _, _, _, _, _, π, gate, _, _, H, G,
      .challenge _ _ _ extract _ k, ⟨s, ⟨ch, tr⟩⟩, w => by
    refine congrArg (extract (π (ChallengeNode.plainRoot C next) ch)) ?_
    exact (extractAlong_weaken _ _ (insertMessagesAux (ChallengeNode.restrictChildFun π ())
      (ChallengeNode.restrictChildFun gate ()) (ProtocolSpec.InsertBound.challenge H s ch)
      (G ∧ gate (ChallengeNode.plainRoot C next) ch) (k (π (ChallengeNode.plainRoot C next) ch)))
      tr w).trans (extractAlong_insertMessagesAux (ChallengeNode.restrictChildFun π ())
      (ChallengeNode.restrictChildFun gate ()) (ProtocolSpec.InsertBound.challenge H s ch)
      (G ∧ gate (ChallengeNode.plainRoot C next) ch) (k (π (ChallengeNode.plainRoot C next) ch))
      tr w)

/-- **Extraction with the tree after inserting prover messages.** Node-by-node extraction with
`T.insertMessages π gate H` along a transcript `tr` of the new protocol is extraction with `T`
along `Transcript.original π tr`. -/
@[simp]
theorem extractAlong_insertMessages {p : ProtocolSpec} {S Ch : ChallengeNode plainRoles p → Type}
    {Wit : Type} {good : Wit → Prop} {W : Transcript p → Type}
    {validOut : (tr : Transcript p) → W tr → Prop}
    {draw : QueryImpl (challengeSpec plainRoles p) ProbComp}
    {ε : ChallengeNode plainRoles p → ℝ≥0∞}
    (π : ∀ c, Ch c → challengeSpec plainRoles p c) (gate : ∀ c, Ch c → Prop)
    {draw' : QueryImpl (challengeSpec plainRoles (p.insertMessages S Ch)) ProbComp}
    {ε' : ChallengeNode plainRoles (p.insertMessages S Ch) → ℝ≥0∞}
    (H : ProtocolSpec.InsertBound π gate draw ε draw' ε')
    (T : RBRKnowledgeTree plainRoles p Wit good W validOut draw ε)
    (tr : Transcript (p.insertMessages S Ch)) (w : W (Transcript.original π tr)) :
    (T.insertMessages π gate H).extractAlong tr w = T.extractAlong (Transcript.original π tr) w :=
  (extractAlong_weaken _ _ (insertMessagesAux π gate H True T) tr w).trans
    (extractAlong_insertMessagesAux π gate H True T tr w)

end RBRKnowledgeTree

section Transfer

variable {p : ProtocolSpec} {S Ch : ChallengeNode plainRoles p → Type}
  {draw : QueryImpl (challengeSpec plainRoles p) ProbComp} {ε : ChallengeNode plainRoles p → ℝ≥0∞}
  {draw' : QueryImpl (challengeSpec plainRoles (p.insertMessages S Ch)) ProbComp}
  {ε' : ChallengeNode plainRoles (p.insertMessages S Ch) → ℝ≥0∞}

namespace KnowledgeStateFunction

variable {StmtIn : Type} {WitIn : StmtIn → Type} {W : StmtIn → Transcript p → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Transcript p) → W stmt tr → Prop}

/-- The certificate of `p.insertMessages S Ch` for one statement `stmt`, from a knowledge state
function `F` of `p` and its local bounds `hF`. Its tree is `F.toKnowledgeTree stmt` with the
inserted messages (`RBRKnowledgeTree.insertMessages`), and its root map is that of `F`. A valid
output in the sense of `validOut'` must pass every gate and be valid for `F` on the original
transcript (`hout`). -/
def insertMessagesCert (F : KnowledgeStateFunction plainRoles p StmtIn W WitIn relIn validOutput)
    (hF : F.LocallyBoundedOfNodes draw ε) (π : ∀ c, Ch c → challengeSpec plainRoles p c)
    (gate : ∀ c, Ch c → Prop) (H : ProtocolSpec.InsertBound π gate draw ε draw' ε')
    (stmt : StmtIn)
    {validOut' : (tr : Transcript (p.insertMessages S Ch)) →
      W stmt (Transcript.original π tr) → Prop}
    (hout : ∀ tr w, validOut' tr w →
      Transcript.Gates gate tr ∧ validOutput stmt (Transcript.original π tr) w) :
    RBRKnowledgeCert plainRoles (p.insertMessages S Ch) (WitIn stmt) (relIn stmt)
      (fun tr => W stmt (Transcript.original π tr)) validOut' draw' ε' where
  WitRoot := F.Witness stmt (.root _) ()
  goodRoot := F.toFun stmt (.root _) ()
  extractRoot := F.extractRoot stmt
  extractRoot_valid := F.emptyTranscript stmt
  tree := ((F.toKnowledgeTree stmt (hF stmt)).insertMessages π gate H).weaken (fun _ h => h) hout

/-- The certificate `F.insertMessagesCert` extracts as `F` does on the original transcript. -/
theorem extractAlong_insertMessagesCert
    (F : KnowledgeStateFunction plainRoles p StmtIn W WitIn relIn validOutput)
    (hF : F.LocallyBoundedOfNodes draw ε) (π : ∀ c, Ch c → challengeSpec plainRoles p c)
    (gate : ∀ c, Ch c → Prop) (H : ProtocolSpec.InsertBound π gate draw ε draw' ε')
    (stmt : StmtIn)
    {validOut' : (tr : Transcript (p.insertMessages S Ch)) →
      W stmt (Transcript.original π tr) → Prop}
    (hout : ∀ tr w, validOut' tr w →
      Transcript.Gates gate tr ∧ validOutput stmt (Transcript.original π tr) w)
    (tr : Transcript (p.insertMessages S Ch)) (w : W stmt (Transcript.original π tr)) :
    (F.insertMessagesCert hF π gate H stmt hout).extractRoot
        ((F.insertMessagesCert hF π gate H stmt hout).tree.extractAlong tr w) =
      F.extractAlong stmt (Transcript.original π tr) w :=
  congrArg (F.extractRoot stmt)
    (((RBRKnowledgeTree.extractAlong_weaken (fun _ h => h) hout
        ((F.toKnowledgeTree stmt (hF stmt)).insertMessages π gate H) tr w).trans
      (RBRKnowledgeTree.extractAlong_insertMessages π gate H
        (F.toKnowledgeTree stmt (hF stmt)) tr w)).trans
      (F.extractAlong_toKnowledgeTree stmt (hF stmt) _ w))

/-- **The knowledge state function after inserting prover messages.** From a knowledge state
function `F` of `p` and its local bounds `hF`, the knowledge state function of
`p.insertMessages S Ch` with the same input relation, output witnesses
`W stmt (Transcript.original π tr)`, and valid outputs that pass every gate and are valid for `F`
on the original transcript. Its state at a node is the state of `F` at the original node together
with the gates of the challenges so far. It takes the draws and errors as data. Its extractor is
that of `F` on the original transcript, which runs without them.
`KnowledgeStateFunction.locallyBoundedOfNodes_insertMessages` gives its local bounds and
`KnowledgeStateFunction.extractAlong_insertMessages` its extractor. -/
def insertMessages (F : KnowledgeStateFunction plainRoles p StmtIn W WitIn relIn validOutput)
    (hF : F.LocallyBoundedOfNodes draw ε) (π : ∀ c, Ch c → challengeSpec plainRoles p c)
    (gate : ∀ c, Ch c → Prop) (H : ProtocolSpec.InsertBound π gate draw ε draw' ε') :
    KnowledgeStateFunction plainRoles (p.insertMessages S Ch) StmtIn
      (fun stmt tr => W stmt (Transcript.original π tr)) WitIn relIn
      (fun stmt tr w => Transcript.Gates gate tr ∧
        validOutput stmt (Transcript.original π tr) w) :=
  RBRKnowledgeCert.toKnowledgeStateFunction relIn _ fun stmt =>
    F.insertMessagesCert hF π gate H stmt fun _ _ h => h

/-- **The local bounds after inserting prover messages.** `F.insertMessages hF π gate H` draws a
bad challenge at each challenge node `c` of the new protocol with probability at most `ε' c`. -/
theorem locallyBoundedOfNodes_insertMessages
    (F : KnowledgeStateFunction plainRoles p StmtIn W WitIn relIn validOutput)
    (hF : F.LocallyBoundedOfNodes draw ε) (π : ∀ c, Ch c → challengeSpec plainRoles p c)
    (gate : ∀ c, Ch c → Prop) (H : ProtocolSpec.InsertBound π gate draw ε draw' ε') :
    (F.insertMessages hF π gate H).LocallyBoundedOfNodes draw' ε' :=
  RBRKnowledgeCert.locallyBoundedOfNodes_toKnowledgeStateFunction relIn _ _

/-- **The extractor after inserting prover messages.** Backward extraction with
`F.insertMessages hF π gate H` along a transcript `tr` of the new protocol is backward extraction
with `F` along `Transcript.original π tr`, from the same output witness. -/
@[simp]
theorem extractAlong_insertMessages
    (F : KnowledgeStateFunction plainRoles p StmtIn W WitIn relIn validOutput)
    (hF : F.LocallyBoundedOfNodes draw ε) (π : ∀ c, Ch c → challengeSpec plainRoles p c)
    (gate : ∀ c, Ch c → Prop) (H : ProtocolSpec.InsertBound π gate draw ε draw' ε')
    (stmt : StmtIn) (tr : Transcript (p.insertMessages S Ch))
    (w : W stmt (Transcript.original π tr)) :
    (F.insertMessages hF π gate H).extractAlong stmt tr w =
      F.extractAlong stmt (Transcript.original π tr) w := by
  rw [insertMessages, RBRKnowledgeCert.extractAlong_toKnowledgeStateFunction]
  exact F.extractAlong_insertMessagesCert hF π gate H stmt _ tr w

end KnowledgeStateFunction

/-- **Round-by-round knowledge soundness after inserting prover messages.** If `p` is
round-by-round knowledge sound from `relIn` to `validOutput`, then `p.insertMessages S Ch` is
round-by-round knowledge sound from `relIn`, with output witnesses
`W stmt (Transcript.original π tr)` and valid outputs that pass every gate and are valid for
`Transcript.original π tr`. The draws and errors satisfy `ProtocolSpec.InsertBound`. The
knowledge state function is `KnowledgeStateFunction.insertMessages`, whose extractor is that of
`p` on the original transcript (`KnowledgeStateFunction.extractAlong_insertMessages`). -/
theorem rbrKnowledgeSoundnessOfNodes_insertMessages {StmtIn : Type} {WitIn : StmtIn → Type}
    {W : StmtIn → Transcript p → Type} {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {validOutput : (stmt : StmtIn) → (tr : Transcript p) → W stmt tr → Prop}
    (h : rbrKnowledgeSoundnessOfNodes plainRoles p relIn validOutput draw ε)
    (π : ∀ c, Ch c → challengeSpec plainRoles p c) (gate : ∀ c, Ch c → Prop)
    (H : ProtocolSpec.InsertBound π gate draw ε draw' ε') :
    rbrKnowledgeSoundnessOfNodes plainRoles (p.insertMessages S Ch)
      (W := fun stmt tr => W stmt (Transcript.original π tr)) relIn
      (fun stmt tr w => Transcript.Gates gate tr ∧ validOutput stmt (Transcript.original π tr) w)
      draw' ε' := by
  obtain ⟨F, hF⟩ := (rbrKnowledgeSoundness_iff_exists_locallyBounded plainRoles).mp h
  exact ⟨F.insertMessages hF π gate H, F.locallyBoundedOfNodes_insertMessages hF π gate H⟩

/-- **Round-by-round soundness after inserting prover messages.** If `p` is round-by-round sound
from `language` for the accepting condition `accepts`, then `p.insertMessages S Ch` is
round-by-round sound from `language` for the condition that every challenge passes its gate and
`accepts` holds on `Transcript.original π tr`. The draws and errors satisfy
`ProtocolSpec.InsertBound`. -/
theorem rbrSoundness_insertMessages {StmtIn : Type} {language : Set StmtIn}
    {accepts : StmtIn → Transcript p → Prop}
    (h : rbrSoundness plainRoles p language accepts draw ε)
    (π : ∀ c, Ch c → challengeSpec plainRoles p c) (gate : ∀ c, Ch c → Prop)
    (H : ProtocolSpec.InsertBound π gate draw ε draw' ε') :
    rbrSoundness plainRoles (p.insertMessages S Ch) language
      (fun stmt tr => Transcript.Gates gate tr ∧ accepts stmt (Transcript.original π tr))
      draw' ε' :=
  rbrSoundness_of_rbrKnowledgeSoundnessOfNodes_unit
    (rbrKnowledgeSoundnessOfNodes_insertMessages
      (rbrKnowledgeSoundnessOfNodes_of_rbrSoundness h) π gate H)

/-! ### Verifiers -/

/-- The verifier `V.ofInserted π check` accepts a transcript with a valid output exactly when
every challenge passes its check and `V` accepts the original transcript with a valid output. -/
theorem Verifier.validAcceptance_ofInserted {ι σ : Type} {ambient : OracleSpec ι}
    {StmtIn StmtOut : Type} (V : Verifier ambient p StmtIn StmtOut)
    (π : ∀ c, Ch c → challengeSpec plainRoles p c) (check : ∀ c, Ch c → Bool)
    (impl : QueryImpl ambient (StateT σ ProbComp)) (stmt : StmtIn)
    (tr : Transcript (p.insertMessages S Ch)) (outputLanguage : Set StmtOut) :
    (V.ofInserted π check).validAcceptance impl stmt tr outputLanguage ↔
      Transcript.Gates (fun c x => check c x = true) tr ∧
        V.validAcceptance impl stmt (Transcript.original π tr) outputLanguage := by
  rw [← Transcript.checkGates_iff]
  by_cases hc : tr.checkGates check = true
  · simp only [Verifier.validAcceptance, Verifier.ofInserted, hc, ite_true, true_and]
  · simp only [Verifier.validAcceptance_iff_support, Verifier.ofInserted, hc, ite_false,
      false_and, iff_false, Bool.false_eq_true]
    rintro ⟨state, stmtOut, final, hmem, -⟩
    simp at hmem

/-- **Round-by-round soundness of the verifier after inserting prover messages.** If `V` is
round-by-round sound, then `V.ofInserted π check` is round-by-round sound for the gates
`check c x = true`, with draws and errors that satisfy `ProtocolSpec.InsertBound`. -/
theorem Verifier.rbrSoundness_ofInserted {ι σ : Type} [Nonempty σ] {ambient : OracleSpec ι}
    {StmtIn StmtOut : Type} {V : Verifier ambient p StmtIn StmtOut}
    {impl : QueryImpl ambient (StateT σ ProbComp)} {inputLanguage : Set StmtIn}
    {outputLanguage : Set StmtOut} (h : V.rbrSoundness impl inputLanguage outputLanguage draw ε)
    (π : ∀ c, Ch c → challengeSpec plainRoles p c) (check : ∀ c, Ch c → Bool)
    (H : ProtocolSpec.InsertBound π (fun c x => check c x = true) draw ε draw' ε') :
    (V.ofInserted π check).rbrSoundness impl inputLanguage outputLanguage draw' ε' := by
  have heq : (fun stmt (tr : Transcript (p.insertMessages S Ch)) =>
      (V.ofInserted π check).validAcceptance impl stmt tr outputLanguage) =
      fun stmt tr => Transcript.Gates (fun c x => check c x = true) tr ∧
        V.validAcceptance impl stmt (Transcript.original π tr) outputLanguage := by
    funext stmt tr
    exact propext (V.validAcceptance_ofInserted π check impl stmt tr outputLanguage)
  change Interactive.rbrSoundness plainRoles _ inputLanguage _ draw' ε'
  rw [heq]
  exact rbrSoundness_insertMessages h π _ H

namespace KnowledgeStateFunction

variable {ι σ : Type} {ambient : OracleSpec ι} {StmtIn StmtOut : Type} {WitIn : StmtIn → Type}
  {W : StmtIn → Transcript p → Type} {V : Verifier ambient p StmtIn StmtOut}
  {impl : QueryImpl ambient (StateT σ ProbComp)} {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {relOut : (stmt : StmtIn) → (tr : Transcript p) → StmtOut → W stmt tr → Prop}

/-- **The knowledge state function of the verifier after inserting prover messages.** From a
knowledge state function `F` of the verifier `V` and its local bounds `hF`, the knowledge state
function of `V.ofInserted π check`, from `relIn` to `relOut` on the original transcript. It is
`KnowledgeStateFunction.insertMessages` with the gates `check c x = true`, and its valid outputs
are the valid acceptances of `V.ofInserted π check` (`Verifier.validAcceptance_ofInserted`). -/
def ofInserted
    (F : KnowledgeStateFunction plainRoles p StmtIn W WitIn relIn
      fun stmt tr w => V.validAcceptance impl stmt tr {stmtOut | relOut stmt tr stmtOut w})
    (hF : F.LocallyBoundedOfNodes draw ε) (π : ∀ c, Ch c → challengeSpec plainRoles p c)
    (check : ∀ c, Ch c → Bool)
    (H : ProtocolSpec.InsertBound π (fun c x => check c x = true) draw ε draw' ε') :
    KnowledgeStateFunction plainRoles (p.insertMessages S Ch) StmtIn
      (fun stmt tr => W stmt (Transcript.original π tr)) WitIn relIn
      fun stmt tr w => (V.ofInserted π check).validAcceptance impl stmt tr
        {stmtOut | relOut stmt (Transcript.original π tr) stmtOut w} :=
  RBRKnowledgeCert.toKnowledgeStateFunction relIn _ fun stmt =>
    F.insertMessagesCert hF π _ H stmt fun tr _ h =>
      (V.validAcceptance_ofInserted π check impl stmt tr _).mp h

/-- `F.ofInserted hF π check H` draws a bad challenge at each challenge node `c` of the new
protocol with probability at most `ε' c`. -/
theorem locallyBoundedOfNodes_ofInserted
    (F : KnowledgeStateFunction plainRoles p StmtIn W WitIn relIn
      fun stmt tr w => V.validAcceptance impl stmt tr {stmtOut | relOut stmt tr stmtOut w})
    (hF : F.LocallyBoundedOfNodes draw ε) (π : ∀ c, Ch c → challengeSpec plainRoles p c)
    (check : ∀ c, Ch c → Bool)
    (H : ProtocolSpec.InsertBound π (fun c x => check c x = true) draw ε draw' ε') :
    (F.ofInserted hF π check H).LocallyBoundedOfNodes draw' ε' :=
  RBRKnowledgeCert.locallyBoundedOfNodes_toKnowledgeStateFunction relIn _ _

/-- **The extractor of the verifier after inserting prover messages.** Backward extraction with
`F.ofInserted hF π check H` along a transcript `tr` of the new protocol is backward extraction
with `F` along `Transcript.original π tr`, from the same output witness. -/
@[simp]
theorem extractAlong_ofInserted
    (F : KnowledgeStateFunction plainRoles p StmtIn W WitIn relIn
      fun stmt tr w => V.validAcceptance impl stmt tr {stmtOut | relOut stmt tr stmtOut w})
    (hF : F.LocallyBoundedOfNodes draw ε) (π : ∀ c, Ch c → challengeSpec plainRoles p c)
    (check : ∀ c, Ch c → Bool)
    (H : ProtocolSpec.InsertBound π (fun c x => check c x = true) draw ε draw' ε')
    (stmt : StmtIn) (tr : Transcript (p.insertMessages S Ch))
    (w : W stmt (Transcript.original π tr)) :
    (F.ofInserted hF π check H).extractAlong stmt tr w =
      F.extractAlong stmt (Transcript.original π tr) w := by
  rw [ofInserted, RBRKnowledgeCert.extractAlong_toKnowledgeStateFunction]
  exact F.extractAlong_insertMessagesCert hF π _ H stmt _ tr w

end KnowledgeStateFunction

/-- **Round-by-round knowledge soundness of the verifier after inserting prover messages.** If
`V` is round-by-round knowledge sound from `relIn` to `relOut`, then `V.ofInserted π check` is
round-by-round knowledge sound from `relIn` to `relOut` read on the original transcript. The output
witnesses at `tr` are those of `V` at `Transcript.original π tr`, and the draws and errors satisfy
`ProtocolSpec.InsertBound`. The knowledge state function is `KnowledgeStateFunction.ofInserted`,
whose extractor is that of `V` on the original transcript
(`KnowledgeStateFunction.extractAlong_ofInserted`). -/
theorem Verifier.rbrKnowledgeSoundnessOfNodes_ofInserted {ι σ : Type} [Nonempty σ]
    {ambient : OracleSpec ι} {StmtIn StmtOut : Type} {WitIn : StmtIn → Type}
    {W : StmtIn → Transcript p → Type} {V : Verifier ambient p StmtIn StmtOut}
    {impl : QueryImpl ambient (StateT σ ProbComp)} {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {relOut : (stmt : StmtIn) → (tr : Transcript p) → StmtOut → W stmt tr → Prop}
    (h : V.rbrKnowledgeSoundnessOfNodes impl relIn relOut draw ε)
    (π : ∀ c, Ch c → challengeSpec plainRoles p c) (check : ∀ c, Ch c → Bool)
    (H : ProtocolSpec.InsertBound π (fun c x => check c x = true) draw ε draw' ε') :
    (V.ofInserted π check).rbrKnowledgeSoundnessOfNodes impl
      (W := fun stmt tr => W stmt (Transcript.original π tr)) relIn
      (fun stmt tr stmtOut w => relOut stmt (Transcript.original π tr) stmtOut w) draw' ε' := by
  obtain ⟨F, hF⟩ := h
  exact ⟨F.ofInserted hF π check H, F.locallyBoundedOfNodes_ofInserted hF π check H⟩

/-! ### Uniform draws -/

/-- A uniform draw read through a cast of its type is a uniform draw of the target type. The two
samplers may be any instances. This is `SampleableType.prEvent_map_cast_uniformSample` with the
cast inside the event. -/
theorem prEvent_uniformSample_cast {α β : Type} [SampleableType α] [SampleableType β]
    (h : α = β) (E : β → Prop) :
    Pr{let x ← $ᵗ α}[E (cast h x)] = Pr{let y ← $ᵗ β}[E y] := by
  simpa only [prEvent_map] using SampleableType.prEvent_map_cast_uniformSample h E

/-- **`InsertBound` for uniform draws.** Let both protocols draw every challenge uniformly. If, at
each challenge node `c` of `p`, every event `E` with probability at most `ε c` gives the event
"the gate passes and `π` lies in `E`" probability at most `ε' c` for a uniform `x : Ch c`, then
`ProtocolSpec.InsertBound` holds with the error `ε' c.original` at each node `c` of the new
protocol. The samplers of the new protocol may be any instances. -/
theorem ProtocolSpec.InsertBound.of_uniform
    [∀ c, SampleableType (challengeSpec plainRoles p c)] [∀ c, SampleableType (Ch c)]
    [∀ c, SampleableType (challengeSpec plainRoles (p.insertMessages S Ch) c)]
    {π : ∀ c, Ch c → challengeSpec plainRoles p c} {gate : ∀ c, Ch c → Prop}
    {ε' : ChallengeNode plainRoles p → ℝ≥0∞}
    (h : ∀ c (E : challengeSpec plainRoles p c → Prop),
      Pr{let y ← $ᵗ (challengeSpec plainRoles p c)}[E y] ≤ ε c →
        Pr{let x ← $ᵗ (Ch c)}[gate c x ∧ E (π c x)] ≤ ε' c) :
    ProtocolSpec.InsertBound π gate (challengeQueryImpl plainRoles p) ε
      (challengeQueryImpl plainRoles (p.insertMessages S Ch)) fun c => ε' c.original := by
  intro c E hE
  exact (prEvent_uniformSample_cast (challengeSpec_insertMessages c)
    (fun x => gate c.original x ∧ E (π c.original x))).le.trans (h c.original E hE)

end Transfer

end Interactive
