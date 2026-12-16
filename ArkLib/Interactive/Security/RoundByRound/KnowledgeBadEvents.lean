/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.BadEvents
public import ArkLib.Interactive.Security.RoundByRound.Extraction
public import ArkLib.Interactive.Security.RoundByRound.KnowledgeTree

/-!
# Round-by-round knowledge soundness from bad events

`RoundByRound/BadEvents.lean` proves round-by-round soundness from one bad event at each challenge.
This module proves round-by-round knowledge soundness from the same data, a `BadEventTree`, for
protocols whose witness is carried back unchanged through every move and is computed only at the
end of the transcript.

The witness type is one fixed type `Wit` at every node. Every step map is the identity. The leaf
map `leaf stmt tr w` turns an output witness `w` into a witness of type `Wit`, and it may read the
input statement and the whole transcript. The knowledge state of a witness `w` at a partial
transcript is "the input relation holds at `w`, or a bad event has happened so far". A challenge
then makes a bad step only if its own bad event happens, and the bound of the bad-event tree
bounds it. The obligation at the end is that a valid output witness `w` gives either the input
relation at `leaf stmt tr w` or a bad event on `tr`.

FRI is the example. Its fold rounds keep the prover's polynomial as the witness, and the query
round computes a polynomial from the committed words at the end of the transcript
(`Fri.fri_rbrKnowledgeSoundness`).

## Main definitions

* `BadEventTree.OccursAt`, `BadEventTree.BadAt`: a bad event has occurred on a partial
  transcript, and the bad event at the node a cursor reaches.
* `KnowledgeStateFunction.ofBadEvents`: the knowledge state function of bad events, with witness
  type `Wit` everywhere, root map `some`, identity step maps and the leaf map `leaf`.
* `RBRKnowledgeTree.ofBadEvents`: the same construction as a round-by-round knowledge soundness
  tree, with a local bound at each challenge node.

## Main statements

* `KnowledgeStateFunction.boundedAt_ofBadEvents`,
  `KnowledgeStateFunction.locallyBounded_ofBadEvents`: the bad-event state function is bounded
  at every statement whose bad events are bounded, and locally bounded by the errors of bounded
  bad events.
* `KnowledgeStateFunction.extractAlong_ofBadEvents`: backward extraction returns the result of
  the leaf map at the completed transcript.
* `rbrKnowledgeSoundnessUsing_of_badEvents`: bounded bad events and a leaf map give
  `Interactive.rbrKnowledgeSoundnessUsing`, with the state function `ofBadEvents`.
* `Verifier.rbrKnowledgeSoundnessUsing_of_badEvents`,
  `OracleVerifier.rbrKnowledgeSoundnessUsing_of_badEvents`: the same for a plain verifier and
  an oracle verifier.

## Implementation notes

* **The bound after a bad challenge.** `BadEventTree.Bounded` gives the bound of a subtree only
  after a challenge that is not bad. After a bad challenge the state of every witness is true, and
  no later challenge can make a bad step. `RBRKnowledgeTree.ofBadEvents` therefore asks for the
  bound only while some witness has a false state, and
  `KnowledgeStateFunction.locallyBounded_ofBadEvents` only at prefixes on which no bad
  event has occurred.
* **Two forms.** `KnowledgeStateFunction.ofBadEvents` names the state function with explicit
  maps, and the theorems of this file use it. Its witness type is `Wit` at every prefix by
  definition, which lets `Composition/MeasuredStages.lean` give it measured stage programs.
  `RBRKnowledgeTree.ofBadEvents` builds the same state function as a tree. Its witness types are
  `Wit` only after unfolding the tree along a history.
* **Comparison with `KnowledgeOfSoundness.lean`.** There the witness is `Unit` and the state is
  "the input is in the language, or the soundness state holds". Here the witness is data, and the
  leaf map has to produce a witness for the input relation from a valid output.

## References

* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/

@[expose] public section

namespace Interactive

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

universe uA

namespace RBRKnowledgeTree

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}

/-- **The round-by-round knowledge soundness tree of bad events.** Every witness type is `Wit` and
every step map is the identity. The state of a witness `w` at a node is "`good w` holds, or a bad
event has happened on the way to the node": a challenge `ch` with bad event `bad` takes the
predicate `good` to `fun w => good w ∨ bad ch`, and a prover move keeps it. The leaf map is
`leaf`. The bad events must be bounded by `ε` whenever some witness has a false root state, and a
valid output witness `w` at a transcript `tr` must give `good (leaf tr w)` or a bad event on
`tr`. -/
def ofBadEvents : {p : FreeM P Unit} → {Wit : Type} → {good : Wit → Prop} →
    {W : Generic.Transcript roles p → Type} →
    {validOut : (tr : Generic.Transcript roles p) → W tr → Prop} →
    {draw : QueryImpl (challengeSpec roles p) ProbComp} →
    {ε : ChallengeNode roles p → ℝ≥0∞} →
    (E : BadEventTree roles p) →
    (leaf : (tr : Generic.Transcript roles p) → W tr → Wit) →
    ((∃ w, ¬ good w) → E.Bounded draw ε) →
    (∀ tr w, validOut tr w → good (leaf tr w) ∨ E.Occurs tr) →
    RBRKnowledgeTree roles p Wit good W validOut draw ε
  | _, _, _, _, _, _, _, .done, leaf, _, hval =>
      .done (leaf ⟨⟩) fun w hw => (hval ⟨⟩ w hw).resolve_right id
  | _, Wit, good, _, _, _, _, .proverMove hsender k, leaf, hbound, hval =>
      .proverMove hsender (fun _ => Wit) (fun _ => good) (fun _ w => w) (fun _ _ h => h) fun x =>
        ofBadEvents (k x) (fun tr => leaf ⟨x, tr⟩) (fun h => hbound h x)
          fun tr w hw => hval ⟨x, tr⟩ w hw
  | .liftBind a next, Wit, good, _, _, draw, _, .challenge hrec bad k, leaf, hbound, hval =>
      .challenge hrec (fun _ => Wit) (fun ch w => good w ∨ bad ch) (fun _ w => w)
        (by
          by_cases hsome : ∃ w, ¬ good w
          · refine le_trans (prEvent_mono _ _ _ fun ch hch => ?_) (hbound hsome).1
            obtain ⟨w, hnot, hw⟩ := hch
            exact hw.resolve_left hnot
          · simp only [not_exists, not_not] at hsome
            exact le_of_eq_of_le
              (prEvent_eq_zero_of_forall_not _ _ fun _ ⟨w, hnot, _⟩ => hnot (hsome w)) zero_le)
        fun ch =>
          ofBadEvents (k ch) (fun tr => leaf ⟨ch, tr⟩)
            (fun ⟨w, hw⟩ => (hbound ⟨w, fun h => hw (.inl h)⟩).2 ch fun hb => hw (.inr hb))
            fun tr w hw => (hval ⟨ch, tr⟩ w hw).elim (fun h => .inl (.inl h))
              fun hocc => hocc.elim (fun hb => .inl (.inr hb)) .inr

end RBRKnowledgeTree

/-! ### Bad events on partial transcripts -/

namespace BadEventTree

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}

/-- **A bad event has occurred on a partial transcript**: some challenge of `history` satisfies the
bad event of its node. At the root no event has occurred. -/
def OccursAt {p t : FreeM P Unit} (E : BadEventTree roles p) :
    (pathPrefix : Cursor.Spine p t) → PartialTranscriptAt roles pathPrefix → Prop
  | .root _, _ => False
  | .down b tail, history =>
      let ⟨⟨x, hx⟩, rest⟩ := history
      match E, b, hx, tail, rest with
      | .proverMove _ k, _, rfl, tail, rest => (k x).OccursAt tail rest
      | .challenge _ bad k, _, rfl, tail, rest => bad x ∨ (k x).OccursAt tail rest
termination_by structural pathPrefix => pathPrefix

/-- **The bad event at a cursor.** For the node that `pathPrefix` reaches after `history`, the
challenge `ch` is bad. At a prover move no move is bad. -/
def BadAt : {p : FreeM P Unit} → BadEventTree roles p → {a : P.A} →
    {next : P.B a → FreeM P Unit} →
    (pathPrefix : Cursor.Spine p (.liftBind a next)) → PartialTranscriptAt roles pathPrefix →
    Move roles a → Prop
  | _, .proverMove _ _, _, _, .root _, _, _ => False
  | _, .challenge _ bad _, _, _, .root _, _, ch => bad ch
  | _, E, _, _, .down b tail, history, ch =>
      match history with
      | ⟨⟨y, hy⟩, rest⟩ =>
          match E, b, hy, tail, rest with
          | .proverMove _ k, _, rfl, tail, rest => (k y).BadAt tail rest ch
          | .challenge _ _ k, _, rfl, tail, rest => (k y).BadAt tail rest ch

/-- After one more move, a bad event has occurred when one had occurred before or the move is bad
at its node. -/
theorem occursAt_snoc : {p : FreeM P Unit} → (E : BadEventTree roles p) → {a : P.A} →
    {next : P.B a → FreeM P Unit} → (pathPrefix : Cursor.Spine p (.liftBind a next)) →
    (history : PartialTranscriptAt roles pathPrefix) → (ch : Move roles a) →
    (E.OccursAt _ (PartialTranscriptAt.snoc roles pathPrefix history ch) ↔
      E.OccursAt pathPrefix history ∨ E.BadAt pathPrefix history ch)
  | _, .proverMove _ k, _, _, pathPrefix, history, ch => by
    cases pathPrefix with
    | root _ => exact ⟨fun h => absurd h id, fun h => h.elim id id⟩
    | down _ tail =>
      rcases history with ⟨⟨y, hy⟩, rest⟩
      cases hy
      exact occursAt_snoc (k y) tail rest ch
  | _, .challenge _ bad k, _, _, pathPrefix, history, ch => by
    cases pathPrefix with
    | root _ =>
      exact ⟨fun h => h.elim .inr (fun h => absurd h id),
        fun h => h.elim (fun h => absurd h id) .inl⟩
    | down _ tail =>
      rcases history with ⟨⟨y, hy⟩, rest⟩
      cases hy
      exact (or_congr Iff.rfl (occursAt_snoc (k y) tail rest ch)).trans or_assoc.symm

/-- At a completed prefix, a bad event has occurred exactly when one occurs on the transcript that
the prefix completes. -/
theorem occursAt_complete : {p : FreeM P Unit} → (E : BadEventTree roles p) →
    (pathPrefix : Cursor.Spine p (.pure ⟨⟩)) → (history : PartialTranscriptAt roles pathPrefix) →
    (E.OccursAt pathPrefix history ↔
      E.Occurs (PartialTranscriptAt.complete roles pathPrefix history))
  | _, .done, pathPrefix, _ => by
    cases pathPrefix
    exact Iff.rfl
  | _, .proverMove _ k, pathPrefix, history => by
    cases pathPrefix with
    | down _ tail =>
      rcases history with ⟨⟨y, hy⟩, rest⟩
      cases hy
      exact occursAt_complete (k y) tail rest
  | _, .challenge _ bad k, pathPrefix, history => by
    cases pathPrefix with
    | down _ tail =>
      rcases history with ⟨⟨y, hy⟩, rest⟩
      cases hy
      exact or_congr Iff.rfl (occursAt_complete (k y) tail rest)

/-- No prover move is bad. -/
theorem not_badAt_of_sender : {p : FreeM P Unit} → (E : BadEventTree roles p) → {a : P.A} →
    {next : P.B a → FreeM P Unit} → (pathPrefix : Cursor.Spine p (.liftBind a next)) →
    (history : PartialTranscriptAt roles pathPrefix) → owner roles a = .sender →
    (ch : Move roles a) → ¬ E.BadAt pathPrefix history ch
  | _, .proverMove _ k, _, _, pathPrefix, history, hs, ch => by
    cases pathPrefix with
    | root _ => exact id
    | down _ tail =>
      rcases history with ⟨⟨y, hy⟩, rest⟩
      cases hy
      exact not_badAt_of_sender (k y) tail rest hs ch
  | _, .challenge hrec _ k, _, _, pathPrefix, history, hs, ch => by
    cases pathPrefix with
    | root _ => exact absurd (hrec.symm.trans hs) nofun
    | down _ tail =>
      rcases history with ⟨⟨y, hy⟩, rest⟩
      cases hy
      exact not_badAt_of_sender (k y) tail rest hs ch

/-- **The bound at a cursor.** If the bad events are bounded and none has occurred on `history`,
the challenge drawn at the cursor is bad with probability at most the error of its node. -/
theorem prob_badAt_le : {p : FreeM P Unit} → (E : BadEventTree roles p) →
    {draw : QueryImpl (challengeSpec roles p) ProbComp} → {ε : ChallengeNode roles p → ℝ≥0∞} →
    E.Bounded draw ε → {a : P.A} → {next : P.B a → FreeM P Unit} →
    (pathPrefix : Cursor.Spine p (.liftBind a next)) → (h : owner roles a = .receiver) →
    (history : PartialTranscriptAt roles pathPrefix) → ¬ E.OccursAt pathPrefix history →
    Pr{let ch ← sampleAt roles draw pathPrefix h}[E.BadAt pathPrefix history ch] ≤
      ε (spineChallenge roles pathPrefix h)
  | _, .proverMove hsender k, _, _, hb, _, _, pathPrefix, h, history, hocc => by
    cases pathPrefix with
    | root _ => exact absurd (hsender.symm.trans h) nofun
    | down _ tail =>
      rcases history with ⟨⟨y, hy⟩, rest⟩
      cases hy
      exact prob_badAt_le (k y) (hb y) tail h rest hocc
  | .liftBind a next, .challenge hrec bad k, draw, _, hb, _, _, pathPrefix, h, history, hocc => by
    cases pathPrefix with
    | root _ =>
      have hsam : sampleAt roles draw (.root _) h = rootDraw roles a next draw hrec :=
        LawfulFunctor.id_map _
      rw [hsam]
      exact hb.1
    | down _ tail =>
      rcases history with ⟨⟨y, hy⟩, rest⟩
      cases hy
      exact prob_badAt_le (k y) (hb.2 y fun hx => hocc (.inl hx)) tail h rest
        fun ho => hocc (.inr ho)

end BadEventTree

/-! ### The knowledge state function of bad events -/

namespace KnowledgeStateFunction

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} {StmtIn Wit : Type}
  {protocol : FreeM P Unit} {W : StmtIn → Generic.Transcript roles protocol → Type}

/-- **The knowledge state function of bad events.** Every witness has the type `Wit`. The state
of a witness `w` at a partial transcript is "`relIn stmt w` holds, or a bad event of `bad stmt`
has occurred so far". The root map is `some`, every step map is the identity, and the leaf map at
a completed prefix is `leaf stmt tr` for the transcript `tr` that the prefix completes. The
obligation `hterminal` says that a valid output witness `w` at `tr` gives the input relation at
`leaf stmt tr w` or a bad event on `tr`. -/
def ofBadEvents (relIn : StmtIn → Wit → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    (bad : StmtIn → BadEventTree roles protocol)
    (leaf : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Wit)
    (hterminal : ∀ stmt tr w, validOutput stmt tr w →
      relIn stmt (leaf stmt tr w) ∨ (bad stmt).Occurs tr) :
    KnowledgeStateFunction roles protocol StmtIn W (fun _ => Wit) relIn validOutput where
  Witness _ _ _ _ := Wit
  toFun stmt _ pathPrefix history w := relIn stmt w ∨ (bad stmt).OccursAt pathPrefix history
  extractRoot _ := some
  extractStep _ _ _ _ _ _ w := w
  extractLeaf stmt pathPrefix history w :=
    leaf stmt (PartialTranscriptAt.complete roles pathPrefix history) w
  emptyTranscript _ w h := ⟨w, rfl, h.resolve_right id⟩
  proverMove pathPrefix history stmt hsender x _ h := h.imp_right fun hocc =>
    ((bad stmt).occursAt_snoc pathPrefix history x |>.mp hocc).resolve_right
      ((bad stmt).not_badAt_of_sender pathPrefix history hsender x)
  fullTranscript pathPrefix history stmt w h := (hterminal stmt _ w h).imp_right
    ((bad stmt).occursAt_complete pathPrefix history).mpr

/-- **The bad-event state function is bounded at a statement** whose bad events are bounded by
`ε`. At a challenge, a witness can become true only if the challenge is bad at its node and no bad
event had occurred before, and `BadEventTree.prob_badAt_le` bounds that event. -/
theorem boundedAt_ofBadEvents (relIn : StmtIn → Wit → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    {draw : QueryImpl (challengeSpec roles protocol) ProbComp}
    {ε : ChallengeNode roles protocol → ℝ≥0∞}
    (bad : StmtIn → BadEventTree roles protocol)
    (leaf : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Wit)
    (hterminal : ∀ stmt tr w, validOutput stmt tr w →
      relIn stmt (leaf stmt tr w) ∨ (bad stmt).Occurs tr)
    (stmt : StmtIn) (hbound : (bad stmt).Bounded draw ε) :
    (ofBadEvents relIn validOutput bad leaf hterminal).BoundedAt draw ε stmt := by
  intro a next pathPrefix h history
  by_cases hocc : (bad stmt).OccursAt pathPrefix history
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun _ ⟨_, hnot, _⟩ =>
      hnot (.inr hocc)) zero_le
  · refine le_trans (prEvent_mono _ _ _ fun ch ⟨w, hnot, hw⟩ => ?_)
      ((bad stmt).prob_badAt_le hbound pathPrefix h history hocc)
    rcases hw with hrel | hsnoc
    · exact absurd (.inl hrel) hnot
    · exact (((bad stmt).occursAt_snoc pathPrefix history ch).mp hsnoc).resolve_left hocc

/-- **The bad-event state function is locally bounded** by the errors `ε` of bounded bad events
(`boundedAt_ofBadEvents` at every statement). -/
theorem locallyBounded_ofBadEvents (relIn : StmtIn → Wit → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    {draw : QueryImpl (challengeSpec roles protocol) ProbComp}
    {ε : ChallengeNode roles protocol → ℝ≥0∞}
    (bad : StmtIn → BadEventTree roles protocol)
    (leaf : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Wit)
    (hbound : ∀ stmt, (bad stmt).Bounded draw ε)
    (hterminal : ∀ stmt tr w, validOutput stmt tr w →
      relIn stmt (leaf stmt tr w) ∨ (bad stmt).Occurs tr) :
    (ofBadEvents relIn validOutput bad leaf hterminal).LocallyBounded draw ε := fun stmt =>
  boundedAt_ofBadEvents relIn validOutput bad leaf hterminal stmt (hbound stmt)

/-- **The bad-event state function extracts with its leaf map.** Along every transcript, the
backward extraction of `ofBadEvents relIn validOutput bad leaf hterminal` returns `some` of the
leaf map at the output witness. -/
theorem extractAlong_ofBadEvents (relIn : StmtIn → Wit → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    (bad : StmtIn → BadEventTree roles protocol)
    (leaf : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Wit)
    (hterminal : ∀ stmt tr w, validOutput stmt tr w →
      relIn stmt (leaf stmt tr w) ∨ (bad stmt).Occurs tr)
    (stmt : StmtIn) (tr : Generic.Transcript roles protocol) (w : W stmt tr) :
    (ofBadEvents relIn validOutput bad leaf hterminal).extractAlong stmt tr w =
      some (leaf stmt tr w) := by
  let K := ofBadEvents relIn validOutput bad leaf hterminal
  have aux (t : FreeM P Unit) (path : Cursor.Spine protocol t)
      (hist : PartialTranscriptAt roles path) (rest : Generic.Transcript roles t)
      (w : W stmt (PartialTranscriptAt.completeWith roles path hist rest)) :
      K.extractFrom stmt path hist rest w =
        leaf stmt (PartialTranscriptAt.completeWith roles path hist rest) w := by
    induction t with
    | pure => rfl
    | lift_bind a next ih =>
      obtain ⟨y, rest⟩ := rest
      exact ih _ _ (PartialTranscriptAt.snoc roles path hist y) rest w
  have key : ∀ (tr' : Generic.Transcript roles protocol) (_ : tr' = tr) (w' : W stmt tr'),
      HEq w' w → leaf stmt tr' w' = leaf stmt tr w := by
    rintro _ rfl w' hw
    rw [eq_of_heq hw]
  have e := PartialTranscriptAt.completeWith_root roles tr
  exact congrArg some
    ((aux protocol (.root protocol) ⟨⟩ tr (cast (congrArg (W stmt) e.symm) w)).trans
      (key _ e _ (cast_heq _ _)))

end KnowledgeStateFunction

/-! ### Round-by-round knowledge soundness from bad events -/

/-- **Bad events give round-by-round knowledge soundness.** Let every witness have the type
`Wit`. Suppose that, for every statement `stmt`, the bad events `bad stmt` are bounded by `ε`.
Suppose also that a valid output witness `w` at a transcript `tr` gives the input witness
`leaf stmt tr w`, for which `relIn` holds unless a bad event occurs on `tr`. Then the protocol is
round-by-round knowledge sound with errors `ε`. The extractor carries the witness back unchanged
through every move and applies `leaf` at the end of the transcript. -/
theorem rbrKnowledgeSoundnessUsing_of_badEvents {P : PFunctor.{uA, 0}}
    (roles : PFunctor.Lens P rolePoly0) {StmtIn Wit : Type} {protocol : FreeM P Unit}
    {W : StmtIn → Generic.Transcript roles protocol → Type}
    (relIn : StmtIn → Wit → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    (draw : QueryImpl (challengeSpec roles protocol) ProbComp)
    (ε : ChallengeNode roles protocol → ℝ≥0∞)
    (bad : StmtIn → BadEventTree roles protocol)
    (leaf : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Wit)
    (hbound : ∀ stmt, (bad stmt).Bounded draw ε)
    (hterminal : ∀ stmt tr w, validOutput stmt tr w →
      relIn stmt (leaf stmt tr w) ∨ (bad stmt).Occurs tr) :
    rbrKnowledgeSoundnessUsing roles protocol (WitIn := fun _ => Wit) relIn validOutput draw ε :=
  ⟨.ofBadEvents relIn validOutput bad leaf hterminal,
    KnowledgeStateFunction.locallyBounded_ofBadEvents relIn validOutput bad leaf hbound
      hterminal⟩

/-- **Bad events give round-by-round knowledge soundness of a plain verifier.** Under the
hypotheses of `rbrKnowledgeSoundnessUsing_of_badEvents`, with the valid output
`V.validAcceptance` for the output relation `relOut`, `V` is round-by-round knowledge sound with
errors `ε`. -/
theorem Verifier.rbrKnowledgeSoundnessUsing_of_badEvents {ι σ : Type} [Nonempty σ]
    {StmtIn Wit : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtOut : Type}
    {W : StmtIn → Transcript protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut) (impl : QueryImpl ambient (StateT σ ProbComp))
    (relIn : StmtIn → Wit → Prop)
    (relOut : (stmt : StmtIn) → (tr : Transcript protocol) → StmtOut → W stmt tr → Prop)
    (draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp)
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞)
    (bad : StmtIn → BadEventTree plainRoles protocol)
    (leaf : (stmt : StmtIn) → (tr : Transcript protocol) → W stmt tr → Wit)
    (hbound : ∀ stmt, (bad stmt).Bounded draw ε)
    (hterminal : ∀ stmt tr w,
      V.validAcceptance impl stmt tr {stmtOut | relOut stmt tr stmtOut w} →
      relIn stmt (leaf stmt tr w) ∨ (bad stmt).Occurs tr) :
    V.rbrKnowledgeSoundnessUsing impl (WitIn := fun _ => Wit) relIn relOut draw ε :=
  Interactive.rbrKnowledgeSoundnessUsing_of_badEvents plainRoles relIn _ draw ε bad leaf hbound
    hterminal

/-- **Bad events give round-by-round knowledge soundness of an oracle verifier.** Under the
hypotheses of `rbrKnowledgeSoundnessUsing_of_badEvents`, for inputs `x` (statement and input
oracle data) and with the valid output `V.validAcceptance` for the output relation `relOut`, `V`
is round-by-round knowledge sound with errors `ε`. -/
theorem OracleVerifier.rbrKnowledgeSoundnessUsing_of_badEvents {protocol : OracleProtocolSpec}
    {StmtIn StmtOut Wit : Type} {In Out : OracleBundle}
    {W : (StmtIn × In.Data) → OracleTranscript protocol → Type}
    (V : OracleVerifier protocol StmtIn StmtOut In Out)
    (relIn : StmtIn × In.Data → Wit → Prop)
    (relOut : (x : StmtIn × In.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output StmtOut Out → W x tr → Prop)
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞)
    (bad : StmtIn × In.Data → BadEventTree oracleRoles protocol)
    (leaf : (x : StmtIn × In.Data) → (tr : OracleTranscript protocol) → W x tr → Wit)
    (hbound : ∀ x, (bad x).Bounded draw ε)
    (hterminal : ∀ x tr w, V.validAcceptance x tr {stmtOut | relOut x tr stmtOut w} →
      relIn x (leaf x tr w) ∨ (bad x).Occurs tr) :
    V.rbrKnowledgeSoundnessUsing (WitIn := fun _ => Wit) relIn relOut draw ε :=
  (V.rbrKnowledgeSoundnessUsing_iff relIn relOut draw ε).mpr
    (Interactive.rbrKnowledgeSoundnessUsing_of_badEvents oracleRoles relIn _ draw ε bad leaf
      hbound hterminal)

end Interactive
