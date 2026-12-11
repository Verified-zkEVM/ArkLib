/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.BadEvents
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
(`Fri.Choreo.fri_rbrKnowledgeSoundness`).

## Main definitions

* `RBRKnowledgeTree.ofBadEvents`: the round-by-round knowledge soundness tree of a bounded
  bad-event tree, with identity step maps and a leaf map.

## Main statements

* `rbrKnowledgeSoundnessOfNodes_of_badEvents`: bounded bad events and a leaf map give
  `Interactive.rbrKnowledgeSoundnessOfNodes`.
* `Verifier.rbrKnowledgeSoundnessOfNodes_of_badEvents`,
  `OracleVerifier.rbrKnowledgeSoundnessOfNodes_of_badEvents`: the same for a plain verifier and
  an oracle verifier.

## Implementation notes

* **The bound after a bad challenge.** `BadEventTree.Bounded` gives the bound of a subtree only
  after a challenge that is not bad. After a bad challenge the state of every witness is true, and
  no later challenge can make a bad step. `ofBadEvents` therefore asks for the bound only while
  some witness has a false state.
* **Comparison with `KnowledgeOfSoundness.lean`.** There the witness is `Unit` and the state is
  "the input is in the language, or the soundness state holds". Here the witness is data, and the
  leaf map has to produce a witness for the input relation from a valid output.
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

/-! ### Round-by-round knowledge soundness from bad events -/

/-- **Bad events give round-by-round knowledge soundness.** Let every witness have the type
`Wit`. Suppose that, for every statement `stmt`, the bad events `bad stmt` are bounded by `ε`.
Suppose also that a valid output witness `w` at a transcript `tr` gives the input witness
`leaf stmt tr w`, for which `relIn` holds unless a bad event occurs on `tr`. Then the protocol is
round-by-round knowledge sound with errors `ε`. The extractor carries the witness back unchanged
through every move and applies `leaf` at the end of the transcript. -/
theorem rbrKnowledgeSoundnessOfNodes_of_badEvents {P : PFunctor.{uA, 0}}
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
    rbrKnowledgeSoundnessOfNodes roles protocol (WitIn := fun _ => Wit) relIn validOutput draw
      ε :=
  RBRKnowledgeCert.toRbrKnowledgeSoundnessOfNodes relIn validOutput draw ε fun stmt =>
    .ofTree (.ofBadEvents (bad stmt) (leaf stmt) (fun _ => hbound stmt) (hterminal stmt))

/-- **Bad events give round-by-round knowledge soundness of a plain verifier.** Under the
hypotheses of `rbrKnowledgeSoundnessOfNodes_of_badEvents`, with the valid output
`V.validAcceptance` for the output relation `relOut`, `V` is round-by-round knowledge sound with
errors `ε`. -/
theorem Verifier.rbrKnowledgeSoundnessOfNodes_of_badEvents {ι σ : Type} [Nonempty σ]
    {StmtIn Wit : Type} {ambient : OracleSpec ι} {protocol : Protocol} {StmtOut : Type}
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
    V.rbrKnowledgeSoundnessOfNodes impl (WitIn := fun _ => Wit) relIn relOut draw ε :=
  RBRKnowledgeCert.verifier_rbrKnowledgeSoundnessOfNodes V impl relIn relOut draw ε fun stmt =>
    .ofTree (.ofBadEvents (bad stmt) (leaf stmt) (fun _ => hbound stmt) (hterminal stmt))

/-- **Bad events give round-by-round knowledge soundness of an oracle verifier.** Under the
hypotheses of `rbrKnowledgeSoundnessOfNodes_of_badEvents`, for inputs `x` (statement and input
oracle data) and with the valid output `V.validAcceptance` for the output relation `relOut`, `V`
is round-by-round knowledge sound with errors `ε`. -/
theorem OracleVerifier.rbrKnowledgeSoundnessOfNodes_of_badEvents {protocol : OracleProtocol}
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
    V.rbrKnowledgeSoundnessOfNodes (WitIn := fun _ => Wit) relIn relOut draw ε :=
  RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessOfNodes V relIn relOut draw ε fun x =>
    .ofTree (.ofBadEvents (bad x) (leaf x) (fun _ => hbound x) (hterminal x))

end Interactive
