/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Basic
public import ArkLib.Interactive.Security.RoundByRound.KnowledgeBadEvents

/-!
# Round-by-round knowledge soundness of a script from bad events

This module states `OracleVerifier.rbrKnowledgeSoundnessUsing_of_badEvents` for the oracle
verifier of a `Choreo` script, with the acceptance condition read off the script's `eval`. It is
the knowledge counterpart of `Choreo.oracleVerifier_rbrSoundnessUsing_of_badEvents`
(`ArkLib/Interactive/Security/Implications/BadEvents.lean`).

The witness is carried back unchanged through every move of the script, and the leaf map computes
it at the end of the transcript from the input, the transcript and the output witness. The
composition theorems of `ArkLib/Interactive/Choreo/Knowledge.lean` take the theorem's conclusion
as it is: its output relation has the form `fun _ _ => relOut`.

## Main definitions

* `Choreo.badEventsKnowledgeStateFunction`: the bad-event knowledge state function of the oracle
  verifier of a script, `KnowledgeStateFunction.ofBadEvents` with acceptance read off `eval`.

## Main statements

* `Choreo.badEventsKnowledgeStateFunction_extractAlong`: its extractor along a transcript is the
  leaf map applied to the output witness.
* `Choreo.boundedAt_badEventsKnowledgeStateFunction`,
  `Choreo.locallyBounded_badEventsKnowledgeStateFunction`: it is bounded at every input whose bad
  events are bounded, and locally bounded by the errors of bounded bad events.
* `Choreo.oracleVerifier_rbrKnowledgeSoundnessUsing_of_badEvents`: bounded bad events, and a leaf
  map whose witness satisfies the input relation unless a bad event occurs on an accepted
  transcript, give round-by-round knowledge soundness of `Choreo.oracleVerifier s`.

## Implementation notes

The theorem is proved from the named state function and its local bound, through
`OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded`. The named state function
has witness type `Wit` at every prefix, which lets `Choreo/MeasuredKnowledge.lean` give it stage
programs (`Choreo.badEventsMeasuredStages`): free root and step programs and a given leaf
program.

## References

* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/

@[expose] public section

namespace Interactive

open Interaction
open PFunctor FreeM OracleComp
open scoped ENNReal

namespace Choreo

section badEvents

variable {In Out : OracleBundle} {StmtIn P Q StmtOut Wit WitOut : Type} {p : OracleProtocolSpec}

/-- **The bad-event knowledge state function of a script.** This is
`KnowledgeStateFunction.ofBadEvents` for `Choreo.oracleVerifier s`: the witness type is `Wit` at
every move, a state is true if the witness satisfies `relIn` or a bad event has occurred, the steps
carry the witness back unchanged, and the leaf map is `leaf`. The side condition `hterminal` reads
acceptance off the script's `eval` (`Choreo.oracleVerifier_validAcceptance_iff`). -/
def badEventsKnowledgeStateFunction
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (relIn : StmtIn × In.Data → Wit → Prop)
    (relOut : OracleVerifier.Output StmtOut Out → WitOut → Prop)
    (bad : StmtIn × In.Data → BadEventTree oracleRoles p)
    (leaf : StmtIn × In.Data → OracleTranscript p → WitOut → Wit)
    (hterminal : ∀ x tr w,
      (∀ chk ∈ ((s x.1).eval x.2 tr).1, chk.holds = true) →
      relOut (((s x.1).eval x.2 tr).2.1, ((s x.1).eval x.2 tr).2.2) w →
      relIn x (leaf x tr w) ∨ (bad x).Occurs tr) :
    (oracleVerifier s).KnowledgeStateFunction relIn (fun _ _ => relOut) :=
  KnowledgeStateFunction.ofBadEvents relIn _ bad leaf fun x tr w hacc =>
    have hiff := oracleVerifier_validAcceptance_iff s x.1 x.2 tr {out | relOut out w}
    hterminal x tr w (hiff.1 hacc).1 (hiff.1 hacc).2

/-- **The extractor of the bad-event state function is the leaf map.** Along every transcript `tr`,
the state function `badEventsKnowledgeStateFunction` extracts from the output witness `w` the
input witness `leaf x tr w`: every step map is the identity and the root map is `some`. -/
theorem badEventsKnowledgeStateFunction_extractAlong
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (relIn : StmtIn × In.Data → Wit → Prop)
    (relOut : OracleVerifier.Output StmtOut Out → WitOut → Prop)
    (bad : StmtIn × In.Data → BadEventTree oracleRoles p)
    (leaf : StmtIn × In.Data → OracleTranscript p → WitOut → Wit)
    (hterminal : ∀ x tr w,
      (∀ chk ∈ ((s x.1).eval x.2 tr).1, chk.holds = true) →
      relOut (((s x.1).eval x.2 tr).2.1, ((s x.1).eval x.2 tr).2.2) w →
      relIn x (leaf x tr w) ∨ (bad x).Occurs tr)
    (x : StmtIn × In.Data) (tr : OracleTranscript p) (w : WitOut) :
    (badEventsKnowledgeStateFunction s relIn relOut bad leaf hterminal).extractAlong x tr w =
      some (leaf x tr w) := by
  let K := badEventsKnowledgeStateFunction s relIn relOut bad leaf hterminal
  have aux (t : OracleProtocolSpec) (path : Cursor.Spine p t)
      (hist : PartialTranscriptAt oracleRoles path) (rest : OracleTranscript t) :
      K.extractFrom x path hist rest w =
        leaf x (PartialTranscriptAt.completeWith oracleRoles path hist rest) w := by
    induction t with
    | pure => rfl
    | liftBind a next ih =>
      obtain ⟨y, rest⟩ := rest
      exact ih _ _ (PartialTranscriptAt.snoc oracleRoles path hist y) rest
  have h := aux p (.root p) ⟨⟩ tr
  rw [PartialTranscriptAt.completeWith_root] at h
  exact congrArg some h

/-- **The bad-event state function of a script is bounded at an input** whose bad events are
bounded by `ε` (`KnowledgeStateFunction.boundedAt_ofBadEvents`). -/
theorem boundedAt_badEventsKnowledgeStateFunction
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (relIn : StmtIn × In.Data → Wit → Prop)
    (relOut : OracleVerifier.Output StmtOut Out → WitOut → Prop)
    {draw : QueryImpl (challengeSpec oracleRoles p) ProbComp}
    {ε : ChallengeNode oracleRoles p → ℝ≥0∞}
    (bad : StmtIn × In.Data → BadEventTree oracleRoles p)
    (leaf : StmtIn × In.Data → OracleTranscript p → WitOut → Wit)
    (hterminal : ∀ x tr w,
      (∀ chk ∈ ((s x.1).eval x.2 tr).1, chk.holds = true) →
      relOut (((s x.1).eval x.2 tr).2.1, ((s x.1).eval x.2 tr).2.2) w →
      relIn x (leaf x tr w) ∨ (bad x).Occurs tr)
    (x : StmtIn × In.Data) (hbound : (bad x).Bounded draw ε) :
    KnowledgeStateFunction.BoundedAt
      (badEventsKnowledgeStateFunction s relIn relOut bad leaf hterminal) draw ε x :=
  KnowledgeStateFunction.boundedAt_ofBadEvents relIn _ bad leaf _ x hbound

/-- **The bad-event state function of a script is locally bounded** by the errors `ε` of bounded
bad events (`KnowledgeStateFunction.locallyBounded_ofBadEvents`). -/
theorem locallyBounded_badEventsKnowledgeStateFunction
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (relIn : StmtIn × In.Data → Wit → Prop)
    (relOut : OracleVerifier.Output StmtOut Out → WitOut → Prop)
    {draw : QueryImpl (challengeSpec oracleRoles p) ProbComp}
    {ε : ChallengeNode oracleRoles p → ℝ≥0∞}
    (bad : StmtIn × In.Data → BadEventTree oracleRoles p)
    (leaf : StmtIn × In.Data → OracleTranscript p → WitOut → Wit)
    (hbound : ∀ x, (bad x).Bounded draw ε)
    (hterminal : ∀ x tr w,
      (∀ chk ∈ ((s x.1).eval x.2 tr).1, chk.holds = true) →
      relOut (((s x.1).eval x.2 tr).2.1, ((s x.1).eval x.2 tr).2.2) w →
      relIn x (leaf x tr w) ∨ (bad x).Occurs tr) :
    KnowledgeStateFunction.LocallyBounded
      (badEventsKnowledgeStateFunction s relIn relOut bad leaf hterminal) draw ε :=
  KnowledgeStateFunction.locallyBounded_ofBadEvents relIn _ bad leaf hbound _

/-- **Bad events give round-by-round knowledge soundness of the oracle verifier of a script.** Let
the witness type be `Wit` at every move, and let the bad events `bad x` be bounded by `ε` for every
input `x` (statement and input oracle data). Suppose that on every transcript `tr` on which every
check of the script holds and whose output satisfies `relOut` with an output witness `w`, the
witness `leaf x tr w` satisfies `relIn`, or a bad event occurs on `tr`. Then
`Choreo.oracleVerifier s` is round-by-round knowledge sound from `relIn` to `relOut` with errors
`ε`. The extractor carries the witness back unchanged and applies `leaf` at the end. -/
theorem oracleVerifier_rbrKnowledgeSoundnessUsing_of_badEvents
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (relIn : StmtIn × In.Data → Wit → Prop)
    (relOut : OracleVerifier.Output StmtOut Out → WitOut → Prop)
    (draw : QueryImpl (challengeSpec oracleRoles p) ProbComp)
    (ε : ChallengeNode oracleRoles p → ℝ≥0∞)
    (bad : StmtIn × In.Data → BadEventTree oracleRoles p)
    (leaf : StmtIn × In.Data → OracleTranscript p → WitOut → Wit)
    (hbound : ∀ x, (bad x).Bounded draw ε)
    (hterminal : ∀ x tr w,
      (∀ chk ∈ ((s x.1).eval x.2 tr).1, chk.holds = true) →
      relOut (((s x.1).eval x.2 tr).2.1, ((s x.1).eval x.2 tr).2.2) w →
      relIn x (leaf x tr w) ∨ (bad x).Occurs tr) :
    (oracleVerifier s).rbrKnowledgeSoundnessUsing relIn (fun _ _ => relOut) draw ε :=
  (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mpr
    ⟨badEventsKnowledgeStateFunction s relIn relOut bad leaf hterminal,
      locallyBounded_badEventsKnowledgeStateFunction s relIn relOut bad leaf hbound
        hterminal⟩

end badEvents

end Choreo

end Interactive
