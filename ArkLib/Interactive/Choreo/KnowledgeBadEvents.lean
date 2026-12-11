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

This module states `OracleVerifier.rbrKnowledgeSoundnessOfNodes_of_badEvents` for the oracle
verifier of a `Choreo` script, with the acceptance condition read off the script's `eval`. It is
the knowledge counterpart of `Choreo.oracleVerifier_rbrSoundness_of_badEvents`
(`ArkLib/Interactive/Security/Implications/BadEvents.lean`).

The witness is carried back unchanged through every move of the script, and the leaf map computes
it at the end of the transcript from the input, the transcript and the output witness. The
composition theorems of `ArkLib/Interactive/Choreo/Knowledge.lean` take the theorem's conclusion
as it is: its output relation has the form `fun _ _ => relOut`.

## Main statements

* `Choreo.oracleVerifier_rbrKnowledgeSoundness_of_badEvents`: bounded bad events, and a leaf map
  whose witness satisfies the input relation unless a bad event occurs on an accepted transcript,
  give round-by-round knowledge soundness of `Choreo.oracleVerifier s`.
-/

@[expose] public section

namespace Interactive

open Interaction
open PFunctor FreeM OracleComp
open scoped ENNReal

namespace Choreo

/-- **Bad events give round-by-round knowledge soundness of the oracle verifier of a script.** Let
the witness type be `Wit` at every move, and let the bad events `bad x` be bounded by `ε` for every
input `x` (statement and input oracle data). Suppose that on every transcript `tr` on which every
check of the script holds and whose output satisfies `relOut` with an output witness `w`, the
witness `leaf x tr w` satisfies `relIn`, or a bad event occurs on `tr`. Then
`Choreo.oracleVerifier s` is round-by-round knowledge sound from `relIn` to `relOut` with errors
`ε`. The extractor carries the witness back unchanged and applies `leaf` at the end. -/
theorem oracleVerifier_rbrKnowledgeSoundness_of_badEvents {In Out : OracleBundle}
    {StmtIn P Q StmtOut Wit WitOut : Type} {p : OracleProtocol}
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
    (oracleVerifier s).rbrKnowledgeSoundnessOfNodes relIn (fun _ _ => relOut) draw ε :=
  OracleVerifier.rbrKnowledgeSoundnessOfNodes_of_badEvents _ relIn _ draw ε bad leaf hbound
    fun x tr w hacc =>
      have hiff := oracleVerifier_validAcceptance_iff s x.1 x.2 tr {out | relOut out w}
      hterminal x tr w (hiff.1 hacc).1 (hiff.1 hacc).2

end Choreo

end Interactive
