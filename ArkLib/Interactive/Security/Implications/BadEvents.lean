/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.BadEvents
public import ArkLib.Interactive.Security.Implications.RoundByRound
public import ArkLib.Interactive.Choreo.Basic

/-!
# Soundness from bad events, and bad events for `Choreo` scripts

`ArkLib.Interactive.Security.RoundByRound.BadEvents` proves round-by-round soundness from bounded
bad events (`BadEventTree`). This module derives ordinary soundness from the same hypotheses, and
states both results for the verifiers of `Choreo` scripts.

Ordinary soundness follows from round-by-round soundness by the union bound
(`Verifier.nonAdaptiveSoundness_of_rbrSoundnessUsing`,
`OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing`). The error is the supremum, over the
paths of the protocol spec, of the sum of the errors of the challenge nodes on the path. The
supremum need not be attained by any path. A challenge node records the public messages before it,
so two paths can meet the same sequence of challenges at different nodes with different errors. If
every path meets the same sequence of challenges and the errors give the `i`-th challenge the same
budget on every path, the error is the sum of these budgets.

For a script `s`, the acceptance of `Choreo.verifier s` and `Choreo.oracleVerifier s` is a statement
about `Choreo.eval`: every check of the script holds and the output lies in the output language
(`Choreo.verifier_validAcceptance_iff`, `Choreo.oracleVerifier_validAcceptance_iff`). The script
corollaries state the terminal obligation in this form: when every check holds and the output lies
in the output language, a bad event has occurred.

## Main statements

* `Verifier.nonAdaptiveSoundness_of_badEvents`, `OracleVerifier.nonAdaptiveSoundness_of_badEvents`:
  bounded bad events, one of which occurs on every accepted transcript, give soundness.
* `Choreo.verifier_rbrSoundnessUsing_of_badEvents`,
  `Choreo.oracleVerifier_rbrSoundnessUsing_of_badEvents`: round-by-round soundness of the verifier
  of a script.
* `Choreo.verifier_nonAdaptiveSoundness_of_badEvents`,
  `Choreo.oracleVerifier_nonAdaptiveSoundness_of_badEvents`: soundness of the verifier of a script.
-/
@[expose] public section

namespace Interactive

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

/-! ### Ordinary soundness -/

/-- **Bad events give soundness of a plain verifier.** Suppose that, for every statement outside
`inputLanguage`, the bad events `bad stmt` are bounded by `ε` and a bad event occurs on every
transcript that `V` accepts with an output in `outputLanguage`. Then `V` is sound against the world
`world` with challenges drawn by `draw`. The error is the supremum, over paths of the protocol spec,
of the sum of `ε` over the challenge nodes on the path. -/
theorem Verifier.nonAdaptiveSoundness_of_badEvents {ι : Type} {StmtIn : Type}
    {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} {StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient) [Nonempty world.State]
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp)
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞)
    (bad : StmtIn → BadEventTree plainRoles protocol)
    (hbound : ∀ stmt ∉ inputLanguage, (bad stmt).Bounded draw ε)
    (hterminal : ∀ stmt ∉ inputLanguage, ∀ tr,
      V.validAcceptance world.impl stmt tr outputLanguage → (bad stmt).Occurs tr) :
    V.nonAdaptiveSoundness (world.prod (.ofStateless draw)) inputLanguage outputLanguage
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) :=
  Verifier.nonAdaptiveSoundness_of_rbrSoundnessUsing
    (V.rbrSoundnessUsing_of_badEvents world.impl inputLanguage outputLanguage draw ε bad hbound
      hterminal)

/-- **Bad events give soundness of an oracle verifier.** Suppose that, for every input outside
`inputLanguage`, the bad events `bad x` are bounded by `ε` and a bad event occurs on every
transcript that `V` accepts with an output in `outputLanguage`. Then `V` is sound with challenges
drawn by `draw`. The error is the supremum, over paths of the protocol spec, of the sum of `ε` over
the challenge nodes on the path. -/
theorem OracleVerifier.nonAdaptiveSoundness_of_badEvents {protocol : OracleProtocolSpec}
    {StmtIn StmtOut : Type} {In Out : OracleBundle}
    (V : OracleVerifier protocol StmtIn StmtOut In Out)
    (inputLanguage : Set (StmtIn × In.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut Out))
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞)
    (bad : StmtIn × In.Data → BadEventTree oracleRoles protocol)
    (hbound : ∀ x ∉ inputLanguage, (bad x).Bounded draw ε)
    (hterminal : ∀ x ∉ inputLanguage, ∀ tr,
      V.validAcceptance x tr outputLanguage → (bad x).Occurs tr) :
    V.nonAdaptiveSoundness (.ofStateless draw) inputLanguage outputLanguage
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn oracleRoles protocol path, ε c) :=
  OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing
    (V.rbrSoundnessUsing_of_badEvents inputLanguage outputLanguage draw ε bad hbound hterminal)

/-! ### The verifiers of `Choreo` scripts -/

namespace Choreo

/-- **Bad events give round-by-round soundness of the verifier of a plain script.** Suppose that,
for every statement outside `inputLanguage`, the bad events `bad stmt` are bounded by `ε`, and that
a bad event occurs on every transcript on which every check of the script holds and the output lies
in `outputLanguage`. Then `Choreo.verifier s` is round-by-round sound with errors `ε`. -/
theorem verifier_rbrSoundnessUsing_of_badEvents {σ : Type} [Nonempty σ]
    {StmtIn P Q StmtOut : Type} {p : ProtocolSpec}
    (s : StmtIn → PlainChoreo P Q StmtOut p)
    (impl : QueryImpl ([]ₒ : OracleSpec PEmpty.{1}) (StateT σ ProbComp))
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (draw : QueryImpl (challengeSpec plainRoles p) ProbComp)
    (ε : ChallengeNode plainRoles p → ℝ≥0∞)
    (bad : StmtIn → BadEventTree plainRoles p)
    (hbound : ∀ stmt ∉ inputLanguage, (bad stmt).Bounded draw ε)
    (hterminal : ∀ stmt ∉ inputLanguage, ∀ tr,
      (∀ chk ∈ ((s stmt).eval () tr).1, chk.holds = true) →
      ((s stmt).eval () tr).2.1 ∈ outputLanguage → (bad stmt).Occurs tr) :
    (verifier s).rbrSoundnessUsing impl inputLanguage outputLanguage draw ε :=
  Verifier.rbrSoundnessUsing_of_badEvents _ impl inputLanguage outputLanguage draw ε bad hbound
    fun stmt hstmt tr hacc =>
      have hiff := verifier_validAcceptance_iff s impl stmt tr outputLanguage
      hterminal stmt hstmt tr (hiff.1 hacc).1 (hiff.1 hacc).2

/-- **Bad events give soundness of the verifier of a plain script.** Under the hypotheses of
`Choreo.verifier_rbrSoundnessUsing_of_badEvents`, `Choreo.verifier s` is sound against the world
`world` with challenges drawn by `draw`. The error is the supremum, over paths of the protocol spec,
of the sum of `ε` over the challenge nodes on the path. -/
theorem verifier_nonAdaptiveSoundness_of_badEvents {StmtIn P Q StmtOut : Type} {p : ProtocolSpec}
    (s : StmtIn → PlainChoreo P Q StmtOut p)
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (draw : QueryImpl (challengeSpec plainRoles p) ProbComp)
    (ε : ChallengeNode plainRoles p → ℝ≥0∞)
    (bad : StmtIn → BadEventTree plainRoles p)
    (hbound : ∀ stmt ∉ inputLanguage, (bad stmt).Bounded draw ε)
    (hterminal : ∀ stmt ∉ inputLanguage, ∀ tr,
      (∀ chk ∈ ((s stmt).eval () tr).1, chk.holds = true) →
      ((s stmt).eval () tr).2.1 ∈ outputLanguage → (bad stmt).Occurs tr) :
    (verifier s).nonAdaptiveSoundness (world.prod (.ofStateless draw)) inputLanguage outputLanguage
      (⨆ path : Path p, ∑ c ∈ challengeNodesOn plainRoles p path, ε c) :=
  Verifier.nonAdaptiveSoundness_of_rbrSoundnessUsing
    (verifier_rbrSoundnessUsing_of_badEvents s world.impl inputLanguage outputLanguage draw ε bad
      hbound hterminal)

/-- **Bad events give round-by-round soundness of the oracle verifier of a script.** Suppose that,
for every input `x` (statement and input oracle data) outside `inputLanguage`, the bad events
`bad x` are bounded by `ε`, and that a bad event occurs on every transcript on which every check of
the script holds and the output statement and output oracle data lie in `outputLanguage`. Then
`Choreo.oracleVerifier s` is round-by-round sound with errors `ε`. -/
theorem oracleVerifier_rbrSoundnessUsing_of_badEvents {In Out : OracleBundle}
    {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (inputLanguage : Set (StmtIn × In.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut Out))
    (draw : QueryImpl (challengeSpec oracleRoles p) ProbComp)
    (ε : ChallengeNode oracleRoles p → ℝ≥0∞)
    (bad : StmtIn × In.Data → BadEventTree oracleRoles p)
    (hbound : ∀ x ∉ inputLanguage, (bad x).Bounded draw ε)
    (hterminal : ∀ x ∉ inputLanguage, ∀ tr,
      (∀ chk ∈ ((s x.1).eval x.2 tr).1, chk.holds = true) →
      (((s x.1).eval x.2 tr).2.1, ((s x.1).eval x.2 tr).2.2) ∈ outputLanguage →
      (bad x).Occurs tr) :
    (oracleVerifier s).rbrSoundnessUsing inputLanguage outputLanguage draw ε :=
  OracleVerifier.rbrSoundnessUsing_of_badEvents _ inputLanguage outputLanguage draw ε bad hbound
    fun x hx tr hacc =>
      have hiff := oracleVerifier_validAcceptance_iff s x.1 x.2 tr outputLanguage
      hterminal x hx tr (hiff.1 hacc).1 (hiff.1 hacc).2

/-- **Bad events give soundness of the oracle verifier of a script.** Under the hypotheses of
`Choreo.oracleVerifier_rbrSoundnessUsing_of_badEvents`, `Choreo.oracleVerifier s` is sound with
challenges drawn by `draw`. The error is the supremum, over paths of the protocol spec, of the sum
of `ε` over the challenge nodes on the path. -/
theorem oracleVerifier_nonAdaptiveSoundness_of_badEvents {In Out : OracleBundle}
    {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (inputLanguage : Set (StmtIn × In.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut Out))
    (draw : QueryImpl (challengeSpec oracleRoles p) ProbComp)
    (ε : ChallengeNode oracleRoles p → ℝ≥0∞)
    (bad : StmtIn × In.Data → BadEventTree oracleRoles p)
    (hbound : ∀ x ∉ inputLanguage, (bad x).Bounded draw ε)
    (hterminal : ∀ x ∉ inputLanguage, ∀ tr,
      (∀ chk ∈ ((s x.1).eval x.2 tr).1, chk.holds = true) →
      (((s x.1).eval x.2 tr).2.1, ((s x.1).eval x.2 tr).2.2) ∈ outputLanguage →
      (bad x).Occurs tr) :
    (oracleVerifier s).nonAdaptiveSoundness (.ofStateless draw) inputLanguage outputLanguage
      (⨆ path : Path p, ∑ c ∈ challengeNodesOn oracleRoles p path, ε c) :=
  OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing
    (oracleVerifier_rbrSoundnessUsing_of_badEvents s inputLanguage outputLanguage draw ε bad hbound
      hterminal)

end Choreo

end Interactive
