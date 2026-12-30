/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Draw
public import ArkLib.Interactive.Security.Implications.KnowledgeSoundness
public import ArkLib.Interactive.Security.Implications.MeasuredKnowledgeSoundness

/-!
# Straight-line extraction for scripts with uniform challenges

A Choreo script uses two sets of statement–witness pairs to state round-by-round knowledge
soundness with the uniform sampler of its protocol `p`.

```text
(oracleVerifier s).rbrKnowledgeSoundness inputRelation outputRelation errorAt
```

This module turns that statement into non-adaptive knowledge soundness of the oracle verifier, in
which every challenge of `p` is drawn by `uniformDraw p` and one straight-line extractor serves
every prover. The extractor is `KnowledgeStateFunction.oracleStraightLineExtractor` of a
knowledge state function that the round-by-round statement provides
(`ArkLib/Interactive/Security/Implications/KnowledgeSoundness.lean`).

A script whose knowledge state function is named and has stage programs (a
`MeasuredKnowledgeStateFunction`) also gets a cost bound for that extractor
(`ArkLib/Interactive/Security/Implications/MeasuredKnowledgeSoundness.lean`). The extractor
runs the stage programs along the transcript from the witness the game supplies.
The stage bounds along the transcript bound the cost of every execution path.

## Main definitions

This module adds no definitions. The extractor is
`KnowledgeStateFunction.oracleStraightLineExtractor`.

## Main statements

* `Choreo.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness`: if every node error is at most
  `e` and every path of `p` meets at most `k` challenges, the oracle verifier is non-adaptively
  knowledge sound with error `k • e`.
* `Choreo.nonAdaptiveKnowledgeSoundnessWithResources_of_locallyBounded`: the same error for the
  extractor of a locally bounded measured knowledge state function, together with the program that
  the extractor runs and the budget of that program
  (`OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources`).

## Implementation notes

The statement takes an arbitrary oracle verifier `V` of `p`, as the corollaries of
`ArkLib.Interactive.Choreo.FiatShamir` do. It applies to `Choreo.oracleVerifier s` and to every
verifier built from it. The non-adaptive model of an oracle verifier draws the challenges of `p`
itself, with the stateless oracle `.ofStateless ⟨uniformDraw p⟩`. The statement therefore needs
neither the plain verifier `V.toPlain` nor the sampler lemmas of
`ArkLib.Interactive.Choreo.FiatShamir`, which compare the samplers of `p.toPlain`.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024].
  Definition 23.1.6 defines straight-line knowledge soundness of an IOP, the notion that the
  statement here gives for the oracle verifier.
-/

@[expose] public section

namespace Interactive

open Choreo Interaction
open PFunctor FreeM OracleComp OracleSpec
open scoped ENNReal

namespace Choreo

variable {p : OracleProtocolSpec} [HasUniformChallenges p]
  {StmtIn StmtOut : Type} {In Out : OracleBundle}
  {WitIn DecodedWit : Type}
  {ProverOut : OracleTranscript p → Type}
  {inputRelation : Set ((StmtIn × In.Data) × WitIn)}
  {outputRelation : Set (OracleVerifier.Output StmtOut Out × DecodedWit)}
  {errorAt : ChallengeNode oracleRoles p → ℝ≥0∞} {k : ℕ} {e : ℝ≥0∞}

/-- **Non-adaptive knowledge soundness from round-by-round knowledge soundness with the uniform
sampler.** Let the oracle verifier `V` of `p` be round-by-round knowledge sound with the uniform
sampler of `p` and node errors at most `e`, and let every path of `p` meet at most `k` challenges.
Then `V` is non-adaptively knowledge sound between the same relations with error `k • e` for
every output decoder `D`. The uniform sampler draws each challenge. -/
theorem nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness
    (V : OracleVerifier p StmtIn StmtOut In Out)
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (OracleVerifier.Output StmtOut Out) DecodedWit)
    (h : V.rbrKnowledgeSoundness inputRelation outputRelation errorAt)
    (hε : ∀ c, errorAt c ≤ e) (hcount : ∀ path, (challengeNodesOn oracleRoles p path).card ≤ k) :
    V.nonAdaptiveKnowledgeSoundness (.ofStateless ⟨uniformDraw p⟩) inputRelation outputRelation D
      (k • e) :=
  OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing_uniform h D hε hcount

variable {Kind : Type} [Finite Kind] {rootBound stepBound leafBound : Kind → ℕ}

/-- **Non-adaptive knowledge soundness with a measured extractor, from round-by-round knowledge
soundness with the uniform sampler.** Let `M` be a measured knowledge state function of the
oracle verifier `V` of `p` whose bad challenges at each node have probability at most the node
error under the uniform sampler, and whose stage budgets are at most `rootBound`, `stepBound` and
`leafBound`. Let the node errors be at most `e` and let every path of `p` meet at most `k`
challenges. Then `V` is non-adaptively knowledge sound with uniform challenges, the extractor
`M.oracleStraightLineExtractor` and error `k • e`. The extractor runs `M.straightLineProgram`.
Each execution path costs at most the leaf bound, one step bound per move and the root bound. -/
theorem nonAdaptiveKnowledgeSoundnessWithResources_of_locallyBounded
    (V : OracleVerifier p StmtIn StmtOut In Out)
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (OracleVerifier.Output StmtOut Out) DecodedWit)
    (M : MeasuredKnowledgeStateFunction Kind oracleRoles p (StmtIn × In.Data)
      (fun _ _ => DecodedWit) (fun _ => WitIn) (fun stmt wit => (stmt, wit) ∈ inputRelation)
      (fun stmt tr wit => V.validAcceptance stmt tr {t | (t, wit) ∈ outputRelation}))
    (bounded : M.LocallyBounded ⟨uniformDraw p⟩ errorAt)
    (budget : M.stages.BudgetAtMost rootBound stepBound leafBound)
    (hε : ∀ c, errorAt c ≤ e) (hcount : ∀ path, (challengeNodesOn oracleRoles p path).card ≤ k) :
    V.nonAdaptiveKnowledgeSoundnessWithResources (.ofStateless ⟨uniformDraw p⟩) inputRelation
      outputRelation D M.oracleStraightLineExtractor (k • e)
      (fun stmt tr => (M.straightLineProgram stmt tr).program)
      (fun _ tr => leafBound + (completeSpine oracleRoles tr).length • stepBound + rootBound) :=
  OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing_uniform M
    bounded budget D hε hcount

end Choreo

end Interactive
