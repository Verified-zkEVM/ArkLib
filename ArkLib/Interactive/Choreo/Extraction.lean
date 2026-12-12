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

A Choreo script states round-by-round knowledge soundness of its oracle verifier with the uniform
sampler of its protocol `p`:
```text
(oracleVerifier s).rbrKnowledgeSoundnessOfNodes relIn relOut ⟨uniformDraw p⟩ errorAt
```
This module turns that statement into classical knowledge soundness of the oracle verifier, in
which every challenge of `p` is drawn by `uniformDraw p` and one straight-line extractor serves
every prover. The extractor is `KnowledgeStateFunction.oracleStraightLineExtractor` of a
knowledge state function that the round-by-round statement provides
(`ArkLib/Interactive/Security/Implications/KnowledgeSoundness.lean`).

A script whose knowledge state function is named and has stage programs (a
`MeasuredKnowledgeStateFunction`) also gets a cost bound for that extractor
(`ArkLib/Interactive/Security/Implications/MeasuredKnowledgeSoundness.lean`). The extractor
returns the run of a named program, which decodes the output witness and runs the stage programs
along the transcript, and every execution path of that program costs at most the decoding budget
plus the stage bounds along the transcript.

## Main definitions

This module adds no definitions. The extractor is
`KnowledgeStateFunction.oracleStraightLineExtractor`.

## Main statements

* `Choreo.classicalKnowledgeSoundness_of_rbrKnowledgeSoundness`: if every node error is at most
  `e` and every path of `p` meets at most `k` challenges, the oracle verifier is classically
  knowledge sound with error `k • e`.
* `Choreo.classicalKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness`: the same error for
  the extractor of a locally bounded measured knowledge state function, together with the program
  that the extractor runs and the budget of that program
  (`OracleVerifier.classicalKnowledgeSoundnessWithResources`).

## Implementation notes

The statement takes an arbitrary oracle verifier `V` of `p`, as the corollaries of
`ArkLib.Interactive.Choreo.FiatShamir` do. It applies to `Choreo.oracleVerifier s` and to every
verifier built from it. The classical model of an oracle verifier draws the challenges of `p`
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
  {WitIn DecodedWit : Type} {W : (StmtIn × In.Data) → OracleTranscript p → Type}
  {ProverOut WitOut : OracleTranscript p → Type}
  {inputRelation : Set ((StmtIn × In.Data) × WitIn)}
  {outputRelation : Set (OracleVerifier.Output StmtOut Out × DecodedWit)}
  {relOut : (stmt : StmtIn × In.Data) → (tr : OracleTranscript p) →
    OracleVerifier.Output StmtOut Out → W stmt tr → Prop}
  {errorAt : ChallengeNode oracleRoles p → ℝ≥0∞} {k : ℕ} {e : ℝ≥0∞}

/-- **Classical knowledge soundness from round-by-round knowledge soundness with the uniform
sampler.** Let the oracle verifier `V` of `p` be round-by-round knowledge sound with the uniform
sampler of `p` and node errors at most `e`, and let every path of `p` meet at most `k` challenges.
Then `V` is classically knowledge sound with every challenge drawn by the uniform sampler, with
error `k • e`. The map `decode` must turn every witness that `D` reads from an accepted output,
and that is related to the output, into an output witness of `relOut` at the oracle transcript
(`hrel`). -/
theorem classicalKnowledgeSoundness_of_rbrKnowledgeSoundness
    (V : OracleVerifier p StmtIn StmtOut In Out)
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output StmtOut Out) DecodedWit)
    (h : V.rbrKnowledgeSoundnessOfNodes (fun stmt wit => (stmt, wit) ∈ inputRelation) relOut
      ⟨uniformDraw p⟩ errorAt)
    (decode : ∀ stmt tr, WitOut tr → Option (W stmt tr))
    (hrel : ∀ stmt tr (out : ProverOut tr) t w, V.validAcceptance stmt tr {t} →
      D.witness ⟨tr, out, some t⟩ t rfl = some w → (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (D.convert tr t w) = some d ∧ relOut stmt tr t d)
    (hε : ∀ c, errorAt c ≤ e) (hcount : ∀ path, (challengeNodesOn oracleRoles p path).card ≤ k) :
    V.classicalKnowledgeSoundness (.ofStateless ⟨uniformDraw p⟩) inputRelation outputRelation D
      (k • e) :=
  OracleVerifier.classicalKnowledgeSoundness_of_rbrKnowledgeSoundness_uniform h D decode hrel hε
    hcount

variable {Kind : Type} [Finite Kind] {rootBound stepBound leafBound : Kind → ℕ}

/-- **Classical knowledge soundness with a measured extractor, from round-by-round knowledge
soundness with the uniform sampler.** Let `M` be a measured knowledge state function of the
oracle verifier `V` of `p` whose bad challenges at each node have probability at most the node
error under the uniform sampler, and whose stage budgets are at most `rootBound`, `stepBound` and
`leafBound`. Let the node errors be at most `e`, let every path of `p` meet at most `k`
challenges, and let `decodeProgram` compute `decode`, with `decode` as in `hrel`. Then `V` is
classically knowledge sound with every challenge drawn by the uniform sampler, the extractor
`M.oracleStraightLineExtractor decode` and error `k • e`. The extractor returns the run of
`M.straightLineProgram decodeProgram stmt tr`, and every execution path of that program costs at
most the decoding budget, plus the leaf bound, the step bound once per move of `tr`, and the root
bound. -/
theorem classicalKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness
    (V : OracleVerifier p StmtIn StmtOut In Out)
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output StmtOut Out) DecodedWit)
    (M : MeasuredKnowledgeStateFunction Kind oracleRoles p (StmtIn × In.Data) W (fun _ => WitIn)
      (fun stmt wit => (stmt, wit) ∈ inputRelation)
      (fun stmt tr wit => V.validAcceptance stmt tr (Set.ofPred fun t => relOut stmt tr t wit)))
    (bounded : M.LocallyBoundedOfNodes ⟨uniformDraw p⟩ errorAt)
    (budget : M.stages.BudgetAtMost rootBound stepBound leafBound)
    (decode : ∀ stmt tr, WitOut tr → Option (W stmt tr))
    (decodeProgram : ∀ stmt tr, BudgetedProgram (decode stmt tr) (Kind → ℕ))
    (hrel : ∀ stmt tr (out : ProverOut tr) t w, V.validAcceptance stmt tr {t} →
      D.witness ⟨tr, out, some t⟩ t rfl = some w → (t, w) ∈ outputRelation →
      ∃ d, decode stmt tr (D.convert tr t w) = some d ∧ relOut stmt tr t d)
    (hε : ∀ c, errorAt c ≤ e) (hcount : ∀ path, (challengeNodesOn oracleRoles p path).card ≤ k) :
    V.classicalKnowledgeSoundnessWithResources (.ofStateless ⟨uniformDraw p⟩) inputRelation
      outputRelation D (M.oracleStraightLineExtractor decode) (k • e)
      (fun stmt tr => (M.straightLineProgram decodeProgram stmt tr).program)
      (fun stmt tr => (decodeProgram stmt tr).budget +
        (leafBound + (completeSpine oracleRoles tr).length • stepBound + rootBound)) :=
  OracleVerifier.classicalKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness_uniform M
    bounded budget D decode decodeProgram hrel hε hcount

end Choreo

end Interactive
