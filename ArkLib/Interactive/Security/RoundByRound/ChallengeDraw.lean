/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Composition
public import ArkLib.Interactive.Security.RoundByRound.KnowledgeSoundness
public import ArkLib.ToVCVio.UniformDraws

/-!
# Restrictions and distributions of challenge draws

A challenge draw `ChallengeDraw q` draws every challenge of the oracle protocol `q`, and
`ChallengeDraw.IsUniform` says that each challenge is drawn uniformly
(`ArkLib.Interactive.Security.Model`). This file restricts a draw to the parts of a protocol and
shows that uniform draws give each challenge the same distribution. Round-by-round knowledge
soundness therefore holds at every uniform draw once it holds at the draw `challengeQueryImpl`.

## Main definitions

* `ChallengeDraw.first`, `ChallengeDraw.second`: the draws for the two parts of an appended
  protocol.
* `ChallengeDraw.child`: the draws for the protocol after the first move.

## Main statements

* `ChallengeDraw.IsUniform.child`, `ChallengeDraw.IsUniform.first`,
  `ChallengeDraw.IsUniform.second`: restrictions of uniform draws are uniform.
* `ChallengeDraw.IsUniform.evalDistEq`, `ChallengeDraw.rootDraw_evalDistEq`: two uniform draws
  give each challenge the same distribution.
* `ChallengeDraw.combine_first_second`: a draw for an appended protocol combines its restrictions
  to the two parts.
* `OracleVerifier.rbrKnowledgeSoundnessUsing_of_uniform`: round-by-round knowledge soundness with
  the `SampleableType` instances holds at every draw of uniform challenges.

## Implementation notes

The restrictions use `prefixDraw`, `suffixDraw` and `combineDraw` of
`ArkLib.Interactive.Composition`, and the comparison of uniform samplers uses
`SampleableType.uniformSample_eq_dist`. These imports are the reason that the lemmas live here and
not beside `ChallengeDraw` in `ArkLib.Interactive.Security.Model`.

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

namespace ChallengeDraw

/-- The draws for the first protocol of an appended protocol. -/
def first {q : OracleProtocolSpec} {k : Path q → OracleProtocolSpec}
    (draw : ChallengeDraw (q.append k)) : ChallengeDraw q :=
  ⟨prefixDraw oracleRoles q k draw⟩

/-- The draws for the second protocol of an appended protocol, at a path of the first. -/
def second {q : OracleProtocolSpec} {k : Path q → OracleProtocolSpec}
    (draw : ChallengeDraw (q.append k)) (r : Path q) : ChallengeDraw (k r) :=
  ⟨suffixDraw oracleRoles q k draw r⟩

/-- The draws for the protocol after the first move. -/
def child {a : OraclePos} {next : OraclePoly.B a → OracleProtocolSpec}
    (draw : ChallengeDraw (.liftBind a next)) (b : OraclePoly.B a) : ChallengeDraw (next b) :=
  ⟨childDraw oracleRoles a next draw b⟩

/-- Uniform draws stay uniform in the protocol after the first move. -/
theorem IsUniform.child {a : OraclePos} {next : OraclePoly.B a → OracleProtocolSpec}
    {draw : ChallengeDraw (.liftBind a next)} (h : draw.IsUniform) (b : OraclePoly.B a) :
    (draw.child b).IsUniform :=
  fun c => h ⟨.inr ⟨b, c.val⟩, c.property⟩

/-- Uniform draws for an appended protocol are uniform draws for its first protocol. -/
theorem IsUniform.first : {q : OracleProtocolSpec} → {k : Path q → OracleProtocolSpec} →
    {draw : ChallengeDraw (q.append k)} → draw.IsUniform → draw.first.IsUniform
  | .pure _, _, _, _ => fun c => c.val.elim
  | .liftBind a next, k, draw, h => by
    rintro ⟨x | ⟨b, c⟩, hc⟩
    · exact h ⟨.inl x, hc⟩
    · exact IsUniform.first (q := next b) (k := fun r => k ⟨b, r⟩)
        (draw := ⟨fun c => draw ⟨.inr ⟨b, c.val⟩, c.property⟩⟩)
        (fun c => h ⟨.inr ⟨b, c.val⟩, c.property⟩) ⟨c, hc⟩

/-- Uniform draws for an appended protocol are uniform draws for its second protocol, at every path
of the first. -/
theorem IsUniform.second : {q : OracleProtocolSpec} → {k : Path q → OracleProtocolSpec} →
    {draw : ChallengeDraw (q.append k)} → draw.IsUniform → (r : Path q) →
      (draw.second r).IsUniform
  | .pure _, _, _, h, ⟨⟩ => h
  | .liftBind _ next, k, draw, h, ⟨b, r⟩ =>
    IsUniform.second (q := next b) (k := fun r => k ⟨b, r⟩)
      (draw := ⟨fun c => draw ⟨.inr ⟨b, c.val⟩, c.property⟩⟩)
      (fun c => h ⟨.inr ⟨b, c.val⟩, c.property⟩) r

/-- Two uniform draws of the same challenge have the same distribution. -/
theorem IsUniform.evalDistEq {q : OracleProtocolSpec} {draw draw' : ChallengeDraw q}
    (h : draw.IsUniform) (h' : draw'.IsUniform) (c : ChallengeNode oracleRoles q) :
    draw c =ᵈ draw' c := by
  obtain ⟨a, ha⟩ := h c
  obtain ⟨b, hb⟩ := h' c
  rw [ha, hb]
  exact SampleableType.uniformSample_eq_dist a b

/-- Two uniform draws give the challenge at the root the same distribution, also when the protocols
differ after the root. -/
theorem rootDraw_evalDistEq {a : OraclePos} {next next' : OraclePoly.B a → OracleProtocolSpec}
    {draw : ChallengeDraw (.liftBind a next)} {draw' : ChallengeDraw (.liftBind a next')}
    (hdraw : draw.IsUniform) (hdraw' : draw'.IsUniform) (h : owner oracleRoles a = .receiver) :
    rootDraw oracleRoles a next draw h =ᵈ rootDraw oracleRoles a next' draw' h := by
  obtain ⟨i, hi⟩ := hdraw ⟨.inl ⟨⟩, h⟩
  obtain ⟨j, hj⟩ := hdraw' ⟨.inl ⟨⟩, h⟩
  unfold rootDraw
  rw [hi, hj]
  exact SampleableType.uniformSample_eq_dist i j

/-- A draw for an appended protocol combines its restrictions to the two parts. -/
theorem combine_first_second {q : OracleProtocolSpec}
    {k : Path q → OracleProtocolSpec} (draw : ChallengeDraw (q.append k)) :
    (⟨combineDraw oracleRoles q k draw.first fun r => draw.second r⟩ :
      ChallengeDraw (q.append k)) = draw :=
  congrArg QueryImpl.mk (combineDraw_prefixDraw_suffixDraw oracleRoles q k draw)

end ChallengeDraw

/-- Round-by-round knowledge soundness with the `SampleableType` instances holds at every draw of
uniform challenges. -/
theorem OracleVerifier.rbrKnowledgeSoundnessUsing_of_uniform {protocol : OracleProtocolSpec}
    [∀ c, SampleableType (challengeSpec oracleRoles protocol c)]
    {StmtIn StmtOut : Type} {In Out : OracleBundle} {WitIn WitOut : Type}
    {V : OracleVerifier protocol StmtIn StmtOut In Out}
    {inputRelation : Set ((StmtIn × In.Data) × WitIn)}
    {outputRelation : Set (OracleVerifier.Output StmtOut Out × WitOut)}
    {ε : ChallengeNode oracleRoles protocol → ℝ≥0∞}
    (h : V.rbrKnowledgeSoundness inputRelation outputRelation ε)
    {draw : ChallengeDraw protocol} (hdraw : draw.IsUniform) :
    V.rbrKnowledgeSoundnessUsing draw inputRelation outputRelation ε :=
  rbrKnowledgeSoundnessUsing_of_evalDistEq
    ((challengeQueryImpl_isUniform (q := protocol)).evalDistEq hdraw) h

end Interactive
