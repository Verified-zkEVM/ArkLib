/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.Choreo.Completeness
import ArkLib.Interactive.Choreo.Knowledge
import ArkLib.Interactive.Choreo.KnowledgeBadEvents
import ArkLib.Interactive.Choreo.KnowledgeToPlain
import ArkLib.Interactive.Choreo.MeasuredFiatShamir
import ArkLib.Interactive.Choreo.Moves

/-!
# Tests for the transfer from oracle to plain verifiers

This file checks the axioms of the state-restoration and Fiat–Shamir theorems in
`ArkLib.Interactive.Choreo.MeasuredFiatShamir`, including their measured extractors. It also
checks the conversion in `KnowledgeToPlain`, the bounds in `Moves`, the bad-event extractor and
perfect completeness at one input (`Choreo.PerfectlyComplete.bind_at`).
-/

/-! ### The leaf map of a composition

The transfer requires total extraction on every transcript. For two scripts with total
extractors, the second extractor receives the output of the first script's `eval`, even when
a check fails. -/

open Interactive Interactive.Choreo Interaction in
example {In Mid Out : OracleBundle} {StmtIn StmtMid StmtOut P Q R : Type}
    {WitIn WitMid WitOut : Type} {relIn : StmtIn × In.Data → WitIn → Prop}
    {relMid : OracleVerifier.Output StmtMid Mid → WitMid → Prop}
    {relOut : OracleVerifier.Output StmtOut Out → WitOut → Prop}
    {p₁ p₂ : OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    (F₁ : (oracleVerifier s₁).KnowledgeStateFunction (W := fun _ _ => WitMid) relIn
      (fun _ _ => relMid))
    (F₂ : (oracleVerifier s₂).KnowledgeStateFunction (W := fun _ _ => WitOut) relMid
      (fun _ _ => relOut))
    (leaf₁ : StmtIn × In.Data → OracleTranscript p₁ → WitMid → WitIn)
    (leaf₂ : StmtMid × Mid.Data → OracleTranscript p₂ → WitOut → WitMid)
    (h₁ : ∀ x tr w, F₁.extractAlong x tr w = some (leaf₁ x tr w))
    (h₂ : ∀ x tr w, F₂.extractAlong x tr w = some (leaf₂ x tr w))
    (x : StmtIn × In.Data) (tr₁ : OracleTranscript p₁) (tr₂ : OracleTranscript p₂) (w : WitOut) :
    (bindKnowledgeStateFunction s₁ s₂ F₁ F₂).extractAlong x
      (Generic.Transcript.append p₁ (fun _ => p₂) tr₁ tr₂) w =
      some (leaf₁ x tr₁ (leaf₂ ((s₁ x.1).eval x.2 tr₁).2 tr₂ w)) := by
  rw [bindKnowledgeStateFunction_extractAlong, oracleAccepts_claim, h₂, Option.bind_some, h₁]

/-! ### Axioms -/

/--
info: 'Interactive.Choreo.Public.oracleAccepts_claim' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.Public.oracleAccepts_claim

/--
info: 'Interactive.Choreo.oracleAccepts_claim' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.oracleAccepts_claim

/--
info: 'Interactive.Choreo.length_completeSpine' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.length_completeSpine

/--
info: 'Interactive.Choreo.pathLength_append' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.pathLength_append

/--
info: 'Interactive.Choreo.pathLength_pure_le' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.pathLength_pure_le

/--
info: 'Interactive.Choreo.pathLength_liftBind_le' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.pathLength_liftBind_le

/--
info: 'Interactive.Choreo.pathLength_append_le' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.pathLength_append_le

/--
info: 'Interactive.Choreo.pathLength_repeatProtocolSpec_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.pathLength_repeatProtocolSpec_le

/--
info: 'Interactive.Choreo.pathLength_repeatDownProtocolSpec_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.pathLength_repeatDownProtocolSpec_le

/--
info: 'Interactive.Choreo.card_challengeNodesOn_pure_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.card_challengeNodesOn_pure_le

/--
info: 'Interactive.Choreo.card_challengeNodesOn_sender_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.card_challengeNodesOn_sender_le

/--
info: 'Interactive.Choreo.card_challengeNodesOn_receiver_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.card_challengeNodesOn_receiver_le

/--
info: 'Interactive.Choreo.card_challengeNodesOn_append_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.card_challengeNodesOn_append_le

/--
info: 'Interactive.KnowledgeStateFunction.boundedAt_of_prEvent_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.KnowledgeStateFunction.boundedAt_of_prEvent_eq

/--
info: 'Interactive.KnowledgeStateFunction.locallyBounded_of_prEvent_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.KnowledgeStateFunction.locallyBounded_of_prEvent_eq

/--
info: 'Interactive.KnowledgeStateFunction.badEvents_occurs' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.KnowledgeStateFunction.badEvents_occurs

/--
info: 'Interactive.KnowledgeStateFunction.badEvents_bounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.KnowledgeStateFunction.badEvents_bounded

/--
info: 'Interactive.Choreo.UniformChallenges.prEvent_draw_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.UniformChallenges.prEvent_draw_eq

/--
info: 'Interactive.KnowledgeStateFunction.badEvents_bounded_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.KnowledgeStateFunction.badEvents_bounded_uniform

/--
info: 'Interactive.KnowledgeStateFunction.plainBadEvents_occurs' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.KnowledgeStateFunction.plainBadEvents_occurs

/--
info: 'Interactive.KnowledgeStateFunction.plainBadEvents_bounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.KnowledgeStateFunction.plainBadEvents_bounded

/--
info: 'Interactive.KnowledgeStateFunction.extractAlong_ofBadEvents' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.KnowledgeStateFunction.extractAlong_ofBadEvents

/--
info: 'Interactive.KnowledgeStateFunction.extractAlong_toPlain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.KnowledgeStateFunction.extractAlong_toPlain

/--
info: 'Interactive.KnowledgeStateFunction.locallyBounded_toPlain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.KnowledgeStateFunction.locallyBounded_toPlain

/--
info: 'Interactive.OracleProtocolSpec.sum_challengeNodesOn_pathOfPlain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.OracleProtocolSpec.sum_challengeNodesOn_pathOfPlain

/--
info: 'Interactive.OracleProtocolSpec.toPlain_srError_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.OracleProtocolSpec.toPlain_srError_le

/--
info: 'Interactive.OracleProtocolSpec.srError_le_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.OracleProtocolSpec.srError_le_uniform

/--
info: 'Interactive.KnowledgeStateFunction.run_plainSRExtractor' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.KnowledgeStateFunction.run_plainSRExtractor

/--
info: 'Interactive.KnowledgeStateFunction.toPlain_srExtractor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.KnowledgeStateFunction.toPlain_srExtractor

/--
info: 'Interactive.MeasuredKnowledgeStateFunction.plainSRExtractor_realizedBy' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.MeasuredKnowledgeStateFunction.plainSRExtractor_realizedBy

/--
info: 'Interactive.MeasuredKnowledgeStateFunction.plainSRProgram_costAtMost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.MeasuredKnowledgeStateFunction.plainSRProgram_costAtMost

/--
info: 'Interactive.Choreo.toPlain_srKnowledgeSoundnessWith' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.toPlain_srKnowledgeSoundnessWith

/--
info: 'Interactive.Choreo.toPlain_fiatShamir_knowledgeSoundnessWith' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.toPlain_fiatShamir_knowledgeSoundnessWith

/--
info: 'Interactive.Choreo.toPlain_srKnowledgeSoundnessWithResources' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.toPlain_srKnowledgeSoundnessWithResources

/--
info: 'Interactive.Choreo.toPlain_fiatShamir_knowledgeSoundnessWithResources' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.toPlain_fiatShamir_knowledgeSoundnessWithResources

/--
info: 'Interactive.Choreo.PerfectlyComplete.bind_at' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.PerfectlyComplete.bind_at

/--
info: 'Interactive.prEvent_map_le_of_prEvent_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.prEvent_map_le_of_prEvent_eq

/--
info: 'Interactive.rbrKnowledgeSoundnessUsing_of_prEvent_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.rbrKnowledgeSoundnessUsing_of_prEvent_eq

/--
info: 'Interactive.srError_le_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.srError_le_uniform

/--
info: 'Interactive.Choreo.badEventsKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.badEventsKnowledgeStateFunction_extractAlong

/--
info: 'Interactive.KnowledgeStateFunction.badEvents' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.KnowledgeStateFunction.badEvents

/--
info: 'Interactive.KnowledgeStateFunction.plainBadEvents' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.KnowledgeStateFunction.plainBadEvents

/--
info: 'Interactive.KnowledgeStateFunction.toPlain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.KnowledgeStateFunction.toPlain

/--
info: 'Interactive.KnowledgeStateFunction.plainSRExtractor' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.KnowledgeStateFunction.plainSRExtractor

/--
info: 'Interactive.MeasuredKnowledgeStateFunction.plainSRBudgetedProgram' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.MeasuredKnowledgeStateFunction.plainSRBudgetedProgram

/--
info: 'Interactive.MeasuredKnowledgeStateFunction.plainSRProgram' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.MeasuredKnowledgeStateFunction.plainSRProgram
