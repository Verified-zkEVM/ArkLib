/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.Choreo.Completeness
import ArkLib.Interactive.Choreo.KnowledgeToPlain
import ArkLib.Interactive.Choreo.MeasuredFiatShamir
import ArkLib.Interactive.Choreo.Moves

/-!
# Tests for the transfer from oracle to plain verifiers

The transfer of `ArkLib.Interactive.Choreo.MeasuredFiatShamir` turns a knowledge state function
of an oracle verifier into state-restoration and Fiat–Shamir knowledge soundness of its plain
verifier, with and without resource bounds. The WHIR tests
(`ArkLibTest.ProofSystem.Whir.Protocol.Log`) instantiate it. This file checks that the generic
theorems of the transfer, of the bad events (`ArkLib.Interactive.Choreo.KnowledgeToPlain`), of the
move and challenge counts (`ArkLib.Interactive.Choreo.Moves`) and of perfect completeness at one
input (`Choreo.PerfectlyComplete.bind_at`) use only the standard axioms.
-/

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
