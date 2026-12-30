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
import ArkLibTest.Interactive.Choreo.FiatShamir

/-!
# Tests for the transfer from oracle to plain verifiers

This file checks the axioms of the state-restoration and Fiat–Shamir theorems in
`ArkLib.Interactive.Choreo.MeasuredFiatShamir`, including their measured extractors. It also
checks the conversion in `KnowledgeToPlain`, the bounds in `Moves`, the bad-event extractor and
perfect completeness at one input (`Choreo.PerfectlyComplete.bind_at`). The executable test
checks both outcomes of the decoder. The square-root script tests the measured transfer with
one keyed query and zero error.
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

/-! ### A commitment followed by one challenge -/

open Interactive Interactive.Choreo Interaction PFunctor FreeM OracleComp OracleSpec

namespace MeasuredTransferTest

private abbrev protocol : OracleProtocolSpec :=
  .oracle Bool OracleInterface.instDefault (.challenge (Fin 3) .done)

private def leaf (_ : Unit) (tr : OracleTranscript protocol) (decoded : Nat) : Nat :=
  let ⟨word, coin, ()⟩ := tr
  decoded + (if (show Bool from word) then 100 else 0) + coin.val

private def state : KnowledgeStateFunction oracleRoles protocol Unit (fun _ _ => Nat) (fun _ => Nat)
    (fun _ _ => True) (fun _ _ _ => True) :=
  .ofBadEvents _ _
    (fun _ => .proverMove rfl fun _ => .challenge rfl (fun _ => False) fun _ => .done)
    leaf (fun _ _ _ _ => Or.inl trivial)

private def charged (cost : Nat) {A B : Type} (f : A → B) :
    BudgetedProgram f (Unit → Nat) where
  program := {
    View := A
    view := id
    Op := Unit
    spec := fun _ _ => Unit
    program := fun input => .liftBind () fun _ => .pure (f input)
    answer := fun _ _ => ()
    cost := fun _ _ => cost }
  budget := fun _ => cost
  realizes := fun _ => rfl
  costAtMost := by
    intro _ path
    obtain ⟨⟨⟩, ⟨⟩⟩ := path
    exact le_rfl

private def measured : MeasuredKnowledgeStateFunction Unit oracleRoles protocol Unit
    (fun _ _ => Nat) (fun _ => Nat) (fun _ _ => True) (fun _ _ _ => True) where
  toKnowledgeStateFunction := state
  stages := { KnowledgeStateFunction.MeasuredStages.zero state with
    leaf := fun x path history => charged 5 (state.extractLeaf x path history) }

private abbrev ambient : OracleSpec PEmpty := []ₒ

private def decode (_ : Unit) (_ : Transcript protocol.toPlain) (input : Option Nat) :
    Option Nat := input.map (· + 1)

private def evaluate (word : Bool) (input : Option Nat) : Option Nat × Nat :=
  let tr : Transcript protocol.toPlain := ⟨word, (2 : Fin 3), ()⟩
  let view : TranscriptAt plainRoles protocol.toPlain tr.path := ⟨tr, rfl⟩
  let program := measured.plainSRProgram (ambient := ambient) (WitOut := fun _ _ => Option Nat)
    (decode := decode) (fun x t => charged 3 (decode x t)) () tr.path view
  let args : SRExtractor.ProgramInput ambient Unit protocol.toPlain
    (fun _ _ => Option Nat) () tr.path := (input, [], [])
  let prepared := program.view args
  let executed := program.program prepared
  (program.run args, (Path.charge program.cost executed
    (Path.ofHandler (program.answer prepared) executed)) ())

-- Decoding costs three. Successful decoding reaches the leaf, which costs another five.
-- Both the commitment and the challenge affect the extracted witness.
/-- info: ((some 7, 8), (some 107, 8), none, 3) -/
#guard_msgs in
#eval (evaluate false (some 4), evaluate true (some 4), evaluate true none)

/-! ### Measured Fiat–Shamir for the square-root script -/

open Choreo.KnowledgeTests Choreo.FiatShamirTests

variable {F : Type} [CommRing F]

private def root (_ : F × OracleBundle.empty.Data) (tr : OracleTranscript (toyProtocolSpec F))
    (_ : Unit) : F :=
  let ⟨w, _, ()⟩ := tr
  w

private def cert :=
  badEventsKnowledgeStateFunction (toy (F := F)) squareRel
    (fun out (_ : Unit) => out ∈ outLang) (fun _ => BadEventTree.none _) root
    fun _ tr _ _ h => by
      obtain ⟨w, c, ⟨⟩⟩ := tr
      exact .inl h

private def measuredToy : MeasuredKnowledgeStateFunction Unit oracleRoles (toyProtocolSpec F)
    (F × OracleBundle.empty.Data) (fun _ _ => Unit) (fun _ => F) squareRel
    (fun x tr _ => (oracleVerifier toy).validAcceptance x tr outLang) where
  toKnowledgeStateFunction := cert
  stages := .zero _

variable [SampleableType F]
  [DecidableEq (ChallengeNode plainRoles (toyProtocolSpec F).toPlain)]
  [DecidableEq (F × OracleBundle.empty.Data)]
  {counts : ℕ ⊕ (PEmpty.{1} ⊕ ((F × OracleBundle.empty.Data) ×
    ChallengeNode plainRoles (toyProtocolSpec F).toPlain)) → Prop} [DecidablePred counts]

-- The accepted output contains a square root. The challenge never causes a bad event.
-- This test charges only the single challenge lookup. Witness conversions are free.
example
    {ProverOut : Transcript (ProtocolSpec.narg (FreeM.Path (toyProtocolSpec F).toPlain)) → Type}
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (D : F × OracleBundle.empty.Data → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (FreeM.Path (toyProtocolSpec F).toPlain)) (roles := plainRoles)
      (ProverOut := ProverOut) (WitOut := fun _ => Unit)
      (OracleVerifier.Output (F × F) (Committed F)) Unit)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    NARG.Verifier.knowledgeSoundnessWithResources
      (oracleVerifier (toy (F := F))).toPlain.fiatShamir (world.prod (.cached _))
      counts {z | squareRel z.1 z.2} {z | z.1 ∈ outLang} D
      (cert.plainSRExtractor (WitOut := fun _ _ => Unit) (fun _ _ _ => some ())).toNARG
      (fun _ => 0)
      (FiatShamir.extractorProgram (fun (_ : Unit) => 1)
        (measuredToy.plainSRProgram (WitOut := fun _ _ => Unit) (decode := fun _ _ _ => some ())
          (fun _ _ => BudgetedProgram.ofFun _)))
      (fun _ _ _ => 1) := by
  have hs := toPlain_fiatShamir_knowledgeSoundnessWithResources
    (W := fun _ _ => Unit) (counts := counts) (errorAt := 0)
    (inputRelation := {z | squareRel z.1 z.2}) (outputRelation := {z | z.1 ∈ outLang})
    (relOut := fun _ _ out _ => out ∈ outLang)
    (WitOut := fun _ => Unit) (oracleVerifier (toy (F := F))) world D cert measuredToy rfl
    (locallyBounded_badEventsKnowledgeStateFunction toy squareRel
      (fun out (_ : Unit) => out ∈ outLang) (fun _ => BadEventTree.none _) root
      (fun _ => BadEventTree.bounded_none _) (by
        rintro _ ⟨w, c, ⟨⟩⟩ _ _ h
        exact .inl h))
    root (by rintro _ ⟨w, c, ⟨⟩⟩ _; rfl)
    (rootBound := 0) (stepBound := 0) (leafBound := 0)
    ⟨fun _ => le_rfl, fun _ _ _ _ _ => le_rfl, fun _ _ _ => le_rfl⟩
    (fun _ _ _ => some ()) (fun _ _ => BudgetedProgram.ofFun _)
    (decodeBound := fun _ => 0) (fun _ _ => le_rfl) (moves := 2)
    (by rintro ⟨w, c, ⟨⟩⟩; exact le_rfl)
    (fun _ _ _ _ _ h => ⟨(), rfl, h⟩) hcounts toy_card_challengeNodesOn (fun _ => 1)
  simpa using! hs

end MeasuredTransferTest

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
[propext, Classical.choice]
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
info: 'Interactive.Choreo.toPlain_srKnowledgeSoundnessWithExtractor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.toPlain_srKnowledgeSoundnessWithExtractor

/--
info: 'Interactive.Choreo.toPlain_fiatShamir_knowledgeSoundnessWithExtractor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.toPlain_fiatShamir_knowledgeSoundnessWithExtractor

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
[propext, Classical.choice, Quot.sound]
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
