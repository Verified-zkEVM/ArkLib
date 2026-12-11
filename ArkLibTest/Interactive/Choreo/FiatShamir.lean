/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.Choreo.FiatShamir
import ArkLibTest.Interactive.Choreo.Knowledge

/-!
# Tests for state restoration and Fiat–Shamir of scripts

The toy protocol of `ArkLibTest.Interactive.Choreo.Knowledge` sends a square root of the claim as
an oracle and then draws one challenge. This file follows it from the `protocol` block to a
Fiat–Shamir knowledge statement.

1. Round-by-round knowledge soundness of the toy protocol with its uniform sampler, from
   `toy_rbrKnowledgeSoundness`.
2. The plain sampler of the toy protocol is its transported uniform sampler, and every path meets
   one challenge.
3. State-restoration knowledge soundness of the plain verifier
   (`Choreo.srKnowledgeSoundness_of_rbrKnowledgeSoundness`).
4. Fiat–Shamir knowledge soundness of the plain verifier
   (`Choreo.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness`).
5. The new theorems use only the standard axioms.
-/

open Interactive Interactive.Choreo Interaction OracleComp OracleSpec PFunctor
open scoped ENNReal

namespace Choreo.FiatShamirTests

open Choreo.KnowledgeTests

variable {F : Type}

/-- The protocol of the toy script: the witness oracle, then one challenge. -/
abbrev toyProtocol (F : Type) : OracleProtocol :=
  FreeM.append (OracleProtocol.oracle F (witInterface F) OracleProtocol.done)
    fun _ => OracleProtocol.challenge F OracleProtocol.done

/-! ### 1. The uniform sampler -/

/-- **Round-by-round knowledge soundness of the toy protocol with its uniform sampler.** The
uniform sampler of an appended protocol is the combination of the uniform samplers of its parts
(`uniformDraw_append`). -/
theorem toy_rbrKnowledgeSoundness_uniform [CommRing F] [SampleableType F] :
    (oracleVerifier (toy (F := F))).rbrKnowledgeSoundnessOfNodes squareRel
      (fun _ _ out (_ : Unit) => out ∈ outLang) ⟨uniformDraw (toyProtocol F)⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles _ (fun _ => _) 0 fun _ => 0) := by
  rw [uniformDraw_append]
  exact toy_rbrKnowledgeSoundness ⟨uniformDraw _⟩ ⟨uniformDraw _⟩

/-! ### 2. The plain sampler and the challenge count -/

/-- With the instances that the evidence gives, the plain sampler of the toy protocol is the
transported uniform sampler, by definition. -/
example [SampleableType F] : challengeQueryImpl plainRoles (toyProtocol F).toPlain =
    (toyProtocol F).plainDrawImpl ⟨uniformDraw (toyProtocol F)⟩ :=
  rfl

/-- Every path of the toy protocol meets one challenge. -/
theorem toy_card_challengeNodesOn (path : FreeM.Path (toyProtocol F)) :
    (challengeNodesOn oracleRoles (toyProtocol F) path).card ≤ 1 := by
  obtain ⟨b, c, path⟩ := path
  refine ((card_challengeNodesOn_sender (roles := oracleRoles) (a := OraclePos.oracle F _)
    (next := fun _ => OracleProtocol.challenge F OracleProtocol.done) rfl b ⟨c, path⟩).trans
    ((card_challengeNodesOn_receiver (roles := oracleRoles) (a := OraclePos.challenge F)
      (next := fun _ => OracleProtocol.done) rfl c path))).le

/-- Every node error of the toy protocol is `0`. -/
theorem toy_error_le (c : ChallengeNode oracleRoles (toyProtocol F)) :
    combineDraw (m := fun _ => ℝ≥0∞) oracleRoles _ (fun _ => _) 0 (fun _ => 0) c ≤ 0 :=
  combineDraw_le oracleRoles _ _ _ _ (fun _ => le_rfl) (fun _ _ => le_rfl) c

/-! ### 3. State restoration -/

variable [CommRing F] [SampleableType F]
  [DecidableEq (ChallengeNode plainRoles (toyProtocol F).toPlain)]
  [DecidableEq (F × OracleBundle.empty.Data)]
  {counts : ℕ ⊕ (PEmpty.{1} ⊕ ((F × OracleBundle.empty.Data) ×
    ChallengeNode plainRoles (toyProtocol F).toPlain)) → Prop} [DecidablePred counts]

/-- **State-restoration knowledge soundness of the toy script.** The plain verifier of the toy
script is state-restoration knowledge sound with error `0` at every budget, over every world for
the empty spec, when all keyed challenge queries count. The output relation asks for an output
claim in `outLang`, and the decoded witness is `Unit`. -/
theorem toy_srKnowledgeSoundness
    {Payload : (F × OracleBundle.empty.Data) → FreeM.Path (toyProtocol F).toPlain → Type}
    {statement : SROutcome ([]ₒ : OracleSpec PEmpty.{1}) (F × OracleBundle.empty.Data)
      (toyProtocol F).toPlain Payload (OracleVerifier.Output (F × F) (Committed F)) →
      Option (OracleVerifier.Output (F × F) (Committed F))}
    {witness : ∀ stmt path, TranscriptAt plainRoles (toyProtocol F).toPlain path →
      OracleVerifier.Output (F × F) (Committed F) → Payload stmt path → Option Unit}
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (hcounts : ∀ key, counts (.inr (.inr key))) (Q : ℕ) :
    (oracleVerifier (toy (F := F))).toPlain.srKnowledgeSoundness (Out := Payload)
      (WitOut := fun _ _ => Unit) world counts {z | squareRel z.1 z.2} {z | z.1 ∈ outLang}
      statement witness (fun _ _ _ _ => ()) Q ((Q + 1 : ℕ) * 0) :=
  srKnowledgeSoundness_of_rbrKnowledgeSoundness (W := fun _ _ => Unit)
    (relOut := fun _ _ out _ => out ∈ outLang) _ world Q toy_rbrKnowledgeSoundness_uniform
    (fun _ _ _ => some ()) (fun _ _ _ _ _ hw => ⟨(), rfl, hw⟩) hcounts toy_error_le
    toy_card_challengeNodesOn

/-! ### 4. Fiat–Shamir -/

/-- **Fiat–Shamir knowledge soundness of the toy script.** The Fiat–Shamir transform of the plain
verifier of the toy script has one extractor with error `0` at every budget, over every world for
the empty spec, when all keyed challenge queries count. The decoder `D` is arbitrary, with
decoded witness `Unit`. -/
theorem toy_fiatShamir_knowledgeSoundness
    {ProverOut : Transcript (Protocol.narg (FreeM.Path (toyProtocol F).toPlain)) → Type}
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (D : F × OracleBundle.empty.Data → Extractor.OutputDecoder
      (protocol := Protocol.narg (FreeM.Path (toyProtocol F).toPlain)) (roles := plainRoles)
      (ProverOut := ProverOut) (WitOut := fun _ => Unit)
      (OracleVerifier.Output (F × F) (Committed F)) Unit)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    NARG.Verifier.knowledgeSoundness (oracleVerifier (toy (F := F))).toPlain.fiatShamir
      (world.prod (.cached _)) counts {z | squareRel z.1 z.2} {z | z.1 ∈ outLang} D
      (fun q => (q + 1 : ℕ) * 0) :=
  fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness (W := fun _ _ => Unit)
    (relOut := fun _ _ out _ => out ∈ outLang) _ world D toy_rbrKnowledgeSoundness_uniform
    (fun _ _ _ => some ()) (fun _ _ _ _ _ hw => ⟨(), rfl, hw⟩) hcounts toy_error_le
    toy_card_challengeNodesOn

/-! ### 5. Axioms -/

/--
info: 'Choreo.FiatShamirTests.toy_srKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_srKnowledgeSoundness

/--
info: 'Choreo.FiatShamirTests.toy_fiatShamir_knowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_fiatShamir_knowledgeSoundness

run_cmd do
  for decl in [``Interactive.rbrKnowledgeSoundnessOfNodes_of_prEvent_eq,
      ``Interactive.OracleProtocol.card_challengeNodesOn_pathOfPlain,
      ``Interactive.OracleVerifier.toPlain_validAcceptance_iff_ofPlainTranscript,
      ``Interactive.Choreo.UniformChallenges.evalDist_plainDraw,
      ``Interactive.Choreo.challengeQueryImpl_toPlain,
      ``Interactive.Choreo.prEvent_challengeQueryImpl_toPlain,
      ``Interactive.Choreo.toPlain_rbrKnowledgeSoundnessOfNodes,
      ``Interactive.Choreo.srKnowledgeSoundness_of_rbrKnowledgeSoundness,
      ``Interactive.Choreo.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness,
      ``Choreo.FiatShamirTests.toy_rbrKnowledgeSoundness_uniform,
      ``Choreo.FiatShamirTests.toy_card_challengeNodesOn,
      ``Choreo.FiatShamirTests.toy_error_le] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end Choreo.FiatShamirTests
