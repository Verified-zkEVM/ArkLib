/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.Choreo.FiatShamir
import ArkLib.ProofSystem.Sumcheck.Relative.Loop
import ArkLibTest.Interactive.Choreo.Knowledge
import Mathlib.Algebra.Field.ZMod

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
5. A sampler that is uniform but differs from the transported one as a program gives every event
   the same probability (`Choreo.prEvent_challengeQueryImpl_toPlain`).
6. Fiat–Shamir knowledge soundness of two rounds of Sum-check over `ZMod 17`, with the positive
   error `1 / 17` at each challenge.
7. The new theorems use only the standard axioms.
-/

open Interactive Interactive.Choreo Interaction OracleComp OracleSpec PFunctor
open scoped ENNReal

namespace Choreo.FiatShamirTests

open Choreo.KnowledgeTests

variable {F : Type}

/-- The protocol of the toy script: the witness oracle, then one challenge. -/
abbrev toyProtocolSpec (F : Type) : OracleProtocolSpec :=
  FreeM.append (OracleProtocolSpec.oracle F (witInterface F) OracleProtocolSpec.done)
    fun _ => OracleProtocolSpec.challenge F OracleProtocolSpec.done

/-! ### 1. The uniform sampler -/

/-- **Round-by-round knowledge soundness of the toy protocol with its uniform sampler.** The
uniform sampler of an appended protocol is the combination of the uniform samplers of its parts
(`uniformDraw_append`). -/
theorem toy_rbrKnowledgeSoundness_uniform [CommRing F] [SampleableType F] :
    (oracleVerifier (toy (F := F))).rbrKnowledgeSoundnessOfNodes squareRel
      (fun _ _ out (_ : Unit) => out ∈ outLang) ⟨uniformDraw (toyProtocolSpec F)⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles _ (fun _ => _) 0 fun _ => 0) := by
  rw [uniformDraw_append]
  exact toy_rbrKnowledgeSoundness ⟨uniformDraw _⟩ ⟨uniformDraw _⟩

/-! ### 2. The plain sampler and the challenge count -/

/-- With the instances that the evidence gives, the plain sampler of the toy protocol is the
transported uniform sampler, by definition. -/
example [SampleableType F] : challengeQueryImpl plainRoles (toyProtocolSpec F).toPlain =
    (toyProtocolSpec F).plainDrawImpl ⟨uniformDraw (toyProtocolSpec F)⟩ :=
  rfl

/-- Every path of the toy protocol meets one challenge. -/
theorem toy_card_challengeNodesOn (path : FreeM.Path (toyProtocolSpec F)) :
    (challengeNodesOn oracleRoles (toyProtocolSpec F) path).card ≤ 1 := by
  obtain ⟨b, c, path⟩ := path
  refine ((card_challengeNodesOn_sender (roles := oracleRoles) (a := OraclePos.oracle F _)
    (next := fun _ => OracleProtocolSpec.challenge F OracleProtocolSpec.done) rfl b ⟨c, path⟩).trans
    ((card_challengeNodesOn_receiver (roles := oracleRoles) (a := OraclePos.challenge F)
      (next := fun _ => OracleProtocolSpec.done) rfl c path))).le

/-- Every node error of the toy protocol is `0`. -/
theorem toy_error_le (c : ChallengeNode oracleRoles (toyProtocolSpec F)) :
    combineDraw (m := fun _ => ℝ≥0∞) oracleRoles _ (fun _ => _) 0 (fun _ => 0) c ≤ 0 :=
  combineDraw_le oracleRoles _ _ _ _ (fun _ => le_rfl) (fun _ _ => le_rfl) c

/-! ### 3. State restoration -/

variable [CommRing F] [SampleableType F]
  [DecidableEq (ChallengeNode plainRoles (toyProtocolSpec F).toPlain)]
  [DecidableEq (F × OracleBundle.empty.Data)]
  {counts : ℕ ⊕ (PEmpty.{1} ⊕ ((F × OracleBundle.empty.Data) ×
    ChallengeNode plainRoles (toyProtocolSpec F).toPlain)) → Prop} [DecidablePred counts]

/-- **State-restoration knowledge soundness of the toy script.** The plain verifier of the toy
script is state-restoration knowledge sound with error `0` at every budget, over every world for
the empty spec, when all keyed challenge queries count. The output relation asks for an output
claim in `outLang`, and the decoded witness is `Unit`. -/
theorem toy_srKnowledgeSoundness
    {Payload : (F × OracleBundle.empty.Data) → FreeM.Path (toyProtocolSpec F).toPlain → Type}
    {statement : SROutcome ([]ₒ : OracleSpec PEmpty.{1}) (F × OracleBundle.empty.Data)
      (toyProtocolSpec F).toPlain Payload (OracleVerifier.Output (F × F) (Committed F)) →
      Option (OracleVerifier.Output (F × F) (Committed F))}
    {witness : ∀ stmt path, TranscriptAt plainRoles (toyProtocolSpec F).toPlain path →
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
    {ProverOut : Transcript (ProtocolSpec.narg (FreeM.Path (toyProtocolSpec F).toPlain)) → Type}
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (D : F × OracleBundle.empty.Data → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (FreeM.Path (toyProtocolSpec F).toPlain)) (roles := plainRoles)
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

/-! ### 5. Another uniform sampler

`Choreo.prEvent_challengeQueryImpl_toPlain` holds for any `SampleableType` instances of the plain
challenge types, not only for the ones that `HasUniformChallenges p` gives. This section supplies
a uniform sampler of `Fin 2` that swaps the two outcomes. The two samplers are then different
programs, and `rfl` does not prove them equal, but every event has the same probability under
both. The example protects the corollaries for callers whose instances are not the derived ones. -/

/-- One challenge in `Fin 2`. -/
abbrev coinProtocolSpec : OracleProtocolSpec :=
  OracleProtocolSpec.challenge (Fin 2) OracleProtocolSpec.done

/-- A uniform sampler of each plain challenge type of `coinProtocolSpec` that swaps the two outcomes of
the derived one. -/
@[instance_reducible]
def swappedSampleable :
    ∀ c : ChallengeNode plainRoles coinProtocolSpec.toPlain,
      SampleableType (challengeSpec plainRoles coinProtocolSpec.toPlain c)
  | ⟨.inl _, _⟩ => show SampleableType (Fin 2) from SampleableType.ofEquiv (Equiv.swap 0 1)
  | ⟨.inr ⟨_, n⟩, _⟩ => n.elim

/-- The challenge node of `coinProtocolSpec.toPlain`. -/
def coinNode : ChallengeNode plainRoles coinProtocolSpec.toPlain := ⟨.inl ⟨⟩, rfl⟩

/-- With the swapped sampler, the plain sampler of `coinProtocolSpec` is not the transported uniform
sampler by definition. -/
example : True := by
  let := swappedSampleable
  fail_if_success
    have : challengeQueryImpl plainRoles coinProtocolSpec.toPlain coinNode =
        coinProtocolSpec.plainDrawImpl ⟨uniformDraw coinProtocolSpec⟩ coinNode := rfl
  trivial

/-- With the swapped sampler, every event has the same probability under the plain sampler and
the transported uniform sampler. -/
example (event : challengeSpec plainRoles coinProtocolSpec.toPlain coinNode → Prop) :
    letI := swappedSampleable
    Pr{let x ← challengeQueryImpl plainRoles coinProtocolSpec.toPlain coinNode}[event x] =
      Pr{let x ← coinProtocolSpec.plainDrawImpl ⟨uniformDraw coinProtocolSpec⟩ coinNode}[event x] :=
  letI := swappedSampleable
  prEvent_challengeQueryImpl_toPlain coinProtocolSpec coinNode event

/-! ### 6. Sum-check

Two rounds of plain Sum-check over `ZMod 17`, with degree bound `1` and domain `{0, 1}`. The
loop is round-by-round knowledge sound with error `1 / 17` at each challenge
(`Sumcheck.Relative.Summand.sumcheck_rbrKnowledgeSoundness`), and every path meets two
challenges. The challenges of `ZMod 17` are drawn through `ZMod.finEquiv 17`. The statement type
`(ZMod 17 × Unit) × Sumcheck.Relative.Input (ZMod 17) 1 2` has computable equality, and the
challenge nodes get the proof-only instance `Classical.decEq`. -/

section Sumcheck

open Sumcheck.Relative

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The challenges of `ZMod 17` are drawn uniformly from `Fin 17` and mapped by `ZMod.finEquiv`. -/
local instance : SampleableType (ZMod 17) := SampleableType.ofEquiv (ZMod.finEquiv 17).toEquiv

/-- The protocol of two rounds of Sum-check over `ZMod 17` with degree bound `1`. -/
abbrev sumcheckTwo : OracleProtocolSpec := sumcheckProtocolSpec (ZMod 17) 1 2

/-- Computable equality of the input statements of the loop. Lean finds it once the statement type
is written as `(ZMod 17 × Unit) × Input (ZMod 17) 1 2`. -/
local instance : DecidableEq ((ZMod 17 × (oracleSummand (ZMod 17) 1).Stmt 2) ×
    ((oracleSummand (ZMod 17) 1).Oracle 2).Data) :=
  inferInstanceAs (DecidableEq ((ZMod 17 × Unit) × Input (ZMod 17) 1 2))

/-- Equality of the plain challenge nodes, for proofs only. The cache of the Fiat–Shamir game keys
its entries by challenge node. -/
noncomputable local instance : DecidableEq (ChallengeNode plainRoles sumcheckTwo.toPlain) :=
  Classical.decEq _

/-- **Fiat–Shamir knowledge soundness of two rounds of Sum-check.** The Fiat–Shamir transform of
the plain verifier of two rounds of plain Sum-check over `ZMod 17` has one extractor with error
`(Q + 2) * (1 / 17)` at every budget `Q`. The world is the empty stateless one, every keyed
challenge query counts, and the decoder `D` is arbitrary, with decoded witness `Unit`. The input
relation is the Sum-check language with `2` variables left, and the output relation is the final
language. -/
theorem sumcheck_fiatShamir_knowledgeSoundness
    {ProverOut : Transcript (ProtocolSpec.narg (FreeM.Path sumcheckTwo.toPlain)) → Type}
    (D : (ZMod 17 × Unit) × Input (ZMod 17) 1 2 → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (FreeM.Path sumcheckTwo.toPlain)) (roles := plainRoles)
      (ProverOut := ProverOut) (WitOut := fun _ => Unit)
      (OracleVerifier.Output (ZMod 17 × Unit) ((oracleSummand (ZMod 17) 1).Oracle 0)) Unit) :
    NARG.Verifier.knowledgeSoundness
      (oracleVerifier ((oracleSummand (ZMod 17) 1).sumcheck ![0, 1] 2)).toPlain.fiatShamir
      ((StatefulOracle.empty (I := unifSpec)).prod (.cached _)) (fun _ => True)
      {z : _ × Unit | z.1 ∈ (oracleSummand (ZMod 17) 1).language ![0, 1] 2}
      {z : _ × Unit | z.1 ∈ (oracleSummand (ZMod 17) 1).language ![0, 1] 0} D
      (fun q => (q + 2 : ℕ) * (1 / 17)) := by
  refine fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness (p := sumcheckTwo)
    (inputRelation := {z : _ × Unit | z.1 ∈ (oracleSummand (ZMod 17) 1).language ![0, 1] 2})
    (outputRelation := {z : _ × Unit | z.1 ∈ (oracleSummand (ZMod 17) 1).language ![0, 1] 0})
    (W := fun _ _ => Unit)
    (relOut := fun _ _ out _ => out ∈ (oracleSummand (ZMod 17) 1).language ![0, 1] 0)
    (counts := fun _ => True) (k := 2) (e := 1 / 17)
    _ _ D ((oracleSummand (ZMod 17) 1).sumcheck_rbrKnowledgeSoundness ![0, 1] 2)
    (fun _ _ _ => some ()) (fun _ _ _ _ _ hw => ⟨(), rfl, hw⟩) (fun _ => trivial)
    (fun c => (sumcheckRbrError_le (ZMod 17) 1 2 c).trans_eq ?_) ?_
  · simp [ZMod.card]
  · refine fun path => (card_challengeNodesOn_repeatDownProtocolSpec_le 2 OracleProtocolSpec.done
      (fun _ => 1) 0 (fun _ path => ?_) (fun _ => le_rfl) path).trans_eq rfl
    rcases path with ⟨_, _, ⟨⟩⟩
    rw [card_challengeNodesOn_sender (h := rfl), card_challengeNodesOn_receiver (h := rfl),
      challengeNodesOn_pure, Finset.card_empty]

end Sumcheck

/-! ### 7. Axioms -/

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

/--
info: 'Choreo.FiatShamirTests.sumcheck_fiatShamir_knowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sumcheck_fiatShamir_knowledgeSoundness

run_cmd do
  for decl in [``Interactive.rbrKnowledgeSoundnessOfNodes_of_prEvent_eq,
      ``Interactive.OracleProtocolSpec.card_challengeNodesOn_pathOfPlain,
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
