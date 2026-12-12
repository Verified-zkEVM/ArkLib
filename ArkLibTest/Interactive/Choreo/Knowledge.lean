/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.Choreo.AttachWitness
import ArkLib.Interactive.Choreo.Knowledge
import ArkLib.Interactive.Security.RoundByRound.Tree

/-!
# Tests for round-by-round knowledge soundness of scripts

The toy protocol has the protocol spec of Spartan's first steps. The input claim is a field element
`x`, and the prover knows a square root `w` of `x`. The prover first sends `w` as an oracle
(`Choreo.attachWitness`). From then on the claim is about the oracle data, and the witness is
`Unit`. A second script draws one challenge `r` and records it in the output statement.

1. The two scripts and the toy protocol, written with a `run` line, which equals `Choreo.bind`.
2. Perfect completeness of the first step.
3. Round-by-round soundness of the challenge step, from a soundness tree.
4. Round-by-round knowledge soundness of the toy protocol, from that of `attachWitness`, the
   challenge step's soundness (`Choreo.rbrKnowledgeSoundness_of_rbrSoundness`) and
   `Choreo.rbrKnowledgeSoundness_bind`.
5. A script that reads a parameter from its input. For a fixed scale `a`, `scaleStep a` sends a
   challenge and maps the claim `c` to `a * c + a`, which is not symmetric in `a` and `c`. The
   script `readScale` reads `a` from its input `(a, c)` and runs `scaleStep a` on `c`. Its
   round-by-round knowledge soundness follows from that of `scaleStep a` for every `a`, by
   `Choreo.rbrKnowledgeSoundness_comap` and `Choreo.rbrKnowledgeSoundness_param`. The input
   relation depends on `a`.
6. The new theorems use only the standard axioms.
-/

open Interactive Interactive.Choreo Interaction OracleComp PFunctor
open scoped Interactive.Choreo.ProtocolNotation ENNReal

namespace Choreo.KnowledgeTests

variable {F : Type} [CommRing F]

/-! ### 1. The scripts -/

/-- The interface of the witness oracle: one query returns the whole witness. -/
abbrev witInterface (F : Type) : OracleInterface F := OracleInterface.instDefault

/-- The oracles after the witness is sent: the empty input bundle and the witness oracle. -/
abbrev Committed (F : Type) : OracleBundle :=
  OracleBundle.empty.sum (OracleBundle.of F (witInterface F))

/-- The input relation: the witness `w` is a square root of the claim `x`. -/
def squareRel (x : F × OracleBundle.empty.Data) (w : F) : Prop := w * w = x.1

/-- The claims after the witness is sent: the witness oracle holds a square root of the claim. -/
def committedLang : Set (OracleVerifier.Output F (Committed F)) := {o | o.2.2 * o.2.2 = o.1}

/-- The output claims of the challenge step: the witness oracle holds a square root of the first
component of the statement. The second component is the challenge. -/
def outLang : Set (OracleVerifier.Output (F × F) (Committed F)) :=
  {o | o.2.2 * o.2.2 = o.1.1}

/-- The first step: the prover sends its witness as an oracle. -/
def commitStep : OracleScript F OracleBundle.empty F (Committed F)
    (OracleProtocolSpec.oracle F (witInterface F) OracleProtocolSpec.done) F Unit :=
  attachWitness (witInterface F)

/-- The second step, with witness `Unit`: the verifier sends a challenge `r`, and the output
statement records it. -/
def challengeStep : OracleScript F (Committed F) (F × F) (Committed F)
    (OracleProtocolSpec.challenge F OracleProtocolSpec.done) :=
  protocol
    input c, oracles M
    verifier sends challenge r : F
    output (c, r), oracles M

/-- The toy protocol: send the witness, then run the challenge step. -/
def toy : OracleScript F OracleBundle.empty (F × F) (Committed F)
    (FreeM.append (OracleProtocolSpec.oracle F (witInterface F) OracleProtocolSpec.done)
      fun _ => OracleProtocolSpec.challenge F OracleProtocolSpec.done) F Unit :=
  fun x => (commitStep x).bind challengeStep

/-- The toy protocol written with `run` lines is `Choreo.bind` of the two steps. -/
example : (protocol
    input x
    run y ← commitStep
    run challengeStep : OracleScript F OracleBundle.empty (F × F) (Committed F) _ F Unit) =
      toy :=
  rfl

/-- The verifier of the first step outputs the input claim with the witness as oracle data. -/
example (x w : F) : (commitStep x).eval () ⟨w, ⟨⟩⟩ = ([], x, ((), w)) :=
  rfl

/-! ### 2. Completeness of the first step -/

/-- Every honest run of the first step on a claim with a square root accepts, and its output
claim is in `committedLang`. -/
theorem commitStep_perfectlyComplete :
    PerfectlyComplete (commitStep (F := F)) {z | squareRel z.1 z.2} {z | z.1 ∈ committedLang} :=
  attachWitness_perfectlyComplete fun _ _ _ h => h

/-! ### 3. Soundness of the challenge step -/

/-- The challenge step is round-by-round sound with error `0` from `committedLang` to `outLang`:
the output claim is the input claim with the challenge added, which does not change membership. -/
theorem challengeStep_rbrSoundness
    (draw : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.challenge F OracleProtocolSpec.done))
      ProbComp) :
    (oracleVerifier (challengeStep (F := F))).rbrSoundness committedLang outLang draw 0 :=
  RBRSoundnessTree.oracleVerifier_rbrSoundness _ _ _ _ _ fun x hx =>
    .oracleChallenge (fun _ => False) (fun _ => by simp) fun r =>
      .done fun _ hacc => hx ((oracleVerifier_validAcceptance_iff _ x.1 x.2 _ _).mp hacc).2

/-! ### 4. Knowledge soundness of the toy protocol -/

/-- **Round-by-round knowledge soundness of the toy protocol**, from `squareRel` to the claims in
`outLang` with witness `Unit`. The error at every challenge is the combination of the errors `0`
of the two steps. -/
theorem toy_rbrKnowledgeSoundness
    (draw₁ : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.oracle F (witInterface F) OracleProtocolSpec.done)) ProbComp)
    (draw₂ : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.challenge F OracleProtocolSpec.done)) ProbComp) :
    (oracleVerifier (toy (F := F))).rbrKnowledgeSoundnessOfNodes squareRel
      (fun _ _ out (_ : Unit) => out ∈ outLang)
      ⟨combineDraw oracleRoles _ (fun _ => _) draw₁ fun _ => draw₂⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles _ (fun _ => _) 0 fun _ => 0) :=
  rbrKnowledgeSoundness_bind _ _
    (attachWitness_rbrKnowledgeSoundness (L := committedLang) (fun _ _ _ h => h) draw₁)
    (rbrKnowledgeSoundness_of_rbrSoundness (challengeStep_rbrSoundness draw₂))

/-! ### 5. A script that reads a parameter from its input -/

/-- The claims about the witness oracle for the scale `a`: the oracle holds a square root of
`a * c + a`, for the claim `c`. -/
def scaledLang (a : F) : Set (OracleVerifier.Output F (Committed F)) :=
  {o | o.2.2 * o.2.2 = a * o.1 + a}

/-- The step for a fixed scale `a`: the verifier sends a challenge `r`, and the output statement
is `a * c + a` for the claim `c`, with `r`. -/
def scaleStep (a : F) : OracleScript F (Committed F) (F × F) (Committed F)
    (OracleProtocolSpec.challenge F OracleProtocolSpec.done) :=
  protocol
    input c, oracles M
    verifier sends challenge r : F
    output (a * c + a, r), oracles M

/-- The script that reads the scale `a` from its input `(a, c)`. -/
def readScale : OracleScript (F × F) (Committed F) (F × F) (Committed F)
    (OracleProtocolSpec.challenge F OracleProtocolSpec.done) :=
  protocol
    input (a, c), oracles M
    verifier sends challenge r : F
    output (a * c + a, r), oracles M

/-- `readScale` runs `scaleStep a` on `c`, for the scale `a` of its input `(a, c)`. -/
example : readScale (F := F) = fun x => scaleStep x.1 x.2 :=
  rfl

/-- For every scale `a`, `scaleStep a` is round-by-round sound with error `0` from `scaledLang a`
to `outLang`: the output claim is in `outLang` exactly when the input claim is in
`scaledLang a`. -/
theorem scaleStep_rbrSoundness (a : F)
    (draw : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.challenge F OracleProtocolSpec.done))
      ProbComp) :
    (oracleVerifier (scaleStep a)).rbrSoundness (scaledLang a) outLang draw 0 :=
  RBRSoundnessTree.oracleVerifier_rbrSoundness _ _ _ _ _ fun x hx =>
    .oracleChallenge (fun _ => False) (fun _ => by simp) fun r =>
      .done fun _ hacc => hx ((oracleVerifier_validAcceptance_iff _ x.1 x.2 _ _).mp hacc).2

/-- **Round-by-round knowledge soundness of `readScale`**, with witness `Unit` and error `0`. The
input relation holds at `((a, c), M)` when `(c, M) ∈ scaledLang a`, and the output relation when
the output claim is in `outLang`. -/
theorem readScale_rbrKnowledgeSoundness
    (draw : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.challenge F OracleProtocolSpec.done))
      ProbComp) :
    (oracleVerifier (readScale (F := F))).rbrKnowledgeSoundnessOfNodes
      (fun x (_ : Unit) => (x.1.2, x.2) ∈ scaledLang x.1.1)
      (fun _ _ out (_ : Unit) => out ∈ outLang) draw 0 := by
  have h (a : F) := rbrKnowledgeSoundness_comap (scaleStep a) (Prod.snd : F × F → F)
    (rbrKnowledgeSoundness_of_rbrSoundness (scaleStep_rbrSoundness a draw))
  exact rbrKnowledgeSoundness_param (fun a (x : F × F) => scaleStep a x.2) Prod.fst h

/-! ### 6. Axioms -/

run_cmd do
  for decl in [``Interactive.rbrKnowledgeSoundnessOfNodes_of_rbrSoundness,
      ``Interactive.OracleVerifier.rbrKnowledgeSoundnessOfNodes_of_rbrSoundness,
      ``Interactive.Verifier.rbrKnowledgeSoundnessOfNodes_of_rbrSoundness,
      ``Interactive.Choreo.rbrKnowledgeSoundness_bindPath_general,
      ``Interactive.Choreo.rbrKnowledgeSoundness_bindPath,
      ``Interactive.Choreo.rbrKnowledgeSoundness_bind,
      ``Interactive.Choreo.rbrKnowledgeSoundness_repeatUp,
      ``Interactive.Choreo.rbrKnowledgeSoundness_repeatUp_uniform,
      ``Interactive.Choreo.rbrKnowledgeSoundness_repeatDown,
      ``Interactive.Choreo.rbrKnowledgeSoundness_repeatDown_uniform,
      ``Interactive.Choreo.rbrKnowledgeSoundness_of_rbrSoundness,
      ``Interactive.rbrKnowledgeSoundness_comap,
      ``Interactive.Choreo.rbrKnowledgeSoundness_comap,
      ``Interactive.Choreo.rbrKnowledgeSoundness_param,
      ``Interactive.Choreo.attachWitness_perfectlyComplete,
      ``Interactive.Choreo.attachWitness_rbrKnowledgeSoundness,
      ``Choreo.KnowledgeTests.commitStep_perfectlyComplete,
      ``Choreo.KnowledgeTests.challengeStep_rbrSoundness,
      ``Choreo.KnowledgeTests.toy_rbrKnowledgeSoundness,
      ``Choreo.KnowledgeTests.scaleStep_rbrSoundness,
      ``Choreo.KnowledgeTests.readScale_rbrKnowledgeSoundness] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end Choreo.KnowledgeTests
