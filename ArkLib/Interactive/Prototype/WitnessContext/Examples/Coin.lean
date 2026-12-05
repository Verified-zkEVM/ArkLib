/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Prototype.WitnessContext.RoundByRound
public import ArkLib.Interactive.Prototype.WitnessContext.Examples.Readouts

/-! # Backward extraction after a Boolean challenge -/

@[expose] public section

namespace Interactive.WitnessContext.Examples.Coin

open PFunctor FreeM Oracle OracleSpec
open scoped ENNReal

open Readouts (coin world counts)

/-- The bit in the completed view. -/
def challenge (tr : Transcript plainRoles coin) : Bool := tr.1

/-- The verifier accepts exactly when the Boolean challenge is true. -/
def acceptTrue : Verifier emptySpec coin Unit (fun _ => Unit) where
  decide _ _ view := OptionT.mk (pure (if challenge view.val = true then some () else none))

/-- Every input has a unit witness. -/
def input (_ _ : Unit) : Prop := True

/-- Acceptance relates the verdict to the unit witness. -/
def output : IndexedRelation (Path coin) (fun _ => Unit) := ⟨fun _ => Unit, fun _ _ _ => True⟩

/-- The certificate type for the fixed terminal witness. -/
abbrev Certificate := KnowledgeStateFunction plainRoles coin Unit
  (fun _ => Submitted output) (fun _ => Unit) input
  (fun x tr w => acceptTrue.validAcceptance world.impl x tr {t | output.rel tr.path t w})

/-- The certificate returns unit at the root and uses unit at every history. -/
def certificate : Certificate where
  Witness := fun _ {_} _ _ => Unit
  toFun := fun _ {_} _ _ _ => True
  extractRoot _ _ := some ()
  extractStep _ {_ _} _ _ _ _ := ()
  extractLeaf _ _ _ _ := ()
  emptyTranscript _ _ _ := ⟨(), rfl, trivial⟩
  proverMove _ _ _ _ _ _ _ := trivial
  fullTranscript _ _ _ _ _ := trivial

/-- A single extractor achieves zero knowledge error at every budget. -/
theorem acceptTrue_zero (Q : ℕ) :
    srKnowledgeSoundnessWith output acceptTrue world counts input
      (srExtractorDirect input output certificate) Q 0 := by
  have hbound : certificate.LocallyBoundedOfNodes (challengeQueryImpl plainRoles coin)
      (fun _ => 0) := by
    intro _ a _ _ _ _
    let : MeasurableSpace (Interaction.TwoParty.Lens.Move plainRoles a) := ⊤
    simp [certificate, KnowledgeStateFunction.badChallenge]
  simpa using srKnowledgeSoundnessWith_of_rbr input output acceptTrue world counts
    certificate hbound (fun _ => trivial) Q

private def useFamily (_ : Unit → Path coin → Type) : Unit := ()
#check_failure useFamily (fun (_ : Unit) (p : Path coin) (v : PlainView coin p) =>
  if challenge v.val = true then Unit else Empty)

end Interactive.WitnessContext.Examples.Coin
