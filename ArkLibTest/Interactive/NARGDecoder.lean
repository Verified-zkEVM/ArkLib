/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Interactive.NonInteractive.Security

/-! The same accepted proof decodes to a valid output witness only on the true input. -/

namespace Interactive.Tests.NARGDecoder

open PFunctor FreeM OracleComp OracleSpec Oracle

private abbrev protocol := Protocol.narg Unit

private abbrev input : PromiseRelation Bool := .ofRel fun stmt (_ : Unit) => stmt = true

private abbrev output (_ : Path protocol) : PromiseRelation Unit := .ofRel fun _ (_ : Unit) => True

private def decoder (stmt : Bool) :
    Extractor.OutputDecoder (l := plainSig) (Out := fun _ => Unit) (Wout := fun _ => Unit)
      output where
  claim _ _ := some ()
  witness _ _ _ := if stmt then some () else none
  convert _ _ := id

private def verifier : NARG.Verifier emptySpec Bool Unit (fun _ => Unit) where
  decide _ _ _ := pure ()

private def adversary (stmt : Bool) :
    AdaptiveProver emptySpec Bool protocol (fun _ => Unit) :=
  .ofProver ⟨stmt, pure ⟨(), pure ()⟩⟩

example (stmt : Bool) : IsQueryBoundP (adversary stmt).nargProgram (fun _ => True) 0 :=
  isQueryBoundP_pure ..

private def observed : Outcome plainSig protocol (fun _ => Unit) (fun _ => Unit) :=
  ⟨⟨(), ()⟩, (), some ()⟩

private theorem valid_iff (stmt : Bool) :
    (decoder stmt).judgement.valid observed ↔ stmt = true := by
  cases stmt
  · constructor
    · rintro ⟨t, ht, w, hw, _⟩
      contradiction
    · intro h; cases h
  · exact iff_of_true ⟨(), rfl, (), rfl, trivial⟩ rfl

private def world : StatefulOracle emptySpec := .ofStateless ⟨fun q => nomatch q⟩

private def extract : Extractor.StraightLine emptySpec protocol input.Witness (fun _ => Unit) :=
  fun _ _ _ _ _ => pure ()

/-- The chooser supplies the statement to the reader. Both provers send the same proof and
payload, and both verdicts accept. Only the true statement reaches the extractor. -/
example (stmt : Bool) :
    experiment (world.prod (.fresh _))
      (verifier.adaptiveExtractionGame (fun x => (decoder x).reader) extract (adversary stmt)) =
      pure ⟨stmt, observed, if stmt then some () else none⟩ := by
  cases stmt <;> rfl

end Interactive.Tests.NARGDecoder
