/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Interactive.Security.StateRestoration.Notions

/-! Regression tests for partial decoding of a state-restoration prover's payload. -/

namespace Interactive.Tests.SRWitness

open PFunctor FreeM OracleComp OracleSpec Oracle

private abbrev s := Protocol.done

private def verifier : Verifier emptySpec s Unit (fun _ => Bool) where
  decide _ _ _ := pure true

private abbrev output (_ : Path s) : PromiseRelation Bool where
  Witness t := if t then Bool else Empty
  rel t w := match t, w with
    | true, b => b = true
    | false, e => nomatch e

private def decode (_ : Unit) (p : Path s) :
    (t : Bool) → Bool → Option ((output p).Witness t)
  | false, _ => none
  | true, b => some b

private def judgement :=
  SROutcome.outputJudgement (ambient := emptySpec) output (fun _ => true) decode

private def obs (t b : Bool) : SROutcome emptySpec Unit s (fun _ _ => Bool) (fun _ => Bool) :=
  ⟨(), (), ⟨(), rfl⟩, b, some t, [], []⟩

/-- Even on a fabricated acceptance of false, decoding requires no element of the empty fiber. -/
example : judgement.witness (obs false true) false rfl = none := rfl

private def prover (b : Bool) : SRProver emptySpec Unit s (fun _ _ => Bool) :=
  pure ⟨(), (), b⟩

private def failExtract : SRExtractor emptySpec Unit s (fun _ => Unit) (fun _ _ => Unit) :=
  .ofDeterministic fun _ _ _ => none

private def world : StatefulOracle emptySpec := .ofStateless ⟨fun q => nomatch q⟩

private instance (q : ChallengeNode plainSig s) : SampleableType (challengeSpec plainSig s q) :=
  nomatch q.val

private instance : DecidableEq (ChallengeNode plainSig s) := fun q => nomatch q.val

private abbrev input : PromiseRelation Unit := .ofRel fun _ (_ : Unit) => False

private def game (b : Bool) :=
  experiment (world.prod (.cached _))
    (srExtractionGame verifier decode (fun _ _ _ _ => ()) failExtract (prover b))

private theorem game_eq (b : Bool) : game b = pure ⟨(), obs true b, none⟩ := rfl

/-- The verifier always accepts. A failing extractor incurs error one on the valid payload. -/
example : Pr{let z ← game true}[input.admissible z.1 ∧ judgement.valid z.2.1 ∧
    ∀ w ∈ z.2.2, ¬input.rel z.1 w] = 1 := by
  classical
  rw [game_eq, prEvent_pure]
  exact ite_eq_left ⟨trivial, ⟨true, rfl, true, rfl, rfl⟩, fun _ h => nomatch h⟩

/-- With the opposite payload, the decoded output witness fails the relation. -/
example : ¬ judgement.valid (obs true false) := by
  rintro ⟨t, h, w, hd, hw⟩
  change some true = some t at h
  obtain rfl := Option.some.inj h
  change some false = some w at hd
  obtain rfl := Option.some.inj hd
  contradiction

end Interactive.Tests.SRWitness
