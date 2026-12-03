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
  SROutcome.outputJudgement (ambient := emptySpec) output (fun _ => some true) decode

private def obs (t b : Bool) : SROutcome emptySpec Unit s (fun _ _ => Bool) (fun _ => Bool) :=
  ⟨(), (), ⟨(), rfl⟩, b, some t, [], []⟩

/-- Decoding returns `none` when the verifier accepts a statement with an empty witness type. -/
example : judgement.witness (obs false true) false rfl = none := rfl

private def prover (b : Bool) : SRProver emptySpec Unit s (fun _ _ => Bool) :=
  pure ⟨(), (), b⟩

private def failExtract : SRExtractor emptySpec Unit s (fun _ => Unit) (fun _ _ => Unit) :=
  .ofDeterministic fun _ _ _ => none

private def world : StatefulOracle unifSpec emptySpec := .ofStateless ⟨fun q => nomatch q⟩

private instance (q : ChallengeNode plainSig s) : SampleableType (challengeSpec plainSig s q) :=
  nomatch q.val

private instance : DecidableEq (ChallengeNode plainSig s) := fun q => nomatch q.val

private abbrev input : PromiseRelation Unit := .ofRel fun _ (_ : Unit) => False

private def game (b : Bool) :=
  (world.prod (.cached _)).experiment
    (srExtractionGame verifier decode (fun _ _ _ _ => ()) failExtract (prover b))

private theorem game_eq (b : Bool) : game b = pure ⟨(), obs true b, none⟩ := rfl

/-- The bad event has probability one when the verifier accepts a valid payload and the
extractor returns no witness. -/
example : Pr{let z ← game true}[input.admissible z.1 ∧ judgement.valid z.2.1 ∧
    ∀ w ∈ z.2.2, ¬input.rel z.1 w] = 1 := by
  classical
  rw [game_eq, prEvent_pure]
  exact ite_eq_left ⟨trivial, ⟨true, rfl, true, rfl, rfl⟩, fun _ h => nomatch h⟩

/-- The false payload decodes to a witness that fails the relation at the accepted statement. -/
example : ¬ judgement.valid (obs true false) := by
  rintro ⟨t, h, w, hd, hw⟩
  change some true = some t at h
  obtain rfl := Option.some.inj h
  change some false = some w at hd
  obtain rfl := Option.some.inj hd
  contradiction

namespace Branch

private abbrev protocol : Protocol := .message Bool fun _ => .done

private abbrev Target (path : Path protocol) := match (path.1 : Bool) with
  | true => Unit
  | false => Empty

private def branchVerifier : Verifier emptySpec protocol Unit Target where
  decide _ path _ := match path with
    | ⟨true, _⟩ => pure ()
    | ⟨false, _⟩ => failure

private abbrev Payload (_ : Unit) (_ : Path protocol) := Unit

private def choose (b : Bool) : SRProver emptySpec Unit protocol Payload :=
  pure ⟨(), ⟨b, ()⟩, ()⟩

private instance : IsEmpty (ChallengeNode plainSig protocol) := by
  constructor
  rintro ⟨node, h⟩
  rcases node with ⟨⟩ | ⟨_, rest⟩
  · contradiction
  · nomatch rest

private instance : DecidableEq (ChallengeNode plainSig protocol) := fun q => isEmptyElim q

private instance (q : ChallengeNode plainSig protocol) :
    SampleableType (challengeSpec plainSig protocol q) := isEmptyElim q

private abbrev counts (_ : (unifSpec + (emptySpec + keyedChallengeSpec Unit protocol)).Domain) :=
  True

private abbrev Record := SROutcome emptySpec Unit protocol Payload Target

private instance : MeasurableSpace Record := ⊤

/-- The prover for branch `b` submits a unit payload and makes zero oracle queries. -/
private def bounded (b : Bool) :
    (branchVerifier.srModel (Out := Payload) world counts 0).Adv :=
  ⟨choose b, isQueryBoundP_pure ..⟩

private def branchOutput (p : Path protocol) : PromiseRelation (Target p) :=
  .ofRel fun _ (_ : Unit) => True

private def claim (obs : Record) : Option (Target obs.path) :=
  match obs.path with
  | ⟨true, _⟩ => some ()
  | ⟨false, _⟩ => none

private def branchDecode (_ : Unit) (p : Path protocol) (_ : Target p) (w : Payload () p) :
    Option Unit := some w

private def branchJudgement := SROutcome.outputJudgement branchOutput claim branchDecode

private def observed (obs : Record) :=
  (obs.verdict.isSome, (branchJudgement.proverStatement obs).isSome)

example : observed <$>
    srGame branchVerifier (bounded true).val = pure (true, true) := rfl

example : observed <$>
    srGame branchVerifier (bounded false).val = pure (false, false) := rfl

example (E : SRExtractor emptySpec Unit protocol input.Witness Payload)
    (h : branchVerifier.srKnowledgeSoundnessWith world counts input branchOutput claim
      branchDecode (fun _ _ _ w => w) E 0 0) :
    branchVerifier.srKnowledgeSoundness world counts input branchOutput claim branchDecode
      (fun _ _ _ w => w) 0 0 :=
  ⟨E, h⟩

end Branch

end Interactive.Tests.SRWitness
