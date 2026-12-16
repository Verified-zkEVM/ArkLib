/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLibTest.ProofSystem.Whir.Protocol

/-!
# WHIR extraction from a plain view and a verifier log

Tests of `ArkLib.ProofSystem.Whir.Protocol.MeasuredKnowledge`. The one-point transcript
includes an oracle commitment that becomes a plain prover message. State restoration
uses the completed view. Fiat–Shamir reconstructs it from the log of challenge answers.

## References

* `ArkLibTest.ProofSystem.Whir.Protocol` supplies the one-point instance.
-/

namespace WhirProtocolTest.OnePoint.Log

open Whir Interactive Interactive.Choreo Interaction OracleComp OracleSpec

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private abbrev Input := ExtractInput F17 D 1 0
private abbrev plain := (whirSpec config).toPlain
private abbrev Public := whirAmbient + keyedChallengeSpec Input plain

/-- Compare the table and claimed value. The table determines the evaluator. -/
private instance : DecidableEq (LinearClaim F17 1) :=
  fun a b => decidable_of_iff (a.weight.table = b.weight.table ∧ a.value = b.value) (by
    rcases a with ⟨⟨t, e, h⟩, x⟩
    rcases b with ⟨⟨t', e', h'⟩, x'⟩
    constructor
    · rintro ⟨ht, hx⟩
      change t = t' at ht
      change x = x' at hx
      subst t' x'
      have : e = e' := funext fun r => (h r).trans (h' r).symm
      subst e'
      rfl
    · rintro h
      cases h
      exact ⟨rfl, rfl⟩)

private instance : DecidableEq Input :=
  inferInstanceAs (DecidableEq (LinearClaim F17 1 × (Unit → Fin 2 → F17)))

/-- A node is either the current move or a node below one of its branches. -/
private def nodeEq {a : PlainPos} {next : PlainPoly.B a → ProtocolSpec}
    (eq : DecidableEq (PlainPoly.B a)) (tail : ∀ b, DecidableEq (Node (next b))) :
    DecidableEq (Node (.liftBind a next : ProtocolSpec)) :=
  inferInstanceAs (DecidableEq (PUnit ⊕ ((b : PlainPoly.B a) × Node (next b))))

/-- The three message types are a pair, an oracle column table and a single coefficient. -/
private instance : DecidableEq (ChallengeNode plainRoles plain) := by
  letI : DecidableEq (Node plain) := by
    refine nodeEq (inferInstanceAs (DecidableEq Unit)) fun _ => ?_
    refine nodeEq (inferInstanceAs (DecidableEq (F17 × F17))) fun _ => ?_
    refine nodeEq (inferInstanceAs (DecidableEq Unit)) fun _ => ?_
    refine nodeEq (inferInstanceAs (DecidableEq (Unit → Fin 1 → F17))) fun _ => ?_
    refine nodeEq (inferInstanceAs (DecidableEq Unit)) fun _ => ?_
    refine nodeEq (inferInstanceAs (DecidableEq Unit)) fun _ => ?_
    refine nodeEq (inferInstanceAs (DecidableEq (Fin 1 → F17))) fun _ => ?_
    refine nodeEq (inferInstanceAs (DecidableEq Unit)) fun _ => ?_
    exact inferInstanceAs (DecidableEq PEmpty)
  exact inferInstanceAs (DecidableEq {n : Node plain // _})

private abbrev world : StatefulOracle unifSpec whirAmbient := .ofStateless ⟨fun i => nomatch i⟩
private def stmt : Input := (claim, word)
private def tr : Transcript plain := (whirSpec config).toPlainTranscript transcript
private def view : TranscriptAt plainRoles plain tr.path := ⟨tr, rfl⟩
private def log : QueryLog Public := FiatShamir.verifierLog stmt view []

/-- The outer option fails on any fresh query. The inner one records extraction failure. -/
private def run (p : OptionT (OracleComp (unifSpec + Public)) (Fin 2 → F17)) :
    Option (Option (List F17)) :=
  (simulateQ (⟨fun _ => none⟩ : QueryImpl (unifSpec + Public) Option) p.run).map
    (Option.map List.ofFn)

private def sr : Option (Option (List F17)) :=
  let e := whirSRExtractor config bounds fractional.mark fractional_secure.terminal
    (WitOut := fun _ _ => Unit)
  run (e.extract stmt tr.path view () [] [])

private def fs (entries : QueryLog Public) : Option (Option (List F17)) :=
  let e := whirFiatShamirExtractor config bounds fractional.mark fractional_secure.terminal
    (WitOut := fun _ => Unit)
  run (e stmt ⟨tr.path, ()⟩ () [] entries)

-- Both witnesses agree. Removing the first recorded challenge prevents completion.
/-- info: (5, some (some [4, 9]), some (some [4, 9]), some none) -/
#guard_msgs in
#eval (log.length, sr, fs log, fs log.tail)

-- The measured programs reproduce both results and the failure on a missing log entry.
/-- info: (some [4, 9], some [4, 9], none) -/
#guard_msgs in
#eval
  let p := whirSRProgram config bounds fractional.mark fractional_secure.terminal
    (WitOut := fun _ _ => Unit)
  let q := FiatShamir.extractorProgram (WitOut := fun _ => Unit) (fun _ => 1) p stmt
    ⟨tr.path, ()⟩
  (((p stmt tr.path view).run ((), [], [])).map List.ofFn,
    (q.run ((), [], log)).map List.ofFn, (q.run ((), [], log.tail)).map List.ofFn)

/-- The closing stage draws a trivial pre-challenge, a field challenge, the only position and a
check seed. With the level draws, every challenge of the protocol has a uniform draw. -/
private instance : HasUniformChallenges (whirSpec config) :=
  let : SampleableType close.R.PreChal := inferInstanceAs (SampleableType PUnit.{1})
  let : SampleableType close.R.Chal := inferInstanceAs (SampleableType F17)
  let : SampleableType close.PosChal := inferInstanceAs (SampleableType PUnit.{1})
  let : SampleableType close.CheckChal := inferInstanceAs (SampleableType F17)
  @HasUniformChallenges.append _ _ inferInstance fun _ => closeSpec.hasUniformChallenges close

/-- **Measured state restoration at the one-point instance.** The extractor has the error
`whirSRError` at every query budget, with no hypothesis on node errors, challenge counts or
transcript lengths. Its program costs at most the budget for `whirMoves config` moves. -/
example {DecodedWit : Type} {outputRelation : Set (ExtractOutput config × DecodedWit)}
    (houtRel : ∀ z ∈ outputRelation, whirOutRel config.close.terminalMode z.1 ()) :
    (oracleVerifier (whir config)).toPlain.srKnowledgeSoundnessWithResources
      (Out := fun _ _ => Unit) world (fun _ => True) {z | whirInRel code 1 1 z.1 z.2}
      outputRelation (fun _ => none) (fun _ _ _ _ _ => none)
      (WitOut := fun _ _ => Unit) (fun _ _ _ _ => ())
      (whirSRExtractor config bounds fractional.mark fractional_secure.terminal)
      (whirSRError config bounds fractional)
      (whirSRProgram config bounds fractional.mark fractional_secure.terminal)
      (fun _ _ => whirMoveBudget config (whirMoves config)) :=
  whir_srKnowledgeSoundnessWithResources config bounds fractional fractional_secure houtRel
    world fun _ => trivial

/-- Each read from the verifier log costs one tick of every kind. -/
private def readCost : CompPoly.ArithmeticCost := fun _ => 1

/-- **Measured Fiat–Shamir at the one-point instance.** The extractor charges at most
`whirChallenges config` log reads in addition to the budget for `whirMoves config` moves. -/
example {DecodedWit : Type} {outputRelation : Set (ExtractOutput config × DecodedWit)}
    (houtRel : ∀ z ∈ outputRelation, whirOutRel config.close.terminalMode z.1 ())
    (dec : Input → Extractor.OutputDecoder
      (protocol := ProtocolSpec.narg (PFunctor.FreeM.Path plain)) (roles := plainRoles)
      (ProverOut := fun _ => Unit) (WitOut := fun _ => Unit) (ExtractOutput config) DecodedWit) :
    NARG.Verifier.knowledgeSoundnessWithResources (oracleVerifier (whir config)).toPlain.fiatShamir
      (world.prod (.cached _)) (fun _ => True) {z | whirInRel code 1 1 z.1 z.2} outputRelation dec
      (whirFiatShamirExtractor config bounds fractional.mark fractional_secure.terminal)
      (whirSRError config bounds fractional)
      (FiatShamir.extractorProgram readCost
        (whirSRProgram config bounds fractional.mark fractional_secure.terminal))
      (fun _ _ => whirChallenges config • readCost + whirMoveBudget config (whirMoves config)) :=
  whir_fiatShamir_knowledgeSoundnessWithResources config bounds fractional fractional_secure
    houtRel world dec (fun _ => trivial) readCost

end WhirProtocolTest.OnePoint.Log

/--
info: 'Whir.whirStraightLineProgram_costAtMost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whirStraightLineProgram_costAtMost

/--
info: 'Whir.whirSRExtractor_realizedBy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whirSRExtractor_realizedBy

/--
info: 'Whir.whirSRProgram_costAtMost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whirSRProgram_costAtMost

/--
info: 'Whir.whir_srKnowledgeSoundnessWithResources' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whir_srKnowledgeSoundnessWithResources

/--
info: 'Whir.whir_fiatShamir_knowledgeSoundnessWithResources' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whir_fiatShamir_knowledgeSoundnessWithResources
