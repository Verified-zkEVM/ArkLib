/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/

import ArkLib.Interactive.Oracle.Replay
import ArkLib.Interactive.Security.Adaptive
import ArkLib.Interactive.Security.Implications.RandomInput
import ArkLibTest.Interactive.LiftContext
import ArkLibTest.Interactive.Security

/-!
# Adaptive replay on two oracle messages

The verifier reads the first word at the challenge, reads the second at the resulting bit and
repeats the first read. The examples distinguish an incomplete replay from a rejection and test
the check on surplus answers from [ChiesaYogev2024, §24]. Runtime checks use the counter
and function oracles from the security tests to track the prover state across a challenge
and across input selection. We also specialize bounded adaptive soundness to the even-number
verifier. A two-message run checks the cuts in the prover log, and a zero-query prover
shows how a valid decoded output can still lead to failed extraction at budget zero.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

namespace Interactive.ReplayTests

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

/-- A Boolean challenge separates two words indexed by bits. -/
abbrev protocol : OracleProtocolSpec :=
  .oracle (Bool → Bool) OracleInterface.instFunction
    (.challenge Bool (.oracle (Bool → Bool) OracleInterface.instFunction .done))

/-- Read the first word twice and require the bit selected in the second word to be set.
Returning the first bit makes the selected branch visible. -/
def verifier : OracleVerifier protocol Unit Bool .empty .empty where
  verify _ view := match view with
    | ⟨(), ⟨challenge, ⟨(), ⟨⟩⟩⟩⟩ =>
      let spec := (pathBundle .empty protocol ⟨(), ⟨(), ⟨(), ⟨⟩⟩⟩⟩).spec
      OptionT.mk do
        let first ← (liftM (spec.query (.inr (.inl challenge))) : OracleComp spec Bool)
        let second ← (liftM (spec.query (.inr (.inr (.inl first)))) : OracleComp spec Bool)
        let again ← (liftM (spec.query (.inr (.inl challenge))) : OracleComp spec Bool)
        return if first == again && second then some first else none
  outputMap _ _ := OracleMap.toEmpty _

/-- Fix the challenge to isolate the dependence on the answer to the first read. -/
abbrev view : ViewTranscript protocol := ⟨(), ⟨false, ⟨(), ⟨⟩⟩⟩⟩

/-- Supply the first bit and independently choose which entries of the second word to open. -/
def answers (first : Bool) (left right : Option Bool) :
    QueryImpl (oracleMessageBundle protocol view.path).spec Option :=
  ⟨fun
    | .inl index => if (index : Bool) then none else some first
    | .inr (.inl index) => if (index : Bool) then right else left
    | .inr (.inr impossible) => impossible.elim⟩

/-- The verifier needs the second word at the selected index. -/
example : verifier.replay () view () (answers false none (some true)) = none := by decide

/-- A supplied zero bit gives an actual rejection. -/
example : verifier.replay () view () (answers false (some false) none) = some none := by decide

/-- Supplying the two requested positions suffices for acceptance. -/
example : verifier.replay () view () (answers false (some true) none) =
    some (some false) := by decide

/-- Flipping only the first answer redirects the second read to a missing position. -/
example : verifier.replay () view () (answers true (some true) none) = none := by decide

/-- The redirected read succeeds when the other position is opened. -/
example : verifier.replay () view () (answers true none (some true)) =
    some (some true) := by decide

/-- Check the ordered reads, including the repeat, and require exactly the selected entry
of the second word. The first word always opens just the challenge position. -/
def check (left right : Option Bool) :
    List (oracleMessageBundle protocol view.path).Query → Bool
  | [.inl false, .inr (.inl false), .inl false] => left.isSome && right.isNone
  | [.inl false, .inr (.inl true), .inl false] => right.isSome && left.isNone
  | _ => false

/-- Use the same submitted entries for answering and checking the domain. -/
def checked (first : Bool) (left right : Option Bool) : Option Bool :=
  verifier.checkedReplay () view () (answers first left right) (check left right)

/-- The repeated read needs no extra answer. -/
example : checked false (some true) none = some false := by decide

/-- An unused extra answer invalidates a submission that would otherwise be accepted. -/
example : checked false (some true) (some true) = none := by decide

/-- Honest partial answers recover the decision on the two full words. -/
example : verifier.replay () view () (answers true none (some true)) =
    some (verifier.verifyWith () view ((), (fun _ => true), (fun bit => bit), ())) := rfl

private abbrev inputWord := OracleBundle.of (Bool → Bool) OracleInterface.instFunction

private def mixedLog : QueryLog (pathBundle inputWord protocol view.path).spec :=
  [⟨.inr (.inl false), true⟩, ⟨.inl true, false⟩, ⟨.inr (.inr (.inl true)), true⟩,
    ⟨.inr (.inl false), true⟩, ⟨.inr (.inr (.inl true)), true⟩]

/-- Dropping the input read must preserve the order of the two repeated message reads. -/
example : OracleVerifier.messageReads mixedLog =
    [.inl false, .inr (.inl true), .inl false, .inr (.inl true)] := rfl

run_cmd do
  unless checked true none (some true) == some true do
    throwError "checked replay lost the redirected read"
  let logged := verifier.verifyWithLog () view ((), (fun _ => true), (fun bit => bit), ())
  unless logged.1 == some true && check none (some true) (OracleVerifier.messageReads logged.2) do
    throwError "the full decision lost a repeated read or changed its order"

section Counter

open SecurityTests

private def counterProver : AdaptiveProver counter Nat coin (fun _ => Nat) where
  State := Unit
  choose := do
    let first ← liftM (counter.query ())
    pure (first, ())
  prover := fun _ _ => countingProver.withCoins

run_cmd do
  let interaction := Interaction.TwoParty.Lens.run coin
    (countingProver.withCoins.simulateWithState proverLogImpl [])
    (sampler plainRoles coin QueryImpl.challengeWithCoins)
  let (result, trace, _) := (simulateQ (traceHandler true) interaction).run ([], 0)
  let answers := result.2.1.2.map fun entry => (entry.2 : Nat)
  unless trace == ["ambient", "challenge", "ambient"] && answers == [0, 1] do
    throwError "the prover log must span the challenge and omit the challenge draw"
  let ((stmt, play), calls, _) := (simulateQ (traceHandler true) counterProver.program).run ([], 7)
  unless stmt == 7 && play.2 == 9 && calls == ["ambient", "ambient", "challenge", "ambient"] do
    throwError "the adaptive program lost the chooser query or reset the counter"

private abbrev counterSpec := unifSpec + (counter + challengeSpec plainRoles coin)

private theorem counterProgram_eq :
    counterProver.program = (do
      let first ← liftM (counterSpec.query (.inr (.inl ())))
      let _ ← liftM (counterSpec.query (.inr (.inl ())))
      let bit ← liftM (counterSpec.query (.inr (.inr ⟨.inl ⟨⟩, rfl⟩)))
      let last ← liftM (counterSpec.query (.inr (.inl ())))
      pure (first, ⟨⟨bit, ⟨⟩⟩, last⟩)) := rfl

private theorem counter_bound : IsQueryBoundP counterProver.program
    (AdaptiveProver.worldSelector (fun _ => True)) 3 := by
  rw [counterProgram_eq]
  simp only [isQueryBoundP_query_bind_iff, AdaptiveProver.worldSelector, isQueryBoundP_pure]
  simp

/-- Choosing the statement, preparing for the challenge and finishing each cost one call. -/
example : BoundedAdaptiveProver counter Nat coin (fun _ => Nat) (fun _ => True) 3 :=
  ⟨counterProver, counter_bound⟩

/-- Budget two runs out before the final counter read, even on the all-zero branch. -/
example : ¬ IsQueryBoundP counterProver.program
    (AdaptiveProver.worldSelector (fun _ => True)) 2 := by
  rw [counterProgram_eq]
  simp only [isQueryBoundP_query_bind_iff, AdaptiveProver.worldSelector]
  intro h
  exact (h.2 (0 : Nat) |>.2 (0 : Nat) |>.2 false).1.elim (fun hn => hn trivial)
    (fun hn => Nat.lt_irrefl 0 hn)

private def drawFirst : AdaptiveProver counter Nat coin (fun _ => Nat) :=
  { counterProver with
    choose := do
      let _ ← liftM (unifSpec.query 1)
      counterProver.choose }

/-- An extra private draw does not consume a unit of the world budget. -/
example : BoundedAdaptiveProver counter Nat coin (fun _ => Nat) (fun _ => True) 3 := by
  refine ⟨drawFirst, ?_⟩
  change IsQueryBoundP drawFirst.program (AdaptiveProver.worldSelector (fun _ => True)) 3
  have draw_eq : drawFirst.program =
      (liftM (counterSpec.query (.inl 1)) >>= fun _ => counterProver.program) := rfl
  rw [draw_eq, isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr (by decide), fun _ => counter_bound⟩

/-- With the empty selector, even the three world calls are free. -/
example : BoundedAdaptiveProver counter Nat coin (fun _ => Nat) (fun _ => False) 0 := by
  refine ⟨counterProver, ?_⟩
  change IsQueryBoundP counterProver.program (AdaptiveProver.worldSelector (fun _ => False)) 0
  rw [counterProgram_eq]
  simp only [isQueryBoundP_query_bind_iff, AdaptiveProver.worldSelector, isQueryBoundP_pure]
  simp

private abbrev twoSends : ProtocolSpec :=
  .message Unit fun _ => .challenge Bool (.message Unit fun _ => .done)

private def sendTwice : ProverStrategy (unifSpec + service) twoSends (fun _ => Unit) := do
  let _ ← liftM (service.query 1)
  pure ⟨(), pure fun _ => do
    let _ ← liftM (service.query 2)
    pure ⟨(), do
      let _ ← liftM (service.query 3)
      pure ()⟩⟩

private def accept : Verifier service twoSends Unit Unit where
  verify _ _ := pure ()

private def sendHandler : QueryImpl (unifSpec + (service + challengeSpec plainRoles twoSends))
    Id where
  toFun
  | .inl n => pure (0 : Fin (n + 1))
  | .inr (.inl n) => n
  | .inr (.inr ⟨.inl _, h⟩) => nomatch h
  | .inr (.inr ⟨.inr ⟨_, .inl _⟩, _⟩) => true
  | .inr (.inr ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, h⟩) => nomatch h
  | .inr (.inr ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, node⟩⟩⟩, _⟩) => node.elim

/-- The second cut follows the challenge. The leaf query belongs to neither message. -/
example : (simulateQ sendHandler (accept.runWithProverLogSegments () sendTwice)).2.1 =
    (⟨[(.empty, [⟨1, 1⟩]), (.cons () (.cons true .empty), [⟨2, 2⟩])],
      [⟨3, 3⟩]⟩ : ProverLogSegments service twoSends) := rfl

/-- The segments of the same run under the fixed replies. -/
private def twoSendSegments : ProverLogSegments service twoSends :=
  (simulateQ sendHandler (accept.runWithProverLogSegments () sendTwice)).2.1

/-- The log at the first send includes the query made to compute that message. -/
example : twoSendSegments.cumulative ⟨0, (by decide : 0 < 2).trans_le (le_of_eq rfl)⟩ =
    [⟨1, 1⟩] := rfl

/-- The log at the second send adds that send's own query but not the leaf query. -/
example : twoSendSegments.cumulative ⟨1, (by decide : 1 < 2).trans_le (le_of_eq rfl)⟩ =
    [⟨1, 1⟩, ⟨2, 2⟩] := rfl

end Counter

open OracleTests SecurityTests in
run_cmd do
  let chooser : ProbComp ((Unit × emptyFamily.Data) × Nat) := pure (((), fun i => i.elim), 8)
  let play : Unit × emptyFamily.Data → Nat → OracleProverStrategy unifSpec tree (fun _ => Nat) :=
    fun _ shift => pure ⟨fun index => index + shift, pure shift⟩
  let game := OracleVerifier.withRandomInput chooser play
    (fun input => queryDecision.run input.1 input.2)
  let (_, obs) := simulateQ oracleHandler game
  unless obs.2.1 == 8 && obs.2.2.map Prod.fst == some 11 do
    throwError "the chosen state must reach the prover and the verifier's read at index 3"

namespace FailedExtraction

open MeasureTheory

local notation "empty" => ([]ₒ : OracleSpec PEmpty)
local notation "zero" => ProtocolSpec.done
local notation "RunOutcome" => Outcome plainRoles zero (fun _ => Bool) Unit

local instance (query : ChallengeNode plainRoles zero) :
    SampleableType (challengeSpec plainRoles zero query) := query.val.elim

private def world : StatefulOracle unifSpec empty :=
  .ofStateless ⟨fun query => query.elim⟩

private def accept : Verifier empty zero Unit Unit where
  verify _ _ := pure ()

private def decoder : Extractor.OutputDecoder (roles := plainRoles) (protocol := zero)
    (ProverOut := fun _ => Bool) Unit Bool where
  claim _ _ := some ()
  witness obs _ _ := some obs.2.1

private def extractor : Extractor.StraightLine empty zero Unit Unit Bool :=
  fun _ _ bit _ _ => OptionT.mk (pure (if bit then some () else none))

private def output : Set (Unit × Bool) := {pair | pair.2 = false}

private def observed : RunOutcome := ⟨⟨⟩, false, some ()⟩

/-- The zero-query prover from the adaptive witness test returns a valid `false` payload.
The extractor succeeds only on `true`, so its error is one even at budget zero. -/
example : ¬ accept.boundedKnowledgeSoundnessWithExtractor world (fun _ => True)
    Set.univ output 0 (fun _ => decoder) extractor 0 := by
  intro h
  let adv : BoundedAdaptiveProver empty Unit zero (fun _ => Bool) (fun _ => True) 0 :=
    ⟨AdaptiveProver.ofProverStrategy ⟨(), pure false⟩, isQueryBoundP_pure ..⟩
  have bound := (h adv).2.2
  let : MeasurableSpace (Unit × RunOutcome × Option Unit) := ⊤
  let bad : Set (Unit × RunOutcome × Option Unit) :=
    {z | decoder.judgement.valid output z.2.1 ∧ ∀ w ∈ z.2.2, (z.1, w) ∉ Set.univ}
  change 𝒟[(pure ((), observed, none) : ProbComp (Unit × RunOutcome × Option Unit))] bad ≤ 0
    at bound
  have mem : ((), observed, none) ∈ bad := ⟨⟨(), rfl, false, rfl, rfl⟩, by simp⟩
  rw [evalDist_pure, Measure.dirac_apply_of_mem mem] at bound
  exact one_ne_zero (nonpos_iff_eq_zero.mp bound)

end FailedExtraction

open LiftContextTests

local instance (query : ChallengeNode plainRoles zero) :
    SampleableType (challengeSpec plainRoles zero query) := query.val.elim

/-- Specialize the unrestricted-to-bounded implication at the existing zero-round verifier. -/
example (world : StatefulOracle unifSpec emptySpec)
    (h : evenVerifier.soundness world evenLanguage evenLanguage 0) :
    evenVerifier.boundedSoundness world (fun _ => True) evenLanguage evenLanguage 0 0 :=
  evenVerifier.boundedSoundness_of_soundness (fun _ => True) 0 h

end Interactive.ReplayTests

run_cmd do
  for decl in [``Interactive.OracleVerifier.fst_verifyWithLog,
      ``OracleComp.mem_support_of_simulateQ_eq_some, ``OracleComp.checkedReplay_eq_some_iff,
      ``Interactive.OracleVerifier.checkedReplay_eq_verifyWith,
      ``Interactive.OracleVerifier.verifyWith_eq_of_checkedReplay_eq_some,
      ``Interactive.Generic.ProverStrategy.mapOutput_simulateWithState_liftTarget,
      ``Interactive.Verifier.runWithLog_proverLog_eq, ``Interactive.Verifier.adaptiveRun_eq_program,
      ``Interactive.Verifier.runWithProverLogSegments_concat,
      ``Interactive.Verifier.runWithProverLogSegments_prefix,
      ``Interactive.Verifier.adaptiveExtractionGame_eq_segments,
      ``Interactive.Verifier.boundedSoundness.mono,
      ``Interactive.Verifier.boundedKnowledgeSoundness.mono,
      ``Interactive.OracleVerifier.soundness_of_randomInput,
      ``Interactive.OracleVerifier.knowledgeSoundness_of_randomInput] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
